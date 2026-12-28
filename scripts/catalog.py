"""Build, search and check the Minor Conjectures catalog. Python 3.10+."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
PROBLEMS = ROOT / "problems"
FIELDS = {"title", "result", "source", "reference", "url", "theorem", "topics", "keywords"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
START, END = "<!-- catalog:start -->", "<!-- catalog:end -->"
RAW = "https://raw.githubusercontent.com/badge1729/minor-conjectures/main/problems"


def paper_path(slug, code):
    path = f"{slug}/{code}.pdf"
    if (PROBLEMS / slug / "original").is_dir():
        # Replaced papers can otherwise show the first edition from a CDN cache.
        digest = hashlib.sha256((PROBLEMS / path).read_bytes()).hexdigest()
        return f"{path}?v={digest[:12]}"
    return path


def reader(slug, code):
    return f"https://cdn.jsdelivr.net/gh/badge1729/minor-conjectures@main/problems/{paper_path(slug, code)}"


def download(slug, code):
    return f"{RAW}/{paper_path(slug, code)}"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_files(slug, code):
    folder = PROBLEMS / slug
    for name in ("README.md", "PROOF.md", "Proof.lean", f"{code}.tex"):
        path = folder / name
        require(path.is_file() and path.read_text("utf-8").strip(), f"Missing or empty: {path}")
    pdf = folder / f"{code}.pdf"
    require(pdf.is_file(), f"Missing paper: {pdf}")
    data = pdf.read_bytes()
    require(data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF"),
            f"Invalid or truncated PDF: {pdf}")
    page = (folder / "README.md").read_text("utf-8")
    for link in (reader(slug, code), f"{code}.tex", download(slug, code)):
        require(f"]({link})" in page, f"{code}: missing entry link to {link}")
    proof = (folder / "PROOF.md").read_text("utf-8")
    require(f"]({reader(slug, code)})" in proof, f"{code}: missing paper in text proof")


def editions(e):
    yield e
    if e["original_theorem"]:
        yield dict(e, slug=e["slug"] + "/original", theorem=e["original_theorem"])


def entries():
    seen = set()
    for folder in sorted(PROBLEMS.iterdir()):
        if folder.name == "README.md":
            continue
        match = re.fullmatch(r"(\d{4})-[a-z0-9]+(?:-[a-z0-9]+)*", folder.name)
        require(match and folder.is_dir(), f"Unexpected entry: {folder}")
        code = "MC-" + match[1]
        require(code not in seen and code != "MC-0000", f"Invalid or duplicate ID: {code}")
        seen.add(code)
        require((folder / "entry.json").is_file(), f"{code}: missing entry.json")
        item = json.loads((folder / "entry.json").read_text("utf-8"))
        require(isinstance(item, dict) and set(item) - {"related", "original_theorem"} == FIELDS, f"{code}: check entry.json fields")
        original = item.pop("original_theorem", None)
        require(bool(original) == (folder / "original").is_dir(),
                f"{code}: original/ and original_theorem must be supplied together")
        related = item.pop("related", {})
        require(isinstance(related, dict), f"{code}: related must map references to URLs")
        for label, link in related.items():
            require(label.strip() and not re.search(r"[\r\n|\[\]]", label)
                    and isinstance(link, str) and link.startswith("https://") and urlsplit(link).netloc
                    and not re.search(r"[\s<>|]", link), f"{code}: invalid related reference")
        for field, value in item.items():
            if field in ("topics", "keywords"):
                require(isinstance(value, list) and value, f"{code}: supply a list for {field}")
            else:
                value = [value]
            for s in value:
                require(isinstance(s, str) and s.strip() == s and s and not re.search(r"[\r\n|]", s),
                        f"{code}: invalid {field}")
        url = urlsplit(item["url"])
        require(url.scheme in ("http", "https") and url.netloc, f"{code}: invalid source URL")
        entry = dict(item, code=code, slug=folder.name, related=related, original_theorem=original)
        for edition in editions(entry):
            require(isinstance(edition["theorem"], str)
                    and re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", edition["theorem"]),
                    f"{code}: invalid theorem name")
            check_files(edition["slug"], code)
        yield entry


def references(e, include_source=False):
    prefix = e["source"] + " · " if include_source else ""
    links = [f"[{prefix}{e['reference']}](<{e['url']}>)"]
    links.extend(f"[{label}](<{url}>)" for label, url in e["related"].items())
    return " · ".join(links)


def render(items):
    if not items:
        empty = "_No results have been added yet._"
        return empty, empty
    rows = ["| Paper | Problem and result | Topics and keywords | Source |",
            "| --- | --- | --- | --- |"]
    grouped = []
    items = sorted(items, key=lambda e: e["code"])
    for e in items:
        terms = ", ".join(e["topics"] + e["keywords"])
        code, slug = e["code"], e["slug"]
        path = f"problems/{slug}"
        supplement = (f"<br>[Original PDF]({reader(slug + '/original', code)})"
                      if e["original_theorem"] else "")
        rows.append(f"| **[{code}.pdf]({reader(slug, code)})**<br>"
                    f"[Download]({download(slug, code)}){supplement} | "
                    f"[{e['title']}]({path}/)<br>{e['result']}<br>"
                    f"[Text proof]({path}/PROOF.md) · [LaTeX]({path}/{code}.tex) · [Lean]({path}/Proof.lean) | "
                    f"{terms} | {references(e, True)} |")
    for field, heading in (("topics", "By topic"), ("source", "By source")):
        groups = {}
        for e in items:
            for label in e[field] if field == "topics" else [e[field]]:
                groups.setdefault(label, []).append(e)
        grouped.append(f"## {heading}")
        for label in sorted(groups, key=str.casefold):
            links = []
            for e in groups[label]:
                code, slug = e["code"], e["slug"]
                supplement = (f"[Original PDF]({reader(slug + '/original', code)}) · "
                              if e["original_theorem"] else "")
                links.append(f"- **[{code}.pdf]({reader(slug, code)})** · [{e['title']}]({slug}/) · "
                             f"[Download]({download(slug, code)}) · [LaTeX]({slug}/{code}.tex) · "
                             f"[Proof]({slug}/PROOF.md) · [Lean]({slug}/Proof.lean) · "
                             f"{supplement}{references(e)}")
            grouped.append(f"### {label}\n\n" + "\n".join(links))
    return "\n".join(rows), "\n\n".join(grouped)


def audit(e):
    path = PROBLEMS / e["slug"] / "Proof.lean"
    name = e["theorem"]
    folder = path.parent
    if (folder / "lakefile.toml").is_file():
        require((folder / "lake-manifest.json").is_file(), f"{folder}: missing dependency lock")
        subprocess.run(["lake", "build", "Proof"], cwd=folder, check=True)
        cmd = ["lake", "env", "lean", "--stdin"]
        source = "import Proof\n"
    else:
        cmd = ["lean", "--stdin"]
        source = path.read_text("utf-8")
    source += f"\n#print axioms {name}\n"
    run = subprocess.run(cmd, cwd=folder, input=source, text=True,
                         encoding="utf-8", stdout=subprocess.PIPE)
    print(e["code"], run.stdout.strip())
    run.check_returncode()
    output = " ".join(run.stdout.split())
    if output.endswith(f"'{name}' does not depend on any axioms"):
        return
    found = re.search(re.escape(f"'{name}' depends on axioms: ") + r"\[([^\]]*)\]$", output)
    require(found and set(found[1].split(", ")) <= ALLOWED, f"{path}: unexpected axiom report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "check", "search"])
    parser.add_argument("terms", nargs="*")
    parser.add_argument("--core-only", action="store_true",
                        help="Check the full catalog but skip proofs with Lake dependencies")
    args = parser.parse_args()
    items = list(entries())
    if args.command == "search":
        terms = " ".join(args.terms).casefold().split()
        matches = 0
        for e in items:
            text = " ".join(str(v) for v in e.values() if v is not None).casefold()
            if all(term in text for term in terms):
                labels = ", ".join([e["reference"], *e["related"]])
                print(f"{e['code']}  {e['title']}  ·  {labels}  ·  problems/{e['slug']}/")
                matches += 1
        print(f"Matches: {matches}")
        return
    for folder, body in zip((ROOT, PROBLEMS), render(items)):
        path = folder / "README.md"
        old = path.read_text("utf-8")
        require(old.count(START) == old.count(END) == 1 and old.index(START) < old.index(END),
                f"{path}: check catalog markers")
        new = old.split(START)[0] + START + "\n" + body + "\n" + END + old.split(END)[1]
        if args.command == "build":
            path.write_text(new, encoding="utf-8", newline="\n")
        else:
            require(old == new, f"{path}: run python scripts/catalog.py build")
    print(f"Catalog entries: {len(items)}")
    if args.command == "check":
        subprocess.run(["lean", "--version"], cwd=ROOT, check=True)
        for entry in items:
            for e in editions(entry):
                if args.core_only and (PROBLEMS / e["slug"] / "lakefile.toml").is_file():
                    print(f"{e['code']} skipped (--core-only)")
                    continue
                audit(e)


if __name__ == "__main__":
    # Keep mathematical symbols intact when Windows redirects the output.
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        raise SystemExit(str(exc)) from exc
