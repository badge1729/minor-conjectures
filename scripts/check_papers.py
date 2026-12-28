"""Check the published PDF artifacts with pypdf and Poppler."""
import argparse
import subprocess
import tempfile
import time
from pathlib import Path

from pypdf import PdfReader

from catalog import PROBLEMS, download, editions, entries, reader, require


def inspect(pdf, code, slug):
    reader = PdfReader(pdf, strict=True)
    require(not reader.is_encrypted and len(reader.pages), f"{pdf}: locked or empty")
    meta = reader.metadata
    require(meta and meta.title and meta.author and meta.subject == code,
            f"{pdf}: missing title, author or catalog ID")
    links = set()
    for number, page in enumerate(reader.pages, 1):
        text = page.extract_text().strip()
        require(text and "??" not in text, f"{pdf}, page {number}: empty or unresolved reference")
        if number == 1:
            require(code in text, f"{pdf}: wrong ID on first page")
        for ref in page.get("/Annots", []):
            action = ref.get_object().get("/A")
            if action:
                links.add(action.get_object().get("/URI"))
    lean = f"https://github.com/badge1729/minor-conjectures/blob/main/problems/{slug}/Proof.lean"
    require(lean in links, f"{pdf}: missing link to the Lean proof")

    with tempfile.TemporaryDirectory() as temp:
        prefix = Path(temp) / "page"
        run = subprocess.run(["pdftoppm", "-gray", "-scale-to", "500", pdf, prefix],
                             check=True, capture_output=True)
        require(b"Syntax Error" not in run.stderr, f"{pdf}: {run.stderr.decode(errors='replace')}")
        pages = list(prefix.parent.glob("page-*.pgm"))
        require(len(pages) == len(reader.pages), f"{pdf}: incomplete render")
        for image in pages:
            # Poppler writes a binary PGM with a three-line header and white = 255.
            pixels = image.read_bytes().split(b"\n", 3)[-1]
            require(sum(pixel < 220 for pixel in pixels) > 100, f"{pdf}: blank {image.stem}")
    return len(reader.pages)


def verify_url(url, expected, inline=False):
    # Retry temporary CDN failures, including a stale copy immediately after a push.
    for delay in (0, 2, 5, 10, 20):
        time.sleep(delay)
        result = subprocess.run(
            ["curl", "-fsSL", "--max-time", "25", "-w", "\\n%{content_type}", url],
            capture_output=True,
        )
        data, _, mime = result.stdout.rpartition(b"\n")
        if result.returncode:
            error = result.stderr.decode(errors="replace").strip()
        elif data != expected:
            error = "published bytes differ"
        elif inline and mime.split(b";")[0] != b"application/pdf":
            error = f"unexpected content type {mime!r}"
        else:
            print(f"Verified {url}")
            return
    raise ValueError(f"{url}: {error}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", action="store_true", help="Check both public PDF routes against main")
    args = parser.parse_args()
    for entry in (edition for e in entries() for edition in editions(e)):
        code, slug = entry["code"], entry["slug"]
        pdf = PROBLEMS / slug / f"{code}.pdf"
        count = inspect(pdf, code, slug)
        urls = [download(slug, code)]
        if code == "MC-0004":
            legacy = pdf.with_name("Odd-cycles.pdf")
            require(legacy.read_bytes() == pdf.read_bytes(), f"Refresh {legacy}")
            urls.append(urls[0].rsplit("/", 1)[0] + "/" + legacy.name)
        if args.remote:
            verify_url(reader(slug, code), pdf.read_bytes(), inline=True)
            for url in urls:
                verify_url(url, pdf.read_bytes())
        print(f"{code} ({slug}): parsed and rendered {count} pages")


if __name__ == "__main__":
    main()
