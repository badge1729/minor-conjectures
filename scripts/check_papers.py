"""Check the published PDF artifacts with pypdf and Poppler."""
import argparse
import subprocess
import tempfile
from pathlib import Path

from pypdf import PdfReader

from catalog import PROBLEMS, download, entries, require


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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remote", action="store_true", help="Also compare downloads from main")
    args = parser.parse_args()
    for entry in entries():
        code, slug = entry["code"], entry["slug"]
        pdf = PROBLEMS / slug / f"{code}.pdf"
        count = inspect(pdf, code, slug)
        names = [pdf.name]
        if code == "MC-0004":
            legacy = pdf.with_name("Odd-cycles.pdf")
            require(legacy.read_bytes() == pdf.read_bytes(), f"Refresh {legacy}")
            names.append(legacy.name)
        if args.remote:
            for name in names:
                url = download(slug, code).rsplit("/", 1)[0] + "/" + name
                data = subprocess.check_output(["curl", "-fsSL", "--max-time", "45",
                                                "--retry", "2", url])
                require(data == pdf.read_bytes(), f"Download differs from local PDF: {url}")
                print(f"Verified download: {name}")
        print(f"{code}: parsed and rendered {count} pages")


if __name__ == "__main__":
    main()
