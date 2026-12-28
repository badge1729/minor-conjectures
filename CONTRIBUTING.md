# Entry guide

[Catalog](README.md#catalog) · [Index](problems/README.md)

## Adding a result

1. Pick the next unused number, starting at `0001`. Create `problems/0001-short-name/` using lowercase words separated by hyphens. The folder supplies the permanent ID `MC-0001`. Keep IDs stable when titles change.
2. Add the files below. Use the same source and topic spelling as the [index](problems/README.md) where possible.
3. Run `python scripts/catalog.py build`, `python scripts/catalog.py check` and `python scripts/check_papers.py`. Commit the entry and both updated indexes together. Edit metadata in the entry, since the generated catalog sections are replaced on each build.

### `entry.json`

Copy this template and replace every value. The source is the publication, site or collection. Use the reference for its specific problem number, sequence ID or date. Add aliases or related search terms under keywords. For additional entries from the same source, optionally include a `"related"` object mapping reference labels to HTTPS links, as in [MC-0006](problems/0006-rogers-ramanujan-signs/entry.json).

```json
{
  "title": "Short descriptive title",
  "result": "One sentence stating the conclusion and its scope.",
  "topics": ["Primary topic", "Secondary topic"],
  "keywords": ["alternative name", "search term"],
  "source": "Source name",
  "reference": "Problem identifier",
  "url": "https://example.org/problem",
  "theorem": "Namespace.mainTheorem"
}
```

### `README.md`

Put the paper, direct download, LaTeX, text proof and Lean links immediately below the title. Follow [MC-0001](problems/0001-friedman-nine/) and substitute the new ID and folder name. State the original question and link to the primary source. Give the precise result, including hypotheses, exceptions and any unresolved cases. Explain what was known and credit earlier work.

### Paper and LaTeX source

Provide a standalone `MC-0001.tex` and its compiled `MC-0001.pdf`, substituting the entry ID. Follow the [paper template](problems/0001-friedman-nine/MC-0001.tex). Keep the title, author and ID on the first page, use the ID as the PDF subject and link the formalization to the entry’s `Proof.lean`. State the theorem and give a complete proof with references. Include figures only where they help explain the argument.

In the entry folder, run `tectonic MC-0001.tex` or run `pdflatex MC-0001.tex` twice. Inspect every page and check the log for missing symbols, overflow and unresolved references. When updating MC-0004, also copy `MC-0004.pdf` to `Odd-cycles.pdf` to preserve existing links. The old TeX filename loads the current source.

For a replacement paper with an independent earlier proof, keep the earlier edition in `original/` under the same ID and set `original_theorem` in the entry metadata. Both editions need the PDF, TeX, README, text proof and Lean file. Update the Lean link embedded in the supplement and use the current PDF links from `scripts/catalog.py`. The main reader and download URLs include a hash of the replacement PDF to distinguish it from the earlier cached file.

### `PROOF.md`

Give a self-contained argument. Explain any reduction to a finite computation and why the checked cases suffice. Identify what the formal theorem establishes and any interpretation needed to recover the mathematical statement.

### `Proof.lean`

Use a standalone Lean file with the repository toolchain when possible. Give the main theorem a stable, fully qualified name matching `entry.json`. End the file outside any namespace. The checker appends its own axiom query.

When a result needs a library, isolate its Lake project in the entry folder. Commit `lakefile.toml`, `lake-manifest.json` and the toolchain pin. Provide a `Proof` target that exports the named theorem. The checker builds that target and audits the imported theorem. Document the dependency setup and add the corresponding cache step in CI. See [MC-0005](problems/0005-abc-spectral-radius/#verification).

## Verification

Install [Python 3.10 or later](https://www.python.org/downloads/) and [elan](https://github.com/leanprover/elan). Run the commands from the repository root. The catalog script uses only the standard library. For a full check, first fetch the Mathlib cache in each Lake project using the instructions for [MC-0005](problems/0005-abc-spectral-radius/#verification), [MC-0008](problems/0008-liu-median-bisectors/#verification), [MC-0009](problems/0009-bajnok-weak-sum-free/#verification) and [MC-0010](problems/0010-francis-type-iii/#verification).

The PDF checks require Poppler’s `pdftoppm` and `python -m pip install "pypdf>=6,<7"`. The live check uses `curl` after a push to `main`. It verifies that jsDelivr serves the paper as `application/pdf` and that both jsDelivr and GitHub deliver the committed bytes. If a new version is still cached, rerun the check after the cache refreshes. CI checks the committed files and builds each paper from source in a temporary directory.

| Command | Purpose |
| --- | --- |
| `python scripts/catalog.py build` | Rebuild the catalog and grouped index from entry metadata. |
| `python scripts/catalog.py check` | Check the index, required files, toolchain and all proof files. |
| `python scripts/catalog.py check --core-only` | Check the indexes and standalone proofs, skipping Lake projects. |
| `python scripts/check_papers.py` | Parse each PDF, check its ID and Lean link, render every page and verify the odd-cycles copy. |
| `python scripts/check_papers.py --remote` | Check the browser PDF content type and compare both public copies with the local PDF. |
| `python scripts/catalog.py search "terms"` | Match all terms across the metadata, ignoring case. |
| `lean problems/0001-short-name/Proof.lean` | Check one file after substituting its actual folder name. |

The audit permits only `propext`, `Classical.choice` and `Quot.sound` as dependencies of the named result. A theorem using fewer axioms also passes. Check the mathematical statement against the source by hand. The automated checks cannot establish that the formulation captures the intended problem.
