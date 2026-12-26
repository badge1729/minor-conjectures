# Entry guide

[Catalog](README.md#catalog) · [Index](problems/README.md)

## Adding a result

1. Pick the next unused number, starting at `0001`. Create `problems/0001-short-name/` using lowercase words separated by hyphens. The folder supplies the permanent ID `MC-0001`. Keep IDs stable when titles change.
2. Add the four files below. Use the same source and topic spelling as the [index](problems/README.md) where possible.
3. Run `python scripts/catalog.py build`, then `python scripts/catalog.py check`. Commit the entry and both updated indexes together. Edit metadata in the entry, since the generated catalog sections are replaced on each build.

### `entry.json`

Copy this template and replace every value. The source is the publication, site or collection. Use the reference for its specific problem number, sequence ID or date. Add aliases or related search terms under keywords.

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

Start with the title. State the original question and link to the primary source. Give the precise result, including hypotheses, exceptions and any unresolved cases. Explain what was known and credit earlier work. Link to [the written proof](#proofmd) and [the Lean file](#prooflean) using relative links in the entry.

### `PROOF.md`

Give a self-contained argument. Explain any reduction to a finite computation and why the checked cases suffice. Identify what the formal theorem establishes and any interpretation needed to recover the mathematical statement.

### `Proof.lean`

Use a standalone Lean file with the repository toolchain and no project dependencies. Give the main theorem a stable, fully qualified name matching `entry.json`. End the file outside any namespace. The checker appends its own axiom query.

## Verification

Install [Python 3.10 or later](https://www.python.org/downloads/) and [elan](https://github.com/leanprover/elan). Run the commands from the repository root. No Python packages are needed.

| Command | Purpose |
| --- | --- |
| `python scripts/catalog.py build` | Rebuild the catalog and grouped index from entry metadata. |
| `python scripts/catalog.py check` | Check the index, required files, toolchain and all proof files. |
| `python scripts/catalog.py search "terms"` | Match all terms across the metadata, ignoring case. |
| `lean problems/0001-short-name/Proof.lean` | Check one file after substituting its actual folder name. |

The audit permits only `propext`, `Classical.choice` and `Quot.sound` as dependencies of the named result. A theorem using fewer axioms also passes. Check the mathematical statement against the source by hand. The automated checks cannot establish that the formulation captures the intended problem.
