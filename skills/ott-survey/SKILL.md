---
name: ott-survey
description: Find open problems in type theory and the lambda calculus, and verify whether catalogued ones are still open, keeping targets/open-type-theory/CATALOGUE.md current with dated evidence. Use when asked to look for new open problems, check a problem's status, or review the catalogue.
---

# Survey open problems

The catalogue (`targets/open-type-theory/CATALOGUE.md`) is the queue the `ott-formalize` skill draws from. A wrong "open" wastes days of proving, so every status needs evidence and a date.

## Tools

- **TheoremSearch** (`mcp__theoremsearch__theorem_search`, configured in `.pi/mcp.json`). It indexes arXiv, the Stacks Project, ProofWiki and Lean code (Mathlib, cslib). Arguments:
  - `query`, `n_results`;
  - `formality`: `informal`, `formal` or `both`;
  - `types`, e.g. `conjecture` or `remark`;
  - `tags`: arXiv categories such as `cs.LO`, `math.LO`, `math.CT`;
  - `paper_filter` (arXiv id prefix) and `year_range`.

  Quirks:
  - `types` returns nothing for `question` or `problem`. Conjectures have type `conjecture`, and most "open problem" sentences are under `remark`.
  - Some key papers aren't indexed, for example 2607.27387, 2309.12164 and 2401.16336. Read those at `https://arxiv.org/html/<id>`.
- **arXiv API:** `curl -s 'http://export.arxiv.org/api/query?search_query=abs:%22storage+operator%22&sortBy=submittedDate&max_results=50'`. Quote phrases: unquoted `type theory` matches any paper containing both words.
- **TLCA List of Open Problems:** <http://tlca.di.unito.it/opltlca/>. The problem pages are `opltlcasu*.html`, linked from `opltlca2.html`. Its statuses date from about 2014.

## Checking an entry's status

1. Find the original source and its date, and quote the statement.
2. Look for later work since that date:
   - the authors' later papers;
   - papers that cite the source or repeat its key phrases;
   - TheoremSearch with `year_range` starting at the source's year;
   - for TLCA problems, the list's own "solved" tags.
3. Record the verdict in the catalogue's status table and the entry itself:
   - `open (checked <date>: <searches run>; nothing found)`, or
   - `solved by <reference> (<date>)`, or
   - `partial: <what was shown> (<reference>)`.

   Never write "open" or "solved" without either the searches you ran or a citation.

## Adding an entry

Add a problem only if:
- it has a crisp mathematical statement;
- it's stated as open in a source you can cite;
- its objects can be defined in Lean 4 on Mathlib.

Give each entry a tier:
- **Tier 1:** a short statement needing little beyond Mathlib.
- **Tier 2:** needs a PTS or dependent-type layer first.
- **Out of scope:** needs univalence or other HoTT features. Lean's `Eq` is a proof-irrelevant `Prop`, which forces UIP, so these can't be judged in Lean.

Each entry records:
- the statement;
- its sources;
- the known partial results, which make good calibration targets;
- the status with its date and evidence;
- what definitions it needs.
