# Notation sheet (Dec 26 to 28)
- `notation-sheet.pdf`: the notation adopted on December 26, 2026. Page 1 says what changed from the first version and why, and gives the rule for the letter of an algebra. Pages 2 and 3 list the notations that the 16 files print.
- Pages 4 and 5 add the notation for ordered structures, adopted on December 27. Page 6 adds clauses, theories and structures, adopted on December 28, and page 7 the same notation for quasi-identities and classes of algebras. Pages 8 to 10 add varieties, quasivarieties, congruences and term conditions, also of December 28.
- Source: `notation-sheet.tex`, `table.tex`, `table-ordered.tex`, `table-horn.tex`, `table-quasi.tex`, `table-varieties.tex`, and `words.sty`, which `../tool/WordsSty.lean` makes from the table `../tool/Voc.lean`.
- To change a symbol, change its row in `../tool/Voc.lean` and run the tool again. The LaTeX files stay readable for the tool, because they name the notation and not the symbol.
