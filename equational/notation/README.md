# Notation sheet (Dec 26)
- `notation-sheet.pdf`: the notation adopted on December 26, 2026. Page 1 says what changed from the first version and why, and gives the rule for the letter of an algebra. Pages 2 and 3 list the notations that the 16 files print.
- Source: `notation-sheet.tex`, `table.tex`, and `words.sty`, which `../tool/WordsSty.lean` makes from the table `../tool/Voc.lean`.
- To change a symbol, change its row in `../tool/Voc.lean` and run the tool again. The LaTeX files stay readable for the tool, because they name the notation and not the symbol.
