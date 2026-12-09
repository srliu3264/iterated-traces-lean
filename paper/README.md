# Paper

`iterated-traces-lean.pdf` describes the formalization: what was formalized, where the formal
statements differ from the wording of the source, how the library was checked, how it was
produced, and what is missing. Every Lean name in it links to the file in this repository.

To rebuild it:

```sh
latexmk -lualatex iterated-traces-lean.tex
```

It needs LuaLaTeX and the fonts Noto Sans Mono, Noto Sans Math and DejaVu Sans, which are used
for the Lean code.

Three lines near the top of `iterated-traces-lean.tex` hold the author's name and the URLs of
this repository and of the companion repository.
