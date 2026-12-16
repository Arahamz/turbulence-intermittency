# The paper

Author: Arash Hamzehloo, ETH Zurich, 2026

*Structure-function exponents compatible with the four-fifths law and the onset of
intermittency in Burgers flow.*

The paper is available on arXiv as
[arXiv:2612.26698](https://arxiv.org/abs/2612.26698).

| File | Content |
| --- | --- |
| `main.tex` | the main LaTeX file: page layout and title block; it inputs the files below |
| `title.tex`, `macros.tex` | the title and the shared notation and theorem environments |
| `sections/` | the abstract, the nine sections, the end matter and the four appendices |
| `refs.bib` | the bibliography |
| `main.bbl` | the bibliography as BibTeX formats it, which arXiv reads |
| `figures/fig1-overview.eps` to `fig9-collapse.eps` | the nine figures, drawn by `../analysis/figures/make_figures.py` |
| `figures/fig1-overview.pdf` to `fig9-collapse.pdf` | the same figures as PDF, converted by `build.sh` with `epstopdf`; pdfLaTeX reads these |
| `main.pdf` | the compiled paper |
| `build.sh` | compiles `main.pdf` |
| `package.sh` | tests the source archive for arXiv and Overleaf, then writes `arxiv_submission.zip` |
| `refs_verification.md` | how each bibliography entry was checked against its record |
| `arxiv_metadata.txt` | title, abstract within the arXiv limit of 1920 characters, comments, MSC classes and suggested categories for the submission form |

## Compiling

```
sh build.sh              # pdfLaTeX and BibTeX through latexmk
sh build.sh --figures    # redraw the figures first
```

The paper is compiled with pdfLaTeX and BibTeX through `latexmk`. pdfLaTeX reads the PDF
copies of the EPS figures. `build.sh` makes a copy with `epstopdf` when it is missing or older
than its EPS file, and always after `--figures`. `build.sh` needs TeX Live with `latexmk`,
`epstopdf` and the `newtx` fonts, Ghostscript, and `python3`; redrawing the figures also needs
`latex` and `dvips`. Before compiling it checks that the Lean statements reproduced in
Appendix C (`sections/appC-lean.tex`) agree character for character with the sources in
`../Intermittency`.

## The arXiv archive

```
sh package.sh
```

The archive holds only the files that compile the paper: `main.tex`, `title.tex`,
`macros.tex`, the folder `sections/`, the folder `figures/` with the nine PDF figures,
`refs.bib` and `main.bbl`. Its section files and figures are those that LaTeX read during
`build.sh`, as recorded in `main.fls`. arXiv reads `main.bbl`, and Overleaf runs BibTeX on
`refs.bib`. The Lean library, the analysis code and the logs stay in this repository.

The script needs the tools of `build.sh`, `zip` and `pdfinfo`. It first runs `build.sh` with
fresh PDF copies of the figures. Then it compiles the staged files twice, each time in an
empty folder. The first test approximates arXiv's pdflatex processing: it runs pdfLaTeX three
times with `main.bbl`, without BibTeX and without shell escape, with the options of arXiv's
log. The second test follows Overleaf: `latexmk` with pdfLaTeX and BibTeX under the job name
`output`.

If a test stops, leaves an undefined citation or reference, or reports a BibTeX problem, the
script writes no archive. It also stops if the arXiv test gives a page count other than that
of `main.pdf`. Before the tests, it checks the file names, the source files
and the metadata of the PDF figures (document information, custom fields and XMP) for common
forms of machine paths, such as a home folder, for the name of the user account and for
e-mail addresses other than the author's. A match stops the script. The tests used TeX Live
2026; arXiv uses TeX Live 2025 by default.

The arXiv submission uses `main.tex` as the top-level file and `pdflatex` as the processor. To
compile the archive on Overleaf, upload the zip file as a new project. The main document is
`main.tex` and the compiler is pdfLaTeX, the default.
