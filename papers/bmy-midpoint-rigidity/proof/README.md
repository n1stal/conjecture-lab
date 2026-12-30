# Reproduction and limits
From this directory run **python3 check.py** (Python 3 standard library). Compare stdout to results.txt. The program checks signed-root derivatives on rational samples, orbit closure by modular arithmetic, and a negative control: a smooth perturbation keeping eight circle tangencies, but violating the midpoint condition away from them. The numerical finite difference checks a derived exact value; it is not the analytic proof.

To verify file integrity from the parent directory: **sha256sum -c SHA256SUMS**.
To typeset the PDF: **SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 tectonic --only-cached paper.tex** in a directory with the source and a populated TeX cache. The build used Tectonic 0.17.0; other TeX installations and cache versions need not produce identical PDF bytes. Two passes of ordinary LaTeX with AMS, geometry and hyperref also typeset the source. The proof does not depend on running any code.
