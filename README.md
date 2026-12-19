# Finite wire costs for a shared index

Two English working drafts on finite tensor restrictions at Euclidean sites. Start with the [main paper](finite-wire-costs.pdf). Each paper is self-contained.

| Document | What it establishes | Files |
| --- | --- | --- |
| Finite wire costs for a shared index near collinearity | At three sites the normalized increment has iterated limits 1 and 2. At four sites motion into a fixed hull lowers cost to first order. | [PDF](finite-wire-costs.pdf) · [AMS source](finite-wire-costs.tex) |
| Equality and finite wire costs on three sites | At the path budget near collinearity, a sum of at most $m$ terms for $mK$ labels must split into ordered diagonal blocks. Two single-term results treat four output labels and a specified half-unit budget. | [PDF](finite-wire-supplement.pdf) · [AMS source](finite-wire-supplement.tex) |
| Mathematical and formal scope | Statement-level correspondence, hypotheses, proof routes and review status. | [Proof status](proof-status.md) |
| Lean formalization | Proofs for both papers, pinned dependencies and checks for 144 declarations. | [Build and verify](lean/README.md) · [Declaration list](lean/Check.lean) |

## Reading the main result

For the points $(0,0)$, $(1,0)$ and $(a,h)$ with fixed $0<a<1$, let $F$ be the least weighted wire length, $T$ the number of bits in the shared label and $\delta$ the increase in hull half-perimeter over the collinear value. For a fixed alphabet of size $d\ge2$ repeated $n\ge1$ times, $T=n\log_2 d$. At height zero the optimum is $T$. For nonzero height the quantity in question is $(F-T)/(\delta T)$.

- Take the number of copies to infinity at a fixed nonzero height, then send the height to zero. The answer is **1**.
- Send the height to zero at any fixed positive number of copies, then let the number of copies grow. The answer is **2**.
- The cost per bit itself has iterated limit 1 in both orders. The difference appears in the coefficient of $h^2$.

The four-site result fixes the label size and the height of the third site before moving the second site. The allowed height range depends on the size. The main paper uses one exact complex restriction. Only Section 5 of the supplement permits errors.

## Verify the formal statements

With Git, elan and Python 3.9 or later installed, run the following from the repository root. See the [Lean guide](lean/README.md) for individual commands and proof locations.

```sh
cd lean
lake exe cache get
python3 verify.py
```

## Build the papers

Use a TeX Live installation with `amsart`, Latin Modern, `mathtools`, `microtype`, `geometry`, `hyperref` and TikZ. Run these commands in the directory containing the sources.

```sh
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error finite-wire-costs.tex
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error finite-wire-supplement.tex
```

Each source includes its bibliography. The drawing lives in the main source. No data files, shell escape or separate bibliography program are needed.

## Draft status

AI systems participated in topic selection, derivations, Lean formalization, checking and writing. Authorship and individual contributions await human confirmation. The comparison with Lean is provisional. Independent peer review and an exhaustive literature search remain outstanding. No claim of priority or publication is made.
