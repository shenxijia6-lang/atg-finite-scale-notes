# Mathematical scope and Lean correspondence

The two drafts number their statements separately. The tables identify the specializations used in each. The [Lean guide](lean/README.md) links the sources and explains how to reproduce the checks.

## Conventions and mathematical hypotheses

- All sites are distinct. Each incident wire contributes one finite-dimensional complex factor. The maps are linear over the complex numbers. Parallel widths multiply. All prices in the papers are in bits. In the slice formulation the right endpoint uses an ordinary transpose, with its two input indices reordered. The slice identities for the coordinate covectors recover the tensor.
- Names without a prefix below start with `ATG.`. The abbreviation **FS** denotes `ATG.FiniteSupplement.` and **S** denotes `ATGSupplement.`. The function `B` is the binary logarithm of a positive integer. In the unmerged wire statements, the sites are numbered from zero. **FS** `cost_units` multiplies a bit cost by the natural logarithm of 2 to give the natural-log cost used by **S**.
- For both main theorems set `noG = true`, $b=0$, $q=1$, $\epsilon=0$ and take one term. The exact constraint is equality to the full diagonal by `exact_three`, `exact_four`, `exact_domain3` and `exact_domain4`. The retained count is $N$. The term and wire formulations agree by `wire_domain_three`, `wire_domain_four` and `wordExact_prices`. Local maps need not be coordinate selections.

## Main paper

| Statement | Parameters and conclusion | Checked declarations |
| --- | --- | --- |
| Theorem 1.1, model | $0<a<1$, integer $d\ge2$, $n\ge1$, $N=d^n$, $T=\log_2 N$. Identical relabeling at all sites, same cost function at height zero and at $h$. | `wordExact_iff`, `wordSequence_eq`, `F3_repeated`, `F3_min` |
| Theorem 1.1, (1.3) | $H\ge0$, $\lvert h\rvert\le H$. Divide the per-copy estimate by $\log_2 d>0$. The lower bound supplies the sign. | `uniform_one_estimate`, `F3_finite`, `F3_upper` |
| Theorem 1.1, (1.4) | Fixed nonzero height gives inner limit 1. At fixed $n$ the zero-height cost is $T$ and the quotient equals 2 when $0<\delta\le\mu/(20N)$. Height limits are punctured and two-sided. | `wire_limits`, `wire_power_finite`, `F3_limits`, `F3_finite`, `exact_size`, `single_block` |
| Theorem 1.1, quadratic coefficients | For $(f_n-1)/h^2$, taking $n$ to infinity first gives $1/(4a(1-a))$. Taking $h$ to zero first gives $1/(2a(1-a))$. The per-bit cost tends to 1 in both orders. | `word_coefficients`, `delta_error` |
| Theorem 1.2, (1.6) | $N\ge2$, $0<v\le1/(6\sqrt N)$, $\lvert u\rvert\le v/2$. Hold $v,N$ fixed. The ordered path gives the minimum. Merged widths in order 12, 23, 34, 13, 24, 14 are $N,N,N,1,1,1$. | `wire_power_Q`, `moving_bounds`, `F4_path`, `Q_exact`, `wire_Q` |
| Theorem 1.2, (1.7) | Hull half-perimeter is constant on the inward interval and has derivative zero at zero. Cost has derivative $-v\log_2(N)/\sqrt{1+v^2}$ there. The outward remainder is bounded by $9u^4/128$. | `wire_crossing`, `F4_crossing`, `F4_full_crossing`, `moving_formula`, `moving_hull_error`, `inward_outward` |
| Corollary 3.3 | $a=1/2$, $N=2^n$, $\delta_n=2^{-n/2}$, $h_n=\sqrt{\delta_n+\delta_n^2}$. For every integer $n\ge16$, the quotient is 2 and the minimizing widths are $N,N,1$. | **FS** `path_wire`, `path_geometry`, `path_minimum` and **S** `midpoint_tree`, `question_five` |

The unmerged four-site power statements specialize to any fixed $N$ by setting $d=N$ and $n=1$. The constant $6N$ in Corollary 2.3 is a sufficient bound. The uniqueness in Proposition 3.2 also follows from the supplement's ordered-block theorem with $m=1$, $K=N$.

For Lemma 2.1 and Proposition 2.2 see **S** `diagonal_approx`, `small_pair`, `triangle_gap`, `product_gap` and **FS** `slice_product`, `single_iff`. Lemma 3.1 uses `sieve_tensor`, `extraction` and `tensor_extract`. The final varying-height implication follows from `one_term_scale`.

The paper uses the endpoint dimension gap to bound the logarithm of a bypass width in Corollary 2.3. The original Lean proofs use `Cap.bridge` with a capacity hypothesis. The three proofs in [CheckRoute.lean](lean/CheckRoute.lean) derive the logarithmic bound and the three-site path criterion from the slice gap. For the four-site theorem, the recorded proof uses `Maps4.gap_data`, `Four.skip_bounds` and `Four.cost_gap`. Agreement concerns the conclusions. The English derivation and the compiled proof terms can take different routes.

## Supplement

| Statement | Specialization | Checked declarations |
| --- | --- | --- |
| Theorem 1.1 and Lemma 2.1 | Positive integers $m,K$, $N=mK$, $0<a<1$, $0\le\delta\le\mu/(20K)$, at most $m$ exact summands. The cap per term is $(l+r)\log_2 K$. The ordered blocks are unique for a fixed output list. Every partition occurs. | **FS** `collinear_rigidity`, `partition_after_widths`, `collinear_converse`, `near_rigidity`, `near_converse` |
| Lemmas 3.1 and 3.2 | Exact total output for the capacity sum. Apply the width bound only to terms with $g\ge K$. The range away from the line includes $\delta=\mu/(20K)$. | **FS** `exact_capacity`, `near_width` and `ATG.Cap.bridge` |
| Lemma 4.1 and Theorem 4.2 | For $yz=N$, feasibility is equivalent to $x\ge N$. The price theorem concerns **four labels on three sites**, including length ties. | **FS** `full_iff`, `four_points_by_length`, `endpoint_open`, `endpoint_tie` and **S** `no_322` |
| Theorem 5.1 | $a=1/2$, $h=0$, $N=3$, $m=b=q=1$, `noG = false`. Absolute error $1/2$ gives relative budget $1/(2\sqrt3)$. One common error tensor controls both cuts. Price $\tfrac12\log_2 6$. | **FS** `half_fixed`, `half_cuts`, `half_explicit_optimum`, `half_minimum`, `half_value` |

## Kernel and semantic checks

Lean 4.32.1 was used with mathlib revision `520045ab14e26149ee970e2e617ca04b09bde5d6`. The original 189-module build passed fresh kernel replay and matched the audited sources byte for byte. A separate check compared the printed types and axiom reports of 141 selected declarations against the audited development. Their combined logical axiom set was `propext`, `Classical.choice` and `Quot.sound`. No proof placeholder or custom axiom appeared in this check. The recorded dependencies of the selected declarations avoid the tracked spectral hypotheses, including the inputs corresponding to Theorems 8.1 and 8.3 of *Arithmetic tensor geometry*, and the open question about a matching upper bound.

The distributed [Lean project](lean/README.md) contains the 177 original modules needed by the import graph of the 141 selected declarations. Each of those modules matches the original snapshot byte for byte. The two import files and [CheckRoute.lean](lean/CheckRoute.lean) bring the build to 180 modules. In a clean project build, the printed types and axiom reports for the original selection matched the earlier check exactly. The three additional slice proofs passed the same axiom check. [Check.lean](lean/Check.lean) lists all 144 declarations.

Kernel replay checks formal propositions with their stated hypotheses. The identification of those propositions with the English text is a provisional semantic check by AI systems of the same family. It does not establish independent peer review, authorship or novelty.
