# Maximum complex Waring rank of ternary sextics

Every complex ternary sextic is a sum of at most **13** sixth powers of linear forms. The sextic $xyz^4+y^4z^2$ requires all 13.

The main theorem in [TernarySextic.lean](TernarySextic.lean) is

```lean
theorem maximum_thirteen : IsGreatest SexticRanks 13
```

Here [`SexticRanks`](TernarySextic/Complex/Rank.lean) contains the complex Waring ranks of **all** homogeneous polynomials of degree six in three variables. The rank is the minimum number of sixth powers of complex linear forms needed to express the polynomial.

* `upper_thirteen` asserts the length bound for every homogeneous sextic.
* `witness_rank` computes the rank of the sextic $xyz^4 + y^4z^2$ as 13.
* `maximum_thirteen` combines the two statements without extra hypotheses.

The definition of [`Length`](TernarySextic/Complex/Basic.lean) uses scalar coefficients and permits zero padding. The theorem `length_iff_unweighted` absorbs the coefficients by taking sixth roots in ℂ. This gives the polynomial identity stated in `sum_of_thirteen_sixth_powers`.

## Build and audit

Install [Elan](https://github.com/leanprover/elan) and Git. From a fresh checkout, run the following in the repository root. Lake uses Lean 4.24.0 and the Mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command runs [Audit.lean](Audit.lean). It prints the definitions, the theorem statements and their axiom dependencies. Check that the line for `TernarySextic.Cpx.maximum_thirteen` lists only `propext`, `Classical.choice` and `Quot.sound`. To run the same build, source scan and dependency checks as GitHub Actions, use Bash and Python 3.

```sh
bash scripts/check.sh
```

To inspect the exact quantifiers and the final result separately, run

```sh
lake env lean --stdin <<'LEAN'
import TernarySextic
open TernarySextic.Cpx
#print TernarySextic.Cpx.Length
#print TernarySextic.Cpx.complexWaringRank
#print TernarySextic.Cpx.SexticRanks
#print TernarySextic.Cpx.UpperBound
#check witness_rank
#check upper_thirteen
#check sum_of_thirteen_sixth_powers
#check maximum_thirteen
#print axioms maximum_thirteen
LEAN
```

## Proof guide

The main proof first checks for a quadratic annihilator. If there is none, the kernel of the middle catalecticant determines which construction applies.

| Case | Mathematical argument | Main files under `TernarySextic/Complex/` |
| --- | --- | --- |
| Apolar quadric | Diagonalize the quadratic. Treat the smooth conic and the pair of lines by binary moments. For a double line lift two binary generators and construct a simple intersection by varying affine lines. | `Quadric.lean`, `Conic.lean`, `DoubleGrid.lean` |
| Reduced cubic | Remove at most one power to obtain a reduced kernel cubic and a free quartic system. A transverse quartic cuts twelve points. | `Reduction.lean`, `Perturb.lean`, `PlaneRegular.lean`, `Bezoutian.lean` |
| Nonzero cubic kernel with only repeated factors | A binary discriminant gives a common double line. The two possible kernels have middle ranks nine and eight. Construct a transverse eigensection and use its thirteen points. | `Pencil.lean`, `RepeatedKernel.lean`, `EigenProjective.lean`, `EigenNodes.lean`, `EigenIndependence.lean` |

For the invertible middle map, `rank_nine_reduction` produces the reduced cubic in the second row. The analytic regular-value argument is in `RegularValue.lean`. The point counts use homogeneous polynomial dimensions and the Nullstellensatz. The final passage from equations to a power decomposition uses `finite_apolarity`.

## Sources

* The rank-13 example is Alessandro De Paris's construction in [High-rank ternary forms of even degree](https://arxiv.org/abs/1706.04604), Proposition 2 with $k=2$. The files `Lower.lean`, `Moments.lean` and `Witness.lean` verify its rank directly.
* The upper bound follows the degree-six argument in Sections 2 and 5 of the manuscript *Maximum complex Waring rank of ternary forms through degree seven*. Proposition 2.2 handles the reduced cubic, Proposition 2.4 treats the double line, and Proposition 5.1 supplies the eigensection construction. The interpretation of eigenvectors by sections of a quotient bundle comes from [Oeding and Ottaviani, Section 3.1](https://arxiv.org/abs/1103.0203). In Lean these sections are triples of cubics and their equations are the three minors.
* For the determinant of divided differences, see [Brazelton, McKean and Pauli, Definition 3.1 and Proposition 3.3](https://arxiv.org/abs/2103.16614). Its diagonal value is the Jacobian. We use this identity to separate simple points and to prove interpolation in the required degrees.
* The initial definitions, the sharp example, and several apolarity and deflation lemmas come from the earlier [TernarySexticLEAN project](https://github.com/daokevin06/TernarySexticLEAN/tree/992de444ab0d70eac78ee467a94989072a9d3038/TernarySextic/Complex).
