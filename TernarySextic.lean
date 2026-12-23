import TernarySextic.Complex
import TernarySextic.Complex.RepeatedKernel
import TernarySextic.Complex.DoubleGrid
import TernarySextic.Complex.PlaneRegular
import TernarySextic.Complex.EigenProjective
import TernarySextic.Complex.EigenNormalize
import TernarySextic.Complex.EigenIndependence
import TernarySextic.Complex.EigenNodes

/-! # The maximum complex Waring rank of ternary sextics -/

namespace TernarySextic.Cpx
open EigenExceptional

/-- Both types of repeated cubic kernel have a transverse eigensection. -/
theorem transverse_section {F : Poly} (hf : F.IsHomogeneous 6) (hk : RepeatedKernel F) :
    TransverseSection F := by
  cases hk with
  | principal q X M hx hm he h _ => exact principal_transverse hf hx hm h he
  | pencil X p hx hp h _ => exact residual_transverse hf hx hp h

/-- Simple eigenpoints in an affine chart suffice. -/
theorem eigen_bound {F : Poly} (hf : F.IsHomogeneous 6) {P : QuarticColumns}
    (hP : P ∈ gradientLifts F) {p : Fin 13 → Directions} {A : Directions}
    (ha : ∀ i, evDir (p i) A = 1) (hi : Function.Injective p)
    (hp : ∀ i, Eigenpoint P (p i)) (hs : ∀ i, NonsingularAt P (p i)) : Length F 13 :=
  EigenIndependence.bound hf hP ha hi hp hs (EigenOdd.no_cubic_on_chart ha hi hp hs)

/-- The bound for every sextic carrying a nonzero quadratic annihilator. -/
theorem quadratic_bound {F : Poly} (hf : F.IsHomogeneous 6)
    (hk : ¬ Function.Injective (quarticContraction F)) : Length F 13 :=
  Quadric.quadric_bound (fun _ h => double_line_thirteen h) hf hk

/-- Every homogeneous ternary sextic is a sum of at most thirteen powers. -/
theorem upper_thirteen : UpperBound 13 := by
  intro F hf
  by_cases hi : Function.Injective (quarticContraction F)
  case neg => exact quadratic_bound hf hi
  by_cases full : Function.Injective (middle F)
  · exact invertible_thirteen Bezoutian.quartic_sections hf full
  by_cases hr : ∀ q, middle F q = 0 → CubicReduction.RepeatedLine q
  · obtain ⟨P,hP,hs⟩ := transverse_section hf (classify_repeated hi full hr)
    obtain ⟨A,p,ha,hj,hp,hreg⟩ := EigenExceptional.thirteen hs
    exact eigen_bound hf hP ha hj hp hreg
  push_neg at hr
  obtain ⟨q,hq,hred⟩ := hr
  exact QuarticBase.reduced_thirteen Bezoutian.quartic_sections hf hi hq hred

/-- A statement directly in terms of polynomial identities. Zero summands
allow a decomposition of length less than thirteen. -/
theorem sum_of_thirteen_sixth_powers {F : MvPolynomial (Fin 3) ℂ}
    (hf : F.IsHomogeneous 6) :
    ∃ x y z : Fin 13 → ℂ, F = ∑ i, lin (x i) (y i) (z i) ^ 6 :=
  (length_iff_unweighted F 13).mp (upper_thirteen F hf)

/-- The maximum complex Waring rank in degree six and three variables. -/
theorem maximum_thirteen : IsGreatest SexticRanks 13 :=
  maximum_thirteen_iff.mpr upper_thirteen

end TernarySextic.Cpx
