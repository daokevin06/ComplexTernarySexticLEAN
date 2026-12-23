import TernarySextic.Complex.Intersection
import TernarySextic.Complex.Reduced

/-!
# Reduction of the invertible middle case to a geometric intersection

First remove one power to produce a reduced cubic and a quartic system
without base points. The construction of a transverse section in
PlaneRegular supplies the twelve remaining powers.
-/

noncomputable section
namespace TernarySextic.Cpx
open CubicReduction

def MiddleRank (F : Poly) := Module.finrank ℂ (LinearMap.range (middle F))

theorem rank_nine_reduction {F : Poly} (hf : F.IsHomogeneous 6)
    (hinj : Function.Injective (middle F)) :
    ∃ (H : Poly) (q : CubicCoords), H.IsHomogeneous 6 ∧ MiddleRank H = 9 ∧
      LinearMap.ker (middle H) = Submodule.span ℂ {q} ∧ ¬ RepeatedLine q ∧
      QuarticsFree H ∧ ∀ n, Length H n → Length F (n + 1) := by
  obtain ⟨m,hm⟩ := exists_length hf
  obtain ⟨x,y,z,q,hq,he,hred⟩ := exists_reduced_deflation hm hinj
  have hr := rank_middle_deflated hinj hq he
  exact ⟨deflated F q x y z,q,deflated_homogeneous hf q x y z,hr,
    ker_middle_deflated hinj hq he,hred,quartics_free hr.ge,fun _ h => length_of_deflated h⟩

/-- The plane section property proved by Bezoutian.quartic_sections. -/
def QuarticSection : Prop :=
  ∀ (H : Poly) (q : CubicCoords), H.IsHomogeneous 6 → middle H q = 0 →
    ¬ RepeatedLine q → QuarticsFree H →
    ∃ (P : Module.Dual ℂ QuarticColumns) (x y z : Fin 12 → ℂ),
      (∀ u, P (quarticContraction H u) = 0) ∧ GeneratedInSix x y z q P

theorem reduced_cubic_twelve (section_exists : QuarticSection)
    {H : Poly} (hh : H.IsHomogeneous 6) {q : CubicCoords}
    (hq : middle H q = 0) (hred : ¬ RepeatedLine q) (hfree : QuarticsFree H) :
    Length H 12 := by
  obtain ⟨P,x,y,z,hP,h⟩ := section_exists H q hh hq hred hfree
  exact length_of_apolar_intersection hh hq hP h

theorem invertible_thirteen (section_exists : QuarticSection)
    {F : Poly} (hf : F.IsHomogeneous 6)
    (hinj : Function.Injective (middle F)) : Length F 13 := by
  obtain ⟨H,q,hh,_,hk,hred,hfree,h⟩ := rank_nine_reduction hf hinj
  have hq : q ∈ LinearMap.ker (middle H) := by
    rw [hk]
    exact Submodule.subset_span (Set.mem_singleton _)
  exact h 12 (reduced_cubic_twelve section_exists hh (LinearMap.mem_ker.mp hq) hred hfree)

end TernarySextic.Cpx
