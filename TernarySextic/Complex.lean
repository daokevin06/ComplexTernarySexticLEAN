import TernarySextic.Complex.Dimension
import TernarySextic.Complex.Reduction
import TernarySextic.Complex.Generic
import TernarySextic.Complex.Moments

/-! # Complex Waring rank of ternary sextics -/

namespace TernarySextic.Cpx

theorem witness_rank_le : complexWaringRank witness ≤ 13 :=
  (rank_le_iff witness 13).mpr witness_thirteen

/-- Theorem 1. Sharpness for the explicit sextic, allowing padding by zero. -/
theorem witness_exact (n : ℕ) : Length witness n ↔ 13 ≤ n := by
  constructor
  · intro h
    by_contra hlt
    exact witness_not_twelve (length_mono h (by omega))
  · exact length_mono witness_thirteen

theorem witness_rank : complexWaringRank witness = 13 := by
  classical
  have h : ∃ n, Length witness n := ⟨13, witness_thirteen⟩
  have he : Nat.find h = 13 := le_antisymm (Nat.find_min' h witness_thirteen)
    ((witness_exact _).1 (Nat.find_spec h))
  unfold complexWaringRank
  rw [dif_pos h, he]
  norm_num

theorem thirteen_attained : (13 : WithTop ℕ) ∈ SexticRanks :=
  ⟨witness, witness_homogeneous, witness_rank⟩

/-- The sharp example reduces the maximum to the universal bound. -/
theorem maximum_thirteen_iff : IsGreatest SexticRanks 13 ↔ UpperBound 13 := by
  constructor
  · intro h F hf
    exact (rank_le_iff F 13).mp (h.2 (show complexWaringRank F ∈ SexticRanks from ⟨F,hf,rfl⟩))
  · intro h
    refine ⟨thirteen_attained, ?_⟩
    rintro r ⟨F,hf,rfl⟩
    exact (rank_le_iff F 13).mpr (h F hf)

open CubicReduction

/-- Geometric input stated using point coordinates and two linear rank tests. -/
def SectionRanks : Prop :=
  ∀ (F : Poly) (q : CubicCoords), F.IsHomogeneous 6 → middle F q = 0 →
    ¬ RepeatedLine q → QuarticsFree F →
    ∃ (P : Module.Dual ℂ QuarticColumns) (x y z : Fin 12 → ℂ),
      (∀ u, P (quarticContraction F u) = 0) ∧
      (∀ i, cubicEval (x i) (y i) (z i) q = 0) ∧
      (∀ i, P (fourthPower ![x i,y i,z i]) = 0) ∧
      Function.Injective (multiples q P) ∧ Function.Surjective (sampleTests x y z)

theorem quarticSection_of_ranks (s : SectionRanks) : QuarticSection := by
  intro F q hf hq hr hb
  obtain ⟨P,x,y,z,hP,hc,hp,hi,hs⟩ := s F q hf hq hr hb
  exact ⟨P,x,y,z,hP,generated_of_ranks hc hp hi hs⟩

end TernarySextic.Cpx
