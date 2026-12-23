import TernarySextic.Complex.Conic
import TernarySextic.Complex.Rank

/-!
# Power spanning and finite apolarity

The coefficient of t in a functional applied to (U + tV)^(d+1)
recovers the functional on V U^d. Euler's identity then gives power
spanning by induction, without a generic rank theorem.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

theorem length_iff_unweighted (F : Poly) (n : ℕ) :
    Length F n ↔ ∃ x y z : Fin n → ℂ, F = ∑ i, lin (x i) (y i) (z i) ^ 6 := by
  constructor
  · rintro ⟨c,x,y,z,rfl⟩
    choose b hb using fun i => IsAlgClosed.exists_pow_nat_eq (c i) (by decide : 0 < 6)
    refine ⟨fun i => b i * x i, fun i => b i * y i, fun i => b i * z i, ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    rw [← hb i, map_pow, ← mul_pow]
    congr 1
    simp only [lin, map_mul]
    ring
  · rintro ⟨x,y,z,rfl⟩
    exact ⟨fun _ => 1,x,y,z, by simp⟩

private theorem separate {s : Set Poly} {F : Poly}
    (h : ∀ φ : Module.Dual ℂ Poly, (∀ U ∈ s, φ U = 0) → φ F = 0) :
    F ∈ Submodule.span ℂ s := by
  by_contra hn
  obtain ⟨φ, hφ, he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hφ
  apply h φ
  intro U hu
  have hm : φ U ∈ (Submodule.span ℂ s).map φ :=
    ⟨U, Submodule.subset_span hu, rfl⟩
  rwa [he, Submodule.mem_bot] at hm

/-- The dual apolarity criterion on a finite support. A linear functional
on the whole polynomial ring is used only on its degree-six piece. -/
theorem finite_apolarity {F : Poly} {n : ℕ} (x y z : Fin n → ℂ)
    (h : ∀ φ : Module.Dual ℂ Poly,
      (∀ i, φ (lin (x i) (y i) (z i) ^ 6) = 0) → φ F = 0) :
    Length F n := by
  let v (i : Fin n) := lin (x i) (y i) (z i) ^ 6
  have hm : F ∈ Submodule.span ℂ (Set.range v) :=
    separate (fun φ hφ => h φ fun i => hφ _ ⟨i,rfl⟩)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  exact ⟨c,x,y,z, by simpa only [v, smul_eq_C_mul] using hc.symm⟩

private theorem first_coefficient (d : ℕ) (φ : Module.Dual ℂ Poly) (U V : Poly)
    (h : ∀ t : ℂ, φ ((C t * V + U) ^ (d+1)) = 0) : φ (V * U^d) = 0 := by
  let b (j : ℕ) := φ (V ^ j * U ^ (d + 1 - j) * ↑((d+1).choose j))
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (d+2), Polynomial.C (b j) * Polynomial.X ^ j
  have hz : P = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero, ← h t, add_pow, map_sum]
    unfold P
    rw [Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      mul_pow, ← map_pow, mul_assoc (C _), mul_assoc (C _), C_mul', map_smul, smul_eq_mul]
    simp only [b, mul_assoc, mul_comm]
  have hb := congrArg (fun Q : Polynomial ℂ => Q.coeff 1) hz
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hb
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))] at hb
  · simp only [b, if_true, pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hb
    rw [mul_comm, ← map_natCast (C : ℂ →+* Poly), C_mul', map_smul, smul_eq_mul] at hb
    exact (mul_eq_zero.mp hb).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)
  · intro j _ hj
    simp [Ne.symm hj]

theorem powers_separate (d : ℕ) (F : Poly) (hf : F.IsHomogeneous d)
    (φ : Module.Dual ℂ Poly) (h : ∀ U, IsLinearForm U → φ (U^d) = 0) :
    φ F = 0 := by
  induction d generalizing F φ with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hf
    have hu := h (lin 0 0 0) ⟨0,0,0,rfl⟩
    rw [pow_zero] at hu
    rw [hf, ← mul_one (C _), C_mul', map_smul, hu, smul_zero]
  | succ d ih =>
    have he := congrArg φ hf.sum_X_mul_pderiv
    rw [map_sum, map_nsmul, nsmul_eq_mul] at he
    have hi (i : Fin 3) : φ (X i * pderiv i F) = 0 := by
      have hx : IsLinearForm (X i) := by
        fin_cases i
        · exact ⟨1,0,0,by simp [lin]⟩
        · exact ⟨0,1,0,by simp [lin]⟩
        · exact ⟨0,0,1,by simp [lin]⟩
      apply ih _ hf.pderiv (φ.comp (LinearMap.mulLeft ℂ (X i)))
      intro U hu
      apply first_coefficient d φ U (X i)
      intro t
      apply h
      simpa using combine hx hu t 1
    rw [Finset.sum_eq_zero (fun i _ => hi i)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero d)

theorem exists_length {F : Poly} (hf : F.IsHomogeneous 6) : ∃ n, Length F n := by
  let s := {P : Poly | ∃ U, IsLinearForm U ∧ P = U^6}
  have hm : F ∈ Submodule.span ℂ s :=
    separate (fun φ hφ => powers_separate 6 F hf φ fun U hu => hφ _ ⟨U,hu,rfl⟩)
  clear hf
  induction hm using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨U,hu,rfl⟩ := hp
    exact ⟨1, by simpa using length_one hu 1⟩
  | zero => exact ⟨0,0,0,0,0,by simp⟩
  | add P Q _ _ hp hq =>
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨n+m,length_add hn hm⟩
  | smul a P _ hp =>
    obtain ⟨n,c,x,y,z,rfl⟩ := hp
    refine ⟨n,fun i => a * c i,x,y,z,?_⟩
    simp only [smul_eq_C_mul, Finset.mul_sum, map_mul, mul_assoc]

theorem rank_finite {F : Poly} (hf : F.IsHomogeneous 6) : complexWaringRank F < ⊤ := by
  obtain ⟨n,hn⟩ := exists_length hf
  exact lt_of_le_of_lt ((rank_le_iff F n).mpr hn) (WithTop.coe_lt_top n)

end TernarySextic.Cpx
