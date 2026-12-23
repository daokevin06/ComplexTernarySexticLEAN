import TernarySextic.Complex.Pencil

/-!
# Singularities of a reduced ternary cubic

Write two singular points as the first two coordinate points. The
only possible terms are xyz, xz², yz² and z³. The first coefficient
is nonzero by reducedness. The first two partial derivatives give
two coordinate points on z = 0 and at most one other singularity.
-/

noncomputable section
namespace TernarySextic.Cpx.CubicReduction

private def columns (p r s : Point) : Point →ₗ[ℂ] Point where
  toFun x := x 0 • p + x 1 • r + x 2 • s
  map_add' x y := by
    simp [add_smul]
    abel
  map_smul' c x := by simp [smul_add,mul_smul]

private theorem basis_through {p r : Point} (hp : p ≠ 0) (hr : ¬ ∃ c : ℂ, r = c • p) :
    ∃ B : Point ≃ₗ[ℂ] Point, ∃ s : Point, ∀ x : Point, B x = x 0 • p + x 1 • r + x 2 • s := by
  let D := columns p r 0
  have hn : ¬ Function.Surjective D := by
    intro hs
    have hi := LinearMap.injective_iff_surjective.mpr hs
    have he : D ![0,0,1] = D 0 := by simp [D,columns]
    exact one_ne_zero (congrFun (hi he) 2 : (1 : ℂ) = 0)
  unfold Function.Surjective at hn
  push_neg at hn
  obtain ⟨s,hs⟩ := hn
  have h : Function.Injective (columns p r s) := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro x hx
    change x 0 • p + x 1 • r + x 2 • s = 0 at hx
    have h₂ : x 2 = 0 := by
      by_contra ne
      have e : x 2 • s = -(x 0 • p + x 1 • r) := eq_neg_of_add_eq_zero_right hx
      apply hs ![-(x 2)⁻¹*x 0,-(x 2)⁻¹*x 1,0]
      calc
        _ = -(x 2)⁻¹ • (x 0 • p + x 1 • r) := by simp [D,columns,smul_add,mul_smul]
        _ = s := by rw [neg_smul,← smul_neg,← e,inv_smul_smul₀ ne]
    rw [h₂,zero_smul,add_zero] at hx
    have h₁ : x 1 = 0 := by
      by_contra ne
      apply hr
      refine ⟨-(x 1)⁻¹ * x 0,?_⟩
      rw [mul_smul,neg_smul,← smul_neg,← eq_neg_of_add_eq_zero_right hx,inv_smul_smul₀ ne]
    rw [h₁, zero_smul, add_zero,smul_eq_zero] at hx
    have h₀ := hx.resolve_right hp
    rw [Submodule.mem_bot]
    funext i
    fin_cases i <;> simp [h₀,h₁,h₂]
  exact ⟨LinearEquiv.ofBijective _ ⟨h,LinearMap.injective_iff_surjective.mp h⟩,s,fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
private theorem expansion (q : CubicCoords) (p r s : Point) (x y z : ℂ) :
    value q (x • p + y • r + z • s) =
      x^3 * value q p + y^3 * value q r + z^3 * value q s +
      x^2*y * part (value q) p r + x^2*z * part (value q) p s +
      y^2*x * part (value q) r p + y^2*z * part (value q) r s +
      z^2*x * part (value q) s p + z^2*y * part (value q) s r +
      x*y*z * (part (value q) (p+r) s - part (value q) p s - part (value q) r s) := by
  simp only [part, value_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [V_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem singular_zero {q : CubicCoords} {p : Point}
    (h : ∀ v, part (value q) p v = 0) : value q p = 0 := by
  have he : part (value q) p p = 3 * value q p := by
    simp only [part,value_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [V_apply, Pi.add_apply, Pi.sub_apply]
    ring
  rw [h,eq_comm,mul_eq_zero] at he
  exact he.resolve_left (by norm_num)

private theorem normal {q : CubicCoords} (h : ¬ RepeatedLine q) {p r : Point}
    (hp : p ≠ 0) (hr : ¬ ∃ c : ℂ, r = c • p)
    (ha : ∀ v, part (value q) p v = 0) (hb : ∀ v, part (value q) r v = 0) :
    ∃ (B : Point ≃ₗ[ℂ] Point) (a b c d : ℂ), a ≠ 0 ∧
      ∀ x : Point, value q (B x) =
        a * x 0 * x 1 * x 2 + (b*x 0+c*x 1+d*x 2) * x 2 ^ 2 := by
  obtain ⟨B,s,e⟩ := basis_through hp hr
  let a := part (value q) (p+r) s
  let b := part (value q) s p
  let c := part (value q) s r
  let d := value q s
  have he (x : Point) : value q (B x) =
      a * x 0 * x 1 * x 2 + (b*x 0+c*x 1+d*x 2) * x 2 ^ 2 := by
    rw [e, expansion, singular_zero ha, singular_zero hb, ha, ha, hb, hb]
    unfold a b c d
    ring
  refine ⟨B,a,b,c,d,?_,he⟩
  intro hz
  apply h
  let L (i : Fin 3) : Form := (LinearMap.proj i).comp B.symm.toLinearMap
  refine ⟨L 2,b • L 0 + c • L 1 + d • L 2,fun v => ?_⟩
  have hv := he (B.symm v)
  rw [B.apply_symm_apply,hz] at hv
  rw [hv]
  simp [L,mul_comm]

private theorem third (a b c : ℂ) : ![a,b,c] 2 = c := rfl

private theorem finite_in_chart {q : CubicCoords} (B : Point ≃ₗ[ℂ] Point)
    {a b c d : ℂ} (ha : a ≠ 0)
    (h : ∀ x : Point, value q (B x) =
      a * x 0 * x 1 * x 2 + (b*x 0+c*x 1+d*x 2) * x 2 ^ 2)
    {x : Point} (hs : ∀ v, part (value q) (B x) v = 0) :
    x = x 0 • (![1,0,0] : Point) ∨ x = x 1 • (![0,1,0] : Point) ∨
      x = x 2 • (![-c/a,-b/a,1] : Point) := by
  have e (v : Point) := hs (B v)
  simp only [part, ← map_add, ← map_sub,h,Pi.add_apply,Pi.sub_apply] at e
  have ez := e ![0,0,1]
  have ex := e ![1,0,0]
  have ey := e ![0,1,0]
  norm_num [third] at ex ey ez
  by_cases hz : x 2 = 0
  · have hxy : a * x 0 * x 1 = 0 := by
      rw [hz] at ez
      linear_combination ez
    rcases (mul_eq_zero.mp hxy) with hx | hy
    · right
      left
      have h₀ := (mul_eq_zero.mp hx).resolve_left ha
      funext i
      fin_cases i <;> simp [h₀,hz,third]
    · left
      funext i
      fin_cases i <;> simp [hy,hz,third]
  right
  right
  have gx : a*x 0+c*x 2 = 0 := by
    apply mul_right_cancel₀ hz
    linear_combination ey / 2
  have gy : a*x 1+b*x 2 = 0 := by
    apply mul_right_cancel₀ hz
    linear_combination ex / 2
  funext i
  fin_cases i <;> simp [third]
  · field_simp
    linear_combination gx
  · field_simp
    linear_combination gy

/-- A reduced cubic has at most three projective singularities. -/
theorem finite_singular {q : CubicCoords} (h : ¬ RepeatedLine q) :
    ∃ s : Set Directions, s.Finite ∧ ∀ p : Directions, p ≠ 0 →
      (∀ v, part (value q) p v = 0) → ∃ u ∈ s, ∃ c : ℂ, p = c • u := by
  by_cases he : ∃ p : Point, p ≠ 0 ∧ ∀ v, part (value q) p v = 0
  case neg =>
    exact ⟨∅,Set.finite_empty,fun p hp hs => (he ⟨p,hp,hs⟩).elim⟩
  obtain ⟨p,hp,h₁⟩ := he
  by_cases hd : ∃ r : Point, (¬ ∃ c : ℂ, r = c • p) ∧ ∀ v, part (value q) r v = 0
  case neg =>
    refine ⟨{p}, Set.finite_singleton _, fun r _ hr => ⟨p,rfl,?_⟩⟩
    exact Classical.byContradiction fun hn => hd ⟨r,hn,hr⟩
  obtain ⟨r,hr,h₂⟩ := hd
  obtain ⟨B,a,b,c,d,ha,hh⟩ := normal h hp hr h₁ h₂
  refine ⟨{B ![1,0,0],B ![0,1,0],B ![-c/a,-b/a,1]}, by simp, ?_⟩
  intro t _ ht
  obtain ⟨x,rfl⟩ := B.surjective t
  rcases finite_in_chart B ha hh ht with e | e | e
  · exact ⟨_,Set.mem_insert _ _,x 0,(congrArg B e).trans (map_smul _ _ _)⟩
  · exact ⟨B ![0,1,0],by simp,x 1,(congrArg B e).trans (map_smul _ _ _)⟩
  · exact ⟨B ![-c/a,-b/a,1],by simp,x 2,(congrArg B e).trans (map_smul _ _ _)⟩

end TernarySextic.Cpx.CubicReduction
