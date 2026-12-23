import TernarySextic.Complex.PlaneParameter
import TernarySextic.Complex.PlaneNodes
import TernarySextic.Complex.Singular

/-!
# A transverse apolar quartic through no singularities

Choose a line through a point off the cubic. Only finitely many cubic
points lie on it. Avoid these points and the finitely many singularities
when choosing a regular parameter. Homogeneity transports the Jacobian
test from the affine chart to arbitrary representatives.
-/

noncomputable section
namespace TernarySextic.Cpx.Bezoutian
open CubicReduction

open Polynomial in
private def lineTest (q : CubicCoords) (x e : Directions) : Polynomial ℂ :=
  let b := fun j => C (x j) + X * C (e j)
  ∑ i, b (cubicAxes i).1 * b (cubicAxes i).2.1 * b (cubicAxes i).2.2 * C (q i)

private theorem eval_lineTest (q : CubicCoords) (x e : Directions) (t : ℂ) :
    (lineTest q x e).eval t = value q (x+t • e) := by
  rw [value_sum]
  simp only [lineTest,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_C,Polynomial.eval_X,V_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

private theorem finite_line {q : CubicCoords} (hn : q ≠ 0) :
    ∃ (A : Directions) (s : Set Directions), s.Finite ∧
      ∀ p : Directions, value q p = 0 → evDir p A = 0 → ∃ u ∈ s, ∃ c : ℂ, p = c • u := by
  obtain ⟨x,hx,_⟩ := common_point hn hn
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    have hz : x = 0 := funext h
    exact hx (by simp [hz,value_sum,V_apply])
  have perm : ∀ i : Fin 3, ∃ j k : Fin 3,
      i ≠ j ∧ j ≠ k ∧ ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨j,k,hij,hjk,hijk⟩ := perm i
  let e : Directions := Pi.single j 1
  let A := x i • (Pi.single k 1 : Directions) - x k • (Pi.single i 1 : Directions)
  let g (t : ℂ) := x+t • e
  have hf : lineTest q x e ≠ 0 := by
    intro hz
    have h := eval_lineTest q x e 0
    rw [hz,Polynomial.eval_zero,zero_smul,add_zero] at h
    exact hx h.symm
  let R := {t : ℂ | (lineTest q x e).IsRoot t}
  have hr : R.Finite := Polynomial.finite_setOf_isRoot hf
  refine ⟨A,insert e (g '' R),(hr.image g).insert e,?_⟩
  intro p hp he
  unfold A at he
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,evDir_single,evDir_single] at he
  let a := p i / x i
  let b := p j - a*x j
  have eq : p = a • x + b • e := by
    funext l
    rcases hijk l with rfl | rfl | rfl
    · simp [a,e,hij,div_mul_cancel₀ _ hi]
    · simp [e,b]
    · simp [e,hjk.symm,a]
      rw [div_mul_eq_mul_div,eq_div_iff hi,mul_comm,mul_comm (p i)]
      exact sub_eq_zero.mp he
  by_cases ha : a = 0
  · exact ⟨e,Set.mem_insert _ _,b,by simpa [ha] using eq⟩
  have hpg : p = a • g (b/a) := by
    rw [eq]
    unfold g
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ha]
  have ht : b/a ∈ R := by
    change (lineTest q x e).eval (b/a) = 0
    rw [eval_lineTest]
    rw [hpg,value_smul] at hp
    exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ ha)
  exact ⟨g (b/a),Set.mem_insert_of_mem _ (Set.mem_image_of_mem g ht),a,hpg⟩

private theorem finite_bad {q : CubicCoords} (hr : ¬ RepeatedLine q) :
    ∃ (A : Directions) (s : Set Directions), s.Finite ∧
      ∀ x : Directions, x ≠ 0 → value q x = 0 →
      (evDir x A = 0 ∨ (cubicDiff q).d x x = 0) → ∃ u ∈ s, ∃ c : ℂ, x = c • u := by
  have hn : q ≠ 0 := by
    rintro rfl
    exact hr ⟨0,0,fun p => by simp [value]⟩
  obtain ⟨A,s,hs,he⟩ := finite_line hn
  obtain ⟨r,hr',hf⟩ := finite_singular hr
  refine ⟨A,s ∪ r,hs.union hr',?_⟩
  intro x hx hq h
  rcases h with hA | hD
  · obtain ⟨u,hu,hc⟩ := he x hq hA
    exact ⟨u,Or.inl hu,hc⟩
  have hpart (v : Directions) : part (value q) x v = 0 := by
    have h := (Transverse.diagonal (cubicDiff q) x v).unique
      (EigenExceptional.value_derivative q x v)
    rw [hD,map_zero] at h
    simp only [tangent,map_sub,map_smul,smul_eq_mul] at h
    exact h.symm
  obtain ⟨u,hu,hc⟩ := hf x hx hpart
  exact ⟨u,Or.inr hu,hc⟩


private theorem both_smul {n : ℕ} {f : Directions → Directions → ℂ} (h : Mixed n f)
    (x : Directions) (c : ℂ) : f (c • x) (c • x) = c^n * f x x := by
  induction h with
  | monomial l m =>
    simp only [word_smul,pow_add]
    ring
  | add _ _ h k => simp only [h,k,mul_add]
  | scale _ _ h =>
    simp only [h]
    ring

/-- An apolar quartic cuts the reduced cubic transversely and avoids
the chosen line at infinity. -/
theorem regular_sections : RegularSections := by
  intro F q _ _ hr hf
  obtain ⟨A,s,hs,he⟩ := finite_bad hr
  obtain ⟨P,hP,ha,h⟩ := parameter_regular A q hf hs
  have good (x : Directions) (hx : x ≠ 0) (hq : value q x = 0) (hp : quartic P x = 0) :
      evDir x A ≠ 0 ∧ (cubicDiff q).d x x ≠ 0 := by
    have avoid : ¬ (evDir x A = 0 ∨ (cubicDiff q).d x x = 0) := by
      intro bad
      obtain ⟨u,hu,c,hc⟩ := he x hx hq bad
      have hn : c ≠ 0 := by
        rintro rfl
        exact hx (by simpa using hc)
      have hm : u ≠ 0 := by
        rintro rfl
        exact hx (by simpa using hc)
      rw [hc,quartic_smul] at hp
      exact mul_ne_zero (pow_ne_zero _ hn) (ha u hu hm) hp
    exact not_or.mp avoid
  refine ⟨P,A,hP,?_⟩
  intro x hx hq hp
  obtain ⟨hn,_⟩ := good x hx hq hp
  let c := (evDir x A)⁻¹
  have hy : c • x ≠ 0 := smul_ne_zero (inv_ne_zero hn) hx
  have hq' : value q (c • x) = 0 := by rw [value_smul,hq,mul_zero]
  have hp' : quartic P (c • x) = 0 := by rw [quartic_smul,hp,mul_zero]
  have he' : evDir (c • x) A = 1 := by
    rw [swap_ev,map_smul,smul_eq_mul,swap_ev]
    exact inv_mul_cancel₀ hn
  have hd : bez A q P (c • x) (c • x) ≠ 0 :=
    h _ he' hq' hp' (good _ hy hq' hp').2
  rw [both_smul (degree_bez A)] at hd
  exact ⟨hn,right_ne_zero_of_mul hd⟩

theorem quartic_sections : QuarticSection :=
  section_of_regular regular_sections

end TernarySextic.Cpx.Bezoutian
