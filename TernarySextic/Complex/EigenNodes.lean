import TernarySextic.Complex.EigenCount
import TernarySextic.Complex.EigenProjective
import TernarySextic.Complex.PlaneNodes

/-!
# Thirteen simple eigenpoints

At a transverse eigenpoint choose two minors with independent
differentials. Their divided differences give a degree-six separator.
Cramer's rule makes its class supported on that ray.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenCount
open MvPolynomial CubicReduction PlaneCount Bezoutian EigenExceptional

set_option maxHeartbeats 1500000

private theorem third {α : Type} (a b c : α) : ![a,b,c] 2 = c := rfl

private theorem lagrange (x y a b : Directions) :
    evDir x a * evDir y b - evDir x b * evDir y a =
      evDir (cross x y) (cross a b) := by
  simp [evDir,cross,third]
  ring

private theorem eval_cross (P : QuarticColumns) (x a b : Directions) :
    quartic (eigenMinor P a b) x = evDir (cross x (eigenEval x P)) (cross a b) := by
  rw [quartic,eigenMinor_eval,← lagrange,← eigenEval_pair,← eigenEval_pair,
    EigenExceptional.flip b (eigenEval x P),EigenExceptional.flip a (eigenEval x P)]

private theorem all_minors {P : QuarticColumns} {x : Directions}
    (hx : x ≠ 0) (h : ∀ a b, quartic (eigenMinor P a b) x = 0) :
    Eigenpoint P x := by
  obtain ⟨Y,hY⟩ := unit_vector (form_ne hx)
  refine ⟨value (P Y) x,?_⟩
  intro L
  have e := h Y L
  rw [quartic,eigenMinor_eval,hY,one_mul,sub_eq_zero,mul_comm] at e
  exact e

private theorem radial {x : Directions} {Q : Module.Dual ℂ QuarticColumns}
    (h : quartic Q x = 0) : evDir x ((quarticDiff Q).d x x) = 0 := by
  have e : (fun t : ℂ => quartic Q (x+t • x)) = fun _ => 0 := by
    funext t
    rw [show x+t • x = (1+t) • x by rw [add_smul,one_smul], quartic_smul,h,mul_zero]
  have hd := Transverse.diagonal (quarticDiff Q) x x
  rw [e] at hd
  exact hd.unique (hasDerivAt_const _ _)

private theorem regular_pair {P : QuarticColumns} {x A : Directions}
    (ha : evDir x A ≠ 0) (he : Eigenpoint P x) (hs : NonsingularAt P x) :
    ∃ Y L M, det A ((quarticDiff (eigenMinor P Y L)).d x x)
      ((quarticDiff (eigenMinor P Y M)).d x x) ≠ 0 := by
  obtain ⟨Y,L,M,v,w,hY,hL,hM,hv,hw,hd⟩ := hs
  let B := (quarticDiff (eigenMinor P Y L)).d x x
  let C := (quarticDiff (eigenMinor P Y M)).d x x
  have hB : evDir x B = 0 := radial (he.minor_zero Y L)
  have hC : evDir x C = 0 := radial (he.minor_zero Y M)
  have e (b u : Directions) (hb : evDir x b = 0) (hu : evDir u Y = 0) :
      jac P x Y b u = evDir u ((quarticDiff (eigenMinor P Y b)).d x x) :=
    (jac_derivative P hY hb hu).unique (Transverse.diagonal (quarticDiff (eigenMinor P Y b)) x u)
  refine ⟨Y,L,M,?_⟩
  intro h
  change det A B C = 0 at h
  have hz : cross B C = 0 := by
    funext i
    have hr := cofactor x A B C i
    rw [h,hB,hC,mul_zero,zero_mul,zero_mul,add_zero,add_zero] at hr
    exact (mul_eq_zero.mp hr.symm).resolve_left ha
  apply hd
  rw [e L v hL hv,e M w hM hw,e L w hL hw,e M v hM hv,mul_comm (evDir w B),
    ← sub_eq_zero, lagrange, hz, map_zero]

private def bez (A : Directions) (Q R : Module.Dual ℂ QuarticColumns)
    (x y : Directions) := det A ((quarticDiff Q).d x y) ((quarticDiff R).d x y)

private theorem degree_bez (A : Directions) (Q R : Module.Dual ℂ QuarticColumns) :
    Mixed 6 (bez A Q R) := by
  have m (i j k : Fin 3) :
      Mixed 6 (fun x y => (quarticDiff R).d x y k *
        (A i * (quarticDiff Q).d x y j - A j * (quarticDiff Q).d x y i)) :=
    ((quarticDiff R).degree k).mul
      ((((quarticDiff Q).degree j).scale (A i)).sub (((quarticDiff Q).degree i).scale (A j)))
  exact ((m 1 2 0).add (m 2 0 1)).add (m 0 1 2)

private theorem left_minor (A : Directions) (Q : Module.Dual ℂ QuarticColumns) (i : Fin 3) :
    Mixed 3 (fun x y => cross A ((quarticDiff Q).d x y) i) := by
  have m (j k : Fin 3) := (((quarticDiff Q).degree k).scale (A j)).sub
      (((quarticDiff Q).degree j).scale (A k))
  fin_cases i
  · exact m 1 2
  · exact m 2 0
  · exact m 0 1

private theorem mixed_smul {n : ℕ} {f : Directions → Directions → ℂ} (h : Mixed n f)
    (s : ℂ) (x y : Directions) : f (s • x) (s • y) = s ^ n * f x y := by
  induction h with
  | monomial l m =>
    simp only [word_smul,pow_add]
    ring
  | add _ _ h₁ h₂ =>
    simp only [h₁,h₂,mul_add]
  | scale c _ h =>
    simp only [h]
    ring

private theorem cramer (A z : Directions) (Q R : Module.Dual ℂ QuarticColumns) (j : Fin 3)
    (ha : evDir z A = 1) (hq : quartic Q z = 0) (hr : quartic R z = 0) (x : Directions) :
    let y := evDir x A • z
    x j * bez A Q R x y =
      (quartic Q x * cross ((quarticDiff R).d x y) A j +
      quartic R x * cross A ((quarticDiff Q).d x y) j) +
      z j * (evDir x A * bez A Q R x y) := by
  intro y
  have e : evDir (x-y) A = 0 := by
    rw [EigenExceptional.flip,map_sub,EigenExceptional.flip A x]
    unfold y
    rw [map_smul,smul_eq_mul,EigenExceptional.flip A z,ha,mul_one,sub_self]
  have hq' : quartic Q y = 0 := by
    unfold y
    rw [quartic_smul,hq,mul_zero]
  have hr' : quartic R y = 0 := by
    unfold y
    rw [quartic_smul,hr,mul_zero]
  have h := cofactor (x-y) A ((quarticDiff Q).d x y) ((quarticDiff R).d x y) j
  rw [e,zero_mul,zero_add,(quarticDiff Q).formula,(quarticDiff R).formula,
    hq',hr',sub_zero,sub_zero,Pi.sub_apply] at h
  unfold bez
  rw [← h,show y j = evDir x A * z j by rfl]
  ring

private theorem body {P : QuarticColumns} :
    ∃ Q : Fin 3 → Poly, (∀ i, (Q i).IsHomogeneous 3) ∧
      ∀ x : Directions, ∀ i, eval x (Q i) = eigenEval x P i := by
  have h (i : Fin 3) : ∃ R : Poly, R.IsHomogeneous 3 ∧
      ∀ x : Directions, eval x R = eigenEval x P i := by
    apply polynomial (cubicDiff (P (Pi.single i 1)))
    simp [value_sum,V_apply]
  choose Q hQ he using h
  exact ⟨Q,hQ,fun x i => he i x⟩

section
variable {P : QuarticColumns} {Q : Fin 3 → Poly}
variable (eqQ : ∀ x : Directions, ∀ i, eval x (Q i) = eigenEval x P i)
include eqQ

private theorem cross_eval (x : Directions) (i : Fin 3) :
    eval x (minors Q i) = cross x (eigenEval x P) i := by
  fin_cases i <;> simp [minors,cross,third,eqQ]

private def combination (Q : Fin 3 → Poly) (a b : Directions) : Poly :=
  ∑ i, minors Q i * C (cross a b i)

private theorem combination_eval (x a b : Directions) :
    eval x (combination Q a b) = quartic (eigenMinor P a b) x := by
  rw [combination,map_sum,eval_cross]
  simp only [map_mul,eval_C,cross_eval eqQ,Fin.sum_univ_three]
  change _ = cross a b 0 * cross x (eigenEval x P) 0 +
    cross a b 1 * cross x (eigenEval x P) 1 + cross a b 2 * cross x (eigenEval x P) 2
  ring

private theorem eigen_of_zero {x : Directions} (hx : x ≠ 0) (h : ∀ i, eval x (minors Q i) = 0) :
    Eigenpoint P x := by
  apply all_minors hx
  intro a b
  rw [← combination_eval eqQ]
  simp [combination,h]

private theorem nonradial (hs : ∀ x : Directions, x ≠ 0 → Eigenpoint P x → NonsingularAt P x) :
    ∃ i j, X i * Q j - X j * Q i ≠ 0 := by
  by_contra! h
  have hz (i) : minors Q i = 0 := by
    fin_cases i
    · exact h 1 2
    · exact h 2 0
    · exact h 0 1
  let x : Directions := Pi.single 0 1
  have hx : x ≠ 0 := by
    intro e
    have hh := congrFun e 0
    simp [x] at hh
  have he := eigen_of_zero eqQ hx (fun i => by rw [hz,map_zero])
  obtain ⟨Y,L,M,v,w,hY,hL,hM,hv,hw,hd⟩ := hs x hx he
  have z (a u : Directions) (ha : evDir x a = 0) (hu : evDir u Y = 0) :
      jac P x Y a u = 0 := by
    have e := jac_derivative P hY ha hu
    have hfun : (fun t : ℂ => eigenMinor P Y a (fourthPower (x+t • u))) = fun _ => 0 := by
      funext t
      change quartic (eigenMinor P Y a) _ = 0
      rw [← combination_eval eqQ]
      simp [combination,hz]
    rw [hfun] at e
    exact e.unique (hasDerivAt_const _ _)
  apply hd
  rw [z L v hL hv,z L w hL hw,zero_mul,zero_mul]

end

private theorem expand_combination {ι : Type} {A : Poly} {B : ι → Poly}
    (Q : Fin 3 → Poly) (a b : Directions) (U : Poly) :
    Expansion (Set.range (minors Q)) A B (combination Q a b * U) := by
  rw [combination,Finset.sum_mul,Fin.sum_univ_three]
  simp only [mul_assoc]
  exact .add (.add (.equation (Set.mem_range_self _) _) (.equation (Set.mem_range_self _) _))
    (.equation (Set.mem_range_self _) _)

private theorem ray_cardinal {ι : Type} [Fintype ι] {P : QuarticColumns}
    (hs : ∀ x : Directions, x ≠ 0 → Eigenpoint P x → NonsingularAt P x)
    {A : Directions} {z : ι → Directions}
    (hz : ∀ i, evDir (z i) A = 1) (he : ∀ i, Eigenpoint P (z i))
    (hc : ∀ x : Directions, x ≠ 0 → Eigenpoint P x → ∃ i, ∃ s : ℂ, x = s • z i) :
    13 ≤ Fintype.card ι := by
  obtain ⟨Q,hQ,eqQ⟩ := body (P := P)
  have hne (i) : z i ≠ 0 := by
    intro h
    have e := hz i
    simp [h,evDir] at e
  have ha (i) : evDir (z i) A ≠ 0 := by
    rw [hz]
    exact one_ne_zero
  choose Y L M hd using fun i => regular_pair (ha i) (he i) (hs _ (hne i) (he i))
  let R i := eigenMinor P (Y i) (L i)
  let S i := eigenMinor P (Y i) (M i)
  choose B hB eB using fun i => homogenize (degree_bez A (R i) (S i)) A (z i)
  apply EigenCount.count_by_separators hQ (nonradial eqQ hs) (equation_one A) hB
  · intro x hx hzero
    by_contra hn
    obtain ⟨i,s,rfl⟩ := hc x hn (eigen_of_zero eqQ hn hx)
    have hsn : s ≠ 0 := by
      rintro rfl
      exact hn (zero_smul _ _)
    have h' := hzero i
    rw [eB,EigenExceptional.flip _ A,map_smul,EigenExceptional.flip A (z i),hz,
      smul_eq_mul,mul_one,mixed_smul (degree_bez A (R i) (S i))] at h'
    exact mul_ne_zero (pow_ne_zero 6 hsn) (hd i) h'
  · intro i j
    obtain ⟨U,_,hu⟩ := homogenize (right_minor (P := S i) A j) A (z i)
    obtain ⟨V,_,hv⟩ := homogenize (left_minor A (R i) j) A (z i)
    have e : X j * B i =
        combination Q (Y i) (L i) * U + combination Q (Y i) (M i) * V +
          z i j • (equation A ^ 1 * B i) := by
      rw [MvPolynomial.funext_iff]
      intro x
      simp only [pow_one,smul_eq_C_mul,map_add,map_mul,eval_C,eval_X,eB,hu,hv,
        combination_eval eqQ,equation_eval]
      exact cramer A (z i) (R i) (S i) j (hz i)
        ((he i).minor_zero _ _) ((he i).minor_zero _ _) x
    rw [e]
    exact .add (.add (expand_combination _ _ _ _) (expand_combination _ _ _ _))
      (.scale _ (.node i 1))

private abbrev Rays (P : QuarticColumns) :=
  {s : Submodule ℂ Directions //
    ∃ x : Directions, x ≠ 0 ∧ Eigenpoint P x ∧ s = Submodule.span ℂ {x}}

private theorem eigen_smul {P : QuarticColumns} {x : Directions}
    (he : Eigenpoint P x) (s : ℂ) : Eigenpoint P (s • x) := by
  obtain ⟨c,hc⟩ := he
  refine ⟨s^2*c,?_⟩
  intro a
  change value (P a) (s • x) = _
  rw [EigenExceptional.value_smul, EigenExceptional.flip _ a, map_smul, smul_eq_mul,
    EigenExceptional.flip a x]
  unfold value
  rw [hc]
  ring

private theorem normalize {ι : Type} [Fintype ι] {P : QuarticColumns}
    (r : ι → Rays P) :
    ∃ A : Directions, ∃ z : ι → Directions, (∀ i, evDir (z i) A = 1) ∧
      (∀ i, Eigenpoint P (z i)) ∧ (∀ i, (r i).val = Submodule.span ℂ {z i}) := by
  choose t ht he hs using fun i => (r i).property
  have hn (i) : linearTest (evDir (t i)) ≠ 0 := by
    intro h
    apply form_ne (ht i)
    apply LinearMap.ext
    intro w
    change evDir (t i) w = 0
    rw [← eval_linearTest,h,map_zero]
  have h : (∏ i, linearTest (evDir (t i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  rw [Ne,MvPolynomial.funext_iff] at h
  push_neg at h
  obtain ⟨A,hA⟩ := h
  rw [map_prod,map_zero] at hA
  have ha (i) : evDir (t i) A ≠ 0 := by
    rw [← eval_linearTest]
    exact Finset.prod_ne_zero_iff.mp hA i (Finset.mem_univ i)
  let z i := (evDir (t i) A)⁻¹ • t i
  refine ⟨A,z,?_,fun i => eigen_smul (he i) _,?_⟩
  · intro i
    unfold z
    rw [EigenExceptional.flip _ A,map_smul,EigenExceptional.flip A (t i),
      smul_eq_mul,inv_mul_cancel₀ (ha i)]
  · intro i
    rw [hs]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact Submodule.mem_span_singleton.mpr ⟨evDir (t i) A,smul_inv_smul₀ (ha i) _⟩
    · apply Submodule.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      exact Submodule.mem_span_singleton.mpr ⟨(evDir (t i) A)⁻¹,rfl⟩

theorem _root_.TernarySextic.Cpx.EigenExceptional.thirteen {P : QuarticColumns}
    (hs : ∀ x : Directions, x ≠ 0 → Eigenpoint P x → NonsingularAt P x) :
    ∃ A : Directions, ∃ z : Fin 13 → Directions, (∀ i, evDir (z i) A = 1) ∧
      Function.Injective z ∧ (∀ i, Eigenpoint P (z i)) ∧
      (∀ i, NonsingularAt P (z i)) := by
  classical
  have hE : Nonempty (Fin 13 ↪ Rays P) := by
    by_cases hf : Finite (Rays P)
    · letI := Fintype.ofFinite (Rays P)
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_fin]
      obtain ⟨A,z,hz,he,h⟩ := normalize (id : Rays P → Rays P)
      apply ray_cardinal hs hz he
      intro x hx hxe
      let i : Rays P := ⟨Submodule.span ℂ {x},x,hx,hxe,rfl⟩
      have hm : x ∈ Submodule.span ℂ {z i} := by
        rw [← h]
        change x ∈ Submodule.span ℂ {x}
        exact Submodule.subset_span (Set.mem_singleton _)
      obtain ⟨s,eq⟩ := Submodule.mem_span_singleton.mp hm
      exact ⟨i,s,eq.symm⟩
    letI : Infinite (Rays P) := ⟨hf⟩
    let e : Fin 13 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
    exact ⟨e.trans (Infinite.natEmbedding _)⟩
  obtain ⟨r⟩ := hE
  obtain ⟨A,z,hz,he,h⟩ := normalize r
  refine ⟨A,z,hz,?_,he,?_⟩
  · intro i j hij
    apply r.injective
    apply Subtype.ext
    rw [h,h,hij]
  · intro i
    apply hs _ _ (he i)
    intro e
    have hh := hz i
    simp [e,evDir] at hh

end TernarySextic.Cpx.EigenCount
