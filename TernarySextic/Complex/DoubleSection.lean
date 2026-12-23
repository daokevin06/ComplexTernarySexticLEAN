import TernarySextic.Complex.DoubleBound

/-!
# Simple affine intersections for the double-line argument

The determinant of two decompositions through a point separates it from
all the other points. Its degree is five. No nonzero form of degree a−1
can vanish on the whole intersection, by counting its multiples in degree
five. Differentiation of a relation now gives independence of the multiples
of the two equations in degree six.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine
open MvPolynomial

private def dim (d : ℕ) := (d+1)*(d+2)/2

private theorem dimension (d : ℕ) : Module.finrank ℂ (Tests d) = dim d := by
  rw [dim, ← PlaneCount.count]
  exact (Nat.mul_div_cancel_left _ (by decide : 0 < 2)).symm

private theorem third (x y z : ℂ) : ![x,y,z] 2 = z := rfl

/-- The two affine coordinates centered at a given common zero. -/
private def Y (u : ℂ) : Poly := X 1 - C u * X 0
private def Z (v : ℂ) : Poly := X 2 - C v * X 0

private theorem expansion {A : Poly} {n : ℕ} {u v : ℂ}
    (h : A.IsHomogeneous (n+1)) (e : eval ![1,u,v] A = 0) :
    ∃ R S : Poly, R.IsHomogeneous n ∧ S.IsHomogeneous n ∧ A = Y u * R + Z v * S := by
  induction n generalizing A with
  | zero =>
    obtain ⟨D,R,S,hD,hR,hS,ha⟩ := decompose h
    have hd : (D + C u * R + C v * S).IsHomogeneous 0 :=
      (hD.add (hR.C_mul _)).add (hS.C_mul _)
    have he : eval ![1,u,v] (D + C u * R + C v * S) = 0 := by
      rw [ha] at e
      simpa [third] using e
    have hz : D + C u * R + C v * S = 0 := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hd
      rw [hd, eval_C] at he
      rw [hd, he, map_zero]
    refine ⟨R,S,hR,hS,?_⟩
    rw [ha]
    unfold Y Z
    linear_combination X 0 * hz
  | succ n ih =>
    obtain ⟨D,R,S,hD,hR,hS,ha⟩ := decompose h
    have he : eval ![1,u,v] (D + C u * R + C v * S) = 0 := by
      rw [ha] at e
      simpa [third] using e
    obtain ⟨W,T,hW,hT,hw⟩ := ih ((hD.add (hR.C_mul _)).add (hS.C_mul _)) he
    have hx : (X 0 : Poly).IsHomogeneous 1 := isHomogeneous_X _ _
    refine ⟨R + W * X 0,S + T * X 0,hR.add (hW.mul hx),hS.add (hT.mul hx),?_⟩
    rw [ha]
    unfold Y Z at hw ⊢
    linear_combination X 0 * hw

/-- The ordinary two by two Jacobian determinant on X = 1. -/
def jac (A B : Poly) (u v : ℂ) : ℂ :=
  eval ![1,u,v] (pderiv 1 A) * eval ![1,u,v] (pderiv 2 B) -
  eval ![1,u,v] (pderiv 2 A) * eval ![1,u,v] (pderiv 1 B)

structure Simple {n : ℕ} (A B : Poly) (y z : Fin n → ℂ) : Prop where
  distinct : Function.Injective (fun i => (y i,z i))
  onA : ∀ i, eval ![1,y i,z i] A = 0
  onB : ∀ i, eval ![1,y i,z i] B = 0
  nonzero : ∀ i, jac A B (y i) (z i) ≠ 0

private theorem deriv_expansion {A R S : Poly} {u v : ℂ} (h : A = Y u * R + Z v * S) :
    eval ![1,u,v] (pderiv 1 A) = eval ![1,u,v] R ∧
    eval ![1,u,v] (pderiv 2 A) = eval ![1,u,v] S := by
  rw [h]
  simp [Y,Z,third]

private theorem sep_zero {u v r s w t : ℂ}
    (ha : u * r + v * s = 0) (hb : u * w + v * t = 0) (h : u ≠ 0 ∨ v ≠ 0) :
    r * t - s * w = 0 := by
  rcases h with hu | hv
  · apply mul_left_cancel₀ hu
    linear_combination t * ha - s * hb
  · apply mul_left_cancel₀ hv
    linear_combination r * hb - w * ha

private theorem separator {n a b : ℕ} {A B : Poly} {y z : Fin n → ℂ}
    (hA : A.IsHomogeneous (a+1)) (hB : B.IsHomogeneous (b+1)) (hs : Simple A B y z)
    (i : Fin n) : ∃ Δ : Poly, Δ.IsHomogeneous (a+b) ∧
      eval ![1,y i,z i] Δ ≠ 0 ∧ ∀ j, j ≠ i → eval ![1,y j,z j] Δ = 0 := by
  obtain ⟨R,S,hR,hS,ha⟩ := expansion hA (hs.onA i)
  obtain ⟨W,T,hW,hT,hb⟩ := expansion hB (hs.onB i)
  refine ⟨R*T-S*W,(hR.mul hT).sub (hS.mul hW),?_,?_⟩
  · have h := hs.nonzero i
    obtain ⟨e₁,e₂⟩ := deriv_expansion ha
    obtain ⟨e₃,e₄⟩ := deriv_expansion hb
    rw [jac,e₁,e₂,e₃,e₄] at h
    rwa [map_sub,map_mul,map_mul]
  · intro j hj
    have h : y j - y i ≠ 0 ∨ z j - z i ≠ 0 := by
      by_contra! he
      exact hj (hs.distinct (Prod.ext (sub_eq_zero.mp he.1) (sub_eq_zero.mp he.2)))
    rw [map_sub,map_mul,map_mul]
    apply sep_zero _ _ h
    · have e := hs.onA j
      rw [ha] at e
      simpa [Y,Z,third] using e
    · have e := hs.onB j
      rw [hb] at e
      simpa [Y,Z,third] using e


private def observe {n : ℕ} (d : ℕ) (y z : Fin n → ℂ) : Tests d →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun i => (pt 1 (y i) (z i)).comp (Tests d).subtype

private theorem onto {n d : ℕ} {y z : Fin n → ℂ}
    (h : ∀ i, ∃ Δ : Poly, Δ.IsHomogeneous d ∧
      eval ![1,y i,z i] Δ ≠ 0 ∧ ∀ j, j ≠ i → eval ![1,y j,z j] Δ = 0) :
    Function.Surjective (observe d y z) := by
  choose Δ hd hn hz using h
  let U (i : Fin n) : Tests d := ⟨Δ i,hd i⟩
  intro f
  refine ⟨∑ i, (f i / eval ![1,y i,z i] (Δ i)) • U i,?_⟩
  funext j
  rw [map_sum,Finset.sum_apply,Finset.sum_eq_single j]
  · rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (hn j)
  · intro i _ hi
    rw [map_smul,Pi.smul_apply]
    have e : observe d y z (U i) j = 0 := hz i j (Ne.symm hi)
    rw [e,smul_zero]
  · simp

private def multiply {a : ℕ} {A : Poly} (h : A.IsHomogeneous a) (b d : ℕ)
    (e : a + b = d) : Tests b →ₗ[ℂ] Tests d :=
  (((LinearMap.mulLeft ℂ A).comp (Tests b).subtype).codRestrict (Tests d) (by
    intro F
    have hf : F.val.IsHomogeneous b := F.property
    change (A * F.val).IsHomogeneous d
    rw [← e]
    exact h.mul hf))

private theorem dimension_at_nodes {n d : ℕ} {y z : Fin n → ℂ}
    (h : Function.Surjective (observe d y z)) :
    n + Module.finrank ℂ (LinearMap.ker (observe d y z)) = dim d := by
  have he := (observe d y z).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,dimension] at he
  simpa using he

private def Counts (n a b : ℕ) : Prop :=
  a + b = 5 ∧ dim 5 < n + dim b ∧
    n + (dim b + dim a) = dim 6

private theorem no_small_curve {n a b : ℕ} {y z : Fin n → ℂ}
    (hc : Counts n a b) (surj : Function.Surjective (observe 5 y z))
    {S : Poly} (hS : S.IsHomogeneous a) (hz : ∀ i, eval ![1,y i,z i] S = 0) : S = 0 := by
  by_contra hn
  let M := multiply hS b 5 hc.1
  have hi : Function.Injective M := by
    intro U V he
    have e : S * U.val = S * V.val := congrArg Subtype.val he
    exact Subtype.ext (mul_left_cancel₀ hn e)
  have hl : LinearMap.range M ≤ LinearMap.ker (observe 5 y z) := by
    rintro _ ⟨U,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change eval ![1,y i,z i] (S * U.val) = 0
    rw [map_mul,hz i,zero_mul]
  have hm := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hi,dimension] at hm
  have hd := dimension_at_nodes surj
  have ht := hc.2.1
  omega

private theorem vanish_relation {n : ℕ} {y z : Fin n → ℂ} {A B R S : Poly}
    (hs : Simple A B y z) (h : A * R + B * S = 0) (i : Fin n) :
    eval ![1,y i,z i] S = 0 := by
  let p := ![1,y i,z i]
  have he (j : Fin 3) :
      eval p (pderiv j A) * eval p R + eval p (pderiv j B) * eval p S = 0 := by
    have e := congrArg (fun F => eval p (pderiv j F)) h
    simpa [p,pderiv_mul,hs.onA i,hs.onB i,mul_comm] using e
  apply mul_left_cancel₀ (hs.nonzero i)
  change (eval p (pderiv 1 A) * eval p (pderiv 2 B) -
      eval p (pderiv 2 A) * eval p (pderiv 1 B)) * eval p S = _ * 0
  linear_combination eval p (pderiv 1 A) * he 2 - eval p (pderiv 2 A) * he 1

set_option maxHeartbeats 800000 in
private theorem span_at_nodes {n a b : ℕ} {y z : Fin n → ℂ} {A B H : Poly}
    (hc : Counts n a b) (hA : A.IsHomogeneous (a+1)) (hB : B.IsHomogeneous (b+1))
    (hs : Simple A B y z) (hn : 0 < n) (hh : H.IsHomogeneous 6)
    (hz : ∀ i, eval ![1,y i,z i] H = 0) :
    ∃ R S : Poly, R.IsHomogeneous b ∧ S.IsHomogeneous a ∧ H = A * R + B * S := by
  have hab := hc.1
  have sep := separator hA hB hs
  rw [hab] at sep
  have surj : Function.Surjective (observe 6 y z) := by
    apply onto
    intro i
    obtain ⟨Δ,hd,he,h⟩ := sep i
    refine ⟨Δ * X 0,hd.mul (isHomogeneous_X _ _),by simpa using he,?_⟩
    intro j hj
    rw [map_mul,h j hj,zero_mul]
  let M := (multiply hA b 6 (by omega)).coprod (multiply hB a 6 (by omega))
  have hi : Function.Injective M := by
    suffices h : ∀ w, M w = 0 → w = 0 by
      intro u v he
      exact sub_eq_zero.mp (h (u - v) (by rw [map_sub,he,sub_self]))
    intro w hw
    have e : A * w.1.val + B * w.2.val = 0 := congrArg Subtype.val hw
    have h2 := no_small_curve hc (onto sep) (show w.2.val.IsHomogeneous a from w.2.property)
      (vanish_relation hs e)
    have ha : A ≠ 0 := by
      intro h
      have h0 := hs.nonzero ⟨0,hn⟩
      simp [jac,h] at h0
    rw [h2,mul_zero,add_zero] at e
    exact Prod.ext (Subtype.ext ((mul_eq_zero.mp e).resolve_left ha)) (Subtype.ext h2)
  have hl : LinearMap.range M ≤ LinearMap.ker (observe 6 y z) := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    funext i
    change eval ![1,y i,z i] (A * w.1.val + B * w.2.val) = 0
    rw [map_add,map_mul,map_mul,hs.onA i,hs.onB i,zero_mul,zero_mul,zero_add]
  have he : LinearMap.range M = LinearMap.ker (observe 6 y z) := by
    by_contra he
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl he)
    rw [LinearMap.finrank_range_of_inj hi,Module.finrank_prod,dimension,dimension] at lt
    have dim := dimension_at_nodes surj
    have cnt := hc.2.2
    omega
  have hm : (⟨H,hh⟩ : Tests 6) ∈ LinearMap.ker (observe 6 y z) :=
    LinearMap.mem_ker.mpr (funext hz)
  rw [← he] at hm
  obtain ⟨w,hw⟩ := hm
  exact ⟨w.1.val,w.2.val,w.1.property,w.2.property,congrArg Subtype.val hw.symm⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem realize (ψ : Dual) :
    ∃ H : Poly, H.IsHomogeneous 6 ∧ ∀ x y z : ℂ, ψ (lin x y z ^ 6) = eval ![x,y,z] H := by
  let s := {f : Module.Dual ℂ Sextics | ∃ a b c : ℂ, f = pointTest a b c}
  have h (f : Module.Dual ℂ Sextics) : f ∈ Submodule.span ℂ s := by
    by_contra hn
    obtain ⟨φ,hφ,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨F,rfl⟩ := (Module.evalEquiv ℂ Sextics).surjective φ
    have hz : F = 0 := by
      apply Subtype.ext
      change F.val = 0
      rw [MvPolynomial.funext_iff]
      intro v
      have hv : v = ![v 0,v 1,v 2] := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · rfl
      have hm : eval ![v 0,v 1,v 2] F.val ∈
          (Submodule.span ℂ s).map (Module.evalEquiv ℂ Sextics F) :=
        ⟨pointTest (v 0) (v 1) (v 2),Submodule.subset_span ⟨_,_,_,rfl⟩,rfl⟩
      rw [hv,map_zero]
      rwa [he,Submodule.mem_bot] at hm
    apply hφ
    change f F = 0
    rw [hz,map_zero]
  have g (f : Module.Dual ℂ Sextics) (hf : f ∈ Submodule.span ℂ s) :
      ∃ H : Poly, H.IsHomogeneous 6 ∧ ∀ x y z : ℂ, f (power x y z) = eval ![x,y,z] H := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a,b,c,rfl⟩ := hf
      refine ⟨(power a b c).val,(power a b c).property,?_⟩
      intro x y z
      simp [pointTest,power,lin,third,mul_comm]
    | zero => exact ⟨0,isHomogeneous_zero _ _ _,by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨A,hA,ha⟩ := hf
      obtain ⟨B,hB,hb⟩ := hg
      exact ⟨_,hA.add hB,by simp [ha,hb]⟩
    | smul c f _ hf =>
      obtain ⟨A,hA,ha⟩ := hf
      exact ⟨_,hA.C_mul c,by simp [ha]⟩
  exact g _ (h (ψ.comp Sextics.subtype))

/-- An elementary geometric condition. The equations can be shifted
by multiples of X² so they have the expected number of distinct zeros
on X = 1 with invertible two by two Jacobian. -/
def SimpleSections : Prop :=
  ∀ (P Q : Poly) (a b : ℕ), ((a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4)) →
    P.IsHomogeneous a → Q.IsHomogeneous b → DisjointOnLine P Q →
    ∀ U V : Poly, U.IsHomogeneous (a-1) → V.IsHomogeneous (b-1) →
      ∃ (W T : Poly) (y z : Fin (a*b) → ℂ), W.IsHomogeneous (a-2) ∧
        T.IsHomogeneous (b-2) ∧ Simple (P + X 0 * U + X 0 ^ 2 * W)
          (Q + X 0 * V + X 0 ^ 2 * T) y z

private theorem counts_of_degrees {a b : ℕ} (h : (a = 2 ∧ b = 5) ∨ (a = 3 ∧ b = 4)) :
    Counts (a*b) (a-1) (b-1) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · unfold Counts
    decide
  · unfold Counts
    decide

private theorem hom_shift {P U W : Poly} {a : ℕ} (ha : 2 ≤ a) (hp : P.IsHomogeneous a)
    (hu : U.IsHomogeneous (a-1)) (hw : W.IsHomogeneous (a-2)) :
    (P + X 0 * U + X 0 ^ 2 * W).IsHomogeneous ((a-1)+1) := by
  have h1 := (isHomogeneous_X ℂ (0 : Fin 3)).mul hu
  have h2 := (isHomogeneous_X_pow (0 : Fin 3) 2).mul hw
  rw [show 1 + (a - 1) = a by omega] at h1
  rw [show 2 + (a - 2) = a by omega] at h2
  rw [show a - 1 + 1 = a by omega]
  exact (hp.add h1).add h2

theorem section_of_simple (sec : SimpleSections) : SectionTheorem := by
  intro P Q a b deg hp hq disj U V hu hv
  obtain ⟨W,T,y,z,hw,ht,hs⟩ := sec P Q a b deg hp hq disj U V hu hv
  have hA := hom_shift (by omega) hp hu hw
  have hB := hom_shift (by omega) hq hv ht
  have hn : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  refine ⟨fun _ => 1,y,z,?_⟩
  intro ψ h
  obtain ⟨H,hh,he⟩ := realize ψ
  have hz (i : Fin (a*b)) : eval ![1,y i,z i] H = 0 := by rw [← he,h]
  obtain ⟨R,S,hR,hS,e⟩ := span_at_nodes (counts_of_degrees deg) hA hB hs hn hh hz
  have hWR := hw.mul hR
  have hTS := ht.mul hS
  rw [show a - 2 + (b - 1) = 4 by omega] at hWR
  rw [show b - 2 + (a - 1) = 4 by omega] at hTS
  refine ⟨R,S,W * R + T * S,hR,hS,hWR.add hTS,?_⟩
  intro u v w
  rw [he,e]
  congr 1
  ring

theorem double_line_of_simple (sec : SimpleSections) {F : Poly}
    (hf : F.IsHomogeneous 6) (he : pderiv 0 (pderiv 0 F) = 0) : Length F 13 :=
  double_line (section_of_simple sec) hf he

end TernarySextic.Cpx.DoubleLine
