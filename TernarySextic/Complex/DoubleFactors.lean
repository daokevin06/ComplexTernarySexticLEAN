import TernarySextic.Complex.DoubleAffine

/-!
# Splitting the higher generator modulo X²

A simple binary root determines a factor modulo X². Dividing out this
factor preserves simplicity at each remaining root. Thus a sequence of
ordinary divisions suffices to produce a product of affine lines.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine.Affine
open MvPolynomial

private theorem third (x y z : ℂ) : ![x,y,z] 2 = z := rfl

def factor (m k : ℂ) : Poly := line m - C k * X 0

theorem factor_hom (m k : ℂ) : (factor m k).IsHomogeneous 1 :=
  (line_hom m).sub (isHomogeneous_C_mul_X _ _)

def bundle {n : ℕ} (m k : Fin n → ℂ) : Poly := ∏ i, factor (m i) (k i)

private theorem leading {B A D : Poly} {m : ℂ} (h : B = X 0 * A + line m * D) :
    eval ![0,1,m] (pderiv 2 B) = eval ![0,1,m] D := by
  rw [h]
  simp [line,third]

private theorem peel {B : Poly} {n : ℕ} {m : ℂ} (h : B.IsHomogeneous (n+2))
    (hz : eval ![0,1,m] B = 0) (hd : eval ![0,1,m] (pderiv 2 B) ≠ 0) :
    ∃ (k : ℂ) (R W : Poly), R.IsHomogeneous (n+1) ∧ W.IsHomogeneous n ∧
      B = factor m k * R + X 0 ^ 2 * W := by
  obtain ⟨A,D,hA,hD,he⟩ := through_point h hz
  rw [leading he] at hd
  let k := -eval ![0,1,m] A / eval ![0,1,m] D
  have h0 : eval ![0,1,m] (A + C k * D) = 0 := by
    rw [map_add,map_mul,eval_C,show k * _ = -eval ![0,1,m] A from div_mul_cancel₀ _ hd,
      add_neg_cancel]
  obtain ⟨G,H,hG,hH,hw⟩ := through_point (hA.add (hD.C_mul _)) h0
  refine ⟨k,D + H * X 0,G + C k * H,hD.add (hH.mul (isHomogeneous_X _ _)),
    hG.add (hH.C_mul _),?_⟩
  rw [he]
  unfold factor
  linear_combination X 0 * hw

private theorem rest {B R W : Poly} {m k u : ℂ}
    (h : B = factor m k * R + X 0 ^ 2 * W) (hu : u ≠ m)
    (hz : eval ![0,1,u] B = 0) (hd : eval ![0,1,u] (pderiv 2 B) ≠ 0) :
    eval ![0,1,u] R = 0 ∧ eval ![0,1,u] (pderiv 2 R) ≠ 0 := by
  rw [h] at hz hd
  have hr : eval ![0,1,u] R = 0 := by simpa [factor,line,third,sub_ne_zero.mpr hu] using hz
  refine ⟨hr,?_⟩
  intro he
  apply hd
  simp [he,hr]

private theorem split_aux {B : Poly} {n : ℕ} (h : B.IsHomogeneous (n+1))
    (m : Fin (n+1) → ℂ) (hi : Function.Injective m)
    (hs : ∀ i, eval ![0,1,m i] B = 0 ∧ eval ![0,1,m i] (pderiv 2 B) ≠ 0) :
    ∃ (k : Fin (n+1) → ℂ) (c : ℂ) (W : Poly), c ≠ 0 ∧ W.IsHomogeneous (n-1) ∧
      (n = 0 → W = 0) ∧ B = C c * bundle m k + X 0 ^ 2 * W := by
  induction n generalizing B with
  | zero =>
    obtain ⟨A,D,hA,hD,he⟩ := through_point h (hs 0).1
    have hd := (hs 0).2
    rw [leading he] at hd
    rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hA hD
    rw [hD,eval_C] at hd
    let k := -A.coeff 0 / D.coeff 0
    have hk : C (D.coeff 0) * C k = -(C (A.coeff 0) : Poly) := by
      rw [mul_comm,← map_mul,show k * _ = -A.coeff 0 from div_mul_cancel₀ _ hd,map_neg]
    refine ⟨fun _ => k,D.coeff 0,0,hd,isHomogeneous_zero _ _ _,fun _ => rfl,?_⟩
    have hprod : bundle m (fun _ => k) = factor (m 0) k :=
      Fin.prod_univ_one (fun i : Fin 1 => factor (m i) k)
    rw [hprod,factor,mul_zero,add_zero]
    rw [hA,hD] at he
    rw [he]
    linear_combination X 0 * hk
  | succ n ih =>
    obtain ⟨s,R,W,hR,hW,e⟩ := peel h (hs 0).1 (hs 0).2
    obtain ⟨k,c,T,hc,hT,ht,he⟩ := ih hR (fun i => m i.succ)
      (fun _ _ h => Fin.succ_inj.mp (hi h)) (fun i => rest e (hi.ne (Fin.succ_ne_zero i))
        (hs i.succ).1 (hs i.succ).2)
    have hh : (factor (m 0) s * T).IsHomogeneous n := by
      by_cases hn : n = 0
      · rw [ht hn,mul_zero]
        exact isHomogeneous_zero _ _ _
      have hh := (factor_hom (m 0) s).mul hT
      rwa [show 1 + (n-1) = n by omega] at hh
    refine ⟨Fin.cons s k,c,W + factor (m 0) s * T,hc,hW.add hh,by simp,?_⟩
    rw [e,he]
    simp only [bundle,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    ring

theorem split_lines {B : Poly} {n : ℕ} (hn : 2 ≤ n) (h : B.IsHomogeneous n)
    (m : Fin n → ℂ) (hi : Function.Injective m)
    (hs : ∀ i, eval ![0,1,m i] B = 0 ∧ eval ![0,1,m i] (pderiv 2 B) ≠ 0) :
    ∃ (k : Fin n → ℂ) (c : ℂ) (W : Poly), c ≠ 0 ∧ W.IsHomogeneous (n-2) ∧
      B = C c * bundle m k + X 0 ^ 2 * W := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨k,c,W,hc,hW,_,e⟩ := split_aux h m hi hs
    exact ⟨k,c,W,hc,hW,e⟩


private def start : Vec := ![0,1,0]
private def step : Vec := ![0,0,1]

private theorem chart (t : ℂ) : point start step t = ![0,1,t] := by
  funext i
  fin_cases i
  all_goals simp [point,start,step,third]

private theorem restriction (F : Poly) (t : ℂ) :
    (along start step F).eval t = eval ![0,1,t] F := by
  rw [at_point,chart]

private theorem derivative (F : Poly) (t : ℂ) :
    (along start step F).derivative.eval t = eval ![0,1,t] (pderiv 2 F) := by
  rw [along_derivative,chart]
  simp [step,third]

theorem slopes {a b : ℕ} {A B : Poly} (hab : a < b)
    (hA : A.IsHomogeneous a) (hB : B.IsHomogeneous b) (h : DisjointOnLine A B) :
    ∃ (R : Poly) (m : Fin b → ℂ), R.IsHomogeneous (b-a) ∧ Function.Injective m ∧
      (∀ i, eval ![0,1,m i] A ≠ 0) ∧
      ∀ i, eval ![0,1,m i] (B + R*A) = 0 ∧ eval ![0,1,m i] (pderiv 2 (B + R*A)) ≠ 0 := by
  let p := along start step A
  let q := along start step B
  have hd : q.natDegree = b := degree_eq start step hB h.1
  have hp : p.natDegree < q.natDegree := by
    rw [hd]
    exact (along_degree start step hA).1.trans_lt hab
  have hn (u : ℂ) : p.eval u = 0 → q.eval u ≠ 0 := by
    unfold p q
    rw [restriction,restriction]
    exact h.2 u
  obtain ⟨s,hs⟩ := generic hp hn
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset s
  have e := hs c hc
  rw [hd] at e
  obtain ⟨m,hi,he⟩ := e
  let R : Poly := C c * X 1 ^ (b-a)
  have hr : along start step R = Polynomial.C c := by
    simp [R,along_X,start,step]
  have hq : along start step (B + R*A) = q + Polynomial.C c * p := by
    rw [map_add,map_mul,hr]
  refine ⟨R,m,isHomogeneous_C_mul_X_pow _ _ _,hi,?_,?_⟩
  · intro i hz
    have h0 : p.eval (m i) = 0 := (restriction _ _).trans hz
    apply hn (m i) h0
    simpa [h0] using (he i).1
  · intro i
    rw [← restriction,← derivative,hq]
    exact he i

end TernarySextic.Cpx.DoubleLine.Affine
