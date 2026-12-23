import TernarySextic.Complex.DoubleFactors
import TernarySextic.Complex.DoubleSection

/-!
# Constructing a transverse affine intersection

The higher equation becomes a product of lines after adding a multiple of
the lower one and a multiple of X². A single constant shift on X = 1 then
gives simple roots on every line away from all pairwise crossings.
-/

noncomputable section
namespace TernarySextic.Cpx.DoubleLine.Affine
open MvPolynomial

private theorem third (x y z : ℂ) : ![x,y,z] 2 = z := rfl

private def startAt (k : ℂ) : Vec := ![1,0,k]
private def toward (m : ℂ) : Vec := ![0,1,m]

private theorem chart (k m u : ℂ) :
    point (startAt k) (toward m) u = ![1,u,k+m*u] := by
  funext i
  fin_cases i
  all_goals simp [point,startAt,toward,third]

private def traceAt (A : Poly) (k m : ℂ) := along (startAt k) (toward m) A

private theorem valueAt (A : Poly) (k m u : ℂ) :
    (traceAt A k m).eval u = eval ![1,u,k+m*u] A := by
  rw [traceAt,at_point,chart]

private theorem slopeAt (A : Poly) (k m u : ℂ) :
    (traceAt A k m).derivative.eval u = eval ![1,u,k+m*u] (pderiv 1 A) +
      m * eval ![1,u,k+m*u] (pderiv 2 A) := by
  rw [traceAt,along_derivative,chart]
  simp [toward,third]

private theorem shifted {A : Poly} {a : ℕ} (ha : 0 < a) (hA : A.IsHomogeneous a)
    (k m : ℂ) (h : eval ![0,1,m] A ≠ 0) :
    ∃ s : Finset ℂ, ∀ c ∉ s, ∃ r : Fin a → ℂ, Function.Injective r ∧ ∀ i,
      eval ![1,r i,k+m*r i] (A + C c * X 0 ^ a) = 0 ∧
      eval ![1,r i,k+m*r i] (pderiv 1 (A + C c * X 0 ^ a)) +
      m * eval ![1,r i,k+m*r i] (pderiv 2 (A + C c * X 0 ^ a)) ≠ 0 := by
  have hd : (traceAt A k m).natDegree = a := degree_eq (startAt k) (toward m) hA h
  obtain ⟨s,hs⟩ := generic (p := 1) (q := traceAt A k m) (by simpa [hd] using ha)
    (by simp)
  refine ⟨s,?_⟩
  intro c hc
  have e := hs c hc
  rw [hd] at e
  obtain ⟨r,hi,he⟩ := e
  refine ⟨r,hi,?_⟩
  intro i
  have hr := he i
  simp [valueAt,slopeAt] at hr
  simpa [pderiv_pow] using hr

private structure Grid {a b : ℕ} (A : Poly) (m k : Fin b → ℂ)
    (r : Fin b → Fin a → ℂ) : Prop where
  inj : ∀ i, Function.Injective (r i)
  zero : ∀ i j, eval ![1,r i j,k i + m i*r i j] A = 0
  slope : ∀ i j, eval ![1,r i j,k i + m i*r i j] (pderiv 1 A) +
      m i * eval ![1,r i j,k i + m i*r i j] (pderiv 2 A) ≠ 0
  apart : ∀ i j l, l ≠ i → eval ![1,r i j,k i + m i*r i j] (factor (m l) (k l)) ≠ 0

private theorem construct {A : Poly} {a b : ℕ} (ha : 0 < a) (hA : A.IsHomogeneous a)
    (m k : Fin b → ℂ) (hi : Function.Injective m) (h : ∀ i, eval ![0,1,m i] A ≠ 0) :
    ∃ (c : ℂ) (r : Fin b → Fin a → ℂ), Grid (A + C c * X 0 ^ a) m k r := by
  classical
  choose s hs using fun i => shifted ha hA (k i) (m i) (h i)
  let crossing (i l : Fin b) := (k l - k i) / (m i - m l)
  let bad (i l : Fin b) := -(traceAt A (k i) (m i)).eval (crossing i l)
  let forbidden (i : Fin b) := s i ∪ Finset.univ.image (bad i)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (Finset.univ.biUnion forbidden)
  have avoids (i : Fin b) : c ∉ s i ∧ ∀ l, bad i l ≠ c := by
    have he : c ∉ forbidden i := fun h => hc (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,h⟩)
    simpa [forbidden] using he
  choose r hr er using fun i => hs i c (avoids i).1
  refine ⟨c,r,hr,fun i j => (er i j).1,fun i j => (er i j).2,?_⟩
  intro i j l hli hz
  have e : r i j = crossing i l := by
    unfold crossing
    rw [eq_div_iff (sub_ne_zero.mpr (hi.ne (Ne.symm hli)))]
    simp [factor,line,third] at hz
    linear_combination hz
  apply (avoids i).2 l
  unfold bad
  rw [← e,valueAt]
  have h0 := (er i j).1
  simp at h0
  exact (eq_neg_of_add_eq_zero_right h0).symm


private theorem onfactor (m k u : ℂ) : eval ![1,u,k + m*u] (factor m k) = 0 := by
  simp [factor,line,third]

private theorem simple_at {A B R H : Poly} {m k u : ℂ}
    (he : B = factor m k * H - R * A) (ha : eval ![1,u,k + m*u] A = 0)
    (hn : eval ![1,u,k + m*u] H ≠ 0)
    (hd : eval ![1,u,k + m*u] (pderiv 1 A) +
      m * eval ![1,u,k + m*u] (pderiv 2 A) ≠ 0) :
    eval ![1,u,k + m*u] B = 0 ∧ jac A B u (k + m*u) ≠ 0 := by
  rw [he]
  constructor
  · rw [map_sub,map_mul,map_mul,onfactor,ha,zero_mul,mul_zero,sub_zero]
  have h1 : pderiv 1 (factor m k) = -C m := by simp [factor,line]
  have h2 : pderiv 2 (factor m k) = 1 := by simp [factor,line]
  convert mul_ne_zero hd hn using 1
  unfold jac
  simp only [map_sub,pderiv_mul,map_add,map_mul,onfactor,ha,h1,h2,map_neg,eval_C,map_one]
  ring

private theorem Grid.node {a b : ℕ} {A B R : Poly} {m k : Fin b → ℂ}
    {r : Fin b → Fin a → ℂ} (g : Grid A m k r) {c : ℂ} (hc : c ≠ 0)
    (he : B = C c * bundle m k - R * A) (i : Fin b) (j : Fin a) :
    eval ![1,r i j,k i + m i*r i j] B = 0 ∧ jac A B (r i j) (k i + m i*r i j) ≠ 0 := by
  let H := C c * ∏ l ∈ Finset.univ.erase i, factor (m l) (k l)
  have e : B = factor (m i) (k i) * H - R * A := by
    rw [he]
    unfold bundle H
    rw [mul_left_comm (factor _ _),
      Finset.mul_prod_erase _ (fun l => factor (m l) (k l)) (Finset.mem_univ i)]
  apply simple_at e (g.zero i j) _ (g.slope i j)
  unfold H
  rw [map_mul,eval_C,map_prod]
  exact mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun l hl =>
    g.apart i j l (Finset.mem_erase.mp hl).1)

private theorem Grid.simple {a b : ℕ} {A B R : Poly} {m k : Fin b → ℂ}
    {r : Fin b → Fin a → ℂ} (g : Grid A m k r) {c : ℂ} (hc : c ≠ 0)
    (he : B = C c * bundle m k - R * A) :
    ∃ y z : Fin (a*b) → ℂ, Simple A B y z := by
  let e : Fin (a*b) ≃ Fin a × Fin b := finProdFinEquiv.symm
  let y (p : Fin (a*b)) := r (e p).2 (e p).1
  let z (p : Fin (a*b)) := k (e p).2 + m (e p).2 * y p
  refine ⟨y,z,?_,fun p => g.zero _ _,fun p => (g.node hc he _ _).1,
    fun p => (g.node hc he _ _).2⟩
  intro p q h
  have hy : y p = y q := congrArg Prod.fst h
  have hz : z p = z q := congrArg Prod.snd h
  have hi : (e p).2 = (e q).2 := by
    by_contra hn
    apply g.apart (e p).2 (e p).1 (e q).2 (Ne.symm hn)
    change eval ![1,y p,z p] (factor (m (e q).2) (k (e q).2)) = 0
    rw [hy,hz]
    exact onfactor _ _ _
  apply e.injective
  refine Prod.ext ?_ hi
  unfold y at hy
  rw [hi] at hy
  exact g.inj _ hy

private theorem lifted_hom {a : ℕ} {P U : Poly}
    (ha : 1 ≤ a) (h : P.IsHomogeneous a) (hu : U.IsHomogeneous (a-1)) :
    (P + X 0 * U).IsHomogeneous a := by
  have hh := (isHomogeneous_X ℂ (0 : Fin 3)).mul hu
  rw [show 1 + (a-1) = a by omega] at hh
  exact h.add hh

/-- The second lifted equation may be replaced by a product of lines
after adding a multiple of the first. Subtract the same multiple of the
shifted first equation at the end. Both changes are then multiples of X². -/
theorem simple_sections : SimpleSections := by
  intro P Q a b deg hP hQ disj U V hU hV
  let A := P + X 0 * U
  let B := Q + X 0 * V
  have ha : 2 ≤ a := by omega
  have hab : a < b := by omega
  have hA : A.IsHomogeneous a := lifted_hom (by omega) hP hU
  have hB : B.IsHomogeneous b := lifted_hom (by omega) hQ hV
  have hd : DisjointOnLine A B := by simpa [DisjointOnLine,A,B] using disj
  obtain ⟨R,m,hR,hi,hm,hs⟩ := slopes hab hA hB hd
  have hprod := hR.mul hA
  rw [Nat.sub_add_cancel hab.le] at hprod
  obtain ⟨k,c,W,hc,hW,e⟩ := split_lines (by omega) (hB.add hprod) m hi hs
  obtain ⟨s,r,g⟩ := construct (by omega) hA m k hi hm
  let D : Poly := C s * X 0 ^ (a-2)
  have hD : D.IsHomogeneous (a-2) := isHomogeneous_C_mul_X_pow _ _ _
  have hT : (R * D).IsHomogeneous (b-2) := by
    have t := hR.mul hD
    rwa [show b-a + (a-2) = b-2 by omega] at t
  have hshift : C s * X 0 ^ a = X 0 ^ 2 * D := by
    unfold D
    rw [mul_left_comm,← pow_add,show 2 + (a-2) = a by omega]
  rw [hshift] at g
  let T := 0 - (W + R * D)
  have hT' : T.IsHomogeneous (b-2) := (isHomogeneous_zero _ _ _).sub (hW.add hT)
  have hsum : B + X 0 ^ 2 * T = C c * bundle m k - R * (A + X 0 ^ 2 * D) := by
    unfold T
    linear_combination e
  obtain ⟨y,z,hyz⟩ := g.simple hc hsum
  exact ⟨D,T,y,z,hD,hT',hyz⟩

end TernarySextic.Cpx.DoubleLine.Affine

namespace TernarySextic.Cpx
open MvPolynomial

/-- A sextic annihilated by a square in standard coordinates has length
at most thirteen. No genericity or intersection hypothesis is required. -/
theorem double_line_thirteen {F : Poly} (hf : F.IsHomogeneous 6)
    (he : pderiv 0 (pderiv 0 F) = 0) : Length F 13 :=
  DoubleLine.double_line_of_simple DoubleLine.Affine.simple_sections hf he

end TernarySextic.Cpx
