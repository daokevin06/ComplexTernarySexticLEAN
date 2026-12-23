import TernarySextic.Complex.Deflation

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

/-!
## Finding a point whose inverse cubic has no repeated line

Suppose the inverse cubics all have a repeated line L at points where
the denominator is nonzero. The reproduction identity forces at least one
directional derivative of the cubic to be nonzero somewhere on L.
The discriminant of each binary restriction forces every derivative to
vanish on L. When every cubic is a cube, a quadratic relation on the
binary coefficients replaces the discriminant.
-/

namespace CubicReduction

abbrev Point := Fin 3 → ℂ
abbrev Form := Point →ₗ[ℂ] ℂ

def V (u : Point) := cubicValues (u 0) (u 1) (u 2)
def value (q : CubicCoords) (p : Point) := cubicEval (p 0) (p 1) (p 2) q
def K (U : CubicCoords →ₗ[ℂ] CubicCoords) (u p : Point) := value (U (V u)) p

theorem V_apply (p : Point) (i : Fin 10) :
    V p i = p (cubicAxes i).1 * p (cubicAxes i).2.1 * p (cubicAxes i).2.2 := by
  have h : ![p 0, p 1, p 2] = p := by
    funext j
    fin_cases j <;> rfl
  simp only [V, cubicValues, h]

theorem value_sum (q : CubicCoords) (p : Point) :
    value q p = ∑ i, V p i * q i := rfl

private def E (i : Fin 3) : Form := LinearMap.proj i

theorem form_expansion (A : Form) (p : Point) :
    A p = p 0 * A ![1,0,0] + p 1 * A ![0,1,0] + p 2 * A ![0,0,1] := by
  have e : p = p 0 • (![1,0,0] : Point) + p 1 • (![0,1,0] : Point) +
      p 2 • (![0,0,1] : Point) := by
    funext j
    fin_cases j <;> simp
  conv =>
    lhs
    rw [e]
  simp only [map_add, map_smul, smul_eq_mul]

set_option maxHeartbeats 2000000 in
private theorem triple (A B C : Form) :
    ∃ q : CubicCoords, ∀ p, value q p = A p * B p * C p := by
  let a : Point := ![A ![1,0,0], A ![0,1,0], A ![0,0,1]]
  let b : Point := ![B ![1,0,0], B ![0,1,0], B ![0,0,1]]
  let c : Point := ![C ![1,0,0], C ![0,1,0], C ![0,0,1]]
  refine ⟨![a 0 * b 0 * c 0,
    a 0 * b 0 * c 1 + a 0 * b 1 * c 0 + a 1 * b 0 * c 0,
    a 0 * b 0 * c 2 + a 0 * b 2 * c 0 + a 2 * b 0 * c 0,
    a 0 * b 1 * c 1 + a 1 * b 0 * c 1 + a 1 * b 1 * c 0,
    a 0 * b 1 * c 2 + a 0 * b 2 * c 1 + a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 + a 2 * b 1 * c 0,
    a 0 * b 2 * c 2 + a 2 * b 0 * c 2 + a 2 * b 2 * c 0,
    a 1 * b 1 * c 1,
    a 1 * b 1 * c 2 + a 1 * b 2 * c 1 + a 2 * b 1 * c 1,
    a 1 * b 2 * c 2 + a 2 * b 1 * c 2 + a 2 * b 2 * c 1,
    a 2 * b 2 * c 2], ?_⟩
  intro p
  rw [form_expansion A p, form_expansion B p, form_expansion C p]
  have third (u v w : ℂ) : ![u,v,w] 2 = w := rfl
  norm_num [value_sum, V_apply, cubicAxes, Fin.sum_univ_succ, a, b, c, third]
  ring

def Reproduces {n : ℕ} (w : Fin n → ℂ) (p : Fin n → Point)
    (q : CubicCoords) (v : Point) : Prop :=
  ∀ A B C : Form, ∑ k, w k * value q (p k) * (A (p k) * B (p k) * C (p k)) =
    A v * B v * C v

theorem reproduces_of_middle {n : ℕ} (w x y z : Fin n → ℂ) {F : Poly}
    (hf : F = ∑ k, MvPolynomial.C (w k) * lin (x k) (y k) (z k) ^ 6)
    {q : CubicCoords} {v : Point} (hq : middle F q = V v) :
    Reproduces w (fun k => ![x k,y k,z k]) q v := by
  let p := fun k => (![x k, y k, z k] : Point)
  have hrow (i : Fin 10) : ∑ k, w k * value q (p k) * V (p k) i = V v i := by
    have hi := congrFun hq i
    change (∑ j, middleMatrix F i j * q j) = V v i at hi
    rw [hf] at hi
    simp only [middleMatrix_sum_power, Finset.sum_mul] at hi
    rw [Finset.sum_comm] at hi
    rw [← hi]
    simp only [value_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    change w k * (V (p k) j * q j) * V (p k) i =
      w k * V (p k) i * V (p k) j * q j
    ring
  intro A B C
  obtain ⟨r, hr⟩ := triple A B C
  simp only [← hr, value_sum r, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hrow i, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact (mul_assoc _ _ _).symm

/-- The linear coefficient of a cubic in a chosen direction. -/
def tangent (v w : Point) : CubicCoords := (2 : ℂ)⁻¹ • (V (v+w) - V (v-w)) - V w

def part (f : Point → ℂ) (v w : Point) := (2 : ℂ)⁻¹ * (f (v+w) - f (v-w)) - f w

theorem value_tangent (U : CubicCoords →ₗ[ℂ] CubicCoords) (v w p : Point) :
    value (U (tangent v w)) p = part (fun u => K U u p) v w := by
  simp only [K, value, tangent, part, map_sub, map_smul, smul_eq_mul]

private theorem V_expand (v w : Point) (t : ℂ) :
    V (v + t • w) = V v + t • tangent v w + t^2 • tangent w v + t^3 • V w := by
  funext i
  simp only [tangent, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, V_apply]
  ring

private theorem diffK (U : CubicCoords →ₗ[ℂ] CubicCoords) (v w p : Point) :
    HasDerivAt (fun t : ℂ => K U (v+t • w) p) (value (U (tangent v w)) p) 0 := by
  let a := value (U (V v)) p
  let b := value (U (tangent v w)) p
  let c := value (U (tangent w v)) p
  let d := value (U (V w)) p
  have e : (fun t : ℂ => K U (v+t • w) p) = fun t => a + t*b + t^2*c + t^3*d := by
    funext t
    simp only [K, V_expand v w t, a, b, c, d, value, map_add, map_smul, smul_eq_mul]
  rw [e]
  have ht := hasDerivAt_id' (0 : ℂ)
  simpa [b] using (((hasDerivAt_const (0 : ℂ) a).add
    (ht.mul_const b)).add ((ht.pow 2).mul_const c)).add ((ht.pow 3).mul_const d)

private theorem tangent_reproduces {n : ℕ} {c : Fin n → ℂ} {p : Fin n → Point}
    {U : CubicCoords →ₗ[ℂ] CubicCoords} (h : ∀ u, Reproduces c p (U (V u)) u)
    (v w : Point) (L M B : Form) (hb : B v = 0) :
    ∑ k, c k * value (U (tangent v w)) (p k) * (L (p k) * M (p k) * B (p k)) =
      L v * M v * B w := by
  calc
    _ = (2 : ℂ)⁻¹ * ((∑ k, c k * K U (v+w) (p k) * (L (p k)*M (p k)*B (p k))) -
        (∑ k, c k * K U (v-w) (p k) * (L (p k)*M (p k)*B (p k)))) -
        ∑ k, c k * K U w (p k) * (L (p k)*M (p k)*B (p k)) := by
          simp only [value_tangent, part, ← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    _ = _ := by
      unfold K
      rw [h _ L M B, h _ L M B, h _ L M B]
      simp only [map_add, map_sub, hb]
      ring

/- A cubic vanishing on L = 0 is a multiple of L. We use that fact
inside the pairing directly, by projecting each argument onto L = 0. -/
set_option maxHeartbeats 1000000 in
private theorem annihilate {n : ℕ} {c : Fin n → ℂ} {p : Fin n → Point}
    {q r : CubicCoords} {v : Point} {L M B : Form} (h : Reproduces c p q v)
    (hq : ∀ X, value q X = L X ^ 2 * M X) (hl : L v ≠ 0) (hb : B v = 0)
    (hr : ∀ X, L X = 0 → value r X = 0) :
    ∑ k, c k * value r (p k) * (L (p k) * M (p k) * B (p k)) = 0 := by
  let P (X : Point) := X - (L X / L v) • v
  let R (i : Fin 3) : Form := E i - (v i / L v) • L
  have rp (i : Fin 3) (X : Point) : R i X = P X i := by
    change X i - (v i / L v) * L X = X i - (L X / L v) * v i
    ring
  have hz (X : Point) : value r (P X) = 0 := by
    apply hr
    simp only [P, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl, sub_self]
  have mono (i j a : Fin 3) :
      ∑ k, c k * (p k i * p k j * p k a - P (p k) i * P (p k) j * P (p k) a) *
        (L (p k) * M (p k) * B (p k)) = 0 := by
    have hz' (A D : Form) :
        ∑ k, c k * value q (p k) * (A (p k) * D (p k) * B (p k)) = 0 := by
      rw [h A D B, hb, mul_zero]
    calc
      _ = (v i / L v) * (∑ k, c k * value q (p k) * (E j (p k) * E a (p k) * B (p k))) +
          (v j / L v) * (∑ k, c k * value q (p k) * (R i (p k) * E a (p k) * B (p k))) +
          (v a / L v) * (∑ k, c k * value q (p k) * (R i (p k) * R j (p k) * B (p k))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have ep (d : Fin 3) (X : Point) : E d X = X d := rfl
        simp only [hq, rp, ep, P, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      _ = 0 := by simp only [hz', mul_zero, add_zero]
  calc
    _ = ∑ k, c k * (value r (p k) - value r (P (p k))) *
        (L (p k) * M (p k) * B (p k)) := by simp only [hz, sub_zero]
    _ = ∑ i, (∑ k, c k * (V (p k) i - V (P (p k)) i) *
        (L (p k) * M (p k) * B (p k))) * r i := by
      simp only [value_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = 0 := by simp only [V_apply, mono, zero_mul, Finset.sum_const_zero]

private theorem transversal (v : Point) :
    ∃ (B : Form) (w : Point), B v = 0 ∧ B w ≠ 0 := by
  by_cases h : v 0 = 0
  · exact ⟨E 0, ![1,0,0], h, one_ne_zero⟩
  · refine ⟨v 0 • E 1 - v 1 • E 0, ![0,1,0], ?_, ?_⟩
    · change v 0 * v 1 - v 1 * v 0 = 0
      ring
    · change v 0 * 1 - v 1 * 0 ≠ 0
      simpa using h

private theorem transverse_tangent {n : ℕ} {c : Fin n → ℂ} {p : Fin n → Point}
    {U : CubicCoords →ₗ[ℂ] CubicCoords} (h : ∀ u, Reproduces c p (U (V u)) u)
    {v : Point} {L M : Form} (hq : ∀ X, K U v X = L X ^ 2 * M X)
    (hne : K U v v ≠ 0) :
    ∃ w X, L X = 0 ∧ value (U (tangent v w)) X ≠ 0 := by
  rw [hq] at hne
  have hl : L v ≠ 0 := fun hz => hne (by simp [hz])
  have hm : M v ≠ 0 := fun hz => hne (by simp [hz])
  obtain ⟨B, w, hb, hw⟩ := transversal v
  by_contra hn
  push_neg at hn
  have hz := annihilate (h v) hq hl hb (r := U (tangent v w)) (hn w)
  rw [tangent_reproduces h v w L M B hb] at hz
  exact mul_ne_zero (mul_ne_zero hl hm) hw hz

/-- The nonreduced locus here consists of the products L²M, including
the case of a triple line. -/
def RepeatedLine (q : CubicCoords) : Prop := ∃ L M : Form, ∀ X, value q X = L X ^ 2 * M X

def discr (a b c d : ℂ) :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*d - 27*a^2*d^2 + 18*a*b*c*d

theorem part_product {f : Point → ℂ} {L M : Form}
    (hf : ∀ X, f X = L X ^ 2 * M X) (v X : Point) :
    part f v X = L v ^ 2 * M X + 2 * L v * L X * M v := by
  simp only [part, hf, map_add, map_sub]
  ring

set_option maxHeartbeats 1000000 in
theorem discr_zero {f : Point → ℂ} {L M : Form}
    (hf : ∀ X, f X = L X ^ 2 * M X) (v X : Point) :
    discr (f v) (part f v X) (part f X v) (f X) = 0 := by
  rw [part_product hf, part_product hf, hf, hf]
  unfold discr
  ring

private theorem pure_zero {f : Point → ℂ} {L M : Form}
    (hf : ∀ X, f X = L X ^ 2 * M X) (hp : ∀ Y, L Y = 0 → M Y = 0) (v X : Point) :
    9 * f v * f X - part f X v * part f v X = 0 := by
  have he := hp (L v • X - L X • v) (by
    simp only [map_sub, map_smul, smul_eq_mul]
    ring)
  simp only [map_sub, map_smul, smul_eq_mul] at he
  rw [part_product hf, part_product hf, hf, hf]
  calc
    _ = -2 * L v * L X * (L v * M X - L X * M v)^2 := by ring
    _ = 0 := by rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero]

private theorem diffPart (U : CubicCoords →ₗ[ℂ] CubicCoords) (v w X Y : Point) :
    DifferentiableAt ℂ (fun t : ℂ => part (K U (v+t • w)) X Y) 0 := by
  unfold part
  exact (((diffK U v w (X+Y)).differentiableAt.sub
    (diffK U v w (X-Y)).differentiableAt).const_mul _).sub (diffK U v w Y).differentiableAt

set_option maxHeartbeats 1000000 in
private theorem diffDiag (U : CubicCoords →ₗ[ℂ] CubicCoords) (v w : Point) :
    DifferentiableAt ℂ (fun t : ℂ => K U (v+t • w) (v+t • w)) 0 := by
  simp only [K, value_sum, V_expand v w, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    map_add, map_smul]
  fun_prop

set_option maxHeartbeats 1000000 in
private theorem discr_derivative {a b c d s : ℂ → ℂ} {a' b' c' d' s' : ℂ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (hc : HasDerivAt c c' 0) (hd : HasDerivAt d d' 0) (hs : HasDerivAt s s' 0)
    (h : ∀ t, s t * discr (a t) (b t) (c t) (d t) = 0)
    (h₀ : s 0 ≠ 0) (h₁ : b 0 ≠ 0) (h₂ : c 0 = 0) (h₃ : d 0 = 0) : d' = 0 := by
  have he := hs.mul ((((((hb.pow 2).mul (hc.pow 2)).sub
    ((ha.const_mul 4).mul (hc.pow 3))).sub
    (((hb.pow 3).const_mul 4).mul hd)).sub
    (((ha.pow 2).const_mul 27).mul (hd.pow 2))).add
    ((((ha.const_mul 18).mul hb).mul hc).mul hd))
  have hz : HasDerivAt (fun t => s t * discr (a t) (b t) (c t) (d t)) 0 0 := by
    simp only [h]
    exact hasDerivAt_const _ _
  have e := he.unique hz
  norm_num [h₂, h₃, h₀, h₁, mul_eq_zero] at e
  exact e

private theorem pure_derivative {a b c d s : ℂ → ℂ} {a' b' c' d' s' : ℂ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0)
    (hc : HasDerivAt c c' 0) (hd : HasDerivAt d d' 0) (hs : HasDerivAt s s' 0)
    (h : ∀ t, s t * (9 * a t * d t - b t * c t) = 0)
    (h₀ : s 0 ≠ 0) (ha₀ : a 0 ≠ 0) (h₁ : b 0 = 0) (h₂ : c 0 = 0) (h₃ : d 0 = 0) :
    d' = 0 := by
  have he := hs.mul (((ha.const_mul 9).mul hd).sub (hb.mul hc))
  have hz : HasDerivAt (fun t => s t * (9 * a t * d t - b t * c t)) 0 0 := by
    simp only [h]
    exact hasDerivAt_const _ _
  have e := he.unique hz
  norm_num [h₁, h₂, h₃, h₀, ha₀, mul_eq_zero] at e
  exact e

private theorem vanish_off {r : CubicCoords} {L M : Form}
    (h : ∀ X, L X = 0 → M X ≠ 0 → value r X = 0)
    {Y : Point} (hy : L Y = 0) (hmy : M Y ≠ 0) (X : Point) (hx : L X = 0) :
    value r X = 0 := by
  by_cases hm : M X = 0
  · have hz (t : ℂ) (ht : t ≠ 0) : value r (X + t • Y) = 0 :=
      h _ (by simp [hy, hx]) (by simp [hm, ht, hmy])
    have h1 := hz 1 one_ne_zero
    have h2 := hz (-1) (by norm_num)
    have h3 := hz 2 (by norm_num)
    have h4 := hz (-2) (by norm_num)
    calc
      _ = (4 * value r (X + (1:ℂ) • Y) + 4 * value r (X + (-1:ℂ) • Y) -
          value r (X + (2:ℂ) • Y) - value r (X + (-2:ℂ) • Y)) / 6 := by
        simp only [value_sum, V_expand X Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by
        rw [h1, h2, h3, h4]
        ring
  · exact h X hx hm

set_option maxHeartbeats 1000000 in
theorem reduced_point {n : ℕ} {c : Fin n → ℂ} {p : Fin n → Point}
    {U : CubicCoords →ₗ[ℂ] CubicCoords} (h : ∀ u, Reproduces c p (U (V u)) u)
    (hp : ∃ u, K U u u ≠ 0) :
    ∃ u, K U u u ≠ 0 ∧ ¬ RepeatedLine (U (V u)) := by
  by_contra hfail
  push_neg at hfail
  by_cases hdouble : ∃ (v : Point) (L M : Form) (Y : Point), K U v v ≠ 0 ∧
      (∀ X, K U v X = L X ^ 2 * M X) ∧ L Y = 0 ∧ M Y ≠ 0
  · obtain ⟨v,L,M,Y,hv,hq,hy,hmy⟩ := hdouble
    obtain ⟨w,T,ht,hder⟩ := transverse_tangent h hq hv
    apply hder
    refine vanish_off ?_ hy hmy T ht
    intro X hx hmx
    have hl : L v ≠ 0 := fun hz => hv (by simp [hq, hz])
    apply discr_derivative (diffK U v w v) (diffPart U v w v X).hasDerivAt
      (diffPart U v w X v).hasDerivAt (diffK U v w X) (diffDiag U v w).hasDerivAt
    · intro t
      by_cases hz : K U (v+t • w) (v+t • w) = 0
      · exact mul_eq_zero_of_left hz _
      obtain ⟨A,D,hf⟩ := hfail _ hz
      exact mul_eq_zero_of_right _ (discr_zero (f := K U (v+t • w)) hf v X)
    · simpa using hv
    · simp only [zero_smul, add_zero, part_product hq]
      simp [hx, hmx, hl]
    · simp only [zero_smul, add_zero, part_product hq]
      simp [hx]
    · simp [hq, hx]
  · obtain ⟨v,hv⟩ := hp
    obtain ⟨L,M,hq⟩ := hfail _ hv
    change ∀ X, K U v X = L X ^ 2 * M X at hq
    have hpure (u : Point) (hu : K U u u ≠ 0) (A D : Form)
        (hf : ∀ X, K U u X = A X ^ 2 * D X) (Y : Point) (hy : A Y = 0) :
        D Y = 0 := by
      by_contra hz
      exact hdouble ⟨u,A,D,Y,hu,hf,hy,hz⟩
    obtain ⟨w,X,hx,hder⟩ := transverse_tangent h hq hv
    have hmx := hpure v hv L M hq X hx
    apply hder
    apply pure_derivative (diffK U v w v) (diffPart U v w X v).hasDerivAt
      (diffPart U v w v X).hasDerivAt (diffK U v w X) (diffDiag U v w).hasDerivAt
    · intro t
      by_cases hz : K U (v+t • w) (v+t • w) = 0
      · exact mul_eq_zero_of_left hz _
      obtain ⟨A,D,hf⟩ := hfail _ hz
      exact mul_eq_zero_of_right _ (pure_zero (f := K U (v+t • w)) hf
        (hpure _ hz A D hf) v X)
    · simpa using hv
    · simpa using hv
    · simp [part_product hq, hx, hmx]
    · simp [part_product hq, hx, hmx]
    · simp [hq, hx]

end CubicReduction

open CubicReduction in
/-- The inverse image of the repeated-line cubics is proper, even after
requiring a nonzero deflation denominator. -/
theorem exists_reduced_deflation {F : Poly} {n : ℕ} (h : Length F n)
    (hF : Function.Injective (middle F)) :
    ∃ (x y z : ℂ) (q : CubicCoords), middle F q = cubicValues x y z ∧
      cubicEval x y z q ≠ 0 ∧ ¬ RepeatedLine q := by
  obtain ⟨a,b,d,q,hq,he⟩ := exists_deflation_point h hF
  obtain ⟨c,x,y,z,hf⟩ := h
  let A := LinearEquiv.ofBijective (middle F)
    ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩
  let U := A.symm.toLinearMap
  have hr (v : Point) : Reproduces c (fun i => ![x i,y i,z i]) (U (V v)) v :=
    reproduces_of_middle c x y z hf (A.apply_symm_apply (V v))
  have hp : ∃ u, K U u u ≠ 0 := by
    refine ⟨![a,b,d], ?_⟩
    change cubicEval a b d (U (cubicValues a b d)) ≠ 0
    have hu : U (middle F q) = q := A.symm_apply_apply _
    rwa [← hq, hu]
  obtain ⟨u,hu,hred⟩ := reduced_point hr hp
  exact ⟨u 0, u 1, u 2, U (V u), A.apply_symm_apply _, hu, hred⟩

end TernarySextic.Cpx
