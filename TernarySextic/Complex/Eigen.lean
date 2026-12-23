import TernarySextic.Complex.Intersection
import TernarySextic.Complex.Generic

/-!
# Apolar eigensections of ternary sextics

Proposition 5.1 of the patchwork manuscript works with triples of cubic
tests. A triple is a linear map from directions to cubic coordinates.
Its image under the middle catalecticant must be a quartic gradient.
We represent the space of these gradients by the span of pure fourth powers.
-/

noncomputable section
namespace TernarySextic.Cpx
open MvPolynomial

/-- The unweighted dot product between test coefficients and moments. -/
def pairCubic (q : CubicCoords) : Module.Dual ℂ CubicCoords where
  toFun v := ∑ i, v i * q i
  map_add' := by
    intro u v
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp [Finset.mul_sum, mul_assoc]

theorem pair_power (q : CubicCoords) (x y z : ℂ) :
    pairCubic q (cubicValues x y z) = cubicEval x y z q := rfl

theorem pair_middle {F : Poly} (hf : F.IsHomogeneous 6) (q r : CubicCoords) :
    pairCubic q (middle F r) = pairCubic r (middle F q) := by
  obtain ⟨n,c,x,y,z,h⟩ := exists_length hf
  rw [middle_expansion h, middle_expansion h, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, pair_power, pair_power, smul_eq_mul, smul_eq_mul]
  ring

theorem eval_times_quad (u : QuadCoords) (a p : Directions) :
    cubicEval (p 0) (p 1) (p 2) (timesQuad u a) =
      quadEval u (p 0) (p 1) (p 2) * evDir p a := by
  have third (x y z : ℂ) : ![x,y,z] 2 = z := rfl
  simp [cubicEval, cubicValues, cubicAxes, timesQuad, Fin.sum_univ_succ,
    quadEval, evDir, third]
  ring

/-- The lift condition is linear, including for singular middle maps. -/
def gradientLifts (F : Poly) : Submodule ℂ QuarticColumns where
  carrier := {P | (middle F).comp P ∈ Submodule.span ℂ (Set.range fourthPower)}
  zero_mem' := by
    change (middle F).comp 0 ∈ Submodule.span ℂ (Set.range fourthPower)
    rw [LinearMap.comp_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    intro P R hP hR
    change (middle F).comp (P + R) ∈ Submodule.span ℂ (Set.range fourthPower)
    rw [LinearMap.comp_add]
    exact Submodule.add_mem _ hP hR
  smul_mem' := by
    intro c P hP
    change (middle F).comp (c • P) ∈ Submodule.span ℂ (Set.range fourthPower)
    have e : (middle F).comp (c • P) = c • (middle F).comp P := by
      apply LinearMap.ext
      intro a
      simp
    rw [e]
    exact Submodule.smul_mem _ _ hP

private theorem gradient_symm {G : QuarticColumns}
    (h : G ∈ Submodule.span ℂ (Set.range fourthPower))
    (u : QuadCoords) (a b : Directions) :
    pairCubic (timesQuad u a) (G b) = pairCubic (timesQuad u b) (G a) := by
  induction h using Submodule.span_induction with
  | mem W hw =>
    obtain ⟨p,rfl⟩ := hw
    change pairCubic _ (evDir p b • cubicValues (p 0) (p 1) (p 2)) =
      pairCubic _ (evDir p a • cubicValues (p 0) (p 1) (p 2))
    rw [map_smul, map_smul, pair_power, pair_power, eval_times_quad, eval_times_quad,
      smul_eq_mul, smul_eq_mul]
    ring
  | zero => simp
  | add W U _ _ hW hU => simp only [LinearMap.add_apply, map_add, hW, hU]
  | smul c W _ hW => simp only [LinearMap.smul_apply, map_smul, hW]

/-- The quartic test corresponding to a two-by-two minor of the rows
of variables and cubic tests, evaluated in directions a and b. -/
def eigenMinor (P : QuarticColumns) (a b : Directions) : Module.Dual ℂ QuarticColumns where
  toFun W := pairCubic (P b) (W a) - pairCubic (P a) (W b)
  map_add' := by
    intro W U
    simp only [LinearMap.add_apply, map_add]
    abel
  map_smul' := by
    intro c W
    simp [mul_sub]

theorem eigenMinor_eval (P : QuarticColumns) (a b p : Directions) :
    eigenMinor P a b (fourthPower p) =
      evDir p a * cubicEval (p 0) (p 1) (p 2) (P b) -
      evDir p b * cubicEval (p 0) (p 1) (p 2) (P a) := by
  change pairCubic (P b) (evDir p a • cubicValues (p 0) (p 1) (p 2)) -
    pairCubic (P a) (evDir p b • cubicValues (p 0) (p 1) (p 2)) = _
  rw [map_smul, map_smul, pair_power, pair_power, smul_eq_mul, smul_eq_mul]

/-- Every minor is apolar. This uses symmetry of the middle pairing
and contraction of each pure quartic, with no invertibility hypothesis. -/
theorem eigenMinor_apolar {F : Poly} (hf : F.IsHomogeneous 6) {P : QuarticColumns}
    (hP : P ∈ gradientLifts F) (a b : Directions) (u : QuadCoords) :
    eigenMinor P a b (quarticContraction F u) = 0 := by
  change pairCubic (P b) (middle F (timesQuad u a)) -
    pairCubic (P a) (middle F (timesQuad u b)) = 0
  rw [pair_middle hf (P b), pair_middle hf (P a)]
  exact sub_eq_zero.mpr (gradient_symm (G := (middle F).comp P) hP u a b)


/-- The actual values of the three cubics, before passing to the quotient by p. -/
def eigenEval (p : Directions) : QuarticColumns →ₗ[ℂ] Directions where
  toFun P i := cubicEval (p 0) (p 1) (p 2) (P (Pi.single i 1))
  map_add' := by
    intro P R
    funext i
    simp
  map_smul' := by
    intro c P
    funext i
    simp

theorem evDir_single (p : Directions) (i : Fin 3) :
    evDir p (Pi.single i 1) = p i := by
  fin_cases i <;> simp [evDir]

/-- Lift any quartic by the inverse middle map. -/
theorem lift_gradient {F : Poly} (hi : Function.Injective (middle F))
    (G : QuarticColumns) (hG : G ∈ Submodule.span ℂ (Set.range fourthPower)) :
    ∃ P ∈ gradientLifts F, (middle F).comp P = G := by
  let A := LinearEquiv.ofBijective (middle F)
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let P := A.symm.toLinearMap.comp G
  have e : (middle F).comp P = G := by
    apply LinearMap.ext
    intro a
    exact A.apply_symm_apply (G a)
  refine ⟨P,?_,e⟩
  change (middle F).comp P ∈ Submodule.span ℂ (Set.range fourthPower)
  rwa [e]

private theorem lift_pure_eval {F : Poly} (hf : F.IsHomogeneous 6)
    {P : QuarticColumns} {q : CubicCoords} {p w : Directions}
    (hP : (middle F).comp P = fourthPower w)
    (hq : middle F q = cubicValues (p 0) (p 1) (p 2)) :
    eigenEval p P = cubicEval (w 0) (w 1) (w 2) q • w := by
  funext i
  let a : Directions := Pi.single i 1
  have e : middle F (P a) = evDir w a • cubicValues (w 0) (w 1) (w 2) :=
    LinearMap.congr_fun hP a
  change pairCubic (P a) (cubicValues (p 0) (p 1) (p 2)) =
    cubicEval (w 0) (w 1) (w 2) q * w i
  rw [← hq, pair_middle hf, e, map_smul, smul_eq_mul, pair_power]
  exact (congrArg (fun c => c * cubicEval (w 0) (w 1) (w 2) q)
    (evDir_single w i)).trans (mul_comm _ _)

def cubicTest (q : CubicCoords) : Poly := ∑ i, cubicMonomial i * C (q i)

theorem eval_cubicTest (q : CubicCoords) (w : Directions) :
    eval w (cubicTest q) = cubicEval (w 0) (w 1) (w 2) q := by
  have hw : ![w 0,w 1,w 2] = w := by
    funext i
    fin_cases i <;> rfl
  change eval w (cubicTest q) = ∑ i, cubicValues (w 0) (w 1) (w 2) i * q i
  simp only [cubicTest, cubicMonomial, cubicValues, map_sum, map_mul, eval_C, eval_X, hw]

private theorem test_nonzero {F : Poly} (hf : F.IsHomogeneous 6)
    {q : CubicCoords} (hm : middle F q ≠ 0) : cubicTest q ≠ 0 := by
  intro h
  apply hm
  have he (x y z : ℂ) : cubicEval x y z q = 0 := by
    have e := eval_cubicTest q ![x,y,z]
    rw [h, map_zero] at e
    exact e.symm
  obtain ⟨n,c,x,y,z,hx⟩ := exists_length hf
  rw [middle_expansion hx]
  simp [he]

def linearTest (φ : Module.Dual ℂ Directions) : Poly :=
  ∑ i, C (φ (Pi.single i 1)) * X i

theorem eval_linearTest (φ : Module.Dual ℂ Directions) (w : Directions) :
    eval w (linearTest φ) = φ w := by
  have hw : ∑ i, w i • (Pi.single i (1 : ℂ) : Directions) = w := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp only [linearTest, map_sum, map_mul, eval_C, eval_X]
  conv_rhs => rw [← hw, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

private theorem cubicValues_ne {p : Directions} (hp : p ≠ 0) :
    cubicValues (p 0) (p 1) (p 2) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 6
  have h2 := congrFun h 9
  have third (x y z : ℂ) : ![x,y,z] 2 = z := rfl
  simp [cubicValues, cubicAxes, third] at h0 h1 h2
  apply hp
  funext i
  fin_cases i <;> simp [h0,h1,h2]

/-- At any nonzero point, the gradient lifts give every value, even before
passing to the projective quotient. A pure quartic at w gives q(w) • w.
A linear functional vanishing on all these vectors would satisfy q · φ = 0. -/
theorem gradient_lift_surjective {F : Poly} (hf : F.IsHomogeneous 6)
    (hi : Function.Injective (middle F)) {p : Directions} (hp : p ≠ 0)
    (v : Directions) : ∃ P ∈ gradientLifts F, eigenEval p P = v := by
  obtain ⟨q,hq⟩ := (LinearMap.injective_iff_surjective.mp hi)
    (cubicValues (p 0) (p 1) (p 2))
  have hne : cubicTest q ≠ 0 := by
    apply test_nonzero hf
    rw [hq]
    exact cubicValues_ne hp
  change v ∈ (gradientLifts F).map (eigenEval p)
  by_contra hn
  obtain ⟨φ,hφ,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hz : cubicTest q * linearTest φ = 0 := by
    apply MvPolynomial.funext_iff.mpr
    intro w
    rw [map_mul, eval_cubicTest, eval_linearTest, map_zero]
    obtain ⟨P,hP,hw⟩ := lift_gradient hi (fourthPower w)
      (Submodule.subset_span (Set.mem_range_self w))
    have hm : φ (eigenEval p P) ∈ ((gradientLifts F).map (eigenEval p)).map φ :=
      ⟨_,⟨P,hP,rfl⟩,rfl⟩
    rwa [he, Submodule.mem_bot, lift_pure_eval hf hw hq, map_smul, smul_eq_mul] at hm
  have hlin := (mul_eq_zero.mp hz).resolve_left hne
  apply hφ
  rw [← eval_linearTest, hlin, map_zero]


/-- Products of quadratic multipliers with the three minors account for
every sextic vanishing on the proposed support. -/
def EigenGenerated {n : ℕ} (x y z : Fin n → ℂ) (P : QuarticColumns) : Prop :=
  ∀ ψ : Module.Dual ℂ Poly, (∀ i, ψ (lin (x i) (y i) (z i) ^ 6) = 0) →
    ∃ u v w : QuadCoords, ∀ a b d : ℂ,
      ψ (lin a b d ^ 6) =
        quadEval u a b d * eigenMinor P ![0,1,0] ![0,0,1] (fourthPower ![a,b,d]) +
        quadEval v a b d * eigenMinor P ![0,0,1] ![1,0,0] (fourthPower ![a,b,d]) +
        quadEval w a b d * eigenMinor P ![1,0,0] ![0,1,0] (fourthPower ![a,b,d])

theorem length_of_apolar_eigenscheme {F : Poly} (hf : F.IsHomogeneous 6)
    {P : QuarticColumns} (hP : P ∈ gradientLifts F)
    {n : ℕ} {x y z : Fin n → ℂ} (hg : EigenGenerated x y z P) :
    Length F n := by
  apply finite_apolarity x y z
  intro ψ hψ
  obtain ⟨u,v,w,he⟩ := hg ψ hψ
  obtain ⟨m,c,A,B,D,h⟩ := exists_length hf
  have hz (q : QuadCoords) (a b : Directions) :
      (∑ i, c i * (quadEval q (A i) (B i) (D i) *
        eigenMinor P a b (fourthPower ![A i,B i,D i]))) = 0 := by
    have e := eigenMinor_apolar hf hP a b q
    rw [quartic_expansion h] at e
    simpa only [map_sum, map_smul, smul_eq_mul, mul_assoc] using e
  rw [h]
  simp only [map_sum, C_mul', map_smul, smul_eq_mul, he, mul_add,
    Finset.sum_add_distrib, hz, add_zero]

end TernarySextic.Cpx
