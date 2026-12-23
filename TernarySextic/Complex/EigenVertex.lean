import TernarySextic.Complex.EigenFinite

/-!
# The vertex of a residual pencil

For a middle kernel of the form u·ker p, the contraction by u is a
nonzero multiple of the pure fourth power of p. Every eigensection
therefore vanishes in the fiber at p.
-/

noncomputable section
namespace TernarySextic.Cpx.EigenExceptional
open CubicReduction QuarticBase

set_option maxHeartbeats 900000

private def triple (a b c : Directions) : CubicCoords := timesQuad (product₂ a b) c

private theorem triple_eval (a b c w : Directions) :
    value (triple a b c) w = evDir w a * evDir w b * evDir w c := by
  unfold value triple
  rw [eval_times_quad _ _ w, ← quadValue_product]
  rfl

private theorem rotate (a b c : Directions) : triple a b c = triple b c a := by
  apply value_injective
  funext w
  rw [triple_eval, triple_eval]
  ring

private theorem triple_axis (i : Fin 10) :
    triple (Pi.single (cubicAxes i).1 1) (Pi.single (cubicAxes i).2.1 1)
      (Pi.single (cubicAxes i).2.2 1) = Pi.single i 1 := by
  apply value_injective
  funext w
  rw [triple_eval, evDir_single, evDir_single, evDir_single, ← V_apply w i,
    value_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The fixed quadratic contraction is a pure fourth power up to scale. -/
theorem pencil_pure {F : Poly} (hf : F.IsHomogeneous 6)
    {u : QuadCoords} (hu : u ≠ 0) {p : Directions} (hp : p ≠ 0)
    (hk : LinearMap.ker (middle F) = (LinearMap.ker (evDir p)).map (timesQuad u)) :
    ∃ d : ℂ, d ≠ 0 ∧ quarticContraction F u = d • fourthPower p := by
  obtain ⟨Y,hY⟩ := unit_vector (form_ne hp)
  let T := middle F (timesQuad u Y)
  have hT : T ≠ 0 := by
    intro h
    have h' : timesQuad u Y ∈ LinearMap.ker (middle F) := h
    rw [hk] at h'
    obtain ⟨a,ha,he⟩ := h'
    obtain rfl := timesQuad_injective hu he
    exact one_ne_zero (hY.symm.trans (LinearMap.mem_ker.mp ha))
  have hline (a : Directions) : middle F (timesQuad u a) = evDir p a • T := by
    have ha : timesQuad u (a - evDir p a • Y) ∈ LinearMap.ker (middle F) := by
      rw [hk]
      refine ⟨a - evDir p a • Y,?_,rfl⟩
      change evDir p (a - evDir p a • Y) = 0
      rw [map_sub, map_smul, hY, smul_eq_mul, mul_one, sub_self]
    rw [LinearMap.mem_ker, map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at ha
    exact ha
  have step (a b c : Directions) :
      pairCubic (triple a b c) T = evDir p c * pairCubic (triple a b Y) T := by
    have h := exchange hf u (product₂ a b) c Y
    rw [hline c, map_smul, smul_eq_mul] at h
    exact h
  let d := pairCubic (triple Y Y Y) T
  have he : T = d • V p := by
    funext i
    have axis : T i = pairCubic (Pi.single i 1) T := by
      change T i = ∑ j, T j * (Pi.single i (1 : ℂ) : CubicCoords) j
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rw [axis, ← triple_axis, step, rotate _ _ Y, step _ Y _, rotate _ Y Y,
      step Y Y, Pi.smul_apply, smul_eq_mul, V_apply, evDir_single, evDir_single, evDir_single]
    unfold d
    ring
  have hd : d ≠ 0 := by
    intro h
    exact hT (by rw [he, h, zero_smul])
  refine ⟨d,hd,?_⟩
  apply LinearMap.ext
  intro a
  change middle F (timesQuad u a) = d • (evDir p a • V p)
  rw [hline, he, smul_comm]

/-- Every section vanishes in the quotient fiber at the vertex. -/
theorem pencil_vertex {F : Poly} (hf : F.IsHomogeneous 6)
    {u : QuadCoords} (hu : u ≠ 0) {p : Directions} (hp : p ≠ 0)
    (hk : LinearMap.ker (middle F) = (LinearMap.ker (evDir p)).map (timesQuad u)) :
    ¬ NonvanishingAt F p := by
  obtain ⟨Y,hY⟩ := unit_vector (form_ne hp)
  obtain ⟨d,hd,he⟩ := pencil_pure hf hu hp hk
  rintro ⟨P,hP,L,hL,hn⟩
  have e := eigenMinor_apolar hf hP Y L u
  rw [he, map_smul, smul_eq_mul, eigenMinor_eval, hY, hL, one_mul, zero_mul, sub_zero] at e
  exact mul_ne_zero hd hn e

end TernarySextic.Cpx.EigenExceptional
