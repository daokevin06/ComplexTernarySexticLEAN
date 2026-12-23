import TernarySextic.Complex.Quadric

/-!
# Classification of nonreduced cubic kernels

Once the conic and reduced cubic cases are excluded, the middle kernel
is either zero, a single cubic with a repeated factor, or a pencil with a
fixed double line. In particular its dimension can never exceed two.
-/

noncomputable section
namespace TernarySextic.Cpx
open CubicReduction

/-- The two types of repeated kernel that require eigensections. -/
inductive RepeatedKernel (F : Poly) : Prop
  | principal (q : CubicCoords) (X M : Form) (hx : X ≠ 0) (hm : M ≠ 0)
      (he : ∀ t, value q t = X t ^ 2 * M t)
      (hk : LinearMap.ker (middle F) = Submodule.span ℂ {q}) (hr : MiddleRank F = 9)
  | pencil (X : Form) (p : Directions) (hx : X ≠ 0) (hp : p ≠ 0)
      (hk : LinearMap.ker (middle F) =
        (LinearMap.ker (evDir p)).map (timesQuad (square X))) (hr : MiddleRank F = 8)

/-- No extra rank hypothesis is needed in the repeated cubic case. -/
theorem classify_repeated {F : Poly} (hi : Function.Injective (quarticContraction F))
    (hs : ¬ Function.Injective (middle F))
    (h : ∀ q, middle F q = 0 → RepeatedLine q) : RepeatedKernel F := by
  rw [← LinearMap.ker_eq_bot] at hs
  by_cases hd : 2 ≤ Module.finrank ℂ (LinearMap.ker (middle F))
  · obtain ⟨X,hx,hk⟩ := fixed_double_line hs (fun q hq => h q hq)
    obtain ⟨p,hp,he,hr⟩ := residual_pencil hi hx hk hd
    refine .pencil X p ?_ hp he hr
    rintro rfl
    apply hx
    apply Quadric.zero_of_Q
    intro t
    simp [Quadric.Q, eval_square]
  obtain ⟨q,hq,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  obtain ⟨X,M,he⟩ := h q hq
  have hk : LinearMap.ker (middle F) = Submodule.span ℂ {q} := by
    symm
    by_contra e
    have le : Submodule.span ℂ {q} ≤ LinearMap.ker (middle F) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hq)
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le e)
    rw [finrank_span_singleton hne] at lt
    omega
  obtain ⟨t,ht,_⟩ := common_point hne hne
  rw [he] at ht
  refine .principal q X M ?_ ?_ he hk ?_
  · rintro rfl
    simp at ht
  · rintro rfl
    simp at ht
  · have ht' := (middle F).finrank_range_add_finrank_ker
    rw [hk, finrank_span_singleton hne,
      show Module.finrank ℂ CubicCoords = 10 by simp [CubicCoords]] at ht'
    unfold MiddleRank
    omega

end TernarySextic.Cpx
