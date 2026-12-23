import TernarySextic.Complex.Deflation

/-!
# Base points of the quartic annihilators

Represent a quartic by its three normalized first derivatives in cubic
coordinates. A quartic test is a linear functional on these three columns.
A base point would force an entire two-dimensional family of cubic
multiples of the same nonzero quadratic into the middle kernel.
-/

noncomputable section
namespace TernarySextic.Cpx

abbrev Directions := Fin 3 → ℂ
abbrev QuadCoords := Fin 6 → ℂ
abbrev QuarticColumns := Directions →ₗ[ℂ] CubicCoords

/-- Multiplication in the ordered monomials xx, xy, xz, yy, yz, zz. -/
def timesQuad (u : QuadCoords) : QuarticColumns where
  toFun a := ![a 0*u 0, a 0*u 1+a 1*u 0, a 0*u 2+a 2*u 0,
    a 0*u 3+a 1*u 1, a 0*u 4+a 1*u 2+a 2*u 1, a 0*u 5+a 2*u 2,
    a 1*u 3, a 1*u 4+a 2*u 3, a 1*u 5+a 2*u 4, a 2*u 5]
  map_add' := by
    intro a b
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro c a
    funext i
    fin_cases i <;> simp <;> ring

/-- Cancellation of a nonzero quadratic in a product of degrees one and two. -/
theorem timesQuad_injective {u : QuadCoords} (hu : u ≠ 0) :
    Function.Injective (timesQuad u) := by
  suffices h : ∀ a, timesQuad u a = 0 → a = 0 by
    intro a b hab
    exact sub_eq_zero.mp (h (a-b) (by rw [map_sub, hab, sub_self]))
  intro a ha
  have e (i : Fin 10) := congrFun ha i
  by_cases h0 : a 0 ≠ 0
  · apply False.elim
    apply hu
    have u0 : u 0 = 0 := by simpa [timesQuad,h0] using e 0
    have u1 : u 1 = 0 := by simpa [timesQuad,h0,u0] using e 1
    have u2 : u 2 = 0 := by simpa [timesQuad,h0,u0] using e 2
    have u3 : u 3 = 0 := by simpa [timesQuad,h0,u1] using e 3
    have u4 : u 4 = 0 := by simpa [timesQuad,h0,u1,u2] using e 4
    have u5 : u 5 = 0 := by simpa [timesQuad,h0,u2] using e 5
    funext i
    fin_cases i <;> simp [u0,u1,u2,u3,u4,u5]
  replace h0 := not_ne_iff.mp h0
  by_cases h1 : a 1 ≠ 0
  · apply False.elim
    apply hu
    have u0 : u 0 = 0 := by simpa [timesQuad,h0,h1] using e 1
    have u1 : u 1 = 0 := by simpa [timesQuad,h0,h1] using e 3
    have u2 : u 2 = 0 := by simpa [timesQuad,h0,h1,u1] using e 4
    have u3 : u 3 = 0 := by simpa [timesQuad,h1] using e 6
    have u4 : u 4 = 0 := by simpa [timesQuad,h1,u3] using e 7
    have u5 : u 5 = 0 := by simpa [timesQuad,h1,u4] using e 8
    funext i
    fin_cases i <;> simp [u0,u1,u2,u3,u4,u5]
  replace h1 := not_ne_iff.mp h1
  by_cases h2 : a 2 ≠ 0
  · apply False.elim
    apply hu
    funext i
    fin_cases i
    · simpa [timesQuad,h0,h2] using e 2
    · simpa [timesQuad,h0,h1,h2] using e 4
    · simpa [timesQuad,h0,h2] using e 5
    · simpa [timesQuad,h1,h2] using e 7
    · simpa [timesQuad,h1,h2] using e 8
    · simpa [timesQuad,h2] using e 9
  replace h2 := not_ne_iff.mp h2
  funext i
  fin_cases i <;> simp [h0,h1,h2]

def quarticContraction (F : Poly) : QuadCoords →ₗ[ℂ] QuarticColumns where
  toFun u := (middle F).comp (timesQuad u)
  map_add' := by
    intro u v
    have he : timesQuad (u + v) = timesQuad u + timesQuad v := by
      apply LinearMap.ext
      intro a
      funext i
      fin_cases i <;> simp [timesQuad] <;> ring
    rw [he, LinearMap.comp_add]
  map_smul' := by
    intro c u
    have he : timesQuad (c • u) = c • timesQuad u := by
      apply LinearMap.ext
      intro a
      funext i
      fin_cases i <;> simp [timesQuad] <;> ring
    rw [he, RingHom.id_apply]
    apply LinearMap.ext
    intro a
    simp

def evDir (p : Directions) : Directions →ₗ[ℂ] ℂ where
  toFun a := a 0*p 0 + a 1*p 1 + a 2*p 2
  map_add' := by
    intros
    simp
    ring
  map_smul' := by
    intros
    simp
    ring

def fourthPower (p : Directions) : QuarticColumns where
  toFun a := evDir p a • cubicValues (p 0) (p 1) (p 2)
  map_add' := by
    intros
    rw [map_add, add_smul]
  map_smul' := by
    intros
    rw [map_smul, RingHom.id_apply, smul_assoc]

private theorem fourthPower_ne_zero {p : Directions} (hp : p ≠ 0) : fourthPower p ≠ 0 := by
  intro h
  have h0 := congrFun (LinearMap.congr_fun h ![1,0,0]) 0
  have h1 := congrFun (LinearMap.congr_fun h ![0,1,0]) 6
  have h2 := congrFun (LinearMap.congr_fun h ![0,0,1]) 9
  simp [fourthPower, evDir, cubicValues, cubicAxes] at h0 h1 h2
  apply hp
  funext i
  fin_cases i <;> simp [h0,h1,h2]

theorem kernel_of_base_point {F : Poly} {p : Directions} (hp : p ≠ 0)
    (hb : fourthPower p ∈ LinearMap.range (quarticContraction F)) :
    2 ≤ Module.finrank ℂ (LinearMap.ker (middle F)) := by
  obtain ⟨u,hu⟩ := hb
  have hn : u ≠ 0 := by
    rintro rfl
    exact fourthPower_ne_zero hp (hu.symm.trans (map_zero _))
  let T := (timesQuad u).comp (LinearMap.ker (evDir p)).subtype
  have hi : Function.Injective T :=
    (timesQuad_injective hn).comp (Submodule.subtype_injective _)
  have hs : LinearMap.range T ≤ LinearMap.ker (middle F) := by
    rintro _ ⟨a,rfl⟩
    change quarticContraction F u a.val = 0
    rw [hu]
    change evDir p a.val • cubicValues (p 0) (p 1) (p 2) = 0
    rw [show evDir p a.val = 0 from a.property, zero_smul]
  have hr := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi] at hr
  have hd := (evDir p).finrank_range_add_finrank_ker
  have he := (LinearMap.range (evDir p)).finrank_le
  have hd3 : Module.finrank ℂ Directions = 3 := by simp [Directions]
  rw [hd3] at hd
  rw [Module.finrank_self] at he
  omega

/-- At each projective point there is a quartic test vanishing on the
quadratic contractions of F and nonzero on the fourth power of the point. -/
def QuarticsFree (F : Poly) : Prop :=
  ∀ p : Directions, p ≠ 0 → ∃ φ : Module.Dual ℂ QuarticColumns,
    φ (fourthPower p) ≠ 0 ∧ ∀ u, φ (quarticContraction F u) = 0

theorem quartics_free {F : Poly}
    (h : 9 ≤ Module.finrank ℂ (LinearMap.range (middle F))) : QuarticsFree F := by
  intro p hp
  have hn : fourthPower p ∉ LinearMap.range (quarticContraction F) := by
    intro hb
    have h2 := kernel_of_base_point hp hb
    have hd := (middle F).finrank_range_add_finrank_ker
    rw [show Module.finrank ℂ CubicCoords = 10 by simp [CubicCoords]] at hd
    omega
  obtain ⟨φ,hφ,he⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  refine ⟨φ,hφ,?_⟩
  intro u
  have hm : φ (quarticContraction F u) ∈ (LinearMap.range (quarticContraction F)).map φ :=
    ⟨_,⟨u,rfl⟩,rfl⟩
  rwa [he, Submodule.mem_bot] at hm

end TernarySextic.Cpx
