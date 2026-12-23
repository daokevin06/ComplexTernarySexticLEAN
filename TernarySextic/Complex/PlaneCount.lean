import TernarySextic.Complex.Basic

/-!
# The homogeneous count for a plane section

In degree n+7, multiplication by the cubic and the quartic uses spaces
of degrees n+4 and n+3. The obvious relations from degree n force
the quotient to have dimension at least twelve.
-/

noncomputable section
namespace TernarySextic.Cpx.PlaneCount
open MvPolynomial

abbrev H (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n

private abbrev Triangle (n : ℕ) := Σ i : Fin (n+1), Fin (i.val+1)
private abbrev Indices (n : ℕ) := {d : Fin 3 →₀ ℕ // d.degree = n}

theorem degree_three (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]

private def toTri (n : ℕ) (d : Indices n) : Triangle n :=
  have h := (degree_three d.val).symm.trans d.property
  ⟨⟨d.val 1 + d.val 2,by omega⟩,⟨d.val 2,by
    change d.val 2 < d.val 1 + d.val 2 + 1
    omega⟩⟩

private theorem tri_ext {n : ℕ} (x y : Triangle n)
    (h : x.1.val = y.1.val) (k : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases y with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  change a = c at h
  change b = d at k
  subst c d
  rfl

private def triangleEquiv (n : ℕ) : Indices n ≃ Triangle n := by
  apply Equiv.ofBijective (toTri n)
  constructor
  · intro a b hab
    have h := congrArg (fun t : Triangle n => t.1.val) hab
    have k := congrArg (fun t : Triangle n => t.2.val) hab
    change a.val 1 + a.val 2 = b.val 1 + b.val 2 at h
    change a.val 2 = b.val 2 at k
    have ea := (degree_three a.val).symm.trans a.property
    have eb := (degree_three b.val).symm.trans b.property
    have h₀ : a.val 0 = b.val 0 := by omega
    have h₁ : a.val 1 = b.val 1 := by omega
    apply Subtype.ext
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact k
  · intro t
    let d := Finsupp.equivFunOnFinite.symm
      (![n-t.1.val, t.1.val-t.2.val, t.2.val] : Fin 3 → ℕ)
    have hd : d.degree = n := by
      rw [degree_three]
      change n-t.1.val + (t.1.val-t.2.val) + t.2.val = n
      omega
    refine ⟨⟨d,hd⟩,tri_ext _ _ ?_ rfl⟩
    change t.1.val-t.2.val+t.2.val = t.1.val
    omega

private def coeffs (n : ℕ) : H n ≃ₗ[ℂ] (Triangle n → ℂ) := by
  unfold H
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e : (Indices n →₀ ℂ) ≃ₗ[ℂ] (Triangle n →₀ ℂ) := Finsupp.domLCongr (triangleEquiv n)
  let g : (Triangle n →₀ ℂ) ≃ₗ[ℂ] (Triangle n → ℂ) := Finsupp.linearEquivFunOnFinite ℂ ℂ (Triangle n)
  let u : Finsupp.supported ℂ ℂ {d : Fin 3 →₀ ℕ | d.degree = n} ≃ₗ[ℂ]
      (Indices n →₀ ℂ) := Finsupp.supportedEquivFinsupp _
  exact u.trans (e.trans g)

instance finiteH (n : ℕ) : FiniteDimensional ℂ (H n) :=
  FiniteDimensional.of_injective (coeffs n).toLinearMap (coeffs n).injective

theorem count (n : ℕ) : 2 * Module.finrank ℂ (H n) = (n+1)*(n+2) := by
  rw [(coeffs n).finrank_eq,Module.finrank_pi]
  simp only [Triangle,Fintype.card_sigma,Fintype.card_fin]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- If the images of the elements Eᵢ span one high degree of the quotient,
there must be at least twelve indices. -/
theorem lower {ι : Type} [Fintype ι] {Q P : Poly}
    (hq : Q.IsHomogeneous 3) (hp : P.IsHomogeneous 4) (hn : Q ≠ 0)
    (n : ℕ) (E : ι → Poly)
    (h : ∀ f : Poly, f.IsHomogeneous (n+7) →
      ∃ (u : H (n+4)) (v : H (n+3)) (c : ι → ℂ),
        f = Q * u.val + P * v.val + ∑ i, c i • E i) :
    12 ≤ Fintype.card ι := by
  let W := H (n+4) × H (n+3) × (ι → ℂ)
  let L : W →ₗ[ℂ] Poly :=
    { toFun := fun w => Q * w.1.val + P * w.2.1.val + ∑ i, w.2.2 i • E i
      map_add' := by
        intro a b
        change Q * (a.1.val+b.1.val) + P * (a.2.1.val + b.2.1.val) +
          ∑ i, (a.2.2 i+b.2.2 i) • E i = _
        simp [mul_add,add_smul,Finset.sum_add_distrib]
        abel
      map_smul' := by
        intro c a
        change Q * (c • a.1.val) + P * (c • a.2.1.val) + ∑ i, (c*a.2.2 i) • E i = _
        simp [smul_add,Finset.smul_sum,smul_smul] }
  have h₁ : H (n+7) ≤ LinearMap.range L := by
    intro f hf
    obtain ⟨u,v,c,he⟩ := h f hf
    exact ⟨(u,v,c),he.symm⟩
  let K : H n →ₗ[ℂ] W :=
    { toFun := fun w =>
        (⟨w.val * P, (show w.val.IsHomogeneous n from w.property).mul hp⟩,
         ⟨-(w.val * Q), ((show w.val.IsHomogeneous n from w.property).mul hq).neg⟩,0)
      map_add' := by
        intro a b
        apply Prod.ext
        · exact Subtype.ext (add_mul a.val b.val P)
        apply Prod.ext
        · apply Subtype.ext
          change -((a.val+b.val)*Q) = -(a.val*Q) + -(b.val*Q)
          ring
        · exact (zero_add _).symm
      map_smul' := by
        intro c a
        apply Prod.ext
        · exact Subtype.ext (smul_mul_assoc c a.val P)
        apply Prod.ext
        · apply Subtype.ext
          change -(c • a.val * Q) = c • -(a.val*Q)
          rw [smul_mul_assoc,smul_neg]
        · change (0 : ι → ℂ) = c • (0 : ι → ℂ)
          simp }
  have hi : Function.Injective K := by
    intro a b e
    have eq : -(a.val * Q) = -(b.val * Q) := congrArg (fun w : W => w.2.1.val) e
    exact Subtype.ext (mul_right_cancel₀ hn (neg_injective eq))
  have h₂ : LinearMap.range K ≤ LinearMap.ker L := by
    rintro _ ⟨w,rfl⟩
    apply LinearMap.mem_ker.mpr
    change Q * (w.val * P) + P * -(w.val * Q) + ∑ i, (0 : ℂ) • E i = 0
    simp
    ring
  have h₃ := Submodule.finrank_mono h₁
  have h₄ := Submodule.finrank_mono h₂
  rw [LinearMap.finrank_range_of_inj hi] at h₄
  have hd := L.finrank_range_add_finrank_ker
  unfold W at hd
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_pi] at hd
  nlinarith [count n,count (n+3),count (n+4),count (n+7)]

end TernarySextic.Cpx.PlaneCount
