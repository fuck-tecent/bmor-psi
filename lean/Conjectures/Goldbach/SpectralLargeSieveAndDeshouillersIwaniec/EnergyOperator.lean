import Mathlib

/-!
# The energy operator T = pi pi-dagger (abstract form of Lemma 3.2, Prop. 6.1, Cor. 6.5)

`H1` is the energy space, `pi : H1 -> H` a contraction into `H` (think L2).
`energyOp pi := pi ∘ pi†`, i.e. `T u = pi r_u` where `r_u = pi† u` is the Riesz
representative of `h ↦ ⟪pi h, u⟫`.

Slot convention: Mathlib's inner product is conjugate-linear in the FIRST slot.
The document's defining identity `<h, r_u>_1 = <pi h, u>` (math convention, linear in the
first slot) becomes, after complex conjugation of both sides, the Mathlib identity
`⟪h, r⟫ = ⟪pi h, u⟫` of exactly the same shape; see `eq_adjoint_iff`.
-/

namespace DISoft

open scoped InnerProductSpace
open ContinuousLinearMap

variable {H H1 : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]

/-- The operator `T = pi ∘ pi†` (the abstract `(Δ+1)⁻¹`). -/
noncomputable def energyOp (π : H1 →L[ℂ] H) : H →L[ℂ] H :=
  π ∘L (ContinuousLinearMap.adjoint π)

lemma energyOp_apply (π : H1 →L[ℂ] H) (u : H) :
    energyOp π u = π (ContinuousLinearMap.adjoint π u) := rfl

/-! ## 1. Basic properties -/

theorem energyOp_isSelfAdjoint (π : H1 →L[ℂ] H) : IsSelfAdjoint (energyOp π) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', energyOp, adjoint_comp, adjoint_adjoint]

lemma inner_energyOp_self (π : H1 →L[ℂ] H) (u : H) :
    ⟪energyOp π u, u⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint π u, ContinuousLinearMap.adjoint π u⟫_ℂ := by
  rw [energyOp_apply, adjoint_inner_right]

theorem re_inner_energyOp_self (π : H1 →L[ℂ] H) (u : H) :
    (⟪energyOp π u, u⟫_ℂ).re = ‖ContinuousLinearMap.adjoint π u‖ ^ 2 := by
  rw [inner_energyOp_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem energyOp_re_nonneg (π : H1 →L[ℂ] H) (u : H) :
    0 ≤ (⟪energyOp π u, u⟫_ℂ).re := by
  rw [re_inner_energyOp_self]; positivity

omit [CompleteSpace H] [CompleteSpace H1] in
lemma opNorm_le_one_of_contraction {π : H1 →L[ℂ] H} (hπ : ∀ h, ‖π h‖ ≤ ‖h‖) :
    ‖π‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun h => by simpa using hπ h)

lemma norm_adjoint_apply_le {π : H1 →L[ℂ] H} (hπ : ∀ h, ‖π h‖ ≤ ‖h‖) (u : H) :
    ‖ContinuousLinearMap.adjoint π u‖ ≤ ‖u‖ := by
  have h1 : ‖ContinuousLinearMap.adjoint π‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact opNorm_le_one_of_contraction hπ
  calc ‖ContinuousLinearMap.adjoint π u‖ ≤ ‖ContinuousLinearMap.adjoint π‖ * ‖u‖ :=
        (ContinuousLinearMap.adjoint π).le_opNorm u
    _ ≤ 1 * ‖u‖ := by gcongr
    _ = ‖u‖ := one_mul _

theorem energyOp_re_le {π : H1 →L[ℂ] H} (hπ : ∀ h, ‖π h‖ ≤ ‖h‖) (u : H) :
    (⟪energyOp π u, u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
  rw [re_inner_energyOp_self]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_adjoint_apply_le hπ u) 2

theorem energyOp_norm_le {π : H1 →L[ℂ] H} (hπ : ∀ h, ‖π h‖ ≤ ‖h‖) :
    ‖energyOp π‖ ≤ 1 := by
  have h1 : ‖π‖ ≤ 1 := opNorm_le_one_of_contraction hπ
  have h2 : ‖ContinuousLinearMap.adjoint π‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact h1
  calc ‖energyOp π‖ ≤ ‖π‖ * ‖ContinuousLinearMap.adjoint π‖ := opNorm_comp_le _ _
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul _

/-! ## 2. Riesz characterization (Lemma 3.2) -/

/-- `r = pi† u` iff `⟪h, r⟫₁ = ⟪pi h, u⟫` for all `h`; this is the document's
`<h, r_u>_1 = <pi h, u>` (conjugated, same shape in Mathlib's convention). -/
theorem eq_adjoint_iff (π : H1 →L[ℂ] H) (u : H) (r : H1) :
    r = ContinuousLinearMap.adjoint π u ↔ ∀ h : H1, ⟪h, r⟫_ℂ = ⟪π h, u⟫_ℂ := by
  constructor
  · rintro rfl h; exact adjoint_inner_right π h u
  · intro hr
    apply ext_inner_left ℂ
    intro h
    rw [hr h, adjoint_inner_right]

theorem energyOp_eq_of_riesz (π : H1 →L[ℂ] H) (u : H) (r : H1)
    (hr : ∀ h : H1, ⟪h, r⟫_ℂ = ⟪π h, u⟫_ℂ) : energyOp π u = π r := by
  rw [energyOp_apply, ← (eq_adjoint_iff π u r).2 hr]

/-! ## 3. Weak-solution criterion (Prop. 4.3 / Cor. 6.5 shape) -/

theorem energyOp_weak_solution (π : H1 →L[ℂ] H) (p : H1) (w : H)
    (hw : ∀ h : H1, ⟪h, p⟫_ℂ = ⟪π h, w⟫_ℂ) : energyOp π w = π p :=
  energyOp_eq_of_riesz π w p hw

/-! ## 4. Gap on an invariant subspace (Prop. 6.1) -/

/-- Invariance of the orthogonal complement of a fixed vector `pi e` with `T (pi e) = pi e`. -/
theorem energyOp_invariant_orthogonal (π : H1 →L[ℂ] H) (e : H1)
    (he : ∀ h : H1, ⟪h, e⟫_ℂ = ⟪π h, π e⟫_ℂ) :
    ∀ u ∈ (ℂ ∙ π e)ᗮ, energyOp π u ∈ (ℂ ∙ π e)ᗮ := by
  intro u hu
  have hfix : energyOp π (π e) = π e := energyOp_weak_solution π e (π e) he
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu ⊢
  have hsym := (energyOp_isSelfAdjoint π).isSymmetric
  have h1 : ⟪π e, energyOp π u⟫_ℂ = ⟪energyOp π (π e), u⟫_ℂ := (hsym (π e) u).symm
  rw [h1, hfix, hu]

theorem energyOp_gap {π : H1 →L[ℂ] H} (K : Submodule ℂ H) {b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ h : H1, π h ∈ K → ‖π h‖ ^ 2 ≤ b * ‖h‖ ^ 2)
    (hK : ∀ u ∈ K, energyOp π u ∈ K) (u : H) (hu : u ∈ K) :
    (⟪energyOp π u, u⟫_ℂ).re ≤ b * ‖u‖ ^ 2 := by
  set r := ContinuousLinearMap.adjoint π u with hr
  set a := (⟪energyOp π u, u⟫_ℂ).re with ha
  have ha' : a = ‖r‖ ^ 2 := re_inner_energyOp_self π u
  have hT : energyOp π u = π r := rfl
  have h1 : ‖π r‖ ^ 2 ≤ b * ‖r‖ ^ 2 := hgap r (hT ▸ hK u hu)
  have h2 : a ≤ ‖π r‖ * ‖u‖ := by
    rw [ha, hT]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have ha0 : 0 ≤ a := by rw [ha']; positivity
  have h3 : a ^ 2 ≤ ‖π r‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ ha0 h2 2
  have h4 : a ^ 2 ≤ b * a * ‖u‖ ^ 2 := by
    calc a ^ 2 ≤ ‖π r‖ ^ 2 * ‖u‖ ^ 2 := h3
      _ ≤ b * ‖r‖ ^ 2 * ‖u‖ ^ 2 := by gcongr
      _ = b * a * ‖u‖ ^ 2 := by rw [ha']
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

/-! ## 5. The restriction to `K`, in the form used by `Resolvent.lean` -/

/-- The restriction `T₀ : K → K` of `T` to an invariant subspace. -/
noncomputable def restrictOp (T : H →L[ℂ] H) (K : Submodule ℂ H)
    (hK : ∀ u ∈ K, T u ∈ K) : K →L[ℂ] K :=
  (T.domRestrict K).codRestrict K (fun x => hK x x.2)

omit [CompleteSpace H] in
lemma restrictOp_apply (T : H →L[ℂ] H) (K : Submodule ℂ H) (hK : ∀ u ∈ K, T u ∈ K)
    (x : K) : ((restrictOp T K hK x : K) : H) = T x := rfl

lemma inner_restrictOp (T : H →L[ℂ] H) (K : Submodule ℂ H) (hK : ∀ u ∈ K, T u ∈ K)
    (x y : K) : ⟪restrictOp T K hK x, y⟫_ℂ = ⟪T x, (y : H)⟫_ℂ := by
  rw [Submodule.coe_inner, restrictOp_apply]

theorem restrictOp_isSelfAdjoint (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (K : Submodule ℂ H) [CompleteSpace K] (hK : ∀ u ∈ K, T u ∈ K) :
    IsSelfAdjoint (restrictOp T K hK) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪restrictOp T K hK x, y⟫_ℂ = ⟪x, restrictOp T K hK y⟫_ℂ
  rw [inner_restrictOp, Submodule.coe_inner, restrictOp_apply]
  exact hT.isSymmetric x y

/-- The three hypotheses of `Resolvent.lean` for `T₀ = T|_K`. -/
theorem restrict_energyOp_hyps {π : H1 →L[ℂ] H} (K : Submodule ℂ H) [CompleteSpace K]
    {b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ h : H1, π h ∈ K → ‖π h‖ ^ 2 ≤ b * ‖h‖ ^ 2)
    (hK : ∀ u ∈ K, energyOp π u ∈ K) :
    IsSelfAdjoint (restrictOp (energyOp π) K hK) ∧
    (∀ x, 0 ≤ (⟪restrictOp (energyOp π) K hK x, x⟫_ℂ).re) ∧
    (∀ x, (⟪restrictOp (energyOp π) K hK x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2) := by
  refine ⟨restrictOp_isSelfAdjoint _ (energyOp_isSelfAdjoint π) K hK, ?_, ?_⟩
  · intro x
    rw [inner_restrictOp]
    exact energyOp_re_nonneg π x
  · intro x
    rw [inner_restrictOp, ← Submodule.norm_coe]
    exact energyOp_gap K hb hgap hK x x.2

/-- Application form: `K` is the orthogonal complement of a fixed vector `pi e`. -/
theorem orthogonal_energyOp_hyps {π : H1 →L[ℂ] H} (e : H1)
    (he : ∀ h : H1, ⟪h, e⟫_ℂ = ⟪π h, π e⟫_ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hgap : ∀ h : H1, π h ∈ (ℂ ∙ π e)ᗮ → ‖π h‖ ^ 2 ≤ b * ‖h‖ ^ 2) :
    IsSelfAdjoint (restrictOp (energyOp π) _ (energyOp_invariant_orthogonal π e he)) ∧
    (∀ x, 0 ≤
      (⟪restrictOp (energyOp π) _ (energyOp_invariant_orthogonal π e he) x, x⟫_ℂ).re) ∧
    (∀ x, (⟪restrictOp (energyOp π) _ (energyOp_invariant_orthogonal π e he) x, x⟫_ℂ).re
      ≤ b * ‖x‖ ^ 2) :=
  restrict_energyOp_hyps _ hb hgap _

end DISoft
