import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMGeometry

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

variable [IsTotallyComplex K]

lemma round_arch_bound (x : Arch K) :
    ∃ z : 𝓞 K, ‖emb z - x‖ ≤ ‖(archFw K).toContinuousLinearMap‖ := by
  let v := archInv K x
  let y (i : Idx K) := ⌊v i⌋
  let z := (RingOfIntegers.basis K).equivFun.symm y
  have hcoord (i : Idx K) : coord z i = y i := by
    change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm y) i = _
    rw [LinearEquiv.apply_symm_apply]
  have he : emb z - x = archFw K ((fun i => (y i : ℝ)) - v) := by
    rw [map_sub,show archFw K v = x from archFw_archInv x,←archFw_coord z]
    simp only [hcoord]
  have hnorm : ‖(fun i => (y i : ℝ)) - v‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
    change -1 ≤ (⌊v i⌋ : ℝ) - v i ∧ (⌊v i⌋ : ℝ) - v i ≤ 1
    exact ⟨by linarith [Int.lt_floor_add_one (v i)],by linarith [Int.floor_le (v i)]⟩
  refine ⟨z,?_⟩
  rw [he]
  exact ((archFw K).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hnorm)

lemma arch_approx_scale (x : Arch K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : 𝓞 K) (r : ℝ), 0 < r ∧ ‖r • emb z - x‖ < ε := by
  let t := (‖(archFw K).toContinuousLinearMap‖ + 1)/ε
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨z,hz⟩ := round_arch_bound (t • x)
  refine ⟨z,t⁻¹,inv_pos.mpr ht,?_⟩
  rw [show t⁻¹ • emb z - x = t⁻¹ • (emb z - t • x) by
    rw [smul_sub,inv_smul_smul₀ ht.ne'],norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    inv_mul_lt_iff₀ ht]
  unfold t
  rw [div_mul_cancel₀ _ hε.ne']
  linarith

lemma exists_nontrivial_emb {ψ : Arch K → ℂ}
    (hscale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x)
    (hcont : ∀ x, (∀ v, x v ≠ 0) → ContinuousAt ψ x)
    (hnt : ∃ x, (∀ v, x v ≠ 0) ∧ ψ x ≠ 1) :
    ∃ β : 𝓞 K, β ≠ 0 ∧ ψ (emb β) ≠ 1 := by
  obtain ⟨x,hx,hψ⟩ := hnt
  have hne : x ≠ 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    intro h
    exact hx v (congrFun h v)
  obtain ⟨δ,hδ,hclose⟩ := (Metric.continuousAt_iff.mp (hcont x hx))
    (dist 1 (ψ x)) (dist_pos.mpr hψ.symm)
  obtain ⟨β,r,hr,hb⟩ := arch_approx_scale x (lt_min hδ (norm_pos_iff.mpr hne))
  obtain ⟨hb₁,hb₂⟩ := lt_min_iff.mp hb
  have hβ : β ≠ 0 := by
    rintro rfl
    simp at hb₂
  refine ⟨β,hβ,?_⟩
  intro h
  rw [←dist_eq_norm] at hb₁
  have hc := hclose hb₁
  rw [hscale (emb β) (emb_ne_zero hβ) r hr,h] at hc
  exact lt_irrefl _ hc

omit [IsTotallyComplex K] in
lemma arch_sq_eq_one_implies_one {ψ : Arch K → ℂ}
    (hmul : ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ (x*x) = ψ x * ψ x)
    (hsq : ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x ^ 2 = 1) :
    ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x = 1 := by
  intro x hx
  choose y hy using (fun v => IsAlgClosed.exists_pow_nat_eq (x v) (by decide : 0 < 2))
  have hne : ∀ v, y v ≠ 0 := by
    intro v hv
    exact hx v (by rw [←hy v,hv]; norm_num)
  have hh : x = y * y := funext (fun v => by rw [←hy v,sq]; rfl)
  rw [hh,hmul y hne,←sq,hsq y hne]

end CMGold
end
