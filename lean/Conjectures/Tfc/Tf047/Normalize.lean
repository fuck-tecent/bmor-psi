import Conjectures.Tfc.Tf047.NormLaw

namespace TF47
open TfcTf000 TfcTf000.AlphaZero MeasureTheory

lemma normFacts {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v)
    (hpos : ∀ x, 0 < v x) (hc : Continuous v)
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x) :
    let ρ := absPow a.p (normalizedProfile a v)
    (∀ x, 0 < ρ x) ∧ Continuous ρ ∧ (∀ x y, ‖x‖ ≤ ‖y‖ → ρ y ≤ ρ x) ∧
    Integrable ρ volume ∧ (∫ x, ρ x^(2/a.p)) = 1 ∧ (∫ x, ρ x^(a.q/a.p)) = 1 := by
  intro ρ
  have h := hv.isAdmissible
  have hf := hv.isSolution.1
  have hn := hv.isSolution.2.2.1
  let c := normalizingAmplitude a v
  let l := normalizingRadius a v
  have hcp : 0 < c := normalizingAmplitude_pos h hf hn
  have hl : 0 < l := normalizingRadius_pos h hf hn
  have he (x) : ρ x = (c*v (l • x))^a.p := by
    unfold ρ absPow
    rw [normalizedProfile_apply,abs_of_pos (mul_pos hcp (hpos _))]
  have hpow (x) (r : ℝ) : ρ x^(r/a.p) = |normalizedProfile a v x|^r := by
    unfold ρ absPow
    rw [←Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ h.p_pos.ne']
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [he]
    exact Real.rpow_pos_of_pos (mul_pos hcp (hpos _)) _
  · simp_rw [show ρ = fun x => (c*v (l • x))^a.p from funext he]
    exact (continuous_const.mul (hc.comp (continuous_const_smul l))).rpow_const
      (fun x => Or.inr h.p_pos.le)
  · intro x y hxy
    rw [he,he]
    apply Real.rpow_le_rpow (mul_pos hcp (hpos _)).le _ h.p_pos.le
    apply mul_le_mul_of_nonneg_left _ hcp.le
    apply hanti
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left hxy (norm_nonneg _)
  · have hi : Integrable (absPow a.p v) volume := hv.isSolution.density_integrable h
    refine ((hi.comp_smul hl.ne').const_mul (c^a.p)).congr ?_
    filter_upwards with x
    rw [he,Real.mul_rpow hcp.le (hpos _).le,absPow,abs_of_pos (hpos _)]
  · simp_rw [hpow,Real.rpow_two]
    exact normalizedProfile_massL2 h hf hn
  · simp_rw [hpow]
    exact normalizedProfile_localLq h hf hn

theorem makeState {N : ℕ} {p q₀ : ℝ} (s : Family N p q₀) (u : ℕ → Profile N)
    (hu : ∀ i, IsGroundState (s.par i) (u i)) :
    ∃ (C : ℕ→ℝ) (a : State s C), ∀ i, TranslationEquivalent (u i) (a.v i) := by
  choose v f htr hgr hc _hf hanti _hfp hrad hpos heq _hint using fun i =>
    midCenter (N:=N) (α:=s.α i) (p:=p) (q:=s.q i) (hu i) s.hp'
  have ho i (x y : Space N) (hxy : ‖x‖ ≤ ‖y‖) : v i y ≤ v i x := by
    rw [hrad,hrad]
    exact hanti i (norm_nonneg _) (norm_nonneg _) hxy
  have h i := normFacts (a:=s.par i) (hgr i) (hpos i) (hc i) (ho i)
  have e i := normLaw (a:=s.par i) (hgr i) (hpos i) (heq i)
  exact ⟨fun i => interaction (s.par i) (normalizedProfile (s.par i) (v i)),
    ⟨v,hgr,fun i => absPow p (normalizedProfile (s.par i) (v i)),fun _ => rfl,fun _ => rfl,
      fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2.1, fun i => (h i).2.2.2.1,
      fun i => (h i).2.2.2.2.1, fun i => (h i).2.2.2.2.2,
      fun i x => (e i x).1,fun i x => (e i x).2⟩,htr⟩

end TF47
