import Conjectures.Tfc.Tf081.SmallSecantBase
import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness

/- SPDX-License-Identifier: Apache-2.0
Adaptation of TF086compact.confine and pot_limit from
Tf086SmoothTests.Upstream.Compactness, by KamyuRuri.
Here the intermediate logarithm is bounded by the larger of the
two endpoint logarithms. It need not itself be monotone. -/
namespace TF085
noncomputable section
open Real MeasureTheory Set Filter Tf086LocalProof TF086compact
open scoped Topology

def secPot (cM F τ : ℝ) (L J : ℝ → ℝ) (t : ℝ) :=
  cM-2*t+2*sec F τ (Real.exp (L t)) (Real.exp (J t))

lemma secPot_bound (c cM F₀ F τ : ℝ) (L J : ℝ → ℝ) (t : ℝ)
    (hF : F₀ ≤ F) (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    (cM + 2 * F₀ - 4/3 + (4/3)*c - 5/4) - (4/3)*(c + 3/2*t + max (L t) (J t)) ≤
      secPot cM F τ L J t := by
  obtain ⟨x,hx,he⟩ := sec_mid F τ (Real.exp_pos (L t)) (Real.exp_pos (J t))
  have hx0 : 0 < x := lt_of_lt_of_le (lt_min (Real.exp_pos _) (Real.exp_pos _)) hx.1
  have hlog : Real.log x ≤ max (L t) (J t) := by
    apply (Real.log_le_iff_le_exp hx0).mpr
    exact hx.2.trans (max_le (Real.exp_le_exp.mpr (le_max_left _ _))
      (Real.exp_le_exp.mpr (le_max_right _ _)))
  rw [secPot,he,slopeCharge]
  linarith only [hF,hlog,hτ1,mul_nonneg hτ (sq_nonneg (Real.log x + 3/2))]

theorem secPot_confine (c cM F₀ M : ℝ) : ∃ C R : ℝ, 0 ≤ R ∧
    ∀ (A L B J : ℝ → ℝ) (F τ : ℝ),
      (∀ t, A t = Real.exp (c + 3/2*t + L t)) →
      Antitone L → Integrable (fun t => (A t)^2) volume → (∫ t, (A t)^2) ≤ 1 →
      Integrable (fun t => (A t * L t)^2) volume → (∫ t, (A t * L t)^2) ≤ M →
      (∀ t, B t = Real.exp (c + 3/2*t + J t)) →
      Antitone J → Integrable (fun t => (B t)^2) volume → (∫ t, (B t)^2) ≤ 1 →
      Integrable (fun t => (B t * J t)^2) volume → (∫ t, (B t * J t)^2) ≤ M →
      F₀ ≤ F → 0 ≤ τ → τ ≤ 1 →
      ∀ t, 1 - C ≤ secPot cM F τ L J t ∧ (t ∉ Icc (-R) R → 1 ≤ secPot cM F τ L J t) := by
  let b := cM + 2 * F₀ - 4/3 + (4/3)*c - 5/4
  obtain ⟨R,hR,ht⟩ := log_tail c M ((3/4)*(b-1))
  refine ⟨3-b,R,hR,?_⟩
  intro A L B J F τ hA hm hi hb hj hM hB hn hi' hb' hj' hM' hF hτ hτ1 t
  have hl : b - (4/3)*(c + 3/2*t + max (L t) (J t)) ≤ secPot cM F τ L J t :=
    secPot_bound c cM F₀ F τ L J t hF hτ hτ1
  rw [add_max] at hl
  constructor
  · linarith only [hl,max_le (log_upper hA hm hi hb t) (log_upper hB hn hi' hb' t)]
  · intro h
    have hs : R < |t| := lt_of_not_ge (fun h' => h (abs_le.mp h'))
    linarith only [hl,max_le (ht A L hA hm hi hb hj hM t hs)
      (ht B J hB hn hi' hb' hj' hM' t hs)]

theorem secPot_limit {L J : ℕ → ℝ → ℝ} {ℓ : ℝ → ℝ} {F τ : ℕ → ℝ} {f cM : ℝ}
    (hf : Tendsto F atTop (𝓝 f)) (hτ : Tendsto τ atTop (𝓝 0))
    (hL : ∀ᵐ x ∂volume, Tendsto (fun n => L n x) atTop (𝓝 (ℓ x)))
    (hJ : ∀ᵐ x ∂volume, Tendsto (fun n => J n x) atTop (𝓝 (ℓ x))) :
    ∀ᵐ x ∂volume, Tendsto (fun n => secPot cM (F n) (τ n) (L n) (J n) x) atTop
      (𝓝 (pot cM f 0 ℓ x)) := by
  filter_upwards [hL,hJ] with x hx hy
  choose z hz he using fun n => sec_mid (F n) (τ n) (Real.exp_pos (L n x)) (Real.exp_pos (J n x))
  have hzlim : Tendsto z atTop (𝓝 (Real.exp (ℓ x))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (((Real.continuous_exp.continuousAt.tendsto.comp hx).min (Real.continuous_exp.continuousAt.tendsto.comp hy)).trans_eq (by rw [min_self]))
      (((Real.continuous_exp.continuousAt.tendsto.comp hx).max (Real.continuous_exp.continuousAt.tendsto.comp hy)).trans_eq (by rw [max_self]))
      (fun n => (hz n).1) (fun n => (hz n).2)
  have hlog := hzlim.log (Real.exp_pos _).ne'
  rw [Real.log_exp] at hlog
  simp only [secPot,he,slopeCharge,pot]
  exact (((hf.sub ((hlog.add_const 1).const_mul (2/3))).add
    ((hτ.div_const 2).mul (((hlog.pow 2).add (hlog.const_mul 3)).add_const 1))).const_mul 2).const_add _

end
end TF085
