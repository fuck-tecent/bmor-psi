import Conjectures.Goldbach.Ogp12SieveShift.SsPBound

/- Uniform constants for the Gaussian switched estimate, based on
   Ogp12SieveShift.SsPBound and Ogp12SieveShift.SsBasis. -/
namespace Conjectures.Goldbach.Anon12Factor_aux
open Conjectures.Goldbach.Ogp12SieveShift_aux
open Finset Filter Topology GaussianChen Ogp12ErdosTotal_aux
noncomputable section
namespace ACost

lemma choose {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 0.005 ∧
      (1+δ)^2 ≤ (1+ε)*(1-δ)^2*(1-50*δ) := by
  let f (d : ℝ) := (1+ε)*(1-d)^2*(1-50*d)-(1+d)^2
  have hc : Continuous f := by unfold f; fun_prop
  have hf : 0 < f 0 := by unfold f; linarith
  have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (f 0)) := hc.continuousWithinAt
  have hm : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d < 0.005 ∧ 0 < f d := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (by norm_num :
      (0:ℝ) < 0.005)).filter_mono nhdsWithin_le_nhds, (tendsto_order.mp ht).1 0 hf]
      with d hd hb hd'
    exact ⟨hd,hb,hd'⟩
  obtain ⟨d,h1,h2,h3⟩ := hm.exists
  exact ⟨d,h1,h2,(sub_pos.mp h3).le⟩

lemma theta_upper {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, gTheta X ≤ (1+δ) * X := by
  obtain ⟨C,hC,h⟩ := gTheta_error 1 one_pos
  filter_upwards [eventually_ge_atTop 2,ssLog.eventually (eventually_ge_atTop (C/δ))]
    with X hx hl
  have hl' : 0 < Real.log X := (div_pos hC hd).trans_le hl
  have h' := (le_abs_self _).trans (h X hx)
  rw [Real.rpow_one] at h'
  have hm : C * X / Real.log X ≤ δ * X := by
    rw [div_le_iff₀ hl']
    rw [div_le_iff₀ hd] at hl
    linarith only [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  linarith only [hm,h']

lemma hprod_upper {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ U : ℕ in atTop, ssHprod U ≤ (1+δ) * (psi 1 * (Real.pi / 4)) := by
  have h : 0 < psi 1 * (Real.pi / 4) := by have := psi_one.1; positivity
  exact ((tendsto_order.mp ssHprod_lim).2 ((1+δ) * (psi 1 * (Real.pi / 4)))
    (by linarith only [mul_pos hd h])).mono (fun _ h => h.le)

lemma base_lower (h : SsVolume) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (1-δ)*2*(psi 1 * (Real.pi / 4))*X ≤ ssBase X * Real.log X ^ 2 := by
  filter_upwards [(ssPower (show (0:ℝ)<1/2 by norm_num)).eventually (eventually_ge_atTop (4/δ)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop 4)] with X hs hx
  rw [← Real.sqrt_eq_rpow,div_le_iff₀ hd] at hs
  have ht : 4 * Real.sqrt X ≤ δ * X := by
    have h' := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (X:ℝ))
    nlinarith only [h',congrArg (δ * ·) (Real.sq_sqrt (Nat.cast_nonneg X : (0:ℝ) ≤ X))]
  have hp : δ * X ≤ δ * (Real.pi/2) * X := by
    linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (show 0 ≤ δ * X by positivity),show 0 ≤ δ * X by positivity]
  have hn : (1-δ)*2*(Real.pi/4)*X ≤ Ogp12FiPrimes_aux.primeIntegral X * Real.log X ^ 2 := by
    linarith only [h hx,ht,hp]
  unfold ssBase
  linarith only [mul_le_mul_of_nonneg_left hn psi_one.1.le]

lemma compare {δ ε L G P t B Y D E A : ℝ}
    (hd : 0 < δ) (hd' : δ < 0.005) (he : 0 < ε)
    (hfit : (1+δ)^2 ≤ (1+ε)*(1-δ)^2*(1-50*δ))
    (hl : 0 < L) (hg : 0 ≤ G) (hp : 0 < P) (hb : 0 ≤ B)
    (ht : 0 ≤ t) (hD : 0 < D) (hE : 0 < E)
    (h₁ : t ≤ (1+δ)*Y) (h₂ : (1-δ)*2*P*Y ≤ B*L^2)
    (h₃ : (1-50*δ)*D*L ≤ 2*E) (h₄ : A ≤ (1+δ)*P) :
    4*t*G*A/E ≤ (4*(1-δ)*L) * (B*(G*((1+ε)/D))) := by
  have hδ : 0 < 1-δ := by linarith
  have hδ' : 0 < 1-50*δ := by linarith
  have hy : 0 ≤ Y := nonneg_of_mul_nonneg_right (ht.trans h₁) (by positivity)
  have h₅ : t*A ≤ ((1+δ)*Y)*((1+δ)*P) :=
    (mul_le_mul_of_nonneg_left h₄ ht).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have h₆ : t*A ≤ ((1+ε)*(1-δ)*(1-50*δ))*(B*L^2)/2 := by
    calc
      _ ≤ (1+δ)^2 * (Y*P) := h₅.trans_eq (by ring)
      _ ≤ (1+ε)*(1-δ)^2*(1-50*δ)*(Y*P) := mul_le_mul_of_nonneg_right hfit (by positivity)
      _ = ((1+ε)*(1-δ)*(1-50*δ)) * ((1-δ)*2*P*Y) / 2 := by ring
      _ ≤ _ := by gcongr
  have h₇ : t*A*D ≤ (1-δ)*L*B*(1+ε)*E := by
    calc
      _ ≤ ((1+ε)*(1-δ)*(1-50*δ))*(B*L^2)/2 * D :=
        mul_le_mul_of_nonneg_right h₆ hD.le
      _ = ((1-δ)*L*B*(1+ε)) * ((1-50*δ)*D*L) / 2 := by ring
      _ ≤ ((1-δ)*L*B*(1+ε)) * (2*E) / 2 := by gcongr
      _ = _ := by ring
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ hE hD).mpr
  linarith only [mul_le_mul_of_nonneg_right h₇ hg]

end ACost
end
end Conjectures.Goldbach.Anon12Factor_aux
