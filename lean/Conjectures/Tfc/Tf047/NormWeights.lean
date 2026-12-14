import Conjectures.Tfc.Tf039.AlphaZeroQuotient

namespace TF47
open TfcTf000 TfcTf000.AlphaZero MeasureTheory

lemma weight_eq {a : Parameters} {v : Profile a.N} (hv : IsGroundState a v) :
    interaction a v * (massExponent a/a.p) = massL2 v ∧
    interaction a v * (1 - massExponent a/a.p) = localLq a.q v := by
  have h := hv.isAdmissible
  have hb := hv.isPohozaevCompetitor.cost_balance
  unfold localEnergy at hb
  have he := hv.isSolution.nehari h
  rw [he] at hb
  have hn := h.N_pos_real.ne'
  have hq := (sub_pos.mpr h.q_gt_two).ne'
  have hp := h.p_pos.ne'
  have hq' := h.q_pos.ne'
  have ha : interaction a v * (massExponent a/a.p) = massL2 v := by
    rw [he,massExponent]
    field_simp
    field_simp at hb
    linarith only [hb]
  refine ⟨ha,?_⟩
  rw [mul_sub,mul_one,ha,he,add_sub_cancel_left]

lemma scale_euler {N : ℕ} {α p q A B c l u θ D : ℝ} (hp : 0<p) (hu : 0<u)
    (ha : 0<A) (hb : 0<B) (hc : 0<c) (hl : 0<l)
    (hA : D * θ = A) (hB : D * (1-θ) = B) (hL : l^N = c^2*A)
    (hR : c^(q-2) = A/B) :
    c^p*(l⁻¹^α*(u^(2-p)+u^(q-p))) =
    c^(2*p)*(l⁻¹^((N:ℝ)+α)*D) *
      (θ*((c*u)^p)^(2/p-1) + (1-θ)*((c*u)^p)^(q/p-1)) := by
  have hpow (r : ℝ) :
      ((c*u)^p)^(r/p-1) = c^(r-p)*u^(r-p) := by
    rw [← Real.rpow_mul (mul_pos hc hu).le,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one,
      Real.mul_rpow hc.le hu.le]
  have h₁ : c^(2-p) = c^2/c^p := by rw [Real.rpow_sub hc,Real.rpow_two]
  have h₂ : c^(q-p) = A/B * (c^2/c^p) := by
    rw [← hR,← h₁,← Real.rpow_add hc,show q-2+(2-p)=q-p by ring]
  have h₃ : c^(2*p) = c^p*c^p := by rw [←Real.rpow_add hc,two_mul]
  rw [Real.rpow_add (inv_pos.mpr hl),Real.rpow_natCast,inv_pow,hL,hpow,hpow,h₁,h₂,h₃]
  rw [mul_assoc,mul_assoc _ D,mul_add D,←mul_assoc D θ, ←mul_assoc D (1-θ),hA,hB]
  field_simp
end TF47
