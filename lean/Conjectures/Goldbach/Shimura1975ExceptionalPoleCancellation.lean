import Mathlib

namespace Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux
open Complex Set Filter Topology
noncomputable section

def Z : ℂ → ℂ := Function.update (fun z => (z-1) * riemannZeta z) 1 1

lemma Z_eq {z : ℂ} (h : z ≠ 1) : Z z = (z-1) * riemannZeta z :=
  Function.update_of_ne h _ _

lemma diffZ : Differentiable ℂ Z := by
  apply differentiableOn_univ.mp
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (c := 1) univ_mem).mp
  constructor
  · apply DifferentiableOn.congr (f := fun z : ℂ => (z-1) * riemannZeta z)
    · exact (differentiableOn_id.sub_const _).mul
        (differentiableOn_riemannZeta.mono fun _ hz => hz.2)
    · exact fun _ hz => Z_eq hz.2
  · exact continuousAt_update_same.mpr riemannZeta_residue_one

def S := {s : ℂ | 0 < s.re ∧ s.re < 2}

lemma openS : IsOpen S :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter (isOpen_lt continuous_re (continuous_const (y := (2 : ℝ))))

def N (s : ℂ) : ℂ :=
  4 * (Real.pi : ℂ) * cos ((Real.pi : ℂ) * s / 2) *
    Gamma (s-1/2+1) * Gamma (12-s) * (2 : ℂ)^(s-12) * Z (2*s-1) /
    (Gamma 12 * Gamma (1/2)) +
  (s-1) * Gamma (s+11) * Z (2*s) /
    ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Gamma 12)

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

lemma gaDiff {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ Gamma s := by
  apply differentiableAt_Gamma
  intro m he
  rw [he, neg_re, natCast_re] at h
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg m))) h

set_option maxHeartbeats 800000 in
lemma diffN : DifferentiableOn ℂ N S := by
  rintro s ⟨hl, hu⟩
  have a : DifferentiableAt ℂ (fun z : ℂ => Gamma (z-1/2+1)) s :=
    (gaDiff (s := s-1/2+1) (by norm_num; linarith)).comp s (by fun_prop)
  have b : DifferentiableAt ℂ (fun z : ℂ => Gamma (12-z)) s :=
    (gaDiff (s := 12-s) (by norm_num; linarith)).comp s (by fun_prop)
  have c : DifferentiableAt ℂ (fun z : ℂ => Gamma (z+11)) s :=
    (gaDiff (s := s+11) (by norm_num; linarith)).comp s (by fun_prop)
  have e : DifferentiableAt ℂ (fun z : ℂ => Z (2*z-1)) s :=
    (diffZ _).comp s (by fun_prop)
  have f : DifferentiableAt ℂ (fun z : ℂ => Z (2*z)) s :=
    (diffZ _).comp s (by fun_prop)
  have g : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ)^(z-12)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
  have j : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ)^(2*z+9)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
  have k : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ)^(z-1)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl pi_ne)
  have l : DifferentiableAt ℂ (fun z : ℂ =>
      4 * (Real.pi : ℂ) * cos ((Real.pi : ℂ) * z / 2)) s := by fun_prop
  have m : DifferentiableAt ℂ (fun z : ℂ => z-1) s := by fun_prop
  have hn : (2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Gamma 12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
        (cpow_ne_zero_iff.mpr (Or.inl pi_ne))) (Gamma_ne_zero_of_re_pos (by norm_num))
  exact ((((((l.mul a).mul b).mul g).mul e).div_const (Gamma 12 * Gamma (1/2))).add
    (((m.mul c).mul f).div ((j.mul k).mul_const (Gamma 12)) hn)).differentiableWithinAt

lemma atOne : N 1 = 0 := by
  simp [N, Complex.cos_pi_div_two]

lemma cosHalf : cos ((Real.pi : ℂ) * (1/2) / 2) = (2 : ℂ)^(1/2 : ℂ) / 2 := by
  have h := congrArg Complex.ofReal Real.cos_pi_div_four
  rw [Real.sqrt_eq_rpow, ofReal_div, ofReal_cpow (by norm_num), ofReal_cos] at h
  push_cast at h
  rw [show (Real.pi : ℂ) * (1/2) / 2 = (Real.pi : ℂ) / 4 by ring]
  exact h

lemma atHalf : N (1/2) = 0 := by
  have hz : Z 0 = 1/2 := by rw [Z_eq zero_ne_one, riemannZeta_zero]; ring
  have ho : Z 1 = 1 := by simp [Z]
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  have hpow : (2 : ℂ)^(1/2 : ℂ) * 2^(1/2-12 : ℂ) =
      ((2 : ℂ)^(2*(1/2)+9 : ℂ))⁻¹ / 2 := by
    rw [← cpow_add _ _ htwo, show (1/2 : ℂ)+(1/2-12) = -(2*(1/2)+9) + (-1) by ring,
      cpow_add _ _ htwo, cpow_neg, cpow_neg, cpow_one]
    simp only [div_eq_mul_inv]
  have hpi : (Real.pi : ℂ) / Gamma (1/2) = ((Real.pi : ℂ)^(1/2-1 : ℂ))⁻¹ := by
    rw [Gamma_one_half_eq, ← cpow_neg, show -((1/2 : ℂ)-1) = 1 - 1/2 by ring,
      cpow_sub _ _ pi_ne, cpow_one]
  unfold N
  rw [cosHalf, show (2 : ℂ)*(1/2)-1 = 0 by ring, hz,
    show (2 : ℂ)*(1/2) = 1 by ring, ho, sub_self, zero_add, Gamma_one,
    show (12 : ℂ)-1/2 = 1/2+11 by ring]
  rw [show (2 : ℂ)*(1/2)+9 = 1+9 by ring] at hpow
  calc
    _ = ((Real.pi : ℂ) / Gamma (1/2)) * Gamma (1/2+11) *
         ((2 : ℂ)^(1/2 : ℂ) * 2^(1/2-12 : ℂ)) / Gamma 12 +
        ((1/2 : ℂ)-1) * Gamma (1/2+11) /
         ((2 : ℂ)^(1+9 : ℂ) * (Real.pi : ℂ)^(1/2-1 : ℂ) * Gamma 12) := by
          simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ = 0 := by rw [hpow, hpi]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

def V (s : ℂ) := dslope (dslope N (1/2)) 1 s / 2

lemma diffV : DifferentiableOn ℂ V S := by
  have ha : S ∈ 𝓝 (1/2 : ℂ) := openS.mem_nhds (by norm_num [S])
  have hb : S ∈ 𝓝 (1 : ℂ) := openS.mem_nhds (by norm_num [S])
  exact ((Complex.differentiableOn_dslope hb).mpr
    ((Complex.differentiableOn_dslope ha).mpr diffN)).div_const _

def P (s : ℂ) : ℂ :=
      4 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) +
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12)

set_option maxHeartbeats 800000 in
lemma Veq (s : ℂ) (ha : s ≠ 1/2) (hb : s ≠ 1) : V s = P s := by
  have h1 : 2*s-1 ≠ 1 := fun e => hb (by linear_combination e / 2)
  have h2 : 2*s ≠ 1 := fun e => ha (by linear_combination e / 2)
  have he : N s = (s-1/2) * ((s-1) * (2 * P s)) := by
    unfold N P
    rw [Gamma_add_one _ (sub_ne_zero.mpr ha), Z_eq h1, Z_eq h2]
    simp only [div_eq_mul_inv]
    ring
  have h : dslope N (1/2) 1 = 0 := by
    rw [dslope_of_ne _ (by norm_num : (1 : ℂ) ≠ 1/2), slope_def_field, atOne, atHalf,
      sub_zero, zero_div]
  unfold V
  rw [dslope_of_ne _ hb, slope_def_field, h, sub_zero, dslope_of_ne _ ha,
    slope_def_field, atHalf, sub_zero, he, mul_div_cancel_left₀ _ (sub_ne_zero.mpr ha),
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hb), mul_div_cancel_left₀ _ (by norm_num)]

end
end Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux

open Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation_aux in
theorem Conjectures.Goldbach.Shimura1975ExceptionalPoleCancellation : (by
  classical
  exact
    let xi := fun s : ℂ => 1 + s * (s-1) * completedRiemannZeta₀ s
    let P := fun s : ℂ =>
      4 * (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s / 2) *
        Complex.Gamma (s-1/2) * Complex.Gamma (12-s) * (2 : ℂ)^(s-12) * riemannZeta (2*s-1) /
        (Complex.Gamma 12 * Complex.Gamma (1/2)) +
      Complex.Gamma (s+11) * riemannZeta (2*s) /
        ((2 : ℂ)^(2*s+9) * (Real.pi : ℂ)^(s-1) * Complex.Gamma 12)
    let strip := {s : ℂ | 0 < s.re ∧ s.re < 2}
    (∃ V : ℂ → ℂ, DifferentiableOn ℂ V strip ∧
      ∀ s ∈ strip, s ≠ 1/2 → s ≠ 1 → V s = P s) ∧
    (∀ R W U : ℂ → ℂ, DifferentiableOn ℂ R strip → DifferentiableOn ℂ W strip →
      DifferentiableOn ℂ U strip →
      (∀ s : ℂ, 1 < s.re → s.re < 2 → R s = xi s * W s * (U s + P s)) →
      ∃ V : ℂ → ℂ, DifferentiableOn ℂ V strip ∧ ∀ s ∈ strip, R s = xi s * V s)) := by
  classical
  intro xi p strip
  constructor
  · exact ⟨V, diffV, fun s _ ha hb => Veq s ha hb⟩
  intro R W U hR hW hU h
  have hd : DifferentiableOn ℂ (fun s => W s * (U s + V s)) strip :=
    hW.mul (hU.add diffV)
  refine ⟨_, hd, ?_⟩
  have hx : Differentiable ℂ xi := by
    have hz := differentiable_completedZeta₀
    unfold xi
    fun_prop
  have hc : Convex ℝ strip := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 2)
  have ho : IsOpen strip := openS
  apply (hR.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hx.differentiableOn.mul hd).analyticOnNhd ho) hc.isPreconnected
    (z₀ := (3/2 : ℂ)) (by norm_num [strip])
  have hright : ∀ᶠ s : ℂ in nhds (3/2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hright, ho.mem_nhds (by norm_num [strip] : (3/2 : ℂ) ∈ strip)] with s hs ht
  have ha : s ≠ 1/2 := by intro he; rw [he] at hs; norm_num at hs
  have hb : s ≠ 1 := by intro he; rw [he] at hs; norm_num at hs
  change R s = xi s * (W s * (U s + V s))
  rw [h s hs ht.2, mul_assoc, Veq s ha hb]
  rfl
