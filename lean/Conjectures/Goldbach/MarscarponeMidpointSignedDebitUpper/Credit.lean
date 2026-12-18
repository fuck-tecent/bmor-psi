import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Base

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointSeed MidpointDebit Euler
open scoped Classical Topology
noncomputable section

lemma aux_form {N q r t : ℕ} [Fact q.Prime] (hn : 2 ≤ N) (hr : r ∈ outer N q)
    (hm : modified N r) (ht : t ∈ markRange N r) (hc : t.Coprime (N*q)) :
    let b := c-exponent N r
    let v := position (markScale N r) t
    t < r ∧ v ∈ Set.Icc u z ∧ Form N q r t (b*u) ((1-v)/u) := by
  intro b v
  obtain ⟨_,hp,hcp,hx,_⟩ := mem_filter.mp hr
  obtain ⟨_,htp,hl,hu⟩ := mem_filter.mp ht
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by linarith
  have hb : c/2 ≤ b ∧ b ≤ c-x₀ := by
    unfold b; constructor <;> linarith [hm.1,hm.2]
  have hbw : b*z ≤ x₀ := by
    have := hb.2
    norm_num [c,x₀,z] at this ⊢
    linarith
  have htr : t < r := by
    have hh : (t:ℝ) < r := hu.trans_le ((Real.rpow_le_rpow_of_exponent_le hN.le hbw).trans hx)
    exact_mod_cast hh
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num [c]) hb.1
  have hu0 : 0 < u := by norm_num [u]
  have hv : v = Real.log t / (b * Real.log N) := by
    unfold v position markScale
    rw [Real.log_rpow hN']
  have ht' : (0:ℝ) < t := by exact_mod_cast htp.pos
  have h1 := Real.log_le_log (show 0 < aCut N r by unfold aCut; positivity) hl
  have h2 := Real.log_lt_log ht' hu
  unfold aCut at h1
  unfold wCut at h2
  rw [Real.log_rpow hN'] at h1 h2
  have hlog := mul_pos hb0 (Real.log_pos hN)
  have hv' : v ∈ Set.Icc u z := by
    rw [hv,Set.mem_Icc,le_div_iff₀ hlog,div_le_iff₀ hlog]
    unfold b
    constructor <;> linarith
  have he : (N:ℝ)^(b*v) = t := by
    rw [hv,show b*(Real.log t/(b*Real.log N)) = exponent N t by
      unfold exponent; field_simp, power_exponent hn htp]
  have ha : cutoff ≤ b*u ∧ b*u ≤ 1 := by
    have h := hb.1
    have h' := hb.2
    unfold c at h h'
    unfold x₀ at h'
    unfold cutoff u
    constructor <;> linarith
  refine ⟨htr,hv',hp,htp,?_,ha.1,ha.2,hl.trans (Nat.cast_le.mpr htr.le),hl,?_⟩
  · rw [marked,ite_eq_right htr.ne']
    exact Nat.coprime_mul_iff_left.mpr ⟨hcp,hc⟩
  · rw [marked,ite_eq_right htr.ne',Nat.cast_mul]
    have hx' := power_exponent hn hp
    rw [show c-b*u*((1-v)/u) = exponent N r + b*v by
      field_simp; unfold b; ring, Real.rpow_add hN',hx',he]

lemma kernel_eq {b v : ℝ} (hb : 0 < b) (hv : v ∈ Set.Icc u z) :
    firstFactor ((1-v)/u) * amp / (b*u) = kernel v / b := by
  have hu : 0 < u := by norm_num [u]
  have hh : 0 < 1-v := by have := hv.2; unfold z at this; linarith
  have hg := Real.exp_pos Real.eulerMascheroniConstant
  unfold firstFactor amp kernel
  rw [show (1-v)/u-1 = (1-v-u)/u by field_simp,Real.exp_neg]
  field_simp
  <;> ring

theorem one_mark (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r ∈ outer N q, modified N r → ∀ t ∈ markRange N r, t.Coprime (N*q) →
        (kernel (position (markScale N r) t) - ε) * (1/(t:ℝ)) *
          (scale N q r / (c-exponent N r)) ≤
          ((oneFiber N q r t).card:ℝ) + costError B N q r t := by
  filter_upwards [pair_estimate B he,eventually_ge_atTop (2:ℕ)] with N h hn
  intro hev q inst hq r hr hm t ht hc
  obtain ⟨htr,hv,hf⟩ := aux_form hn hr hm ht hc
  let b := c-exponent N r
  let v := position (markScale N r) t
  have ha : r ∈ active N q := by
    obtain ⟨hh,hp,_,hw⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hh,hp,hw⟩
  have hi : t ∈ inner N r := by simpa only [inner,ite_eq_left hm] using mem_erase.mpr ⟨htr.ne,ht⟩
  have hs : 2+1/100 ≤ (1-v)/u ∧ (1-v)/u ≤ 4 := by
    have h1 : u ≤ v := hv.1
    have h2 : v ≤ z := hv.2
    unfold u at h1
    unfold z at h2
    unfold u
    constructor <;> linarith
  have H := h hev q hq r ha t hi _ _ hf hs.1 hs.2 rfl
  have hb : 0 < b ∧ b ≤ 1 := by
    have h1 := hm.1
    have h2 := hm.2
    unfold x₀ at h1
    unfold c at h2
    unfold b c
    constructor <;> linarith
  rw [kernel_eq hb.1 hv,marked,ite_eq_right htr.ne',Nat.cast_mul] at H
  apply le_trans _ H
  have hh : (kernel v - ε)/b ≤ kernel v / b - ε := by
    rw [sub_div]
    exact sub_le_sub_left (le_div_self he.le hb.1 hb.2) _
  have hbq : 0 ≤ bq N q := (by norm_num : (0:ℝ) ≤ 2/5).trans (bq_lower N q hq.1)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh
    (div_nonneg (mul_nonneg hbq (U_pos hn).le) (by positivity : 0 ≤ (r:ℝ)*t)))
  unfold scale v b
  ring

end
end SignedDebit.Sieve
