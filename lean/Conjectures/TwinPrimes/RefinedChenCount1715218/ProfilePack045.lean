import Conjectures.TwinPrimes.RefinedChenCount1715218.ProfilePack025

section PartProfileUpper

noncomputable section
namespace Chen1715.Profile

open Chen1715.Base ChenCore BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve.Cost
open scoped Topology

theorem small_param (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 74 ∧ δ * A < ε := by
  have h : ContinuousAt (fun t : ℝ => t*A) 0 :=
    (continuousAt_id' _).mul continuousAt_const
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1/74 ∧ δ*A < ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/74 by norm_num)).filter_mono nhdsWithin_le_nhds,
      (h.continuousWithinAt (s := Set.Ioi 0)).tendsto.eventually
        (eventually_lt_nhds (show (0:ℝ)*A < ε by simpa using hε))]
      with δ h h' h''
    exact ⟨h,h'.le,h''⟩
  exact hev.exists

def upperProfile (s : ℝ) : ℝ :=
  buchstabF cBuchstab s * exp (-eulerMascheroniConstant) / (2*z)

theorem uniform_profile {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ marks X,
      upperProfile (markRatio X r) ≤ price (Base.size X r) + e := by
  have hc : ContinuousOn upperProfile (Set.Icc 2 6) :=
    (((buchstabF_continuousOn cBuchstab).mono
      (fun x hx => Set.mem_Ioi.mpr (by linarith [hx.1]))).mul continuousOn_const).div_const _
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) e he
  have hl := (rounding_limit.const_mul 2).div_const z
  rw [mul_zero,zero_div] at hl
  filter_upwards [mark_window,hl.eventually (eventually_lt_nhds hδ)] with X hx hr
  intro r hmark
  obtain ⟨_,ha,hb,hd⟩ := hx r hmark
  have ht := h _ ha _ hb (by rw [Real.dist_eq]; exact hd.trans_lt hr)
  rw [Real.dist_eq] at ht
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans ht.le))

theorem mark_upper_point {u e : ℝ} (hu : 0 < u) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, ∀ r ∈ marks X,
      WPlus chenG (markLevel X (Nat.log 2 r)) (large X u) *
        exp (-eulerMascheroniConstant) / (2*z) ≤
        (price (Base.size X r) + e) * sieveV chenG (large X u) := by
  obtain ⟨δ,hδ,hδ',hk⟩ := small_param
    (WeakChen17693.bjsLyapBound * exp (-eulerMascheroniConstant) / (2*z)) (half_pos he)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    large_condition hu hδ, mark_window, uniform_profile (half_pos he)] with X hx hc hr hw
  intro r hmark
  change 1 < (X:ℝ) at hx
  have h := WeakChen17693.WPlus_le_buchstabF (P := large X u)
    (one_lt_rpow hx z_pos) (hr r hmark).1 hδ hδ' (fun _ hp => large_spec hp)
    (hc ((X:ℝ)^z))
  have hz := z_pos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (exp_pos (-eulerMascheroniConstant)).le) (by positivity : 0 ≤ 2*z)).trans ?_
  have hn := add_le_add (hw r hmark) hk.le
  have hf : upperProfile (markRatio X r) +
      δ * (WeakChen17693.bjsLyapBound * exp (-eulerMascheroniConstant) / (2*z)) ≤
      price (Base.size X r) + e := by linarith only [hn]
  convert mul_le_mul_of_nonneg_right hf (V_pos (large X u)).le using 1
  unfold upperProfile markRatio
  ring

theorem mark_upper {u e : ℝ} (hu : 0 < u) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop,
      (∑ r ∈ marks X, chenG r * WPlus chenG (markLevel X (Nat.log 2 r)) (large X u)) *
        exp (-eulerMascheroniConstant) / (2*z) ≤
        (3.38975 + e) * sieveV chenG (large X u) := by
  obtain ⟨δ,hδ,_,hk⟩ := small_param (∫ t in z..b, (1:ℝ)/t) he
  have hl := price_limit.add (total_weight.const_mul δ)
  have ht := hl.eventually (eventually_lt_nhds
    (show priceIntegral + δ*(∫ t in z..b, (1:ℝ)/t) < 3.38975+e from
      (add_lt_add_of_le_of_lt) price_le hk))
  filter_upwards [mark_upper_point hu hδ, ht] with X hp hm
  have hsum : (∑ r ∈ marks X, chenG r * (price (Base.size X r)+δ)) ≤ 3.38975 + e := by
    simp_rw [mul_add,sum_add_distrib,← sum_mul]
    rw [mul_comm _ δ]
    exact hm.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum (V_pos _).le)
  rw [sum_mul,sum_div,sum_mul]
  refine sum_le_sum fun r hr => ?_
  convert mul_le_mul_of_nonneg_left (hp r hr) (chenG_range r).1 using 1 <;> ring

end Chen1715.Profile
end

end PartProfileUpper

section PartProfileBjs

noncomputable section
namespace Chen1715.Profile

open ChenCore BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve.Cost

private theorem decay_nn : ∀ n, 1 ≤ n → 0 ≤ constDecaySeq n :=
  fun n hn => (validDecaySeq_const.1 n hn).1.le

private theorem tau_mono {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/74) :
    ∀ n, tauPrimeBJS constDecaySeq δ n ≤ tauPrimeBJS constDecaySeq (1/74) n
  | 0 => le_rfl
  | 1 => le_rfl
  | n+2 => by
    have hg : 0 ≤ gammaBJS 2 := by rw [gammaBJS_two]; exact (exp_pos _).le
    have hk : 0 ≤ kappa2 := by norm_num [kappa2]
    have hc := decay_nn (n+2) (by omega)
    have hp := tauPrimeBJS_nonneg hδ.le decay_nn (n+1)
    have hi := tau_mono hδ hδ' (n+1)
    rw [tauPrimeBJS,tauPrimeBJS]
    apply add_le_add
    · apply add_le_add_left
      exact mul_le_mul hi (by gcongr) (by positivity) (hp.trans hi)
    · gcongr

private theorem error_point {δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/74)
    (hs : 1 ≤ s) {n : ℕ} (hn : 1 ≤ n) :
    E_bjs (1+δ) n s ≤ δ * tauPrimeBJS constDecaySeq (1/74) n := by
  have ha := h_bjs_antitone (zero_le_one.trans hs)
  rw [h_bjs_of_le_two (by norm_num : (0:ℝ) ≤ 2)] at ha
  have hb : exp 2 * h_bjs s ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left ha (exp_pos 2).le).trans ?_
    rw [← exp_add,add_neg_cancel,exp_zero]
  refine (E_bjs_le_tauBJS hδ hδ' validDecaySeq_const n s hn hs).trans ?_
  rw [mul_assoc (δ * _)]
  have hc := tauBJS_nonneg hδ.le decay_nn n
  refine (mul_le_of_le_one_right (mul_nonneg hδ.le hc) hb).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((tauBJS_le_tauPrimeBJS hδ hδ' decay_nn n).trans (tau_mono hδ hδ' n)) hδ.le

private theorem error_even {δ s : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/74)
    (hs : 1 ≤ s) (K : ℕ) :
    (∑ k ∈ Icc 1 K, E_bjs (1+δ) (2*k) s) ≤ δ * WeakChen17693.bjsLyapBound := by
  have ht := tauPrimeBJS_summable (by norm_num : (0:ℝ)<1/74) le_rfl validDecaySeq_const
  have hu := ht.sum_le_tsum ((Icc 1 K).image (fun k : ℕ => 2*k))
    (fun n _ => tauPrimeBJS_nonneg (by norm_num) decay_nn n)
  rw [sum_image (by intro x _ y _ h; dsimp at h; omega)] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hδ.le)
  rw [mul_sum]
  exact sum_le_sum fun k hk => error_point hδ hδ' hs (by have := (mem_Icc.mp hk).1; omega)

theorem lower_bjs {P : Finset ℕ} {Z D δ : ℝ}
    (hz : 1 < Z) (hD : Z^2 ≤ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/74)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ (p:ℝ) < Z)
    (hc : AllLevelsMertensCond chenG P (1+δ)) :
    (buchstabf cBuchstab (log D / log Z) - δ * WeakChen17693.bjsLyapBound) *
        sieveV chenG P ≤ WMinus chenG D P := by
  let s := log D / log Z
  have hZ := zero_lt_one.trans hz
  have hs : 2 ≤ s := by
    have h := log_le_log (by positivity) hD
    rw [log_pow] at h
    exact (le_div_iff₀ (log_pos hz)).mpr (by simpa using h)
  have hf := External.buchstabSeriesPremise_proved.buchstabf_le_one_sub_sum hs P.card
  have he := error_even hδ hδ' (by linarith only [hs] : 1 ≤ s) P.card
  have hT : ∑ k ∈ Icc 1 P.card, T_sum chenG (2*k) D P ≤
      sieveV chenG P * ((∑ k ∈ Icc 1 P.card, fHat (2*k) s) +
        (∑ k ∈ Icc 1 P.card, E_bjs (1+δ) (2*k) s)) := by
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro k hk
    exact T_sum_le_fHat_add_E_bjs (by have := (mem_Icc.mp hk).1; omega : 1 ≤ 2*k)
      hz (by simp [hD]) (fun p hp => ⟨(hP p hp).1.two_le,(hP p hp).2.2⟩)
      (fun p _ => ⟨(chenG_range p).1,(chenG_range p).2.le⟩) (by linarith only [hδ]) hc
  have hsum : (∑ k ∈ Icc 1 P.card, fHat (2*k) s) +
      (∑ k ∈ Icc 1 P.card, E_bjs (1+δ) (2*k) s) ≤
      1 - (buchstabf cBuchstab s - δ * WeakChen17693.bjsLyapBound) := by
    linarith only [hf,he]
  have h := hT.trans (mul_le_mul_of_nonneg_left hsum (V_pos P).le)
  rw [WMinus,ri_main_term_lower_eq _ _ _ (fun p hp => (hP p hp).1.one_le)]
  unfold s at h
  linarith only [h]

end Chen1715.Profile
end

end PartProfileBjs

section PartProfileLower

noncomputable section
namespace Chen1715.Profile

open Chen1715.Base ChenCore BuchstabSwitching Filter Finset Real
open TwinSwitch.Sieve.Cost
open scoped Topology

theorem lower_window :
    ∀ᶠ X : ℕ in atTop, ((X:ℝ)^z)^2 ≤ (lowerLevel X:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    lowerRatio_limit.eventually
      (eventually_gt_nhds (show 2 < dLower/z by norm_num [dLower,z]))] with X hX h
  change 1 < (X:ℝ) at hX
  have hZ := one_lt_rpow hX z_pos
  have hD : 0 < (lowerLevel X:ℝ) :=
    (floor_guard hX (d := dLower) (by norm_num [dLower])).1
  apply (log_le_log_iff (by have := zero_lt_one.trans hZ; positivity) hD).mp
  rw [log_pow,Nat.cast_ofNat]
  exact (lt_div_iff₀ (log_pos hZ)).mp h |>.le

theorem lower_bound {u e : ℝ} (hu : 0 < u) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop,
      (5.34480 - e) * sieveV chenG (large X u) ≤ WMinus chenG (lowerLevel X) (large X u) *
        exp (-eulerMascheroniConstant) / z := by
  obtain ⟨δ,hδ,hδ',hk⟩ := small_param
    (WeakChen17693.bjsLyapBound * exp (-eulerMascheroniConstant) / z) (half_pos he)
  have hz := z_pos
  have hd : 0 < dLower/z := by norm_num [dLower,z]
  have hL : ContinuousAt (buchstabf cBuchstab) (dLower/z) :=
    (buchstabf_continuousOn cBuchstab).continuousAt (isOpen_Ioi.mem_nhds hd)
  have h := ((hL.tendsto.comp lowerRatio_limit).mul_const (exp (-eulerMascheroniConstant))).div_const z
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    large_condition hu hδ, lower_window, h.eventually
      (eventually_gt_nhds (show 5.34480 - e/2 <
        buchstabf cBuchstab (dLower/z) * exp (-eulerMascheroniConstant) / z from
          (sub_lt_self _ (half_pos he)).trans_le lower))] with X hx hc hD hm
  change 1 < (X:ℝ) at hx
  change 5.34480 - e/2 < buchstabf cBuchstab (lowerRatio X) *
    exp (-eulerMascheroniConstant) / z at hm
  have hB := lower_bjs (P := large X u) (one_lt_rpow hx z_pos) hD hδ hδ'
    (fun _ hp => large_spec hp) (hc ((X:ℝ)^z))
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (exp_pos (-eulerMascheroniConstant)).le) hz.le)
  have hf : 5.34480 - e ≤ buchstabf cBuchstab (lowerRatio X) * exp (-eulerMascheroniConstant) / z -
      δ * (WeakChen17693.bjsLyapBound * exp (-eulerMascheroniConstant) / z) := by
    linarith only [hm,hk]
  convert mul_le_mul_of_nonneg_right hf (V_pos (large X u)).le using 1
  unfold lowerRatio
  ring

end Chen1715.Profile
end

end PartProfileLower
