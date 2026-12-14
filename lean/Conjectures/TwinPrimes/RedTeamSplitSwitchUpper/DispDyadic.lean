import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyadicInput
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispEnvelope
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispMainPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS1Final
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispS2Power
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispCutoffBudget

open Finset Filter BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

private lemma on_nat {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) :
    ∀ᶠ X : ℕ in atTop, p (X : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually h

/-- High-conductor Type II estimate for the three dyadic modulus columns. -/
theorem dyadicHighDistribution (hspec : ETwo.SpectralInput) : DyadicHighDistribution := by
  intro u hu A B
  let margin := Sieve.binSlack/2
  let D := blockErrorPower A B
  let Ccut := blockCutoffPower A B
  have hm : 0 < margin := by norm_num [margin, Sieve.binSlack]
  have hm₁ : margin ≤ 1 := by norm_num [margin, Sieve.binSlack]
  have hm₀ : (1/10^8 : ℝ) ≤ margin := by norm_num [margin, Sieve.binSlack]
  have hδ : 0 < dispDelta margin u := dispDelta_pos hm hu
  obtain ⟨P,hP⟩ := exists_nat_ge (2000 / margin)
  have hP' : 20 ≤ (P : ℝ)*margin/100 := by
    have hh := (div_le_iff₀ hm).mp hP
    linarith
  obtain ⟨C₂,hC₂,hTwo⟩ := mixedTwo_power P
  obtain ⟨C₃,hC₃,hThree⟩ := smoothThree_power hspec P
  have hPB := on_nat (eventually_powerBudget hm hm₁ hu hP')
  have hD₁ := on_nat (eventually_divisor_power_divK (j := 1) hm hu)
  have hDB := on_nat (eventually_divisor_power_divK (j := B) hm hu)
  have hDB' := on_nat (eventually_divisor_power_divK (j := B+1) hm hu)
  have hcut := on_nat (eventually_cutoff_rough Ccut hu)
  have hln := on_nat (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)))
  have hn₃ := on_nat ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9/20)).eventually
    (eventually_ge_atTop (6 : ℝ)))
  have hsmall₂ := on_nat (eventually_normalize_block_error Ccut 4 D C₂ hδ)
  have hsmall₃ := on_nat (eventually_normalize_block_error Ccut 0 D C₃ hδ)
  have hmain := on_nat (main_power D B Ccut (by simp [D, Ccut, blockErrorPower, blockCutoffPower]))
  obtain ⟨C₁,hC₁,hOne⟩ := firstOne_power
  have hsmall₁ := on_nat (eventually_normalize_block_error Ccut 6 D C₁ hδ)
  refine ⟨blockConstant B, blockConstant_pos B, ?_⟩
  filter_upwards [scales margin hm₀, hPB, hD₁, hDB, hDB', hcut, hln, hn₃,
    hsmall₁, hsmall₂, hsmall₃, hmain, on_nat hThree, eventually_ge_atTop (16 : ℕ)]
    with X hsc pb hτ hτB hτB' hcut' hlog hNlo hep₁ hep₂ hep₃ hv h3 hX
  intro t q r s N U V Q R S I ht₁ ht₂ hshape hN₁ hN₂ hNU₁ hNU₂ hUV hV hi hQ hQ' hR hR' hS hS' a w ha hao hw hwo hwr
  let L : ℕ := blockCutoff X A B
  let K : ℕ := dispK (X : ℝ) margin u
  let W : ℕ := dispW (X : ℝ) u
  let T := (bulkT R S).filter (roughModulus W)
  let β := ETwo.splitWeight R S w
  have hx : 1 ≤ (X : ℝ) := pb.x_ge
  have hN3 : 3 ≤ N := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx ht₁
    have hnr : (3 : ℝ) ≤ N := by linarith [hNlo.trans hh, hN₁]
    exact_mod_cast hnr
  have hU : 1 ≤ U := by
    by_contra! h
    have hzero : U = 0 := by omega
    rw [hzero, mul_zero, mul_zero] at hNU₁
    omega
  have hNMlo : (X : ℝ)/3 ≤ (N : ℝ)*U := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
    exact_mod_cast (show X ≤ (N*U)*3 by simpa only [mul_comm] using hNU₁)
  have hNMhi : (N : ℝ)*U ≤ 2*(X : ℝ) := by exact_mod_cast hNU₂
  have hY : 1 ≤ dispY (X : ℝ) margin := pb.y_ge
  have sc := hsc ht₁ ht₂ hshape hU (by omega : 1 ≤ N) hQ hR hS hN₁ hN₂ hNMlo
    (hNMhi.trans (by linarith)) hQ' hR' hS' hY (le_refl _)
  have hL : 1 ≤ L := hcut'.1
  have hLW : L < W := hcut'.2.1
  have hT : T ⊆ bulkT R S := Finset.filter_subset _ _
  have hTw (z : ℕ) (hz : z ∈ T) : roughModulus W z := (Finset.mem_filter.mp hz).2
  have hTpos : ∀ z ∈ T, 0 < z ∧ Odd z := by
    intro z hz
    obtain ⟨hI,hOdd⟩ := Finset.mem_filter.mp (hT hz)
    exact ⟨sc.eTwo.tpos.trans (Finset.mem_Icc.mp hI).1, hOdd⟩
  have hz : ∀ z ∈ bulkT R S, z ∉ T → β z = 0 := by
    intro z hz hnot
    apply splitWeight_zero_of_not_rough w _ (fun hr => hnot (Finset.mem_filter.mpr ⟨hz,hr⟩))
    intro v _ w' _ hp
    by_contra hn
    apply hp
    intro p hp' hpd
    exact_mod_cast pb.w_le.trans (hwr v w' hn p hp' hpd)
  have hX12 : (12 : ℝ)*(X : ℝ) ≤ (X : ℝ)^10 := by
    have hX16 : (16 : ℝ) ≤ X := by exact_mod_cast hX
    have hPow : (X : ℝ) ≤ (X : ℝ)^9 := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ (9 : ℕ) by decide)
    have hX9 : (12 : ℝ) ≤ (X : ℝ)^9 := (by norm_num : (12 : ℝ) ≤ 16).trans (hX16.trans hPow)
    simpa only [pow_succ] using mul_le_mul_of_nonneg_right hX9 (by positivity : (0 : ℝ) ≤ X)
  have hτ6 (n : ℕ) (hn : n ≤ 6*U*N) : n.divisors.card ≤ K := by
    have hn' : (n : ℝ) ≤ 6*(U : ℝ)*N := by exact_mod_cast hn
    have hn'' : (n : ℝ) ≤ 12*(X : ℝ) := by nlinarith only [hn',hNMhi]
    simpa only [pow_one] using hτ n (hn''.trans hX12)
  have hτPair (m : ℕ) (hm' : m ∈ Icc 1 (3*U)) (i : ℕ) (hi' : i ∈ I) :
      (m*i-2).divisors.card ≤ K := by
    apply hτ6
    have hh := Nat.mul_le_mul (Finset.mem_Icc.mp hm').2 (hi i hi').2.2
    have hh' : (3*U)*(2*N) = 6*U*N := by ring
    exact (Nat.sub_le _ _).trans (hh.trans_eq hh')
  have hXt : (X : ℝ) ≤ (X : ℝ)^10 :=
    (show (X : ℝ) ≤ 12*(X : ℝ) by linarith).trans hX12
  have hprodT (v w' : ℕ) (hv' : v ∈ Icc R (2*R)) (hw' : w' ∈ Icc S (2*S)) :
      ((v*w' : ℕ) : ℝ) ≤ (X : ℝ)^10 := by
    have hh₀ := Nat.mul_le_mul (Finset.mem_Icc.mp hv').2 (Finset.mem_Icc.mp hw').2
    have hh₁ : v*w' ≤ 4*(R*S) := hh₀.trans_eq (by ring)
    exact (show ((v*w' : ℕ) : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) by exact_mod_cast hh₁).trans
      (sc.eTwo.tbound.trans hXt)
  have hτT (z : ℕ) (hz : z ∈ bulkT R S) : (z : ℝ) ≤ (X : ℝ)^10 := by
    have hh : (z : ℝ) ≤ ((4*(R*S) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).2
    exact hh.trans (sc.eTwo.tbound.trans hXt)
  have hτbulk (z : ℕ) (hz : z ∈ bulkT R S) : z.divisors.card ≤ K := by
    simpa only [pow_one] using hτ z (hτT z hz)
  have hβbound (z : ℕ) (hz : z ∈ T) : ‖β z‖ ≤ (K : ℝ)^2 := by
    have hh := splitWeight_norm_divisors (R := R) w B hS (hTpos z hz).1 hw
    have h' : ‖β z‖ ≤ (K : ℝ) := hh.trans (by exact_mod_cast hτB' z (hτT z (hT hz)))
    exact h'.trans (by have hK : (1 : ℝ) ≤ K := by exact_mod_cast pb.k_ge
                       nlinarith [mul_le_mul_of_nonneg_left hK (show (0 : ℝ) ≤ K by positivity)])
  have hwBound (v : ℕ) (hv' : v ∈ Icc R (2*R)) (w' : ℕ) (hw' : w' ∈ Icc S (2*S)) :
      ‖w v w'‖ ≤ K := (hw v w').trans (by exact_mod_cast hτB _ (hprodT v w' hv' hw'))
  have hqI (q' : ℕ) (hq' : q' ∈ ETwo.qWindow Q) (i : ℕ) (hi' : i ∈ I) : i.Coprime q' := by
    obtain ⟨hq₁,hq₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1
    exact (hi i hi').1.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hq₁ ((hq₂.trans_lt sc.q_lt).trans (hi i hi').2.1))
  have hJ : Sieve.ordinary U V ⊆ Icc U (2*U) := by
    intro j hj
    have hh := Finset.mem_Ioc.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_Icc.mpr ⟨hh.1.le, by omega⟩
  let E : ℝ := (U : ℝ)*N^2/Q/(Real.log (X : ℝ))^D
  have hEcoeff : 0 ≤ (U : ℝ)*N^2/Q := by positivity
  have h₁ : ‖firstOne I T β Q U L - fixedZero1 I T β Q U L‖ ≤ E := by
    have hh := hOne sc pb hL hLW hi hT hTw
      (fun n hn => by simpa only [pow_one] using hτ n hn) hβbound
    exact block_remove_cap (i := 2) (j := 6) (e := 6) pb.k_ge hL hx
      hEcoeff hC₁.le (by decide) le_rfl hh hep₁
  have h₂ : ‖mixedTwo I T β Q U L - fixedZero2 I T β Q U L‖ ≤ E := by
    have hh := hTwo sc pb hm₁ hNMlo hLW hi hT hTw hτ6 hβbound
    exact block_remove_cap (i := 4) (j := 2) (e := 4) pb.k_ge hL hx
      hEcoeff hC₂.le le_rfl (by decide) hh hep₂
  have h₃ : ‖smoothThree I β U Q R S - zero3full I β U Q R S‖ ≤ E := by
    have hh := h3 sc pb hshape.short hN₁ hQ' hN3 hi hT hz hTw hτbulk hτPair hwBound
    exact block_remove_cap (i := 0) (j := 0) (e := 0) pb.k_ge hL hx
      hEcoeff hC₃.le le_rfl le_rfl (by simpa only [pow_zero, mul_one] using hh) hep₃
  have hVmain := hv sc hm₀ hshape.short hN₁ hQ' hi hw
  rw [← highBlock_fold I (Sieve.ordinary U V) a w Q R S L T hT hz
    (fun q' _ hqo => hao q' hqo) (fun v _ w' _ h => hwo v w' h)]
  exact highBlock_envelope I (Sieve.ordinary U V) T a β A B hQ hU hL hJ hT hTpos hz hqI ha
    (zero_lt_one.trans_le hlog) (sc.q_log hlog) (hNMhi.trans (by linarith))
    h₁ h₂ h₃ hVmain

end
end TwinSwitch.Disp
