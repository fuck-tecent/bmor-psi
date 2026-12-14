import Conjectures.Goldbach.FareyCubeSqrtDensityRatio

/- Adapted from Goldbach-Proofs, Apache-2.0,
Chen1973SwitchedP3IntegralUpperBound/ChenPrimeHarmonicBlock.lean,
revision c6a5a42cd0b842eec733443a0beacaa839792dba.
Modified by Tazocin to use the shared Mertens estimates from
FareyCubeSqrtDensityRatio. -/

open Real Finset Filter Topology ErdosStraus.PrimeEstimates.Mertens
namespace ChenP3

noncomputable def strictPrimes (x:ℝ) : Finset ℕ :=
  (primesUpTo ⌊x⌋₊).filter (fun p => (p:ℝ) < x)

theorem mem_strictPrimes {p:ℕ} {x:ℝ} :
    p ∈ strictPrimes x ↔ p.Prime ∧ (p:ℝ) < x := by
  simp only [strictPrimes,mem_filter,mem_primesUpTo]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,Nat.le_floor h.2.le⟩,h.2⟩

noncomputable def strictPrimeSum (x:ℝ) : ℝ := ∑ p ∈ strictPrimes x, 1/(p:ℝ)

private theorem strictPrime_error {x:ℝ} (hx:0 < x) :
    |primeReciprocalSum ⌊x⌋₊ - strictPrimeSum x| ≤ 1/x := by
  classical
  let S := primesUpTo ⌊x⌋₊
  let T := strictPrimes x
  have sub : T ⊆ S := filter_subset _ _
  have diff : ∑ p ∈ (S \ T), 1 / (p:ℝ) =
      primeReciprocalSum ⌊x⌋₊ - strictPrimeSum x :=
    eq_sub_of_add_eq (sum_sdiff sub)
  have hval : ∀ p ∈ S \ T, (p:ℝ)=x := by
    intro p hp
    have h := Finset.mem_sdiff.mp hp
    have a := mem_primesUpTo.mp h.1
    exact le_antisymm ((Nat.le_floor_iff hx.le).mp a.2)
      (le_of_not_gt (fun hlt => h.2 (mem_strictPrimes.mpr ⟨a.1,hlt⟩)))
  have hc : (S\T).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact_mod_cast (hval a ha).trans (hval b hb).symm
  rw [←diff,abs_of_nonneg (sum_nonneg fun p _ => by positivity)]
  calc ∑ p ∈ S\T, 1 / (p:ℝ) = ∑ _p ∈ S\T, 1/x := sum_congr rfl fun p hp => by rw [hval p hp]
    _ ≤ 1/x := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)

theorem strictPrime_residual_tendsto :
    Tendsto (fun x:ℝ => strictPrimeSum x - Real.log (Real.log x)) atTop (𝓝 mertensSecondConstant) := by
  obtain ⟨C,_,hC⟩ := mertensSecond
  have hlim : Tendsto (fun x:ℝ => 1/x + C / Real.log x) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x:ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h₂ : Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using h₁.add h₂
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  rw [Real.norm_eq_abs]
  have hu := strictPrime_error (by linarith : 0<x)
  rw [abs_sub_comm] at hu
  calc |strictPrimeSum x - log (log x) - mertensSecondConstant| =
      |strictPrimeSum x - primeReciprocalSum ⌊x⌋₊ +
        (primeReciprocalSum ⌊x⌋₊ - (log (log x) + mertensSecondConstant))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hu (hC x hx))

noncomputable def primeBlock (X a b : ℝ) : Finset ℕ := strictPrimes (X^b) \ strictPrimes (X^a)

theorem mem_primeBlock {X a b:ℝ} {p:ℕ} :
    p ∈ primeBlock X a b ↔ p.Prime ∧ X^a ≤ (p:ℝ) ∧ (p:ℝ) < X^b := by
  rw [primeBlock,Finset.mem_sdiff,mem_strictPrimes,mem_strictPrimes]
  grind

theorem primeBlock_tendsto {a b:ℝ} (ha:0 < a) (hab:a ≤ b) :
    Tendsto (fun X:ℝ => ∑ p ∈ primeBlock X a b, 1/(p:ℝ)) atTop (𝓝 (log (b/a))) := by
  have hb := ha.trans_le hab
  have hA := strictPrime_residual_tendsto.comp (tendsto_rpow_atTop ha)
  have hB := strictPrime_residual_tendsto.comp (tendsto_rpow_atTop hb)
  have h := (hB.sub hA).add_const (log (b/a))
  simp only [sub_self,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  have hx : 0 < X := by linarith
  have hxlog := log_pos hX
  have sub : strictPrimes (X^a) ⊆ strictPrimes (X^b) := by
    intro p hp
    rw [mem_strictPrimes] at hp ⊢
    exact ⟨hp.1,hp.2.trans_le (rpow_le_rpow_of_exponent_le hX.le hab)⟩
  have heq := eq_sub_of_add_eq (sum_sdiff (f:=fun p:ℕ => 1/(p:ℝ)) sub)
  change (strictPrimeSum (X^b)-log (log (X^b))) - (strictPrimeSum (X^a)-log (log (X^a))) +
    log (b/a) = ∑ p ∈ (strictPrimes (X^b) \ strictPrimes (X^a)), 1/(p:ℝ)
  rw [heq, log_rpow hx, log_rpow hx, log_mul hb.ne' hxlog.ne', log_mul ha.ne' hxlog.ne',log_div hb.ne' ha.ne']
  unfold strictPrimeSum
  ring

end ChenP3
