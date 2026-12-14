import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointGrh.SiftedRestrictionCore
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Transference
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

private lemma ch_eq_unitExp {M : ℕ} [NeZero M] (r x : G M) :
    ch r x = Erdos12Proof.unitExp (Erdos12Proof.cyclicFrequency r * ((x.val : ℤ) : ℝ)) := by
  have h1 : ch r x = ZMod.stdAddChar ((-(r.val : ℤ) * (x.val : ℤ) : ℤ) : ZMod M) := by
    unfold ch
    congr 1
    push_cast
    simp
  rw [h1, ZMod.stdAddChar_coe]
  unfold Erdos12Proof.unitExp Erdos12Proof.cyclicFrequency
  congr 1
  push_cast
  ring

private lemma prod_one_add_sieveLocalWeight_le_totient_ratio {W : ℕ} (hW : 1 ≤ W)
    {D : ℝ} (hD : 0 ≤ D) :
    ∏ p ∈ (Finset.univ : Finset (Erdos12Proof.primesThrough D)).filter (fun p : Erdos12Proof.primesThrough D => (p : ℕ) ∣ W),
        (1 + Erdos12Proof.sieveLocalWeight (p : ℕ)) ≤
      (W : ℝ) / (Nat.totient W : ℝ) := by
  classical
  have hWne : W ≠ 0 := by omega
  let R : Finset (Erdos12Proof.primesThrough D) :=
    (Finset.univ : Finset (Erdos12Proof.primesThrough D)).filter (fun p : Erdos12Proof.primesThrough D => (p : ℕ) ∣ W)
  let T : Finset ℕ := R.image (fun p : Erdos12Proof.primesThrough D => (p : ℕ))
  have hT_sub : T ⊆ W.primeFactors := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hdiv : (p : ℕ) ∣ W := (Finset.mem_filter.mp hp).2
    have hpr : (p : ℕ).Prime := ((Erdos12Proof.mem_primesThrough hD).mp p.property).1
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdiv, hWne⟩
  have hprod_eq : ∏ p ∈ R, (1 + Erdos12Proof.sieveLocalWeight (p : ℕ)) =
      ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := by
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun p _ => ?_
      have hpr : (p : ℕ).Prime := ((Erdos12Proof.mem_primesThrough hD).mp p.property).1
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.one_lt
      unfold Erdos12Proof.sieveLocalWeight
      field_simp [sub_ne_zero.mpr hp1.ne']
      ring
    · intro a _ b _ hab
      exact Subtype.ext hab
  rw [hprod_eq]
  have hge1 : ∀ q ∈ W.primeFactors, (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := by
    intro q hq
    have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.one_lt
    rw [one_le_div (by linarith)]
    linarith
  have hsub_le : ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) ≤
      ∏ q ∈ W.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) := by
    have hnn : ∀ q ∈ T, (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1) := fun q hq =>
      le_trans zero_le_one (hge1 q (hT_sub hq))
    rw [← Finset.prod_sdiff hT_sub]
    have hrest : (1 : ℝ) ≤ ∏ q ∈ W.primeFactors \ T, ((q : ℝ) / ((q : ℝ) - 1)) := by
      have hind : ∀ s : Finset ℕ, (∀ q ∈ s, (1 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 1)) →
          (1 : ℝ) ≤ ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) - 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s has ih =>
          intro h
          rw [Finset.prod_insert has]
          have h1 := h a (Finset.mem_insert_self a s)
          have h2 := ih fun q hq => h q (Finset.mem_insert_of_mem hq)
          nlinarith
      exact hind _ fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1
    have hTnn : (0 : ℝ) ≤ ∏ q ∈ T, ((q : ℝ) / ((q : ℝ) - 1)) := Finset.prod_nonneg hnn
    nlinarith
  have htot_eq : (∏ q ∈ W.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) =
      (W : ℝ) / (Nat.totient W : ℝ) := by
    have hq := Nat.totient_eq_mul_prod_factors W
    have hqR : (Nat.totient W : ℝ) =
        (W : ℝ) * ∏ q ∈ W.primeFactors, (1 - ((q : ℝ))⁻¹) := by
      have hcast := congrArg (fun x : ℚ => (x : ℝ)) hq
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
        Rat.cast_one, Rat.cast_inv] using hcast
    have htot_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [eq_div_iff htot_pos.ne', hqR]
    have hinv : (∏ q ∈ W.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) *
        (∏ q ∈ W.primeFactors, (1 - ((q : ℝ))⁻¹)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun q hq => ?_
      have hpr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hpr.one_lt
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hqsub : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hq0, hqsub]
    calc (∏ q ∈ W.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) *
          ((W : ℝ) * ∏ q ∈ W.primeFactors, (1 - ((q : ℝ))⁻¹))
        = (W : ℝ) * ((∏ q ∈ W.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) *
            (∏ q ∈ W.primeFactors, (1 - ((q : ℝ))⁻¹))) := by ring
      _ = (W : ℝ) := by rw [hinv, mul_one]
  exact hsub_le.trans_eq htot_eq

private lemma exists_crt_shift (W b : ℕ) (_hcop : Nat.Coprime b W)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ ¬ p ∣ W) :
    ∃ s : ℕ, ∀ p ∈ Q, ((W * s : ℕ) : ZMod p) = (b : ZMod p) := by
  let P : ℕ := ∏ p ∈ Q, p
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (hQ p hp).1.pos
  have : NeZero P := ⟨by omega⟩
  have hcopWP : Nat.Coprime W P := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hQ p hp).1.coprime_iff_not_dvd.mpr (hQ p hp).2).symm
  let u : (ZMod P)ˣ := ZMod.unitOfCoprime W hcopWP
  let s : ℕ := ((b : ZMod P) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)).val
  refine ⟨s, fun p hp => ?_⟩
  have hpP : p ∣ P := Finset.dvd_prod_of_mem id hp
  have hWP : ((W * s : ℕ) : ZMod P) = (b : ZMod P) := by
    push_cast
    simp only [s, ZMod.natCast_zmod_val]
    have hu : (W : ZMod P) = (u : ZMod P) := rfl
    rw [hu]
    calc (u : ZMod P) * ((b : ZMod P) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P))
        = (b : ZMod P) * ((u : ZMod P) * ((u⁻¹ : (ZMod P)ˣ) : ZMod P)) := by ring
      _ = (b : ZMod P) := by rw [Units.mul_inv, mul_one]
  have hcast := congrArg (ZMod.castHom hpP (ZMod p)) hWP
  simpa only [map_natCast] using hcast

private lemma sum_sq_le_log_mul_psiAP {W b M : ℕ} [NeZero M] (hW : 1 ≤ W) (hbW : b < W)
    (f : G M → ℝ) (hf_nn : ∀ x : G M, 0 ≤ f x)
    (hf_le : ∀ x : G M, f x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ))
    (hf_supp : ∀ x : G M, f x ≠ 0 → (W * x.val + b).Prime) :
    (∑ x : G M, (f x) ^ 2) ≤
      ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) * psiAP W b (W * M) := by
  classical
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have htot_nn : (0 : ℝ) ≤ (Nat.totient W : ℝ) / (W : ℝ) := by positivity
  have hWM_pos : 0 < W * M := Nat.mul_pos hW (NeZero.pos M)
  have hpt : ∀ x : G M, (f x) ^ 2 ≤
      ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) *
        ArithmeticFunction.vonMangoldt (W * x.val + b) := by
    intro x
    by_cases h0 : f x = 0
    · rw [h0, zero_pow (by decide : 2 ≠ 0)]
      have hlog_nn : 0 ≤ Real.log ((W * M : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hWM_pos)
      exact mul_nonneg (mul_nonneg (sq_nonneg _) hlog_nn) ArithmeticFunction.vonMangoldt_nonneg
    · have hpr : (W * x.val + b).Prime := hf_supp x h0
      have hpos : (0 : ℝ) < ((W * x.val + b : ℕ) : ℝ) := by exact_mod_cast hpr.pos
      have hle_WM : W * x.val + b ≤ W * M := by
        have hxlt : x.val < M := x.val_lt
        have h1 : W * x.val + b < W * (x.val + 1) := by rw [mul_add, mul_one]; omega
        have h2 : W * (x.val + 1) ≤ W * M := Nat.mul_le_mul_left W (by omega)
        omega
      have hlog_le : Real.log ((W * x.val + b : ℕ) : ℝ) ≤ Real.log ((W * M : ℕ) : ℝ) :=
        Real.log_le_log hpos (by exact_mod_cast hle_WM)
      have hlog_nn : 0 ≤ Real.log ((W * x.val + b : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hpr.one_le)
      have hfx := hf_le x
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      have hsq : (f x) ^ 2 ≤
          (((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (hf_nn x) hfx 2
      calc (f x) ^ 2
          ≤ ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 *
              (Real.log ((W * x.val + b : ℕ) : ℝ) * Real.log ((W * x.val + b : ℕ) : ℝ)) := by
            linarith [show (((Nat.totient W : ℝ) / (W : ℝ)) *
              Real.log ((W * x.val + b : ℕ) : ℝ)) ^ 2 =
              ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 *
                (Real.log ((W * x.val + b : ℕ) : ℝ) * Real.log ((W * x.val + b : ℕ) : ℝ)) by ring]
        _ ≤ ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 *
              (Real.log ((W * M : ℕ) : ℝ) * Real.log ((W * x.val + b : ℕ) : ℝ)) := by
            gcongr
        _ = ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) *
              Real.log ((W * x.val + b : ℕ) : ℝ) := by ring
  calc ∑ x : G M, (f x) ^ 2
      ≤ ∑ x : G M, ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) *
          ArithmeticFunction.vonMangoldt (W * x.val + b) := Finset.sum_le_sum fun x _ => hpt x
    _ = ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) *
          ∑ x : G M, ArithmeticFunction.vonMangoldt (W * x.val + b) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) * psiAP W b (W * M) := by
        have hlog_nn : 0 ≤ Real.log ((W * M : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hWM_pos)
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg _) hlog_nn)
        unfold psiAP
        let img : Finset ℕ := (Finset.univ : Finset (G M)).image (fun x => W * x.val + b)
        have hinj : Set.InjOn (fun x : G M => W * x.val + b) ((Finset.univ : Finset (G M)) : Set (G M)) := by
          intro x _ y _ hxy
          dsimp only at hxy
          have h1 : W * x.val = W * y.val := by omega
          have h2 : x.val = y.val := Nat.eq_of_mul_eq_mul_left hW h1
          exact ZMod.val_injective M h2
        have hsub : img ⊆ (Finset.range (W * M + 1)).filter (fun k => k % W = b % W) := by
          intro k hk
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hk
          rw [Finset.mem_filter, Finset.mem_range]
          have hxlt : x.val < M := x.val_lt
          have h1 : W * x.val + b < W * (x.val + 1) := by rw [mul_add, mul_one]; omega
          have h2 : W * (x.val + 1) ≤ W * M := Nat.mul_le_mul_left W (by omega)
          exact ⟨by omega, by rw [Nat.mul_add_mod]⟩
        rw [← Finset.sum_image (f := ArithmeticFunction.vonMangoldt) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          ArithmeticFunction.vonMangoldt_nonneg

set_option maxHeartbeats 1600000 in
/-- Uniform L^(5/2) restriction estimate for W-tricked prime functions on ZMod M,
    with an absolute constant K independent of W, b, and M. -/
theorem wtricked_prime_restriction_5over2 :
    ∃ K : ℝ, 0 < K ∧
      ∀ (W b : ℕ), 1 ≤ W → b < W → Nat.Coprime b W →
        ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
          ∀ (f : G M → ℝ),
            (∀ x : G M, 0 ≤ f x) →
            (∀ x : G M, f x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)) →
            (∀ x : G M, f x ≠ 0 →
              (W * x.val + b).Prime ∧ Real.sqrt (M : ℝ) < ((W * x.val + b : ℕ) : ℝ)) →
            (∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2)) ≤ K ^ ((5 : ℝ) / 2) := by
  classical
  have hq : (2 : ℝ) < (5 : ℝ) / 2 := by norm_num
  have hc_pos : 0 < Erdos12Proof.fullSieveDensityConstant := Erdos12Proof.fullSieveDensityConstant_pos
  have hR_pos : 0 < Erdos12Proof.restrictionMomentConstant ((5 : ℝ) / 2) :=
    Erdos12Proof.restrictionMomentConstant_pos hq
  let C_abs : ℝ :=
    Erdos12Proof.restrictionMomentConstant ((5 : ℝ) / 2) *
      (128 / Erdos12Proof.fullSieveDensityConstant) ^ ((5 : ℝ) / 4)
  have hCabs_pos : 0 < C_abs := by positivity
  let K : ℝ := C_abs ^ ((2 : ℝ) / 5)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hCabs_pos _
  have hK_pow : K ^ ((5 : ℝ) / 2) = C_abs := by
    dsimp only [K]
    rw [← Real.rpow_mul hCabs_pos.le]
    norm_num
  obtain ⟨C_grh, hCgrh_pos, hgrh⟩ := grh_psiAP_error
  refine ⟨K, hK_pos, ?_⟩
  intro W b hW hbW hcop
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have htot_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  -- For large M, psiAP W b (W * M) <= 2 * (W * M) / totient W.
  have hgrh_asymp : ∃ M₁ : ℕ, 4 ≤ M₁ ∧ ∀ M : ℕ, M₁ ≤ M →
      psiAP W b (W * M) ≤ 2 * ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) := by
    have hlim : Tendsto (fun M : ℕ =>
        C_grh * Real.sqrt ((W * M : ℕ) : ℝ) * (Real.log (2 * (W : ℝ) * ((W * M : ℕ) : ℝ))) ^ 2 /
          (((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun y : ℝ => Real.log y / y ^ ((1 : ℝ) / 4)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun y : ℝ => (Real.log y / y ^ ((1 : ℝ) / 4)) ^ 2) atTop (nhds 0) := by
        simpa using h1.pow 2
      have harg : Tendsto (fun M : ℕ => 2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) atTop atTop := by
        refine Tendsto.const_mul_atTop (by positivity) ?_
        have : (fun M : ℕ => ((W * M : ℕ) : ℝ)) = fun M : ℕ => (W : ℝ) * (M : ℝ) := by
          funext M; push_cast; ring
        rw [this]
        exact Tendsto.const_mul_atTop hWposR tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun M : ℕ =>
          C_grh * (Nat.totient W : ℝ) * Real.sqrt (2 * (W : ℝ)) *
            (Real.log (2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) /
              (2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2) atTop (nhds 0) := by
        simpa using (h2.comp harg).const_mul (C_grh * (Nat.totient W : ℝ) * Real.sqrt (2 * (W : ℝ)))
      refine h3.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by push_cast; positivity
      have h2Wpos : (0 : ℝ) < 2 * (W : ℝ) := by positivity
      have hprod_pos : (0 : ℝ) < 2 * (W : ℝ) * ((W * M : ℕ) : ℝ) := mul_pos h2Wpos hWMpos
      have hpow : ((2 * (W : ℝ) * ((W * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 4)) ^ 2 =
          Real.sqrt (2 * (W : ℝ)) * Real.sqrt ((W * M : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le,
          show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
          ← Real.sqrt_eq_rpow, Real.sqrt_mul h2Wpos.le]
      rw [div_pow, hpow]
      have hsq : Real.sqrt ((W * M : ℕ) : ℝ) * Real.sqrt ((W * M : ℕ) : ℝ) = ((W * M : ℕ) : ℝ) :=
        Real.mul_self_sqrt hWMpos.le
      have hsq2 : Real.sqrt (2 * (W : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2Wpos).ne'
      have hsqWM : Real.sqrt ((W * M : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hWMpos).ne'
      field_simp [hsq2, hsqWM, hWMpos.ne', htot_pos.ne']
      nlinarith [hsq]
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds one_pos))
    refine ⟨max 4 M₁, le_max_left _ _, fun M hM => ?_⟩
    have hM4 : 4 ≤ M := le_trans (le_max_left _ _) hM
    have hWM2 : 2 ≤ W * M := by nlinarith
    have herr := hgrh W b (W * M) hW hcop hWM2
    have hWMpos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by exact_mod_cast (show 0 < W * M by omega)
    have hmain_pos : (0 : ℝ) < ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) := div_pos hWMpos htot_pos
    have hlt := hM₁ M (le_trans (le_max_right _ _) hM)
    have hbd : C_grh * Real.sqrt ((W * M : ℕ) : ℝ) * (Real.log (2 * (W : ℝ) * ((W * M : ℕ) : ℝ))) ^ 2 ≤
        ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) := by
      have := (div_lt_iff₀ hmain_pos).mp hlt
      linarith
    have habs := (abs_le.mp herr).2
    linarith [show 2 * ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) =
      ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) + ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ) by ring]
  obtain ⟨M₁, hM₁_4, hM₁⟩ := hgrh_asymp
  let M₀ : ℕ := max (max M₁ (W * W + 4)) (⌈Erdos12Proof.roughSieveThreshold ^ 2⌉₊ + 4)
  refine ⟨M₀, fun M _ hM f hf_nn hf_le hf_supp => ?_⟩
  have hM1 : M₁ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMW2 : W * W ≤ M := by
    have : W * W + 4 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    omega
  have hM4 : 4 ≤ M := le_trans hM₁_4 hM1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos hMgt1
  let D : ℝ := Real.sqrt (M : ℝ)
  have hD_ge_thresh : Erdos12Proof.roughSieveThreshold ≤ D := by
    have hsq : Erdos12Proof.roughSieveThreshold ^ 2 ≤ (M : ℝ) := by
      have hceil : (⌈Erdos12Proof.roughSieveThreshold ^ 2⌉₊ : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (show ⌈Erdos12Proof.roughSieveThreshold ^ 2⌉₊ ≤ M by
          have := le_trans (le_max_right _ _) hM; omega)
      exact (Nat.le_ceil _).trans hceil
    have hthresh_pos : 0 ≤ Erdos12Proof.roughSieveThreshold := Erdos12Proof.roughSieveThreshold_pos.le
    calc Erdos12Proof.roughSieveThreshold
        = Real.sqrt (Erdos12Proof.roughSieveThreshold ^ 2) := (Real.sqrt_sq hthresh_pos).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hsq
  have hD_pos : 0 < D := lt_of_lt_of_le Erdos12Proof.roughSieveThreshold_pos hD_ge_thresh
  have hD_le_M : D ≤ (M : ℝ) := by
    dsimp only [D]
    exact Real.sqrt_le_iff.mpr ⟨hMpos.le, by nlinarith⟩
  have hlogD : Real.log D = Real.log (M : ℝ) / 2 := by
    dsimp only [D]; exact Real.log_sqrt hMpos.le
  let z : ℝ := Erdos12Proof.restrictionSieveLevel D (M : ℝ)
  have hDlogs := Erdos12Proof.roughSieveThreshold_log hD_ge_thresh
  obtain ⟨hz1, hzD, hz4, _⟩ :=
    Erdos12Proof.restrictionSieveLevel_properties D (M : ℝ) hD_pos hD_le_M hDlogs.1
  let P_all := Erdos12Proof.primesThrough D
  let m_all : P_all → ℕ := fun p => (p : ℕ)
  let R_bad : Finset P_all := Finset.univ.filter (fun p : P_all => (p : ℕ) ∣ W)
  let ι := {p : P_all // p ∉ R_bad}
  let m_cop : ι → ℕ := fun p => (p.1 : ℕ)
  have hm_all_prime : ∀ p : P_all, (m_all p).Prime := fun p =>
    ((Erdos12Proof.mem_primesThrough hD_pos.le).mp p.property).1
  have hm_cop_prime : ∀ p : ι, (m_cop p).Prime := fun p => hm_all_prime p.1
  have hm_cop_cop : ∀ p q : ι, p ≠ q → (m_cop p).Coprime (m_cop q) := by
    intro p q hpq
    exact (Nat.coprime_primes (hm_cop_prime p) (hm_cop_prime q)).mpr fun h =>
      hpq (Subtype.ext (Subtype.ext h))
  -- Lower bound on sieveMass m_cop z.
  have hG_all : (Erdos12Proof.fullSieveDensityConstant / 8) * Real.log D ≤
      Erdos12Proof.sieveMass m_all z := by
    rw [Erdos12Proof.finitePrimeSieveMass_eq]
    exact Erdos12Proof.fullSieve_density_rough D (M : ℝ) hD_ge_thresh hD_le_M
  have hG_rem := Erdos12Proof.sieveMass_remove_bound m_all (fun p => (hm_all_prime p).one_lt) z R_bad
  have hprod_le := prod_one_add_sieveLocalWeight_le_totient_ratio hW hD_pos.le
  have hG_cop_pos : 0 < Erdos12Proof.sieveMass m_cop z :=
    Erdos12Proof.sieveMass_pos (fun p => (hm_cop_prime p).one_lt) hz1
  have hG_cop : ((Nat.totient W : ℝ) / (W : ℝ)) * (Erdos12Proof.fullSieveDensityConstant / 16) *
      Real.log (M : ℝ) ≤ Erdos12Proof.sieveMass m_cop z := by
    have hmul1 : Erdos12Proof.sieveMass m_all z ≤
        Erdos12Proof.sieveMass m_cop z * ((W : ℝ) / (Nat.totient W : ℝ)) :=
      hG_rem.trans (mul_le_mul_of_nonneg_left hprod_le hG_cop_pos.le)
    have hmul2 : (Erdos12Proof.fullSieveDensityConstant / 8) * (Real.log (M : ℝ) / 2) ≤
        Erdos12Proof.sieveMass m_cop z * ((W : ℝ) / (Nat.totient W : ℝ)) := by
      rw [← hlogD]; exact hG_all.trans hmul1
    have hratio_pos : (0 : ℝ) < (Nat.totient W : ℝ) / (W : ℝ) := div_pos htot_pos hWposR
    have hmul3 := mul_le_mul_of_nonneg_left hmul2 hratio_pos.le
    have hcancel : ((Nat.totient W : ℝ) / (W : ℝ)) *
        (Erdos12Proof.sieveMass m_cop z * ((W : ℝ) / (Nat.totient W : ℝ))) =
        Erdos12Proof.sieveMass m_cop z := by
      field_simp [hWposR.ne', htot_pos.ne']
    rw [hcancel] at hmul3
    linarith [show ((Nat.totient W : ℝ) / (W : ℝ)) *
      ((Erdos12Proof.fullSieveDensityConstant / 8) * (Real.log (M : ℝ) / 2)) =
      ((Nat.totient W : ℝ) / (W : ℝ)) * (Erdos12Proof.fullSieveDensityConstant / 16) *
        Real.log (M : ℝ) by ring]
  -- CRT shift s for all primes p <= D not dividing W.
  let Q_cop : Finset ℕ := P_all.filter (fun p => ¬ p ∣ W)
  have hQ_cop : ∀ p ∈ Q_cop, p.Prime ∧ ¬ p ∣ W := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨((Erdos12Proof.mem_primesThrough hD_pos.le).mp hp.1).1, hp.2⟩
  obtain ⟨s, hs⟩ := exists_crt_shift W b hcop Q_cop hQ_cop
  -- Shifted support T and coefficients b_coeff on Z.
  let suppG : Finset (G M) := Finset.univ.filter (fun x : G M => f x ≠ 0)
  let T : Finset ℤ := suppG.image (fun x : G M => (x.val : ℤ) + (s : ℤ))
  let b_coeff : ℤ → ℂ := fun n =>
    if h : 0 ≤ n - (s : ℤ) ∧ (n - (s : ℤ)).toNat < M then
      (f ((n - (s : ℤ)).toNat : G M) : ℂ)
    else 0
  have hinj_shift : Set.InjOn (fun x : G M => (x.val : ℤ) + (s : ℤ)) (suppG : Set (G M)) := by
    intro x _ y _ hxy
    dsimp only at hxy
    have : x.val = y.val := by omega
    exact ZMod.val_injective M this
  have hb_at : ∀ x : G M, b_coeff ((x.val : ℤ) + (s : ℤ)) = (f x : ℂ) := by
    intro x
    have hsub : (x.val : ℤ) + (s : ℤ) - (s : ℤ) = (x.val : ℤ) := by omega
    simp only [b_coeff, hsub, Int.toNat_natCast, ZMod.natCast_zmod_val]
    split_ifs with h
    · rfl
    · exact absurd ⟨Int.natCast_nonneg _, x.val_lt⟩ h
  -- Interval condition for T.
  have hinterval : ∀ n ∈ T, (s : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ (s : ℝ) + (M : ℝ) := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    push_cast
    have hxlt : (x.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast x.val_lt.le
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) x.val], by linarith⟩
  -- Sifted condition for T.
  have hsifted : ∀ n ∈ T, ∀ i : ι, (n : ZMod (m_cop i)) ≠ 0 := by
    intro n hn i
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hfx_ne : f x ≠ 0 := (Finset.mem_filter.mp hx).2
    obtain ⟨hpr_x, hgtD⟩ := hf_supp x hfx_ne
    have hi_ndvd : ¬ (m_cop i) ∣ W := by
      have hi_not : i.1 ∉ R_bad := i.2
      simp only [R_bad, Finset.mem_filter, Finset.mem_univ, true_and] at hi_not
      exact hi_not
    have hi_mem : m_cop i ∈ Q_cop := Finset.mem_filter.mpr ⟨i.1.property, hi_ndvd⟩
    have hcrt := hs (m_cop i) hi_mem
    intro hzero
    have hWx : ((W * x.val + b : ℕ) : ZMod (m_cop i)) = 0 := by
      have h1 : ((W * x.val + b : ℕ) : ZMod (m_cop i)) =
          (W : ZMod (m_cop i)) * ((x.val : ZMod (m_cop i)) + (s : ZMod (m_cop i))) := by
        push_cast at hcrt ⊢
        rw [mul_add, hcrt]
      rw [h1]
      have h2 : ((x.val : ZMod (m_cop i)) + (s : ZMod (m_cop i))) = 0 := by
        simpa using hzero
      rw [h2, mul_zero]
    have hdvd : m_cop i ∣ W * x.val + b := (ZMod.natCast_eq_zero_iff _ _).mp hWx
    have hp_leD : (m_cop i : ℝ) ≤ D := ((Erdos12Proof.mem_primesThrough hD_pos.le).mp i.1.property).2
    have hlt_p : m_cop i < W * x.val + b := by
      exact_mod_cast lt_of_le_of_lt hp_leD hgtD
    rcases (Nat.dvd_prime hpr_x).mp hdvd with h1 | heq
    · exact (hm_cop_prime i).ne_one h1
    · omega
  -- Connect finiteFourierSum to F f r.
  have hF_norm : ∀ r : G M, ‖Erdos12Proof.finiteFourierSum T b_coeff (Erdos12Proof.cyclicFrequency r)‖ =
      (M : ℝ) * ‖F f r‖ := by
    intro r
    have hsum : Erdos12Proof.finiteFourierSum T b_coeff (Erdos12Proof.cyclicFrequency r) =
        Erdos12Proof.unitExp (Erdos12Proof.cyclicFrequency r * (s : ℝ)) *
          ∑ x : G M, (f x : ℂ) * ch r x := by
      unfold Erdos12Proof.finiteFourierSum
      rw [Finset.sum_image hinj_shift]
      have hfilt : ∑ x : G M, (f x : ℂ) * ch r x = ∑ x ∈ suppG, (f x : ℂ) * ch r x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
        have h0 : f x = 0 := by
          by_contra hne
          exact hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        simp [h0]
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hb_at x, ch_eq_unitExp]
      have harg : Erdos12Proof.cyclicFrequency r * (((x.val : ℤ) + (s : ℤ) : ℤ) : ℝ) =
          Erdos12Proof.cyclicFrequency r * ((x.val : ℤ) : ℝ) +
            Erdos12Proof.cyclicFrequency r * (s : ℝ) := by push_cast; ring
      rw [harg, Erdos12Proof.unitExp_add]
      ring
    rw [hsum, norm_mul, Erdos12Proof.unitExp_norm, one_mul]
    unfold F C
    rw [norm_div, Complex.norm_natCast, mul_div_cancel₀ _ hMpos.ne']
  -- Bound coefficientEnergy T b_coeff.
  have henergy : Erdos12Proof.coefficientEnergy T b_coeff ≤
      4 * ((Nat.totient W : ℝ) / (W : ℝ)) * (M : ℝ) * Real.log (M : ℝ) := by
    have heq : Erdos12Proof.coefficientEnergy T b_coeff = ∑ x : G M, (f x) ^ 2 := by
      unfold Erdos12Proof.coefficientEnergy
      rw [Finset.sum_image hinj_shift]
      have h1 : ∑ x ∈ suppG, ‖b_coeff ((x.val : ℤ) + (s : ℤ))‖ ^ 2 = ∑ x ∈ suppG, (f x) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hb_at x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hnx => ?_
      have h0 : f x = 0 := by
        by_contra hne
        exact hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      simp [h0]
    rw [heq]
    have hsq_le := sum_sq_le_log_mul_psiAP hW hbW f hf_nn hf_le (fun x hx => (hf_supp x hx).1)
    have hpsi := hM₁ M hM1
    have hlog_WM : Real.log ((W * M : ℕ) : ℝ) ≤ 2 * Real.log (M : ℝ) := by
      have hW_le : (W : ℝ) ≤ (M : ℝ) := by
        have : W ≤ W * W := Nat.le_mul_self W
        exact_mod_cast le_trans this hMW2
      have hWM_le : ((W * M : ℕ) : ℝ) ≤ (M : ℝ) ^ 2 := by push_cast; nlinarith
      have hWM_pos : (0 : ℝ) < ((W * M : ℕ) : ℝ) := by push_cast; positivity
      calc Real.log ((W * M : ℕ) : ℝ)
          ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log hWM_pos hWM_le
        _ = 2 * Real.log (M : ℝ) := by rw [Real.log_pow]; norm_num
    have hpsi_nn : 0 ≤ psiAP W b (W * M) := by
      unfold psiAP; exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hlogWM_nn : 0 ≤ Real.log ((W * M : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ W * M by nlinarith))
    calc ∑ x : G M, (f x) ^ 2
        ≤ ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) * psiAP W b (W * M) := hsq_le
      _ ≤ ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * (2 * Real.log (M : ℝ)) *
            (2 * ((W * M : ℕ) : ℝ) / (Nat.totient W : ℝ)) := by
          have h1 : ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * Real.log ((W * M : ℕ) : ℝ) ≤
              ((Nat.totient W : ℝ) / (W : ℝ)) ^ 2 * (2 * Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_WM (sq_nonneg _)
          exact mul_le_mul h1 hpsi hpsi_nn (by positivity)
      _ = 4 * ((Nat.totient W : ℝ) / (W : ℝ)) * (M : ℝ) * Real.log (M : ℝ) := by
          push_cast
          field_simp [hWposR.ne', htot_pos.ne']
          ring
  -- Apply translated_sifted_restriction_moment on Finset.univ : Finset (G M).
  have hrest := Erdos12Proof.translated_sifted_restriction_moment m_cop
    (Finset.univ : Finset (G M)) (Erdos12Proof.cyclicFrequency (M := M)) T b_coeff
    hm_cop_prime hm_cop_cop ((5 : ℝ) / 2) hq (M : ℝ) (1 / (M : ℝ)) z (s : ℝ)
    (one_div_pos.mpr hMpos) hz1 hz4 hinterval hsifted
    (fun i _ j _ hij => Erdos12Proof.cyclicFrequency_separated hij)
  have hinv : (1 / (M : ℝ))⁻¹ = (M : ℝ) := by field_simp [hMpos.ne']
  rw [hinv] at hrest
  -- Simplify RHS bound.
  have hbase : (((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
      Erdos12Proof.coefficientEnergy T b_coeff ≤
      (128 / Erdos12Proof.fullSieveDensityConstant) * (M : ℝ) ^ 2 := by
    have hdenom_pos : 0 < ((Nat.totient W : ℝ) / (W : ℝ)) *
        (Erdos12Proof.fullSieveDensityConstant / 16) * Real.log (M : ℝ) := by positivity
    have h1 : ((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z ≤
        (2 * (M : ℝ)) / (((Nat.totient W : ℝ) / (W : ℝ)) *
          (Erdos12Proof.fullSieveDensityConstant / 16) * Real.log (M : ℝ)) := by
      have h2M : (M : ℝ) + (M : ℝ) = 2 * (M : ℝ) := by ring
      rw [h2M]
      exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hG_cop
    calc (((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
          Erdos12Proof.coefficientEnergy T b_coeff
        ≤ ((2 * (M : ℝ)) / (((Nat.totient W : ℝ) / (W : ℝ)) *
            (Erdos12Proof.fullSieveDensityConstant / 16) * Real.log (M : ℝ))) *
            (4 * ((Nat.totient W : ℝ) / (W : ℝ)) * (M : ℝ) * Real.log (M : ℝ)) :=
          mul_le_mul h1 henergy (Erdos12Proof.coefficientEnergy_nonneg _ _) (by positivity)
      _ = (128 / Erdos12Proof.fullSieveDensityConstant) * (M : ℝ) ^ 2 := by
          field_simp [hWposR.ne', htot_pos.ne', hc_pos.ne', hlogM_pos.ne']
          ring
  have hM52_pos : (0 : ℝ) < (M : ℝ) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hMpos _
  have hLHS : ∑ r : G M, ‖Erdos12Proof.finiteFourierSum T b_coeff (Erdos12Proof.cyclicFrequency r)‖ ^ ((5 : ℝ) / 2) =
      (M : ℝ) ^ ((5 : ℝ) / 2) * ∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hF_norm r, Real.mul_rpow hMpos.le (norm_nonneg _)]
  rw [hLHS] at hrest
  have hRHS_rpow : ((((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
      Erdos12Proof.coefficientEnergy T b_coeff) ^ (((5 : ℝ) / 2) / 2) ≤
      (128 / Erdos12Proof.fullSieveDensityConstant) ^ ((5 : ℝ) / 4) * (M : ℝ) ^ ((5 : ℝ) / 2) := by
    have hnn : 0 ≤ (((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
        Erdos12Proof.coefficientEnergy T b_coeff :=
      mul_nonneg (div_nonneg (by positivity) hG_cop_pos.le) (Erdos12Proof.coefficientEnergy_nonneg _ _)
    have hexp : ((5 : ℝ) / 2) / 2 = (5 : ℝ) / 4 := by norm_num
    rw [hexp]
    calc ((((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
            Erdos12Proof.coefficientEnergy T b_coeff) ^ ((5 : ℝ) / 4)
        ≤ ((128 / Erdos12Proof.fullSieveDensityConstant) * (M : ℝ) ^ 2) ^ ((5 : ℝ) / 4) :=
          Real.rpow_le_rpow hnn hbase (by norm_num)
      _ = (128 / Erdos12Proof.fullSieveDensityConstant) ^ ((5 : ℝ) / 4) *
            ((M : ℝ) ^ 2) ^ ((5 : ℝ) / 4) := Real.mul_rpow (by positivity) (sq_nonneg _)
      _ = (128 / Erdos12Proof.fullSieveDensityConstant) ^ ((5 : ℝ) / 4) *
            (M : ℝ) ^ ((5 : ℝ) / 2) := by
          congr 1
          rw [← Real.rpow_natCast (M : ℝ) 2, ← Real.rpow_mul hMpos.le]
          norm_num
  have hfinal : (M : ℝ) ^ ((5 : ℝ) / 2) * ∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2) ≤
      (M : ℝ) ^ ((5 : ℝ) / 2) * C_abs := by
    calc (M : ℝ) ^ ((5 : ℝ) / 2) * ∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2)
        ≤ Erdos12Proof.restrictionMomentConstant ((5 : ℝ) / 2) *
            ((((M : ℝ) + (M : ℝ)) / Erdos12Proof.sieveMass m_cop z) *
              Erdos12Proof.coefficientEnergy T b_coeff) ^ (((5 : ℝ) / 2) / 2) := hrest
      _ ≤ Erdos12Proof.restrictionMomentConstant ((5 : ℝ) / 2) *
            ((128 / Erdos12Proof.fullSieveDensityConstant) ^ ((5 : ℝ) / 4) *
              (M : ℝ) ^ ((5 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hRHS_rpow hR_pos.le
      _ = (M : ℝ) ^ ((5 : ℝ) / 2) * C_abs := by dsimp only [C_abs]; ring
  rw [hK_pow]
  exact (mul_le_mul_iff_of_pos_left hM52_pos).mp hfinal

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
