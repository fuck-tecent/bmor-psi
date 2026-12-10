import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.MajorArcShiftedA

/-!
# Shifted Major-Arc Main Term and Euler Tail Error

Continuation of `MajorArcShiftedA`: shifted archimedean integral, Fourier transform of the
low-modulus major-arc product, Euler-tail error, and the smoothed main-term theorem
`majorArcLow_shifted_main_term_error`.
-/

namespace KcTwoCoeff

open scoped BigOperators Convolution FourierTransform
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩


def arithAmpLocal (q : ℕ) : ℂ := ((moebius q : ℤ) : ℂ) / (q.totient : ℂ)

private def ramMassLocal (n q : ℕ) : ℂ :=
  arithAmpLocal q ^ 2 * ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), rationalPhase n q a

lemma totient_primeSupport_local {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (Finset.mem_insert_self ..)
    have hS' q hq := hS q (Finset.mem_insert_of_mem hq)
    change (∏ q ∈ insert p S, q).totient = _
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul, Nat.totient_prime hP, ← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))

set_option maxHeartbeats 400000 in
/-- Euler-product tail error for even `n` with `n ≤ P ^ 6` (generalizes `n ≤ P ^ 3` to `Q0 ≥ N^(1/5)`). -/
lemma euler_tail_even_error_pow6 {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n P : ℕ), 0 < n → Even n → 16 ≤ P → n ≤ P ^ 6 →
      |(∏ p ∈ primesThrough P, (1 + localTerm n p)) - singularSeriesS n| ≤
        C * (n : ℝ) ^ ε / (P : ℝ) := by
  -- Reuse `weighted_euler_bound_three_quarters hε` to bound the odd prime-factor product!
  obtain ⟨C0, hC0, hC0_bd⟩ := weighted_euler_bound_three_quarters hε
  refine ⟨200 * C0, by positivity, ?_⟩
  intro n P hn heven hP hnP6
  have hP0 : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP16 : (16 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  -- Factor `∏_{p ∈ primesThrough P} (1 + localTerm n p) = 2 * A1 * B1`
  set A1 := ∏ p ∈ Finset.range (P + 1), twinFactor p
  set A2 := twinConst
  set B1 := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set B2 := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hfact : ∏ p ∈ primesThrough P, (1 + localTerm n p) = 2 * A1 * B1 := by
    -- Exact factorization: p = 2 gives factor 2; odd primes p ≤ P give twinFactor p * (if p | n then (p-1)/(p-2) else 1)
    have h2mem : 2 ∈ primesThrough P :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
    rw [← Finset.mul_prod_erase _ _ h2mem]
    have h2val : 1 + localTerm n 2 = 2 := by
      have h2dvd : 2 ∣ n := even_iff_two_dvd.mp heven
      simp [localTerm, h2dvd]; norm_num
    rw [h2val]
    have herase : (primesThrough P).erase 2 =
        (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) := by
      ext p
      simp only [Finset.mem_erase, primesThrough, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hne, hr, hp⟩; exact ⟨hr, hp, by have := hp.two_le; omega⟩
      · rintro ⟨hr, hp, h2⟩; exact ⟨by omega, hr, hp⟩
    rw [herase]
    have hsplit : ∀ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
        1 + localTerm n p =
          twinFactor p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
      intro p hp
      obtain ⟨_, hpr, h2⟩ := Finset.mem_filter.mp hp
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2
      unfold twinFactor localTerm
      rw [ite_eq_left (show Nat.Prime p ∧ 2 < p from ⟨hpr, h2⟩)]
      split_ifs with hdvd
      · field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) - 2 ≠ 0)]; ring
      · ring
    rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib]
    have hA1 : ∏ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p), twinFactor p = A1 := by
      dsimp only [A1]
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun p _ => ?_
      unfold twinFactor
      split_ifs <;> rfl
    have hB1 : ∏ p ∈ (Finset.range (P + 1)).filter (fun p => Nat.Prime p ∧ 2 < p),
          (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) = B1 := by
      dsimp only [B1]
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun _ _ => rfl
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors, ne_eq]
      constructor
      · rintro ⟨⟨hr, hpr, h2⟩, hdvd⟩; exact ⟨⟨hpr, hdvd, hn.ne'⟩, h2, by omega⟩
      · rintro ⟨⟨hpr, hdvd, _⟩, h2, hle⟩; exact ⟨⟨by omega, hpr, h2⟩, hdvd⟩
    rw [hA1, hB1, mul_assoc]
  -- Bound `0 ≤ A1 - A2 ≤ 2 / P` (elementary tail of `∏_{p > P} (1 - 1/(p-1)^2)`)
  have hA_diff : 0 ≤ A1 - A2 ∧ A1 - A2 ≤ 2 / (P : ℝ) := by
    have hfac_pos : ∀ p, 0 < twinFactor p := fun p => by
      unfold twinFactor; split_ifs with h
      · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        have : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) this
        linarith
      · norm_num
    have hfac_le1 : ∀ p, twinFactor p ≤ 1 := fun p => by
      unfold twinFactor; split_ifs
      · have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
        linarith
      · exact le_rfl
    have hA1_le1 : A1 ≤ 1 := by
      calc A1 ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => (hfac_pos p).le) (fun p _ => hfac_le1 p)
        _ = 1 := by simp
    have hA1_pos : 0 < A1 := Finset.prod_pos fun p _ => hfac_pos p
    -- Compare finite products `∏_{p ≤ M} twinFactor p` with `A1` for all `M ≥ P`
    have hpart : ∀ M : ℕ, P ≤ M →
        A1 - (∏ p ∈ Finset.range (M + 1), twinFactor p) ≤ 2 / (P : ℝ) ∧
        (∏ p ∈ Finset.range (M + 1), twinFactor p) ≤ A1 := by
      intro M hPM
      have hsplitM : ∏ p ∈ Finset.range (M + 1), twinFactor p =
          A1 * ∏ p ∈ Finset.Ioc P M, twinFactor p := by
        dsimp only [A1]
        have hu : Finset.range (M + 1) = Finset.range (P + 1) ∪ Finset.Ioc P M := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
        have hd : Disjoint (Finset.range (P + 1)) (Finset.Ioc P M) :=
          Finset.disjoint_left.mpr fun k h1 h2 => by
            simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
        rw [hu, Finset.prod_union hd]
      have htail_le1 : ∏ p ∈ Finset.Ioc P M, twinFactor p ≤ 1 := by
        calc _ ≤ ∏ _p ∈ Finset.Ioc P M, (1 : ℝ) :=
              Finset.prod_le_prod₀ (fun p _ => (hfac_pos p).le) (fun p _ => hfac_le1 p)
          _ = 1 := by simp
      have htail_ge : 1 - ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p) ≤
          ∏ p ∈ Finset.Ioc P M, twinFactor p := by
        have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - twinFactor p ∧ 1 - twinFactor p ≤ 1) →
            1 - ∑ p ∈ s, (1 - twinFactor p) ≤ ∏ p ∈ s, twinFactor p := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert a s ha ih =>
            intro hs
            rw [Finset.sum_insert ha, Finset.prod_insert ha]
            have ha0 := hs a (Finset.mem_insert_self a s)
            have hs' := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
            have hta : twinFactor a = 1 - (1 - twinFactor a) := by ring
            have hprod_nn : 0 ≤ ∏ p ∈ s, twinFactor p := Finset.prod_nonneg fun p _ => (hfac_pos p).le
            have hsum_nn : 0 ≤ ∑ p ∈ s, (1 - twinFactor p) :=
              Finset.sum_nonneg fun p hp => (hs p (Finset.mem_insert_of_mem hp)).1
            nlinarith
        exact hind _ fun p _ => ⟨by linarith [hfac_le1 p], by linarith [hfac_pos p]⟩
      have hsum_le : ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p) ≤ 2 / (P : ℝ) := by
        have hpt : ∀ p ∈ Finset.Ioc P M,
            1 - twinFactor p ≤ 1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ) := by
          intro p hp
          have hpP : P < p := (Finset.mem_Ioc.mp hp).1
          unfold twinFactor
          split_ifs with h
          · rw [sub_sub_cancel]
            have h1 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
            have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [h1, h2]
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            rw [show 1 / ((p : ℝ) - 2) - 1 / ((p : ℝ) - 1) =
              1 / (((p : ℝ) - 2) * ((p : ℝ) - 1)) by field_simp [hp1.ne', hp2.ne']; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          · rw [sub_self]
            have h1 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := Nat.cast_sub (by omega)
            have h2 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [h1, h2]
            have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
              have : (16 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 16 < p)
              linarith
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le hp2 (by linarith)
        have htele : ∑ p ∈ Finset.Ioc P M, (1 / ((p - 2 : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) =
            1 / ((P - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) := by
          let e : ℕ ↪ ℕ := ⟨fun k => P + k + 1, fun a b h => by dsimp at h; omega⟩
          have hIoc : Finset.Ioc P M = (Finset.range (M - P)).map e := by
            ext k
            simp only [Finset.mem_Ioc, Finset.mem_map, Finset.mem_range]
            constructor
            · intro ⟨h1, h2⟩; exact ⟨k - P - 1, by omega, by change P + (k - P - 1) + 1 = k; omega⟩
            · rintro ⟨j, hj, rfl⟩; change P < P + j + 1 ∧ P + j + 1 ≤ M; omega
          rw [hIoc, Finset.sum_map]
          have hsum := Finset.sum_range_sub' (fun k => (1 : ℝ) / ((P - 1 + k : ℕ) : ℝ)) (M - P)
          have hcongr : ∑ k ∈ Finset.range (M - P),
                (1 / ((e k - 2 : ℕ) : ℝ) - 1 / ((e k - 1 : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range (M - P),
                (1 / ((P - 1 + k : ℕ) : ℝ) - 1 / ((P - 1 + (k + 1) : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            change (1 : ℝ) / ((P + k + 1 - 2 : ℕ) : ℝ) - 1 / ((P + k + 1 - 1 : ℕ) : ℝ) = _
            rw [show P + k + 1 - 2 = P - 1 + k by omega, show P + k + 1 - 1 = P - 1 + (k + 1) by omega]
          rw [hcongr, hsum, add_zero, show P - 1 + (M - P) = M - 1 by omega]
        calc ∑ p ∈ Finset.Ioc P M, (1 - twinFactor p)
            ≤ 1 / ((P - 1 : ℕ) : ℝ) - 1 / ((M - 1 : ℕ) : ℝ) :=
              (Finset.sum_le_sum hpt).trans_eq htele
          _ ≤ 1 / ((P - 1 : ℕ) : ℝ) := by
              have : (0 : ℝ) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by positivity
              linarith
          _ ≤ 2 / (P : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ P), Nat.cast_one,
                div_le_div_iff₀ (by linarith) hP0]
              linarith
      rw [hsplitM]
      constructor
      · nlinarith
      · nlinarith
    have hmulti : Multipliable twinFactor := by
      have hsumm : Summable (fun p : ℕ => Real.log (twinFactor p)) := by
        have hdom : Summable (fun p : ℕ => (4 : ℝ) / ((p : ℝ) ^ 2)) :=
          (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4
        refine Summable.of_norm_bounded_eventually hdom ?_
        filter_upwards [Nat.cofinite_eq_atTop ▸ Filter.eventually_ge_atTop 4] with p hp
        unfold twinFactor
        split_ifs with h
        · have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hx : 0 < 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          have hx_half : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
            rw [one_div_le_one_div (by positivity) (by norm_num)]; nlinarith
          have hneg : Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 0 :=
            Real.log_nonpos (by linarith) (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonpos hneg]
          have hlog : -Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ 2 / ((p : ℝ) - 1) ^ 2 := by
            have h1sub : 0 < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by linarith
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1sub)
            rw [Real.log_inv] at h1
            have h2 : (1 - 1 / ((p : ℝ) - 1) ^ 2)⁻¹ - 1 ≤ 2 * (1 / ((p : ℝ) - 1) ^ 2) := by
              rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1sub]
              nlinarith
            have h2' : 2 * (1 / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 := by ring
            linarith
          calc -Real.log (1 - 1 / ((p : ℝ) - 1) ^ 2)
              ≤ 2 / ((p : ℝ) - 1) ^ 2 := hlog
            _ ≤ 2 / ((p : ℝ) ^ 2 / 2) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                nlinarith
            _ = 4 / (p : ℝ) ^ 2 := by ring
        · simp; positivity
      have hhas : HasProd (fun p : ℕ => Real.exp (Real.log (twinFactor p)))
          (Real.exp (∑' p : ℕ, Real.log (twinFactor p))) := hsumm.hasSum.rexp
      exact ⟨_, hhas.congr_fun fun p => (Real.exp_log (hfac_pos p)).symm⟩
    have htend : Tendsto (fun M : ℕ => ∏ p ∈ Finset.range (M + 1), twinFactor p) atTop (nhds A2) := by
      have hhas := hmulti.hasProd
      exact hhas.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
    constructor
    · exact ge_of_tendsto (tendsto_const_nhds.sub htend)
        (Filter.eventually_atTop.mpr ⟨P, fun M hM => by linarith [(hpart M hM).2]⟩)
    · exact le_of_tendsto (tendsto_const_nhds.sub htend)
        (Filter.eventually_atTop.mpr ⟨P, fun M hM => (hpart M hM).1⟩)
  -- Bound `B2 ≤ C0 * n ^ ε` using `weighted_euler_bound_three_quarters hε`
  have hB2_bd : B2 ≤ C0 * (n : ℝ) ^ ε := by
    have hsub : n.primeFactors.filter (fun p => 2 < p) ⊆ primesThrough n := by
      intro p hp
      obtain ⟨hpf, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hpf)),
         Nat.prime_of_mem_primeFactors hpf⟩
    have hpt : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
        ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p| := by
      intro p hp
      obtain ⟨hpf, h2⟩ := Finset.mem_filter.mp hp
      have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hpf
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hlt : localTerm n p = 1 / ((p : ℝ) - 1) := by simp [localTerm, hdvd]
      rw [hlt, abs_of_pos (one_div_pos.mpr hp1_pos)]
      have hge1 : (2 : ℝ) ≤ (p : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ (3 : ℝ) ^ (3 : ℕ) := by norm_num
        have h2' : (2 : ℝ) ^ (4 : ℕ) ≤ (p : ℝ) ^ (3 : ℕ) := h1.trans (pow_le_pow_left₀ (by norm_num) hp3 3)
        have h3 := Real.rpow_le_rpow (by positivity) h2' (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (p : ℝ) 3, ← Real.rpow_mul (by linarith)] at h3
        norm_num at h3
        exact h3
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by
        field_simp [(by linarith : (p : ℝ) - 2 ≠ 0)]; ring]
      have hdiv : 1 / ((p : ℝ) - 2) ≤ 2 * (1 / ((p : ℝ) - 1)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) hp1_pos]; linarith
      calc 1 + 1 / ((p : ℝ) - 2) ≤ 1 + 2 * (1 / ((p : ℝ) - 1)) := by linarith
        _ ≤ 1 + (p : ℝ) ^ (3 / 4 : ℝ) * (1 / ((p : ℝ) - 1)) := by
            nlinarith [one_div_pos.mpr hp1_pos]
    calc B2 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p),
            (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 3 ≤ p)
            exact div_nonneg (by linarith) (by linarith)) hpt
      _ ≤ ∏ p ∈ primesThrough n, (1 + (p : ℝ) ^ (3 / 4 : ℝ) * |localTerm n p|) :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hsub (fun p _ => by positivity) fun p _ _ =>
            le_add_of_nonneg_right (by positivity)
      _ ≤ C0 * (n : ℝ) ^ ε := hC0_bd n n hn
  -- Factor `B2 = B1 * ∏_{p ∈ S_hi} (p-1)/(p-2)` where `S_hi.card ≤ 5` (since `(P+1)^6 > P^6 ≥ n`)
  let S_hi := n.primeFactors.filter (fun p => 2 < p ∧ P < p)
  have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P)) S_hi :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : n.primeFactors.filter (fun p => 2 < p ∧ p ≤ P) ∪ S_hi =
      n.primeFactors.filter (fun p => 2 < p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, S_hi]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hle : p ≤ P
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  have hB2_eq : B2 = B1 * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    dsimp only [B1, B2]; rw [← Finset.prod_union hdisj, hunion]
  have hB1_nn : 0 ≤ B1 := Finset.prod_nonneg fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
    exact div_nonneg (by linarith) (by linarith)
  have hhi_ge1 : 1 ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    calc (1 : ℝ) = ∏ _p ∈ S_hi, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => by
            have : (3 : ℝ) ≤ (p : ℝ) := by
              exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
            exact (one_le_div (by linarith : (0 : ℝ) < (p : ℝ) - 2)).mpr (by linarith)
  have hB1_le_B2 : B1 ≤ B2 := by rw [hB2_eq]; nlinarith
  have hcard_hi : S_hi.card ≤ 5 := by
    by_contra hgt; push Not at hgt
    have hprod_ge : (P + 1) ^ S_hi.card ≤ ∏ p ∈ S_hi, p := by
      calc (P + 1) ^ S_hi.card = ∏ _p ∈ S_hi, (P + 1) := by simp
        _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => by
            have := (Finset.mem_filter.mp hp).2.2; omega
    have hprod_le_n : (∏ p ∈ S_hi, p) ≤ n :=
      Nat.le_of_dvd hn ((Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n))
    have h6 : (P + 1) ^ 6 ≤ (P + 1) ^ S_hi.card := Nat.pow_le_pow_right (by omega) hgt
    have hlt : P ^ 6 < (P + 1) ^ 6 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hhi_le : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ 1 + 32 / (P : ℝ) := by
    have hfac : ∀ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 1 + 2 / (P : ℝ) := by
      intro p hp
      have hpP : (P : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
      have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      rw [show ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) by field_simp [hp2.ne']; ring]
      have : 1 / ((p : ℝ) - 2) ≤ 2 / (P : ℝ) := by rw [div_le_div_iff₀ hp2 hP0]; linarith
      linarith
    have h1 : (∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (1 + 2 / (P : ℝ)) ^ S_hi.card := by
      calc _ ≤ ∏ _p ∈ S_hi, (1 + 2 / (P : ℝ)) :=
            Finset.prod_le_prod₀ (fun p hp => by
              have : (3 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (by have := (Finset.mem_filter.mp hp).2.1; omega : 3 ≤ p)
              exact div_nonneg (by linarith) (by linarith)) hfac
        _ = (1 + 2 / (P : ℝ)) ^ S_hi.card := by simp
    have h2 : (1 + 2 / (P : ℝ)) ^ S_hi.card ≤ (1 + 2 / (P : ℝ)) ^ 5 := by
      have h1le : (1 : ℝ) ≤ 1 + 2 / (P : ℝ) := by
        have h0 : (0 : ℝ) ≤ 2 / (P : ℝ) := by positivity
        linarith
      exact pow_le_pow_right₀ h1le hcard_hi
    have h3 : (1 + 2 / (P : ℝ)) ^ 5 ≤ 1 + 32 / (P : ℝ) := by
      -- Since `x = 2/P ≤ 1/8`, `(1 + x)^5 = 1 + 5x + 10x^2 + 10x^3 + 5x^4 + x^5 ≤ 1 + 16x = 1 + 32/P`
      set x := 2 / (P : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx8 : x ≤ 1 / 8 := by dsimp [x]; rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
      have hx2 : x ^ 2 ≤ x := by nlinarith
      have hx3 : x ^ 3 ≤ x := by nlinarith
      have hx4 : x ^ 4 ≤ x := by nlinarith
      have hx5 : x ^ 5 ≤ x := by nlinarith
      have hexp : (1 + x) ^ 5 = 1 + 5 * x + 10 * x ^ 2 + 10 * x ^ 3 + 5 * x ^ 4 + x ^ 5 := by ring
      have h32 : 32 / (P : ℝ) = 16 * x := by dsimp [x]; ring
      nlinarith
    exact h1.trans (h2.trans h3)
  -- Combine `2 * A1 * B1 - 2 * A2 * B2`
  have hA2_le1 : A2 ≤ 1 := by
    have hA1_le1 : A1 ≤ 1 := by
      calc A1 ≤ ∏ _p ∈ Finset.range (P + 1), (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun p _ => by
              unfold twinFactor; split_ifs with h
              · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
                have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
                  one_div_le_one_div_of_le (by norm_num) (by nlinarith)
                linarith
              · norm_num)
              (fun p _ => by
                unfold twinFactor; split_ifs
                · have h0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
                  linarith
                · exact le_rfl)
        _ = 1 := by simp
    linarith [hA_diff.1]
  have hA2_nn : 0 ≤ A2 := by linarith [twinConst_ge_half]
  rw [hfact]
  change |2 * A1 * B1 - 2 * A2 * B2| ≤ _
  have hsplit_diff : 2 * A1 * B1 - 2 * A2 * B2 = 2 * (A1 - A2) * B1 + 2 * A2 * (B1 - B2) := by ring
  rw [hsplit_diff]
  have hB_diff : |B1 - B2| ≤ B1 * (32 / (P : ℝ)) := by
    rw [hB2_eq, show B1 - B1 * ∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2) =
      -(B1 * ((∏ p ∈ S_hi, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - 1)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hB1_nn (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hB1_nn
  have hB1_bd : B1 ≤ C0 * (n : ℝ) ^ ε := hB1_le_B2.trans hB2_bd
  calc |2 * (A1 - A2) * B1 + 2 * A2 * (B1 - B2)|
      ≤ |2 * (A1 - A2) * B1| + |2 * A2 * (B1 - B2)| := abs_add_le _ _
    _ = 2 * (A1 - A2) * B1 + 2 * A2 * |B1 - B2| := by
        rw [abs_of_nonneg (by nlinarith [hA_diff.1, hB1_nn]), abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 2 * A2)]
    _ ≤ 2 * (2 / (P : ℝ)) * (C0 * (n : ℝ) ^ ε) + 2 * 1 * ((C0 * (n : ℝ) ^ ε) * (32 / (P : ℝ))) := by
        have h1 := mul_le_mul hA_diff.2 hB1_bd hB1_nn (by positivity)
        have h2 := mul_le_mul hA2_le1 (hB_diff.trans (mul_le_mul_of_nonneg_right hB1_bd (by positivity)))
          (abs_nonneg _) zero_le_one
        linarith
    _ = 68 * C0 * (n : ℝ) ^ ε / (P : ℝ) := by ring
    _ ≤ 200 * C0 * (n : ℝ) ^ ε / (P : ℝ) := by
        apply div_le_div_of_nonneg_right _ hP0.le
        have : 0 ≤ C0 * (n : ℝ) ^ ε := by positivity
        linarith

end

end KcTwoCoeff
