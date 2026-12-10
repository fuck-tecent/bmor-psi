import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.A.Lem35

/-! Block H-A: Lemma 3.2 (common marks) of the fixed-shift paper (owner KSA). -/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShiftTII.HA

open KcShiftTII

lemma sum_inv_sq_Ioc_le (K : ℕ) (hK : 1 ≤ K) (M : ℕ) :
    ∑ n ∈ Finset.Ioc K M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have key : ∀ M, K ≤ M →
      ∑ n ∈ Finset.Ioc K M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hKM ih =>
      rw [Finset.sum_Ioc_succ_top hKM]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have h : (1 : ℝ) / (((M + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  by_cases hKM : K ≤ M
  · have := key M hKM
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- The number of pairs in `S` with a common prime factor, all prime factors exceeding `Q`. -/
lemma noncop_pairs_le (S : Finset ℕ) (Y : ℕ) (Q : ℝ) (hQ : 1 ≤ Q)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ 4 * Y)
    (hprime : ∀ a ∈ S, ∀ p, p.Prime → p ∣ a → Q < p) :
    (∑ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ)) ≤ 32 * (Y : ℝ) ^ 2 / Q := by
  classical
  set P := (Finset.Icc 1 (4 * Y)).filter (fun p : ℕ => p.Prime ∧ Q < (p : ℝ)) with hP
  have h1 : ∀ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ) ≤
      ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) := by
    intro a ha
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun b hb => ?_
    split_ifs with hnc
    · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · have hg1 : Nat.gcd a b ≠ 1 := hnc
      have hp : (Nat.gcd a b).minFac.Prime := Nat.minFac_prime hg1
      have hpg : (Nat.gcd a b).minFac ∣ Nat.gcd a b := Nat.minFac_dvd _
      have hpa : (Nat.gcd a b).minFac ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
      have hpb : (Nat.gcd a b).minFac ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
      have hpP : (Nat.gcd a b).minFac ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩, hp,
          hprime a ha _ hp hpa⟩
        exact le_trans (Nat.le_of_dvd (by have := (hS a ha).1; omega) hpa) (hS a ha).2
      have := Finset.single_le_sum (f := fun p => if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0)
        (fun i _ => by split_ifs <;> norm_num) hpP
      simp only [if_pos (And.intro hpa hpb)] at this
      simpa using this
  have h2 : ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) =
      ∑ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ^ 2 := by
    have e : ∀ a b p : ℕ, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) =
        (if p ∣ a then (1 : ℝ) else 0) * (if p ∣ b then (1 : ℝ) else 0) := by
      intro a b p; by_cases h1 : p ∣ a <;> by_cases h2 : p ∣ b <;> simp [h1, h2]
    simp only [e]
    have c1 : ∀ a, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a then (1 : ℝ) else 0) *
        (if p ∣ b then (1 : ℝ) else 0) = ∑ p ∈ P, ∑ b ∈ S, (if p ∣ a then (1 : ℝ) else 0) *
        (if p ∣ b then (1 : ℝ) else 0) := fun a => Finset.sum_comm
    simp only [c1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sq, Finset.sum_mul_sum]
  have h3 : ∀ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ≤ 4 * (Y : ℝ) / (p : ℝ) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : S.filter (fun a => p ∣ a) ⊆ (Finset.Ioc 0 (4 * Y)).filter (fun a => p ∣ a) := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(hS a ha'.1).1, (hS a ha'.1).2⟩, ha'.2⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
    have : (((4 * Y) / p : ℕ) : ℝ) ≤ ((4 * Y : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
    push_cast at this
    exact le_trans (by exact_mod_cast hc) this
  have hQ0 : 0 < Q := by linarith
  have hK1 : 1 ≤ ⌊Q⌋₊ := Nat.le_floor (by simpa using hQ)
  have hPsub : P ⊆ Finset.Ioc ⌊Q⌋₊ (4 * Y) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hQ0.le).mpr hp'.2.2, (Finset.mem_Icc.mp hp'.1).2⟩
  have h4 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 2 / Q := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPsub (fun _ _ _ => by positivity)) ?_
    refine le_trans (sum_inv_sq_Ioc_le _ hK1 _) ?_
    have hfl : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
    have hK1R : (1 : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hK1
    rw [div_le_div_iff₀ (by linarith) hQ0]
    linarith
  calc (∑ a ∈ S, ((S.filter (fun b => ¬ Nat.Coprime a b)).card : ℝ))
      ≤ ∑ a ∈ S, ∑ b ∈ S, ∑ p ∈ P, (if p ∣ a ∧ p ∣ b then (1 : ℝ) else 0) :=
        Finset.sum_le_sum h1
    _ = ∑ p ∈ P, (∑ a ∈ S, (if p ∣ a then (1 : ℝ) else 0)) ^ 2 := h2
    _ ≤ ∑ p ∈ P, (4 * (Y : ℝ) / (p : ℝ)) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => pow_le_pow_left₀ ?_ (h3 p hp) 2
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    _ = 16 * (Y : ℝ) ^ 2 * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_; ring
    _ ≤ 16 * (Y : ℝ) ^ 2 * (2 / Q) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 32 * (Y : ℝ) ^ 2 / Q := by ring

theorem lem32 : Lem32Stmt := by
  intro θ₂ ζ δ C E ζβ B₀ k hθ hθ2 hθζ hζ1 hδ hδ2 hC hE hB₀ hB₀E hk N hN
  obtain ⟨C₃₁, hC31, h31⟩ := tau_sq_prog
  refine ⟨1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k, by positivity, ?_⟩
  obtain ⟨x₀, hx₀3, hx₀⟩ := x_large (ζ := ζ) N hθ (by linarith) hθζ hk
  refine ⟨x₀, hx₀3, fun x hx => ?_⟩
  obtain ⟨hxpos, hL20, hLN, _, hLk⟩ := hx₀ x hx
  intro lam M₁ M₂ a b c₂ d₂ α β hD Y hY hne
  obtain ⟨hL1, hT3, hmn, hlogT, hAT, hmark, hα, hβ, hXx, _, _⟩ :=
    data_setup hB₀ hδ hxpos hL20 hLN hLk hD
  have hF := hD.1
  have hB0 : 0 < B₀ := by linarith
  set T := 4 * M₁ * M₂ with hT
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  set X : ℝ := (M₁ : ℝ) * (M₂ : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  -- the bound for one pair
  set Mp : ℝ := 32 * C₃₁ * (8 : ℝ) ^ k * X / (Y : ℝ) * L ^ (4 * C + 3) with hMp
  have hpair : ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y,
      QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b' ≤ Mp := by
    intro a' ha' b' hb'
    unfold QpairAbs
    have h4 := sum4_le (fun u l => 0 < (u : ℤ) - N ∧ (a' : ℤ) ∣ (u : ℤ) - N ∧
        (b' : ℤ) ∣ (l : ℤ) - N ∧ ((u : ℤ) - N) / (a' : ℤ) = ((l : ℤ) - N) / (b' : ℤ))
      (Finset.Ioc a b) (Finset.Ioc c₂ d₂) T hmn (fun m => ‖α m‖) (fun n => ‖β n‖) (L ^ C)
      (fun m => ⟨norm_nonneg _, hα m⟩) (fun n => ⟨norm_nonneg _, hβ n⟩)
    refine le_trans h4 ?_
    obtain ⟨⟨haY, _⟩, hasq, hacard, _⟩ := AY_facts hF hB0 hL1 ha'
    obtain ⟨⟨hbY, _⟩, hbsq, hbcard, _⟩ := AY_facts hF hB0 hL1 hb'
    have hp := pair_tau_bound32 hC31 h31 T hT3 a' b' k hasq hacard hbsq hbcard
      (hAT Y a' ha') (hAT Y b' hb') N
    rw [pow_C_four hLpos]
    have hLC : 0 ≤ L ^ (4 * C) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_left hp hLC) ?_
    have haYR : (Y : ℝ) ≤ a' := by exact_mod_cast haY
    have hbYR : (Y : ℝ) ≤ b' := by exact_mod_cast hbY
    have hinv : (1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2 ≤ 1 / (Y : ℝ) := by
      have h1 : 1 / (a' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) haYR
      have h2 : 1 / (b' : ℝ) ≤ 1 / (Y : ℝ) := one_div_le_one_div_of_le (by linarith) hbYR
      linarith
    have hlogT0 : 0 ≤ Real.log (T : ℝ) := by
      apply Real.log_nonneg; exact_mod_cast (show 1 ≤ T by omega)
    have hlog3 : Real.log (T : ℝ) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlogT0 hlogT 3
    have hTR : (T : ℝ) = 4 * X := by rw [hT, hX]; push_cast; ring
    have hL43 : L ^ (4 * C + 3) = L ^ (4 * C) * L ^ 3 := by
      rw [Real.rpow_add hLpos]; norm_num
    rw [hMp, hL43]
    calc L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * Real.log (T : ℝ) ^ 3 *
          ((1 / (a' : ℝ) + 1 / (b' : ℝ)) / 2))
        ≤ L ^ (4 * C) * (C₃₁ * 8 ^ k * (T : ℝ) * (2 * L) ^ 3 * (1 / (Y : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hLC
          apply mul_le_mul _ hinv (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = 32 * C₃₁ * 8 ^ k * X / (Y : ℝ) * (L ^ (4 * C) * L ^ 3) := by
          rw [hTR]; ring
  -- the number of pairs
  have hQ1 : 1 ≤ L ^ B₀ := Real.one_le_rpow hL1.le hB0.le
  have hcount := noncop_pairs_le (AY x N k lam Y) Y (L ^ B₀) hQ1
    (fun a' ha' => by
      have := (AY_facts hF hB0 hL1 ha').1
      exact ⟨le_trans hY this.1, this.2⟩)
    (fun a' ha' p hp hpa => (hmark Y a' p ha' hp hpa).1)
  have hMp0 : 0 ≤ Mp := by rw [hMp]; positivity
  have htot : (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
      (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := by
    calc (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b')
        ≤ ∑ a' ∈ AY x N k lam Y, ∑ _b' ∈ (AY x N k lam Y).filter
          (fun b' => ¬ Nat.Coprime a' b'), Mp := by
          refine Finset.sum_le_sum fun a' ha' => Finset.sum_le_sum fun b' hb' => ?_
          exact hpair a' ha' b' (Finset.mem_filter.mp hb').1
      _ = Mp * ∑ a' ∈ AY x N k lam Y,
          (((AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b')).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀) := mul_le_mul_of_nonneg_left hcount hMp0
  refine le_trans htot ?_
  -- the size of V
  have hlogL : 20 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]; exact hL20
  have h40 : 40 ≤ lam 1 := by nlinarith [hF.1]
  have hk5 : Real.exp (2 * lam k) ≤ 5 * x := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hLθ : 0 ≤ L ^ θ₂ := by positivity
    have h2 : 2 * lam k ≤ L := by nlinarith [hF.2.1]
    calc Real.exp (2 * lam k) ≤ Real.exp L := Real.exp_le_exp.mpr h2
      _ = x := Real.exp_log hxpos
      _ ≤ 5 * x := by linarith
  have hV := Vmass_lower (N := N) hF hB0 hL1 h40 hk5
  have hV2 : 1 ≤ (576 : ℝ) ^ k * Vmass x N k lam ^ 2 := by
    have h1 : (((1 : ℝ) / 24) ^ k) ^ 2 ≤ Vmass x N k lam ^ 2 :=
      pow_le_pow_left₀ (by positivity) hV 2
    have h2 : (576 : ℝ) ^ k * (((1 : ℝ) / 24) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    nlinarith [pow_pos (show (0 : ℝ) < 576 by norm_num) k]
  -- the powers of L
  have hLexp : L ^ (4 * C + 3) / L ^ B₀ ≤ L ^ (-E) := by
    rw [← Real.rpow_sub hLpos]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by linarith)
  have hLE0 : 0 ≤ L ^ (-E) := by positivity
  have hYpos : (0 : ℝ) < Y := by linarith
  calc Mp * (32 * (Y : ℝ) ^ 2 / L ^ B₀)
      = 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * (L ^ (4 * C + 3) / L ^ B₀) := by
        rw [hMp]; field_simp; ring
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) :=
        mul_le_mul_of_nonneg_left hLexp (by positivity)
    _ ≤ 1024 * C₃₁ * (8 : ℝ) ^ k * X * (Y : ℝ) * L ^ (-E) *
          ((576 : ℝ) ^ k * Vmass x N k lam ^ 2) :=
        le_mul_of_one_le_right (by positivity) hV2
    _ = 1024 * C₃₁ * (8 : ℝ) ^ k * (576 : ℝ) ^ k * Vmass x N k lam ^ 2 * X * (Y : ℝ) *
          L ^ (-E) := by ring

end KcShiftTII.HA
