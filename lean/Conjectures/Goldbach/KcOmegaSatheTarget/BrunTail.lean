import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop118
import Conjectures.Goldbach.KcOmegaSatheTarget.Brun
import Conjectures.Goldbach.KcOmegaMertensSmooth.MertensB

/-! # The truncation level of Brun's sieve at `z = exp(L^ζ)` (KOT) -/

namespace KcSatheTarget

namespace Brun

open Finset

/-- the truncation level `R0 = ⌈C1 log log N⌉` -/
noncomputable def R0of (C1 : ℝ) (N : ℕ) : ℕ := Nat.ceil (C1 * Real.log (Real.log (N:ℝ)))

theorem brun_tail (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ f ∈ (Pz (zcut ζ N)).divisors.filter (fun f => f.primeFactors.card = R0of C1 N + 1),
          (1:ℝ) / (Nat.totient f : ℝ)) ≤ Real.log (N:ℝ) ^ (-A) ∧
      (((Pz (zcut ζ N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1)).card : ℝ)
          ≤ (N:ℝ) ^ δ ∧
      ∀ f ∈ (Pz (zcut ζ N)).divisors.filter (fun f => f.primeFactors.card ≤ R0of C1 N + 1),
          (f:ℝ) ≤ (N:ℝ) ^ δ := by
  obtain ⟨K, hK⟩ := Mertens.sum_prime_div_eq_log_log
  set C1 : ℝ := A + 20 with hC1
  set ε : ℝ := (1 - ζ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set K' : ℝ := |K|
  set B0 : ℝ := (C1 / ε + 2) / δ
  set Lbig : ℝ := max 1 (max (Real.exp (K' / (1 - ζ))) (B0 ^ (1 / ε)))
  refine ⟨C1, by positivity, Nat.ceil (Real.exp Lbig), fun N hN => ?_⟩
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le (Real.exp_pos Lbig) (le_trans (Nat.le_ceil _) (by exact_mod_cast hN))
  set L := Real.log (N:ℝ) with hLdef
  have hLbig : Lbig ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLbig
  have hL0 : 0 < L := by linarith
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  set z := zcut ζ N with hzdef
  have hzL : Real.log z = L ^ ζ := by rw [hzdef, zcut, Real.log_exp]
  have hLz1 : 1 ≤ L ^ ζ := Real.one_le_rpow hL1 hζ0.le
  have hz : Real.exp 1 ≤ z := by rw [hzdef, zcut]; exact Real.exp_le_exp.mpr hLz1
  have hz2 : (2:ℝ) ≤ z := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hz
  have hz1 : (1:ℝ) ≤ z := by linarith
  set n := R0of C1 N + 1 with hn
  have hnlow : C1 * Real.log L ≤ (n:ℝ) := by
    rw [hn]; push_cast
    have := Nat.le_ceil (C1 * Real.log L); unfold R0of; rw [← hLdef]; linarith
  have hnup : (n:ℝ) ≤ C1 * Real.log L + 2 := by
    rw [hn]; push_cast; unfold R0of; rw [← hLdef]
    have := Nat.ceil_lt_add_one (show 0 ≤ C1 * Real.log L by positivity); linarith
  -- the exponent bound `n L^ζ ≤ δ L`
  have hexp : (n:ℝ) * L ^ ζ ≤ δ * L := by
    have hlog : Real.log L ≤ L ^ ε / ε := Real.log_le_rpow_div hL0.le hε0
    have hLε1 : 1 ≤ L ^ ε := Real.one_le_rpow hL1 hε0.le
    have hB : B0 ≤ L ^ ε := by
      have h1 : B0 ^ (1 / ε) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLbig
      have hB0 : 0 ≤ B0 := by positivity
      calc B0 = (B0 ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hB0, one_div_mul_cancel hε0.ne', Real.rpow_one]
        _ ≤ L ^ ε := Real.rpow_le_rpow (by positivity) h1 hε0.le
    have h1 : (n:ℝ) ≤ (C1 / ε + 2) * L ^ ε := by
      have : C1 * Real.log L ≤ C1 * (L ^ ε / ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : C1 * (L ^ ε / ε) = C1 / ε * L ^ ε := by ring
      nlinarith
    have h3 : L ^ ε * L ^ ζ * L ^ ε = L := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, hε]; ring_nf; exact Real.rpow_one L
    have h4 : (C1 / ε + 2) ≤ δ * L ^ ε := by
      have : B0 * δ = C1 / ε + 2 := by
        show (C1 / ε + 2) / δ * δ = C1 / ε + 2
        field_simp
      nlinarith
    have hLz0 : 0 ≤ L ^ ζ := by positivity
    calc (n:ℝ) * L ^ ζ ≤ (C1 / ε + 2) * L ^ ε * L ^ ζ := mul_le_mul_of_nonneg_right h1 hLz0
      _ ≤ δ * L ^ ε * L ^ ε * L ^ ζ := by
          apply mul_le_mul_of_nonneg_right _ hLz0
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = δ * (L ^ ε * L ^ ζ * L ^ ε) := by ring
      _ = δ * L := by rw [h3]
  have hzn : z ^ n ≤ (N:ℝ) ^ δ := by
    rw [← Real.exp_log (show 0 < z by linarith), ← Real.exp_nat_mul, hzL,
      Real.rpow_def_of_pos hNpos]
    apply Real.exp_le_exp.mpr
    rw [← hLdef]; linarith
  have hmem : ∀ f ∈ (Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n), (f:ℝ) ≤ (N:ℝ) ^ δ := by
    intro f hf
    rw [Finset.mem_filter] at hf
    calc (f:ℝ) ≤ z ^ f.primeFactors.card := le_pow_of_mem_divisors_Pz hz1 hf.1
      _ ≤ z ^ n := pow_le_pow_right₀ hz1 hf.2
      _ ≤ _ := hzn
  refine ⟨?_, ?_, hmem⟩
  · -- the tail sum
    rw [sum_inv_totient_omega]
    set g : ℕ → ℝ := fun p => 1 / ((p:ℝ) - 1)
    set T0 := (Pz z).primeFactors
    have hprime : ∀ p ∈ T0, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
    have hg0 : ∀ p ∈ T0, 0 ≤ g p := by
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      show 0 ≤ 1 / ((p:ℝ) - 1); apply div_nonneg <;> linarith
    have hSw := Sw_le_pow g T0 hg0 n
    set S := ∑ p ∈ T0, g p
    have hS0 : 0 ≤ S := Finset.sum_nonneg hg0
    -- Mertens
    have hT0 : T0 = (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime := by
      show (Pz z).primeFactors = _
      rw [primeFactors_Pz]
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pos, by omega⟩, h2⟩
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨by omega, h2⟩
    have hS2 : S ≤ 2 * ∑ p ∈ (Finset.Ioc 0 (Nat.floor z)).filter Nat.Prime, (1:ℝ) / p := by
      rw [Finset.mul_sum, ← hT0]
      apply Finset.sum_le_sum
      intro p hp
      have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
      show 1 / ((p:ℝ) - 1) ≤ 2 * (1 / (p:ℝ))
      rw [div_le_iff₀ (by linarith)]
      field_simp
      linarith
    have hM := hK z hz2
    have hll : Real.log (Real.log z) = ζ * Real.log L := by
      rw [hzL, Real.log_rpow hL0]
    have hK' : K' ≤ (1 - ζ) * Real.log L := by
      have h1 : Real.exp (K' / (1 - ζ)) ≤ L :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLbig
      have h2 : K' / (1 - ζ) ≤ Real.log L := by
        rw [Real.le_log_iff_exp_le hL0]; exact h1
      rw [div_le_iff₀ (by linarith)] at h2; linarith
    have hKabs : K ≤ K' := le_abs_self K
    have hSL : S ≤ 2 * Real.log L := by
      have := (abs_le.mp hM).2
      rw [hll] at this
      nlinarith
    have hfact : (n:ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n :=
      Real.pow_div_factorial_le_exp (n:ℝ) (Nat.cast_nonneg n) n
    have hn0 : (0:ℝ) < n := by rw [hn]; positivity
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    have hratio : S * Real.exp 1 ≤ Real.exp (-1) * n := by
      have hem : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have hEE : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
        mul_le_mul he.le he.le he0.le (by norm_num)
      have h1 : 2 * (Real.exp 1 * Real.exp 1) ≤ C1 := by rw [hC1]; linarith
      have h2 : S * Real.exp 1 ≤ 2 * Real.log L * Real.exp 1 := mul_le_mul_of_nonneg_right hSL he0.le
      have h3 : 2 * Real.log L * Real.exp 1 * Real.exp 1 ≤ C1 * Real.log L := by
        have := mul_le_mul_of_nonneg_right h1 hlogL0
        linarith
      have hEi : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
      calc S * Real.exp 1 ≤ 2 * Real.log L * Real.exp 1 := h2
        _ = Real.exp (-1) * (2 * Real.log L * Real.exp 1 * Real.exp 1) := by
            linear_combination (-(2 * Real.log L * Real.exp 1)) * hem
        _ ≤ Real.exp (-1) * (C1 * Real.log L) := mul_le_mul_of_nonneg_left h3 hEi
        _ ≤ Real.exp (-1) * n := mul_le_mul_of_nonneg_left hnlow hEi
    have hbase : S * Real.exp 1 / n ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hn0]; linarith
    have hfac0 : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    calc Sw g n T0 ≤ S ^ n / (n.factorial : ℝ) := hSw
      _ = (S / n) ^ n * ((n:ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [div_pow]; field_simp
      _ ≤ (S / n) ^ n * Real.exp n :=
          mul_le_mul_of_nonneg_left hfact (pow_nonneg (div_nonneg hS0 hn0.le) n)
      _ = (S * Real.exp 1 / n) ^ n := by
          rw [mul_div_right_comm, mul_pow, ← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (-1) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = Real.exp (-(n:ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(C1 * Real.log L)) := Real.exp_le_exp.mpr (by linarith)
      _ = L ^ (-C1) := by
          rw [Real.rpow_def_of_pos hL0]; ring_nf
      _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hC1]; linarith)
  · -- the number of moduli
    have hsub : (Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n) ⊆
        Finset.Icc 1 (Nat.floor ((N:ℝ) ^ δ)) := by
      intro f hf
      have h1 := hmem f hf
      rw [Finset.mem_filter, Nat.mem_divisors] at hf
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_ne_zero (fun h => by rw [h] at hf; exact hf.1.2 (by simpa using hf.1.1)),
        Nat.le_floor h1⟩
    calc (((Pz z).divisors.filter (fun f => f.primeFactors.card ≤ n)).card : ℝ)
        ≤ ((Finset.Icc 1 (Nat.floor ((N:ℝ) ^ δ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ (N:ℝ) ^ δ := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          exact Nat.floor_le (by positivity)

end Brun

end KcSatheTarget
