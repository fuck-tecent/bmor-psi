import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcOmegaBetahatSumV2
import Conjectures.Goldbach.KcOmegaNestedWeightV2

namespace KcOmegaShiftEven

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

def zz (ζ : ℝ) (N : ℕ) : ℝ := Real.exp ((Real.log (N : ℝ)) ^ ζ)

def C2 : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

def Sval (N : ℕ) : ℝ :=
  2 * C2 * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Hval (j N : ℕ) : ℝ :=
  Sval N * (N : ℝ) * (Real.log (Real.log (N : ℝ))) ^ (j - 1) /
    (((Nat.factorial (j - 1)) : ℝ) * (Real.log (N : ℝ)) ^ 2)

def piJ (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card

def piJb (j N : ℕ) : ℕ :=
  ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card

def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

theorem C2_pos : 0 < C2 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 / ((p : ℝ) - 1) ^ 2 else 0
  have hf : Summable f := by
    have major := (Real.summable_one_div_nat_add_rpow (-1) 2).2 (by norm_num)
    refine Summable.of_nonneg_of_le (fun p => by dsimp [f]; split_ifs <;> positivity) (fun p => ?_) major
    simp only [Real.rpow_two, sq_abs, ← sub_eq_add_neg]
    dsimp [f]; split_ifs <;> first | exact le_rfl | positivity
  have hfac : ∀ p : ℕ, (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) = 1 + -f p := by
    intro p; dsimp [f]; split_ifs <;> ring
  have hpos : ∀ p : ℕ, 0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
    intro p; split_ifs with h
    · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
      have hsq : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    · norm_num
  unfold C2
  rw [← Real.rexp_tsum_eq_tprod hpos]
  · exact Real.exp_pos _
  · simpa only [hfac] using Real.summable_log_one_add_of_summable hf.neg


theorem rho_ge_one (d : ℕ) : 1 ≤ rho d := by
  unfold rho
  calc (1 : ℝ) = ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
        have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
        rw [one_le_div (by linarith)]; linarith


theorem mertens_second :
    ∃ (C M : ℝ), 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨C, ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant, hC, fun x hx => ?_⟩
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩
  rw [hset]; exact hM x hx

theorem card_primeFactors_le_two_log (N : ℕ) (hN : 0 < N) :
    (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have h3 : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast le_trans h1 h2
  have h4 : Real.log ((2 : ℝ) ^ N.primeFactors.card) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  have h5 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  nlinarith [mul_nonneg (Nat.cast_nonneg N.primeFactors.card) (sub_nonneg.mpr h5.le)]

theorem sum_inv_primes_interval_diff (C M : ℝ) (hC : 0 < C)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
        (Real.log (Real.log x) + M)| ≤ C / Real.log x)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |(∑ p ∈ (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ)), (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 2 * C / Real.log a := by
  have hb : 2 ≤ b := ha.trans hab
  have hLa : 0 < Real.log a := Real.log_pos (by linarith)
  have hLab : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  have hsplit : (Finset.Icc 1 ⌊b⌋₊).filter (fun p => Nat.Prime p ∧ a < (p : ℝ)) =
      ((Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime) \ ((Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp, hpa⟩
      refine ⟨⟨⟨h1, h2⟩, hp⟩, fun h => ?_⟩
      have : (p : ℝ) ≤ a := (Nat.le_floor_iff (by linarith)).mp h.1.2
      linarith
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hna⟩
      refine ⟨⟨h1, h2⟩, hp, ?_⟩
      by_contra hle; push Not at hle
      exact hna ⟨⟨h1, Nat.le_floor hle⟩, hp⟩
  have hsub : (Finset.Icc 1 ⌊a⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊b⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hab))
  rw [hsplit, Finset.sum_sdiff_eq_sub hsub]
  have h1 := hM b hb
  have h2 := hM a ha
  have hCb : C / Real.log b ≤ C / Real.log a := div_le_div_of_nonneg_left hC.le hLa hLab
  have h2C : 2 * C / Real.log a = C / Real.log a + C / Real.log a := by ring
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem sum_inv_divisors_gt (N : ℕ) (hN : 0 < N) {y : ℝ} (hy : 0 < y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N ∧ y < (p : ℝ)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (N : ℝ) / y := by
  have hsub : S ⊆ N.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2.1, hN.ne'⟩
  have h1 : ∀ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 1 / y := fun p hp =>
    one_div_le_one_div_of_le hy (hS p hp).2.2.le
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) * (1 / y) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul S (fun p => (1 : ℝ) / (p : ℝ)) (1 / y) h1
    _ ≤ (N.primeFactors.card : ℝ) * (1 / y) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    _ ≤ (2 * Real.log (N : ℝ)) * (1 / y) :=
        mul_le_mul_of_nonneg_right (card_primeFactors_le_two_log N hN) (by positivity)
    _ = 2 * Real.log (N : ℝ) / y := by ring

theorem sum_inv_sq_primes_le_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ 2 := by
  have hle : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h0 : 0 < (p : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  let M := S.sup id + 2
  have hsub : S ⊆ Finset.Icc 2 M := fun p hp =>
    Finset.mem_Icc.mpr ⟨(hS p hp).two_le, (Finset.le_sup (f := id) hp).trans (by omega)⟩
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ))
      ≤ ∑ p ∈ S, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hle
    _ ≤ ∑ p ∈ Finset.Icc 2 M, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
        have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have : (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 1) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
    _ = ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun p _ => p - 2) ?_ ?_ ?_ ?_
        · intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
        · intro p₁ hp₁ p₂ hp₂ h; rw [Finset.mem_Icc] at hp₁ hp₂; omega
        · intro k hk; rw [Finset.mem_range] at hk
          exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p hp; rw [Finset.mem_Icc] at hp
          have h1 : p - 2 + 1 = p - 1 := by omega
          have h2 : p - 2 + 2 = p := by omega
          rw [h1, h2]
    _ = 1 - (1 : ℝ) / ((M : ℕ) : ℝ) := by
        have htel := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (M - 1)
        have hM1 : M - 1 + 1 = M := by omega
        have hcongr : ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range (M - 1), ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / (((k + 1) + 1 : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun _ _ => rfl
        rw [hcongr, htel, hM1]; norm_num
    _ ≤ 2 := by
        have hM0 : 0 ≤ (1 : ℝ) / ((M : ℕ) : ℝ) := by positivity
        linarith

theorem sum_inv_prime_excess_le_six (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 6 := by
  have hle : ∀ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2)) ≤ 3 * ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).2
    rw [mul_one_div, div_le_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  calc ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 2))
      ≤ ∑ p ∈ S, 3 * ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) := Finset.sum_le_sum hle
    _ = 3 * ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 3 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_primes_le_two S fun p hp => (hS p hp).1) (by norm_num)
    _ = 6 := by norm_num


def gamma (k : ℕ) : ℝ :=
  if 7 ≤ k then ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) else 0

def phiRec (n : ℕ) : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
    (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
      (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) n

def betaHat (n : ℕ) : ℝ := 1 - phiRec n n

theorem gamma_nonneg (k : ℕ) : 0 ≤ gamma k := by
  unfold gamma; split_ifs with h
  · have h7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem gamma_lt_half (k : ℕ) : gamma k < 1 / 2 := by
  unfold gamma; split_ifs with h
  · have : (7 : ℝ) ≤ k := by exact_mod_cast h
    rw [div_lt_iff₀ (by linarith)]; linarith
  · norm_num

theorem gamma_mono {a b : ℕ} (hab : a ≤ b) : gamma a ≤ gamma b := by
  unfold gamma; split_ifs with ha hb hb
  · have ha' : (7 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · omega
  · have hb' : (7 : ℝ) ≤ b := by exact_mod_cast hb
    exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

theorem betaHat_eq_zero_of_le_six {n : ℕ} (hn : n ≤ 6) : betaHat n = 0 := by
  unfold betaHat phiRec
  suffices h : ∀ t : ℕ, t ≤ n →
      (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
        (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
          (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) t) t = 1 by
    rw [h n le_rfl, sub_self]
  intro t ht
  induction t with
  | zero => rfl
  | succ t _ =>
    change (if t + 1 ≤ t then _ else 1 - ∑ i ∈ Finset.Icc 1 (t + 1), _) = 1
    rw [ite_eq_right (by omega)]
    have hsum0 : ∑ i ∈ Finset.Icc 1 (t + 1),
        (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i *
          (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
            (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t + 1),
              (Nat.choose (t + 1) i : ℝ) * (gamma (n - (t + 1) + i)) ^ i * phi (t + 1 - i)) t) (t + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_Icc.mp hi
      have harg : n - (t + 1) + i ≤ 6 := by omega
      have hg0 : gamma (n - (t + 1) + i) = 0 := by unfold gamma; rw [ite_eq_right (by omega)]
      rw [hg0, zero_pow (by omega), mul_zero, zero_mul]
    rw [hsum0, sub_zero]

/-- Multinomial coefficient weight for occupancy vector `v : Fin r → ℕ` with `∑ v ≤ r`. -/
def multinomTerm (r : ℕ) (w : Fin r → ℝ) (wout : ℝ) (v : Fin r → ℕ) : ℝ :=
  ((Nat.factorial r : ℝ) / ((∏ i : Fin r, (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin r, v i) : ℝ))) *
    (∏ i : Fin r, (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin r, v i)

/-- Bad-occupancy predicate: `∑ v ≤ r` and for every `K' ∈ [1, r]`, `∑_{i < K'} v i < K'`. -/
def isBadOcc (r : ℕ) (v : Fin r → ℕ) : Prop :=
  (∑ i : Fin r, v i) ≤ r ∧
    ∀ K' ∈ Finset.Icc 1 r, ∑ i ∈ Finset.univ.filter (fun i : Fin r => (i : ℕ) < K'), v i < K'

/-- Multinomial probability of bad occupancy under threshold function `θ : ℕ → ℝ` (with `θ 0 = 0`). -/
def multinomBad (r : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v
    else 0

/-- Multinomial probability of good occupancy (`∑ v ≤ r` and `¬ isBadOcc r v`). -/
def multinomGood (r : ℕ) (θ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
    if (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v then
      multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v
    else 0

theorem one_sub_betaHat_eq_multinomBad {r : ℕ} (hr : 7 ≤ r) :
    1 - betaHat r = multinomBad r gamma := by
  have h := Conjectures.Goldbach.KcOmegaBetahatSumV2 r hr 0 (Nat.zero_le r)
  simp only [Nat.sub_zero, zero_add] at h
  unfold betaHat phiRec multinomBad multinomTerm isBadOcc gamma
  rw [sub_sub_cancel, h]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> [skip; rfl]
  have hprod : (∏ x : Fin r,
      ((if 7 ≤ 1 + (x : ℕ) then (((1 + (x : ℕ) : ℕ) : ℝ) - 6) / (2 * ((1 + (x : ℕ) : ℕ) : ℝ) + 4) else 0) -
        if 7 ≤ (x : ℕ) then (((x : ℕ) : ℝ) - 6) / (2 * ((x : ℕ) : ℝ) + 4) else 0) ^ v x) =
    ∏ x : Fin r,
      ((if 7 ≤ (x : ℕ) + 1 then ((((x : ℕ) + 1 : ℕ) : ℝ) - 6) / (2 * (((x : ℕ) + 1 : ℕ) : ℝ) + 4) else 0) -
        if 7 ≤ (x : ℕ) then (((x : ℕ) : ℝ) - 6) / (2 * ((x : ℕ) : ℝ) + 4) else 0) ^ v x := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.add_comm 1 (i : ℕ)]
  rw [hprod]

/-- General multinomial identity by induction on the number of buckets `m`. -/
theorem sum_multinom_general (m : ℕ) : ∀ (r : ℕ) (w : Fin m → ℝ) (wout : ℝ),
    ∑ v ∈ (Fintype.piFinset (fun _ : Fin m => Finset.range (r + 1))).filter (fun v => (∑ i : Fin m, v i) ≤ r),
      ((Nat.factorial r : ℝ) / ((∏ i : Fin m, (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin m, v i) : ℝ))) *
        (∏ i : Fin m, (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin m, v i) =
    (∑ i : Fin m, w i + wout) ^ r := by
  induction m with
  | zero =>
    intro r w wout
    have hcard : ((Fintype.piFinset (fun _ : Fin 0 => Finset.range (r + 1))).filter
        (fun v => (∑ i : Fin 0, v i) ≤ r)) = {Fin.elim0} := by
      ext v; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · rintro rfl; exact ⟨fun i => Fin.elim0 i, by rw [Fin.sum_univ_zero]; exact Nat.zero_le r⟩
    rw [hcard, Finset.sum_singleton]
    have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero, Fin.prod_univ_zero, Fin.prod_univ_zero,
      Nat.sub_zero, one_mul, div_self hf, one_mul, one_mul, zero_add]
  | succ m ih =>
    intro r w wout
    let w' : Fin m → ℝ := fun i => w i.castSucc
    let wl : ℝ := w (Fin.last m)
    have hsplit_sum : ∑ i : Fin (m + 1), w i + wout = ∑ i : Fin m, w' i + (wl + wout) := by
      rw [Fin.sum_univ_castSucc]; ring
    rw [hsplit_sum, ← ih r w' (wl + wout)]
    let S_m := (Fintype.piFinset (fun _ : Fin m => Finset.range (r + 1))).filter (fun v => (∑ i : Fin m, v i) ≤ r)
    let S_m1 := (Fintype.piFinset (fun _ : Fin (m + 1) => Finset.range (r + 1))).filter (fun v => (∑ i : Fin (m + 1), v i) ≤ r)
    change ∑ v ∈ S_m1, _ = ∑ u ∈ S_m, _
    have hmap : ∀ v ∈ S_m1, (fun i : Fin m => v i.castSucc) ∈ S_m := by
      intro v hv
      obtain ⟨hpi, hle⟩ := Finset.mem_filter.mp hv
      rw [Fin.sum_univ_castSucc] at hle
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hpi i.castSucc, by dsimp only; omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hupi, hule⟩ := Finset.mem_filter.mp hu
    let R := r - ∑ i : Fin m, u i
    have hbij : ∑ v ∈ S_m1.filter (fun v => (fun i : Fin m => v i.castSucc) = u),
        ((Nat.factorial r : ℝ) / ((∏ i : Fin (m + 1), (Nat.factorial (v i) : ℝ)) * (Nat.factorial (r - ∑ i : Fin (m + 1), v i) : ℝ))) *
          (∏ i : Fin (m + 1), (w i) ^ (v i)) * wout ^ (r - ∑ i : Fin (m + 1), v i) =
      ∑ a ∈ Finset.range (R + 1),
        ((Nat.factorial r : ℝ) / (((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial a : ℝ)) * (Nat.factorial (R - a) : ℝ))) *
          ((∏ i : Fin m, (w' i) ^ (u i)) * wl ^ a) * wout ^ (R - a) := by
      refine Finset.sum_bij (fun v _ => v (Fin.last m)) ?_ ?_ ?_ ?_
      · intro v hv
        obtain ⟨hv1, hveq⟩ := Finset.mem_filter.mp hv
        have hle := (Finset.mem_filter.mp hv1).2
        rw [Fin.sum_univ_castSucc] at hle
        have hsu : ∑ i : Fin m, v i.castSucc = ∑ i : Fin m, u i := by
          refine Finset.sum_congr rfl fun i _ => congrFun hveq i
        rw [Finset.mem_range]; omega
      · intro v₁ hv₁ v₂ hv₂ hlast
        have h1 := (Finset.mem_filter.mp hv₁).2
        have h2 := (Finset.mem_filter.mp hv₂).2
        ext i; refine Fin.lastCases hlast (fun j => ?_) i
        exact (congrFun h1 j).trans (congrFun h2 j).symm
      · intro a ha
        have haR : a ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        let v : Fin (m + 1) → ℕ := Fin.snoc u a
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩, ?_⟩, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [v, Fin.snoc_last, Finset.mem_range]; omega
          · simp only [v, Fin.snoc_castSucc]; exact Fintype.mem_piFinset.mp hupi j
        · rw [Fin.sum_univ_castSucc]; simp only [v, Fin.snoc_castSucc, Fin.snoc_last]; omega
        · ext j; simp [v]
        · simp [v]
      · intro v hv
        have hveq := (Finset.mem_filter.mp hv).2
        have hsu : ∑ i : Fin (m + 1), v i = ∑ i : Fin m, u i + v (Fin.last m) := by
          rw [Fin.sum_univ_castSucc]; congr 1
          exact Finset.sum_congr rfl fun i _ => congrFun hveq i
        have hpf1 : ∏ i : Fin (m + 1), (Nat.factorial (v i) : ℝ) =
            (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial (v (Fin.last m)) : ℝ) := by
          rw [Fin.prod_univ_castSucc]; congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [congrFun hveq i]
        have hpf2 : ∏ i : Fin (m + 1), (w i) ^ (v i) = (∏ i : Fin m, (w' i) ^ (u i)) * wl ^ (v (Fin.last m)) := by
          rw [Fin.prod_univ_castSucc]; congr 1
          exact Finset.prod_congr rfl fun i _ => by rw [congrFun hveq i]
        have hsub : r - ∑ i : Fin (m + 1), v i = R - v (Fin.last m) := by rw [hsu]; dsimp [R]; omega
        rw [hpf1, hpf2, hsub]
    rw [hbij]
    have hbin : (wl + wout) ^ R = ∑ a ∈ Finset.range (R + 1),
        ((Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ))) * wl ^ a * wout ^ (R - a) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haR : a ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hch : (Nat.choose R a : ℝ) = (Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ)) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial haR
        have hden : (0 : ℝ) < (Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ) := by positivity
        rw [eq_div_iff hden.ne', ← mul_assoc]; exact_mod_cast hnat
      rw [hch]; ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hR0 : (Nat.factorial R : ℝ) ≠ 0 := by positivity
    have hU0 : (∏ i : Fin m, (Nat.factorial (u i) : ℝ)) ≠ 0 := by positivity
    have ha0 : (Nat.factorial a : ℝ) ≠ 0 := by positivity
    have hra0 : (Nat.factorial (R - a) : ℝ) ≠ 0 := by positivity
    change ((Nat.factorial r : ℝ) / (((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial a : ℝ)) *
        (Nat.factorial (R - a) : ℝ))) * ((∏ i : Fin m, (w' i) ^ (u i)) * wl ^ a) * wout ^ (R - a) =
      (Nat.factorial r : ℝ) / ((∏ i : Fin m, (Nat.factorial (u i) : ℝ)) * (Nat.factorial R : ℝ)) *
        (∏ i : Fin m, (w' i) ^ (u i)) *
        ((Nat.factorial R : ℝ) / ((Nat.factorial a : ℝ) * (Nat.factorial (R - a) : ℝ)) * wl ^ a * wout ^ (R - a))
    field_simp [hR0, hU0, ha0, hra0]

theorem sum_multinomTerm_eq_pow (r : ℕ) (w : Fin r → ℝ) (wout : ℝ) :
    ∑ v ∈ (Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1))).filter (fun v => (∑ i : Fin r, v i) ≤ r),
      multinomTerm r w wout v = (∑ i : Fin r, w i + wout) ^ r :=
  sum_multinom_general r r w wout

theorem multinomBad_add_multinomGood (r : ℕ) (θ : ℕ → ℝ) (h0 : θ 0 = 0) :
    multinomBad r θ + multinomGood r θ = 1 := by
  unfold multinomBad multinomGood
  rw [← Finset.sum_add_distrib]
  have h1 : ∀ v ∈ Fintype.piFinset (fun _ : Fin r => Finset.range (r + 1)),
      (if isBadOcc r v then multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0) +
      (if (∑ i : Fin r, v i) ≤ r ∧ ¬ isBadOcc r v then
        multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0) =
      if (∑ i : Fin r, v i) ≤ r then multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v else 0 := by
    intro v _
    by_cases hbad : isBadOcc r v
    · rw [ite_eq_left hbad, ite_eq_right (fun h => h.2 hbad), ite_eq_left hbad.1, add_zero]
    · by_cases hle : (∑ i : Fin r, v i) ≤ r
      · rw [ite_eq_right hbad, ite_eq_left ⟨hle, hbad⟩, ite_eq_left hle, zero_add]
      · rw [ite_eq_right hbad, ite_eq_right (fun h => hle h.1), ite_eq_right hle, add_zero]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, sum_multinomTerm_eq_pow]
  have htel : ∑ i : Fin r, (θ ((i : ℕ) + 1) - θ (i : ℕ)) = θ r - θ 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => θ (k + 1) - θ k) r]
    exact Finset.sum_range_sub θ r
  rw [htel, h0, sub_zero, add_sub_cancel, one_pow]

/-- Perturbed threshold `θ_δ k = gamma k - δ` for `k ≥ 7` and `0` for `k ≤ 6`. -/
def thetaPert (δ : ℝ) (k : ℕ) : ℝ :=
  if 7 ≤ k then gamma k - δ else 0

private theorem continuous_finset_sum_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_thetaPert (k : ℕ) : Continuous (fun δ : ℝ => thetaPert δ k) := by
  unfold thetaPert
  by_cases h : 7 ≤ k
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; exact continuous_const

theorem exists_perturbed_theta {r : ℕ} (hr : 7 ≤ r) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 36 ∧
      |multinomBad r (thetaPert δ) - (1 - betaHat r)| ≤ τ := by
  have hcont : Continuous (fun δ : ℝ => multinomBad r (thetaPert δ)) := by
    unfold multinomBad multinomTerm
    refine continuous_finset_sum_loc _ _ fun v _ => ?_
    by_cases h : isBadOcc r v
    · simp only [ite_eq_left h]
      refine Continuous.mul (Continuous.mul continuous_const ?_) ?_
      · refine continuous_finset_prod_loc (Finset.univ : Finset (Fin r))
          (fun (i : Fin r) (δ : ℝ) => (thetaPert δ ((i : ℕ) + 1) - thetaPert δ (i : ℕ)) ^ v i) fun i _ => ?_
        exact ((continuous_thetaPert _).sub (continuous_thetaPert _)).pow _
      · exact (continuous_const.sub (continuous_thetaPert r)).pow _
    · simp only [ite_eq_right h]; exact continuous_const
  have h0 : thetaPert 0 = gamma := by
    funext k; unfold thetaPert gamma; split_ifs <;> ring
  have hval : multinomBad r (thetaPert 0) = 1 - betaHat r := by
    rw [h0, one_sub_betaHat_eq_multinomBad hr]
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt τ hτ
  let δ := min (η / 2) (1 / 72)
  refine ⟨δ, lt_min (by positivity) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  have hdist : dist δ 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hb := hball hdist
  rw [Real.dist_eq, hval] at hb
  exact hb.le

/-! ### 5. Elementary `powersetCard` product bounds and bucket occupancy decomposition -/

theorem powersetCard_prod_le {α : Type*} [DecidableEq α] (B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) (m : ℕ) :
    ∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x ≤ (∑ x ∈ B, f x) ^ m / (Nat.factorial m : ℝ) := by
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [le_div_iff₀ hm_pos]
  let injSet := (Fintype.piFinset (fun _ : Fin m => B)).filter (fun g : Fin m → α => Function.Injective g)
  have hfiber : (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) * (Nat.factorial m : ℝ) =
      ∑ g ∈ injSet, ∏ i : Fin m, f (g i) := by
    have hmap : ∀ g ∈ injSet, Finset.univ.image g ∈ B.powersetCard m := by
      intro g hg
      obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ g ∈ injSet.filter (fun g => Finset.univ.image g = S),
        ∏ i : Fin m, f (g i) = ∏ x ∈ S, f x := by
      intro g hg
      obtain ⟨hgi, hge⟩ := Finset.mem_filter.mp hg
      rw [← hge, Finset.prod_image fun i _ j _ h => (Finset.mem_filter.mp hgi).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    -- Cardinality of bijections `Fin m ≃ S` equals `m!`
    have heq_card : (injSet.filter (fun g => Finset.univ.image g = S)).card = Fintype.card (Fin m ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg =>
        Equiv.ofBijective (fun i => ⟨g i, by rw [← (Finset.mem_filter.mp hg).2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
          ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rw [← (Finset.mem_filter.mp hg).2] at hx
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
             exact ⟨i, Subtype.ext hi⟩⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ h; ext i; exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2,
          fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        · ext i; rfl
    rw [heq_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  rw [hfiber]
  calc ∑ g ∈ injSet, ∏ i : Fin m, f (g i)
      ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin m => B), ∏ i : Fin m, f (g i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun g hg _ =>
          Finset.prod_nonneg fun i _ => hf (g i) (Fintype.mem_piFinset.mp hg i)
    _ = (∑ x ∈ B, f x) ^ m := by
        rw [← Finset.prod_univ_sum (fun _ : Fin m => B) (fun _ x => f x), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]

theorem powersetCard_prod_ge {α : Type*} [DecidableEq α] (B : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ B, 0 ≤ f x) (m : ℕ) :
    (∑ x ∈ B, f x) ^ m / (Nat.factorial m : ℝ) -
        ((m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) / (Nat.factorial m : ℝ) ≤
      ∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x := by
  have hm_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
  rw [← sub_div, div_le_iff₀ hm_pos]
  let P := Fintype.piFinset (fun _ : Fin m => B)
  let injSet := P.filter (fun g : Fin m → α => Function.Injective g)
  let nonInj := P.filter (fun g : Fin m → α => ¬ Function.Injective g)
  have hfiber : (∑ S ∈ B.powersetCard m, ∏ x ∈ S, f x) * (Nat.factorial m : ℝ) =
      ∑ g ∈ injSet, ∏ i : Fin m, f (g i) := by
    have hmap : ∀ g ∈ injSet, Finset.univ.image g ∈ B.powersetCard m := by
      intro g hg; obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Fintype.mem_piFinset.mp hpi i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    obtain ⟨hSB, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ g ∈ injSet.filter (fun g => Finset.univ.image g = S), ∏ i : Fin m, f (g i) = ∏ x ∈ S, f x := by
      intro g hg; obtain ⟨hgi, hge⟩ := Finset.mem_filter.mp hg
      rw [← hge, Finset.prod_image fun i _ j _ h => (Finset.mem_filter.mp hgi).2 h]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have heq_card : (injSet.filter (fun g => Finset.univ.image g = S)).card = Fintype.card (Fin m ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun g hg =>
        Equiv.ofBijective (fun i => ⟨g i, by rw [← (Finset.mem_filter.mp hg).2]; exact Finset.mem_image_of_mem g (Finset.mem_univ i)⟩)
          ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2 (congrArg Subtype.val h),
           fun ⟨x, hx⟩ => by
             rw [← (Finset.mem_filter.mp hg).2] at hx
             obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx; exact ⟨i, Subtype.ext hi⟩⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro g₁ _ g₂ _ h; ext i; exact congrArg Subtype.val (Equiv.congr_fun h i)
      · intro e _
        refine ⟨fun i => (e i).1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => hSB (e i).2,
          fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩, ?_⟩
        · ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
        · ext i; rfl
    rw [heq_card, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])), Fintype.card_fin]
  have htot : (∑ x ∈ B, f x) ^ m = ∑ g ∈ injSet, ∏ i : Fin m, f (g i) + ∑ g ∈ nonInj, ∏ i : Fin m, f (g i) := by
    have hpow : (∑ x ∈ B, f x) ^ m = ∑ g ∈ P, ∏ i : Fin m, f (g i) := by
      symm
      rw [← Finset.prod_univ_sum (fun _ : Fin m => B) (fun _ x => f x), Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hpow]
    exact (Finset.sum_filter_add_sum_filter_not P (fun g => Function.Injective g) _).symm
  rw [hfiber, htot]
  suffices hni : ∑ g ∈ nonInj, ∏ i : Fin m, f (g i) ≤ (m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) by
    linarith
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hemp : nonInj = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun g _ hnot => hnot fun i j _ => ?_
      ext; omega
    rw [hemp, Finset.sum_empty]
    have h1 : 0 ≤ ∑ x ∈ B, (f x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have h2 : 0 ≤ ∑ x ∈ B, f x := Finset.sum_nonneg hf
    positivity
  · let pairs := (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)
    have hcov : nonInj ⊆ pairs.biUnion (fun ij => P.filter (fun g => g ij.1 = g ij.2)) := by
      intro g hg
      obtain ⟨hgP, hnot⟩ := Finset.mem_filter.mp hg
      unfold Function.Injective at hnot; push Not at hnot
      obtain ⟨i, j, hij, hne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hgP, hij⟩⟩
    have hper : ∀ ij ∈ pairs, ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) =
        (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) := by
      intro ij hij
      have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
      let rest : Finset (Fin m) := Finset.univ.erase ij.1 |>.erase ij.2
      have hrcard : rest.card = m - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      -- Biject `P.filter (g ij.1 = g ij.2)` with `B × (rest → B)` via `g ↦ (g ij.1, fun k : rest => g k)`
      have hprod_eq : ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) =
          ∑ x ∈ B, ∑ h ∈ Fintype.piFinset (fun _ : rest => B), (f x) ^ 2 * ∏ k : rest, f (h k) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun g _ => (g ij.1, fun k : rest => g k.1)) ?_ ?_ ?_ ?_
        · intro g hg
          have hgP := (Finset.mem_filter.mp hg).1
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hgP ij.1,
            Fintype.mem_piFinset.mpr fun k => Fintype.mem_piFinset.mp hgP k.1⟩
        · intro g₁ hg₁ g₂ hg₂ heq
          have h1 := (Finset.mem_filter.mp hg₁).2
          have h2 := (Finset.mem_filter.mp hg₂).2
          have hfst : g₁ ij.1 = g₂ ij.1 := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          ext k
          by_cases hk1 : k = ij.1
          · rw [hk1, hfst]
          · by_cases hk2 : k = ij.2
            · rw [hk2, ← h1, ← h2, hfst]
            · have hkr : k ∈ rest := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩
              exact congrFun hsnd ⟨k, hkr⟩
        · intro xh hxh
          obtain ⟨hxB, hhP⟩ := Finset.mem_product.mp hxh
          let g : Fin m → α := fun k => if hk : k ∈ rest then xh.2 ⟨k, hk⟩ else xh.1
          have hg1 : g ij.1 = xh.1 := dite_eq_right (by simp [rest])
          have hg2 : g ij.2 = xh.1 := dite_eq_right (by simp [rest])
          refine ⟨g, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, hg1.trans hg2.symm⟩, ?_⟩
          · dsimp only [g]; split_ifs with hk
            · exact Fintype.mem_piFinset.mp hhP ⟨k, hk⟩
            · exact hxB
          · exact Prod.ext hg1 (funext fun k => dite_eq_left k.2)
        · intro g hg
          have heq := (Finset.mem_filter.mp hg).2
          have hsplit : (Finset.univ : Finset (Fin m)) = insert ij.2 (insert ij.1 rest) := by
            ext k; simp only [rest, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true, true_iff]; tauto
          have hnot2 : ij.2 ∉ insert ij.1 rest := by simp [rest, hne.symm]
          have hnot1 : ij.1 ∉ rest := by simp [rest]
          rw [hsplit, Finset.prod_insert hnot2, Finset.prod_insert hnot1, ← heq, ← Finset.prod_coe_sort rest]
          ring
      rw [hprod_eq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      congr 1
      rw [← Finset.prod_univ_sum (fun _ : rest => B) (fun _ x => f x), Finset.prod_const,
        Finset.card_univ, Fintype.card_coe, hrcard]
    have hbiUnion_le : ∀ (s : Finset (Fin m × Fin m)) (t : Fin m × Fin m → Finset (Fin m → α))
        (F : (Fin m → α) → ℝ), (∀ ij ∈ s, ∀ g ∈ t ij, 0 ≤ F g) →
        ∑ g ∈ s.biUnion t, F g ≤ ∑ ij ∈ s, ∑ g ∈ t ij, F g := by
      intro s t F hF
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h1 : ∑ g ∈ t a ∪ u.biUnion t, F g ≤ ∑ g ∈ t a, F g + ∑ g ∈ u.biUnion t, F g := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := F)
          have hnn : 0 ≤ ∑ g ∈ t a ∩ u.biUnion t, F g :=
            Finset.sum_nonneg fun g hg => hF a (Finset.mem_insert_self a u) g (Finset.mem_inter.mp hg).1
          linarith
        have h2 := ih fun ij hij => hF ij (Finset.mem_insert_of_mem hij)
        linarith
    calc ∑ g ∈ nonInj, ∏ k : Fin m, f (g k)
        ≤ ∑ g ∈ pairs.biUnion (fun ij => P.filter (fun g => g ij.1 = g ij.2)), ∏ k : Fin m, f (g k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun g hg _ => by
            obtain ⟨ij, _, hij⟩ := Finset.mem_biUnion.mp hg
            exact Finset.prod_nonneg fun k _ => hf (g k) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hij).1 k)
      _ ≤ ∑ ij ∈ pairs, ∑ g ∈ P.filter (fun g => g ij.1 = g ij.2), ∏ k : Fin m, f (g k) :=
          hbiUnion_le pairs _ _ fun ij _ g hg =>
            Finset.prod_nonneg fun k _ => hf (g k) (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hg).1 k)
      _ = (pairs.card : ℝ) * ((∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) := by
          rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 * ((∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2)) := by
          have hpc : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
            have h1 : pairs.card ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
            simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
            have : (pairs.card : ℝ) ≤ (m : ℝ) * (m : ℝ) := by exact_mod_cast h1
            linarith [sq (m : ℝ)]
          have hnn : 0 ≤ (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) :=
            mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (Finset.sum_nonneg hf) _)
          exact mul_le_mul_of_nonneg_right hpc hnn
      _ = (m : ℝ) ^ 2 * (∑ x ∈ B, (f x) ^ 2) * (∑ x ∈ B, f x) ^ (m - 2) := by ring

/-- Exact occupancy decomposition of `powersetCard r U` over `r` disjoint buckets `U_i ⊆ U`
    and the complement `U_out = U \ ⋃ i, U_i`. -/
theorem powersetCard_bucket_decomp {α : Type*} [DecidableEq α] (r : ℕ) (U : Finset α)
    (B : Fin r → Finset α) (hsub : ∀ i, B i ⊆ U)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j))
    (f : α → ℝ) (v : Fin r → ℕ) (hv : (∑ i : Fin r, v i) ≤ r) :
    let Bout := U \ Finset.univ.biUnion B
    (∑ S ∈ (U.powersetCard r).filter (fun S => ∀ i : Fin r, (S ∩ B i).card = v i), ∏ x ∈ S, f x) =
      (∏ i : Fin r, ∑ T ∈ (B i).powersetCard (v i), ∏ x ∈ T, f x) *
        (∑ Tout ∈ Bout.powersetCard (r - ∑ i : Fin r, v i), ∏ x ∈ Tout, f x) := by
  intro Bout
  rw [Finset.prod_univ_sum (fun i : Fin r => (B i).powersetCard (v i)) (fun _ T => ∏ x ∈ T, f x),
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hdisj_out : ∀ i : Fin r, Disjoint (B i) Bout := fun i =>
    Finset.disjoint_left.mpr fun x hx hxo => (Finset.mem_sdiff.mp hxo).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
  refine Finset.sum_bij (fun S _ => (fun i : Fin r => S ∩ B i, S ∩ Bout)) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSU, hSlen⟩ := Finset.mem_powersetCard.mp hSp
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSc i⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, ?_⟩⟩
    have hpart : S = (Finset.univ.biUnion fun i => S ∩ B i) ∪ (S ∩ Bout) := by
      ext x; simp only [Bout, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (Finset.univ.biUnion fun i => S ∩ B i) (S ∩ Bout) :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hxo).2
    have hd2 : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B i) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard := congrArg Finset.card hpart
    rw [hSlen, Finset.card_union_of_disjoint hd1, Finset.card_biUnion hd2] at hcard
    simp only [hSc] at hcard; dsimp only; omega
  · intro S₁ hS₁ S₂ hS₂ heq
    have hS₁U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₁).1).1
    have hS₂U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₂).1).1
    have h1 : (fun i : Fin r => S₁ ∩ B i) = (fun i : Fin r => S₂ ∩ B i) := congrArg Prod.fst heq
    have h2 : S₁ ∩ Bout = S₂ ∩ Bout := congrArg Prod.snd heq
    ext x
    have hmem : ∀ S : Finset α, S ⊆ U → (x ∈ S ↔ (∃ i, x ∈ S ∩ B i) ∨ x ∈ S ∩ Bout) := by
      intro S hSU; simp only [Bout, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx; by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hmem S₁ hS₁U, hmem S₂ hS₂U, h2]
    simp only [congrFun h1]
  · intro p hp
    obtain ⟨hpi, hout⟩ := Finset.mem_product.mp hp
    have hTi : ∀ i, p.1 i ⊆ B i ∧ (p.1 i).card = v i := fun i => Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hpi i)
    obtain ⟨hToutU, hToutc⟩ := Finset.mem_powersetCard.mp hout
    let S := (Finset.univ.biUnion p.1) ∪ p.2
    have hpw : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint p.1 :=
      fun i _ j _ hij => (hdisj i j hij).mono (hTi i).1 (hTi j).1
    have hdout : Disjoint (Finset.univ.biUnion p.1) p.2 :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) ((hTi i).1 hi) (hToutU hxo)
    have hSBi : ∀ i : Fin r, S ∩ B i = p.1 i := by
      intro i; ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩ | h2, hxi⟩
        · by_cases hji : j = i
          · rwa [← hji]
          · exact False.elim (Finset.disjoint_left.mp (hdisj j i hji) ((hTi j).1 hj) hxi)
        · exact False.elim (Finset.disjoint_left.mp (hdisj_out i) hxi (hToutU h2))
      · intro hx; exact ⟨Or.inl ⟨i, hx⟩, (hTi i).1 hx⟩
    have hSBout : S ∩ Bout = p.2 := by
      ext x; simp only [S, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩ | h2, hxo⟩
        · exact False.elim (Finset.disjoint_left.mp (hdisj_out j) ((hTi j).1 hj) hxo)
        · exact h2
      · intro hx; exact ⟨Or.inr hx, hToutU hx⟩
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, fun i => by rw [hSBi i, (hTi i).2]⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1; exact hsub i ((hTi i).1 hi)
      · exact (Finset.mem_sdiff.mp (hToutU h2)).1
    · rw [Finset.card_union_of_disjoint hdout, Finset.card_biUnion hpw, hToutc]
      simp only [fun i => (hTi i).2]; omega
    · exact Prod.ext (funext hSBi) hSBout
  · intro S hS
    have hSU := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    have hpart : S = (Finset.univ.biUnion fun i => S ∩ B i) ∪ (S ∩ Bout) := by
      ext x; simp only [Bout, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hx; by_cases h : ∃ i, x ∈ B i
        · obtain ⟨i, hi⟩ := h; exact Or.inl ⟨i, hx, hi⟩
        · exact Or.inr ⟨hx, hSU hx, h⟩
      · rintro (⟨_, hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hd1 : Disjoint (Finset.univ.biUnion fun i => S ∩ B i) (S ∩ Bout) :=
      Finset.disjoint_left.mpr fun x hx hxo => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact Finset.disjoint_left.mp (hdisj_out i) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hxo).2
    have hd2 : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => S ∩ B i) :=
      fun i _ j _ hij => (hdisj i j hij).mono Finset.inter_subset_right Finset.inter_subset_right
    nth_rw 1 [hpart]
    rw [Finset.prod_union hd1, Finset.prod_biUnion hd2]

private theorem list_prod_le_pow (l : List ℕ) (q : ℕ) (hq : ∀ x ∈ l, x ≤ q) :
    l.prod ≤ q ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hq a (by simp)) (ih fun x hx => hq x (by simp [hx]))

theorem cardFactors_eq_length (n : ℕ) :
    ArithmeticFunction.cardFactors n = n.primeFactorsList.length := by
  simp [ArithmeticFunction.cardFactors_apply]

theorem rho_le_two_pow_cardFactors (d : ℕ) :
    rho d ≤ (2 : ℝ) ^ (ArithmeticFunction.cardFactors d) := by
  unfold rho
  have hle : ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (2 : ℝ) := by
    refine Finset.prod_le_prod₀ (fun p hp => by
      have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
      exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
    rw [div_le_iff₀ (by linarith)]; linarith
  rw [Finset.prod_const] at hle
  refine hle.trans (pow_le_pow_right₀ (by norm_num) ?_)
  calc (d.primeFactors.filter (fun p => 2 < p)).card
      ≤ d.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ d.primeFactorsList.length := by
        rw [Nat.primeFactors]; exact List.toFinset_card_le _
    _ = ArithmeticFunction.cardFactors d := (cardFactors_eq_length d).symm

private theorem sum_inv_cardFactors_le (N : ℕ) : ∀ s : ℕ,
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s := by
  intro s; induction s with
  | zero =>
    rw [pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = 0) ⊆ {1} := fun d hd => by
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      have hd1 := (Finset.mem_Icc.mp hdI).1
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      rw [cardFactors_eq_length] at hcf
      have hmem : p ∈ d.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
      have hpos : 0 < d.primeFactorsList.length := List.length_pos_of_mem hmem
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by simp)
  | succ s ih =>
    let Ps := (Finset.Icc 1 N).filter Nat.Prime
    let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s)
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1) ⊆
        (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      intro d hd
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      have hdne1 : d ≠ 1 := fun h => by subst h; simp at hcf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne1
      refine Finset.mem_image.mpr ⟨(p, d / p), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hpd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hdN⟩, hp⟩
      · have hdp_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hcf_mul : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / p) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpd]
          exact ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega)
        rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
        have hcf_dp : ArithmeticFunction.cardFactors (d / p) = s := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self d p).trans hdN⟩, hcf_dp⟩
    calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1), (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product]
          have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * m : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
            intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
      _ ≤ (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s + 1) := (pow_succ' _ s).symm

theorem sum_inv_cardFactors_with_prime_le (N s : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1 ∧ ∃ p ∈ P, p ∣ d), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s := by
  let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s)
  have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1 ∧ ∃ p ∈ P, p ∣ d) ⊆
      (P ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2) := by
    intro d hd
    obtain ⟨hdI, hcf, p, hpP, hpd⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    have hp := hP p hpP
    have hdp_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
    have hcf_mul : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / p) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hpd]
      exact ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega)
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
    have hcf_dp : ArithmeticFunction.cardFactors (d / p) = s := by omega
    exact Finset.mem_image.mpr ⟨(p, d / p), Finset.mem_product.mpr ⟨hpP,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self d p).trans hdN⟩, hcf_dp⟩⟩, Nat.mul_div_cancel' hpd⟩
  calc _ ≤ ∑ d ∈ (P ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ P ×ˢ Ms, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
    _ = (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ p ∈ P, ∑ m ∈ Ms, (1 : ℝ) / ((p * m : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
          intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s :=
        mul_le_mul_of_nonneg_left (sum_inv_cardFactors_le N s) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem sum_inv_cardFactors_nonsqf_le (N s : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d), (1 : ℝ) / (d : ℝ) ≤
      2 * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (s - 2) := by
  let Ps := (Finset.Icc 1 N).filter Nat.Prime
  let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s - 2)
  have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d) ⊆
      (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2) := by
    intro d hd
    obtain ⟨hdI, hcf, hnsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
    obtain ⟨p, hp, hppd⟩ := hnsq
    have hpp_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have hdp_pos : 1 ≤ d / (p * p) := Nat.div_pos (Nat.le_of_dvd (by omega) hppd) hpp_pos
    have hcf_mul : ArithmeticFunction.cardFactors d =
        ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / (p * p)) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hppd]
      rw [ArithmeticFunction.cardFactors_mul hpp_pos.ne' (by omega), ArithmeticFunction.cardFactors_mul hp.ne_zero hp.ne_zero]
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
    have hcf_dp : ArithmeticFunction.cardFactors (d / (p * p)) = s - 2 := by omega
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) ((dvd_mul_right p p).trans hppd)).trans hdN
    exact Finset.mem_image.mpr ⟨(p, d / (p * p)), Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self _ _).trans hdN⟩, hcf_dp⟩⟩,
      Nat.mul_div_cancel' hppd⟩
  calc _ ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
    _ = (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) * (p : ℝ))) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * p * m : ℕ) : ℝ) =
            ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
          intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    _ ≤ 2 * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s - 2) :=
        mul_le_mul (sum_inv_sq_primes_le_two Ps fun p hp => (Finset.mem_filter.mp hp).2)
          (sum_inv_cardFactors_le N (s - 2)) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)


theorem exists_maxPrime_factor {m r : ℕ} (hm : 2 ≤ m) (hcf : ArithmeticFunction.cardFactors m = r + 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ m ≤ q ^ (r + 1) ∧ 1 ≤ m / q ∧ ArithmeticFunction.cardFactors (m / q) = r := by
  have hne : m.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩⟩
  let q := m.primeFactors.max' hne
  have hqmem : q ∈ m.primeFactors := Finset.max'_mem _ hne
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
  have hle_pow : m ≤ q ^ (r + 1) := by
    have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
    have hlen : m.primeFactorsList.length = r + 1 := by rw [← cardFactors_eq_length, hcf]
    rw [← hprod, ← hlen]
    refine list_prod_le_pow m.primeFactorsList q fun p hp => ?_
    have hp' := (Nat.mem_primeFactorsList (by omega)).mp hp
    exact Finset.le_max' m.primeFactors p (Nat.mem_primeFactors.mpr ⟨hp'.1, hp'.2, by omega⟩)
  have hmq_pos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) hqp.pos
  have hcf_mul : ArithmeticFunction.cardFactors m =
      ArithmeticFunction.cardFactors q + ArithmeticFunction.cardFactors (m / q) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hqdvd]
    exact ArithmeticFunction.cardFactors_mul hqp.ne_zero (by omega)
  rw [ArithmeticFunction.cardFactors_apply_prime hqp] at hcf_mul
  exact ⟨q, hqp, hqdvd, hle_pow, hmq_pos, by omega⟩


theorem sum_inv_sqf_card_le (N s : ℕ) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d ≤ N ∧ Squarefree d ∧ d.primeFactors.card = s) :
    ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s / (Nat.factorial s : ℝ) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  have hmaps : ∀ d ∈ S, d.primeFactors ∈ P.powersetCard s := fun d hd => by
    obtain ⟨hdN, hsq, hcard⟩ := hS d hd
    refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, hcard⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hdpos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, (Nat.le_of_dvd hdpos hpd).trans hdN⟩, hpp⟩
  have hinj : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := fun d₁ h₁ d₂ h₂ heq => by
    rw [← Nat.prod_primeFactors_of_squarefree (hS d₁ h₁).2.1,
      ← Nat.prod_primeFactors_of_squarefree (hS d₂ h₂).2.1, heq]
  have heq_img : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) = ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun d hd => ?_
    nth_rw 1 [← Nat.prod_primeFactors_of_squarefree (hS d hd).2.1]
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun _ _ => (one_div _).symm
  rw [heq_img]
  have hsub : S.image Nat.primeFactors ⊆ P.powersetCard s := fun T hT => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hT; exact hmaps d hd
  calc ∑ T ∈ S.image Nat.primeFactors, ∏ p ∈ T, (1 : ℝ) / (p : ℝ)
      ≤ ∑ T ∈ P.powersetCard s, ∏ p ∈ T, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ ≤ (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ s / (Nat.factorial s : ℝ) :=
        powersetCard_prod_le P (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) s


end

end KcOmegaShiftEven
