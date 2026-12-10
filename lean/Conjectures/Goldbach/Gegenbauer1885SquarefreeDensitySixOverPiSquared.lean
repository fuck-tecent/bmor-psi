import Mathlib


/- Adapted from lixiang90, AnalyticNumberTheory (Apache-2.0). -/
noncomputable section
open Finset Filter Asymptotics
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius Topology
namespace Gegenbauer1885SquarefreeDensitySixOverPiSquaredProof


theorem LSeries_moebius_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
  exact eq_inv_of_mul_eq_one_right hmul


theorem LSeries_moebius_eq_one_div_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (μ n : ℂ)) s = 1 / riemannZeta s := by
  rw [LSeries_moebius_eq_inv_riemannZeta hs, one_div]

private theorem isSquare_mul_iff_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmn : m.Coprime n) : IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  rw [Nat.isSquare_iff_even_factorization, Nat.isSquare_iff_even_factorization,
    Nat.isSquare_iff_even_factorization]
  constructor
  · intro h
    constructor <;> intro p hp
    · by_cases hpm : p ∣ m
      · have hpn : ¬ p ∣ n := fun hpn ↦ hp.ne_one (Nat.dvd_one.mp (hmn ▸ Nat.dvd_gcd hpm hpn))
        have hfac := h p hp
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpn, add_zero] at hfac
        exact hfac
      · rw [Nat.factorization_eq_zero_of_not_dvd hpm]
        exact Even.zero
    · by_cases hpn : p ∣ n
      · have hpm : ¬ p ∣ m := fun hpm ↦ hp.ne_one (Nat.dvd_one.mp (hmn ▸ Nat.dvd_gcd hpm hpn))
        have hfac := h p hp
        rw [Nat.factorization_mul hm hn, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpm, zero_add] at hfac
        exact hfac
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Even.zero
  · rintro ⟨hm_sq, hn_sq⟩ p hp
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
    exact (hm_sq p hp).add (hn_sq p hp)

private theorem isSquare_prime_pow_iff {p k : ℕ} (hp : p.Prime) :
    IsSquare (p ^ k) ↔ Even k := by
  rw [Nat.isSquare_iff_even_factorization]
  constructor
  · intro h
    have := h p hp
    simpa [hp.factorization_self] using this
  · intro hk q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hk.mul_right _

def moebiusSqAF : ArithmeticFunction ℤ where
  toFun n := if n ≠ 0 ∧ IsSquare n then μ (Nat.sqrt n) else 0
  map_zero' := by simp


@[simp]
theorem moebiusSqAF_apply (n : ℕ) :
    moebiusSqAF n = if n ≠ 0 ∧ IsSquare n then μ (Nat.sqrt n) else 0 := rfl


theorem isMultiplicative_moebiusSqAF : moebiusSqAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, fun {m n} hm hn hmn ↦ ?_⟩
  simp only [moebiusSqAF_apply, ne_eq, mul_eq_zero, hm, hn, or_self, not_false_eq_true, true_and,
    isSquare_mul_iff_of_coprime hm hn hmn]
  by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n <;> simp [h1, h2]
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have ha0 : a ≠ 0 := by rintro rfl; simp [ha] at hm
  have hb0 : b ≠ 0 := by rintro rfl; simp [hb] at hn
  have hma : m = a * a := ha
  have hnb : n = b * b := hb
  have hab : a.Coprime b := by
    have hmn' : Nat.Coprime (a * a) (b * b) := hma ▸ hnb ▸ hmn
    exact (Nat.Coprime.coprime_dvd_left (dvd_mul_left a a) hmn').coprime_dvd_right
      (dvd_mul_left b b)
  rw [hma, hnb]
  have hsq : a * a * (b * b) = (a * b) * (a * b) := by ring
  rw [hsq, Nat.sqrt_eq (a * b), Nat.sqrt_eq a, Nat.sqrt_eq b]
  exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab


def absMoebiusAF : ArithmeticFunction ℕ where
  toFun n := if Squarefree n then 1 else 0
  map_zero' := by simp [not_squarefree_zero]


@[simp]
theorem absMoebiusAF_apply (n : ℕ) :
    absMoebiusAF n = if Squarefree n then 1 else 0 := rfl


theorem absMoebiusAF_coe_int (n : ℕ) : (absMoebiusAF n : ℤ) = |μ n| := by
  simp [absMoebiusAF, ArithmeticFunction.abs_moebius]


theorem isMultiplicative_absMoebiusAF : absMoebiusAF.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp, fun {m n} _ _ hmn ↦ ?_⟩
  simp only [absMoebiusAF_apply, Nat.squarefree_mul hmn]
  by_cases h1 : Squarefree m <;> by_cases h2 : Squarefree n <;> simp [h1, h2]


theorem zeta_mul_moebiusSq_eq_absMoebius :
    (ζ : ArithmeticFunction ℤ) * moebiusSqAF = (absMoebiusAF : ArithmeticFunction ℤ) := by
  have hmul : ((ζ : ArithmeticFunction ℤ) * moebiusSqAF).IsMultiplicative :=
    ArithmeticFunction.isMultiplicative_zeta.natCast.mul isMultiplicative_moebiusSqAF
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _
    isMultiplicative_absMoebiusAF.natCast]
  intro p k hp
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
    ArithmeticFunction.natCoe_apply, absMoebiusAF_apply]
  have h1 : moebiusSqAF p = 0 := by
    rw [moebiusSqAF_apply, ite_eq_right]
    intro h
    have he := (isSquare_prime_pow_iff hp (k := 1)).mp (by simpa using h.2)
    exact (by decide : ¬ Even 1) he
  rcases k with _ | _ | k
  · simp
  · rw [pow_one, ite_eq_left hp.squarefree, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one, moebiusSqAF_apply, ite_eq_left ⟨one_ne_zero, ⟨1, one_mul 1⟩⟩, Nat.sqrt_one,
      ArithmeticFunction.moebius_apply_one, h1, add_zero]
    rfl
  · have hnsq : ¬ Squarefree (p ^ (k + 2)) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      omega
    rw [ite_eq_right hnsq]
    have hzero : ∀ x ∈ Finset.range (k + 3), 3 ≤ x → moebiusSqAF (p ^ x) = 0 := by
      intro x _ hx
      rw [moebiusSqAF_apply]
      split_ifs with h
      · obtain ⟨j, hj⟩ := (isSquare_prime_pow_iff hp).mp h.2
        have hj2 : j ≥ 2 := by omega
        have hsqrt : Nat.sqrt (p ^ x) = p ^ j := by
          rw [hj, ← two_mul, mul_comm 2 j, pow_mul, sq, Nat.sqrt_eq (p ^ j)]
        rw [hsqrt, ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
        simp [show j ≠ 1 by omega]
      · rfl
    have htrunc : ∑ x ∈ Finset.range (k + 3), moebiusSqAF (p ^ x) =
        ∑ x ∈ Finset.range 3, moebiusSqAF (p ^ x) := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun x ↦ moebiusSqAF (p ^ x)) (m := 3)
        (n := k + 3) (by omega)
      rw [← hsplit]
      have htail : ∑ x ∈ Finset.Ico 3 (k + 3), moebiusSqAF (p ^ x) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
          (Finset.mem_Ico.mp hx).1
      rw [htail, add_zero]
    rw [htrunc, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2 : moebiusSqAF (p ^ 2) = -1 := by
      rw [moebiusSqAF_apply, ite_eq_left ⟨pow_ne_zero 2 hp.ne_zero, ⟨p, sq p⟩⟩, sq, Nat.sqrt_eq p,
        ArithmeticFunction.moebius_apply_prime hp]
    simp [h1, h2]


theorem nat_floor_div_nat {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / (d : ℝ)⌋₊ = ⌊x⌋₊ / d := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hiff : ∀ k : ℕ, k ≤ ⌊x / (d : ℝ)⌋₊ ↔ k ≤ ⌊x⌋₊ / d := fun k => by
    rw [Nat.le_floor_iff (div_nonneg hx hd0.le), le_div_iff₀ hd0, ← Nat.cast_mul,
      ← Nat.le_floor_iff hx, Nat.le_div_iff_mul_le hd]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
private lemma sqrt_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hx

theorem summable_one_div_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable


theorem tsum_one_div_sq : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 :=
  hasSum_zeta_two.tsum_eq


theorem summable_moebius_div_sq : Summable (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) := by
  refine summable_one_div_sq.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using hmu


theorem tsum_moebius_div_sq : ∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hL := LSeries_moebius_eq_one_div_riemannZeta hs
  rw [riemannZeta_two] at hL
  have htsum_eq : LSeries (fun n : ℕ => (μ n : ℂ)) 2 = ((∑' n : ℕ, (μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Complex.cpow_two]
      push_cast
      rfl
  have hdiv : (1 : ℂ) / ((Real.pi : ℂ) ^ 2 / 6) = (((6 / Real.pi ^ 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [htsum_eq, hdiv] at hL
  exact Complex.ofReal_inj.mp hL


theorem tail_sum_one_div_sq_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 ≤ (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let g : ℕ → ℝ := fun k => ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k => by
    dsimp only [g]
    have hk0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hle : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ (k + N)
    exact sub_nonneg.mpr (inv_anti₀ hk0 hle)
  have hpart : ∀ K : ℕ, ∑ k ∈ Finset.range K, g k =
      (N : ℝ)⁻¹ - ((K + N : ℕ) : ℝ)⁻¹ := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [g]
      have hcast : ((K + 1 + N : ℕ) : ℝ) = ((K + N + 1 : ℕ) : ℝ) := by
        congr 1; omega
      rw [hcast]
      ring
  have htend : Tendsto (fun K : ℕ => ∑ k ∈ Finset.range K, g k) atTop (𝓝 (N : ℝ)⁻¹) := by
    simp_rw [hpart]
    have h0 : Tendsto (fun K : ℕ => ((K + N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp ?_
      refine tendsto_natCast_atTop_atTop.comp ?_
      exact tendsto_add_atTop_nat N
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  have hg_hasSum : HasSum g (N : ℝ)⁻¹ :=
    (hasSum_iff_tendsto_nat_of_nonneg hg_nonneg (N : ℝ)⁻¹).mpr htend
  have htail_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ ∑' k : ℕ, g k := by
        refine htail_sum.tsum_le_tsum (fun k => ?_) hg_hasSum.summable
        have hm0 : (0 : ℝ) < (k + N : ℕ) := Nat.cast_pos.mpr (by omega)
        have hm1 : (0 : ℝ) < (k + N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((k + (N + 1) : ℕ) : ℝ) = ((k + N + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hsub : ((k + N + 1 : ℕ) : ℝ) = ((k + N : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        dsimp only [g]
        have hg_eq : ((k + N : ℕ) : ℝ)⁻¹ - ((k + N + 1 : ℕ) : ℝ)⁻¹ =
            1 / (((k + N : ℕ) : ℝ) * ((k + N + 1 : ℕ) : ℝ)) := by
          field_simp [hm0.ne', hm1.ne']
          linarith
        rw [hg_eq]
        refine one_div_le_one_div_of_le (mul_pos hm0 hm1) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by linarith) hm1.le
    _ = (N : ℝ)⁻¹ := hg_hasSum.tsum_eq


theorem abs_sum_Icc_div_sq_sub_tsum_le {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ 1)
    (hs : Summable (fun n : ℕ => c n / (n : ℝ) ^ 2)) {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2| ≤ (N : ℝ)⁻¹ := by
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hrange : ∑ d ∈ Finset.range (N + 1), c d / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 := by
    have h0 : c 0 / ((0 : ℕ) : ℝ) ^ 2 = 0 := by simp
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N),
      Finset.sum_insert (by simp), zero_add, h0, zero_add]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k
    simp [Finset.mem_Icc, Finset.mem_Ico]
  rw [hrange] at hsplit
  have hdiff : ∑ d ∈ Finset.Icc 1 N, c d / (d : ℝ) ^ 2 - ∑' n : ℕ, c n / (n : ℝ) ^ 2 =
      -∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith
  rw [hdiff, abs_neg]
  have htail_sum : Summable (fun k : ℕ => c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr hs
  have htail1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  calc |∑' k : ℕ, c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2|
      ≤ ∑' k : ℕ, ‖c (k + (N + 1)) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm htail_sum.norm
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine htail_sum.norm.tsum_le_tsum (fun k => ?_) htail1
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((k + (N + 1) : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right (hc _) (sq_nonneg _)
    _ ≤ (N : ℝ)⁻¹ := tail_sum_one_div_sq_le hN


theorem abs_sum_Icc_one_div_sq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2 - Real.pi ^ 2 / 6| ≤ (N : ℝ)⁻¹ := by
  rw [← tsum_one_div_sq]
  exact abs_sum_Icc_div_sq_sub_tsum_le (fun _ => by norm_num) summable_one_div_sq hN


theorem abs_sum_Icc_moebius_div_sq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| ≤ (N : ℝ)⁻¹ := by
  rw [← tsum_moebius_div_sq]
  refine abs_sum_Icc_div_sq_sub_tsum_le (fun n => ?_) summable_moebius_div_sq hN
  have hmu : (|(μ n : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  simpa using hmu


theorem inv_floor_le_two_div {x : ℝ} (hx : 1 ≤ x) : ((⌊x⌋₊ : ℝ))⁻¹ ≤ 2 / x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hfloor_pos : (0 : ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr h1
  have hlt : x < 2 * (⌊x⌋₊ : ℝ) := by
    have h1r : (1 : ℝ) ≤ ⌊x⌋₊ := Nat.one_le_cast.mpr h1
    linarith [Nat.lt_floor_add_one x]
  rw [inv_eq_one_div, div_le_div_iff₀ hfloor_pos hx0]
  linarith

theorem moebius_sq_eq_sum_sq_dvd_int (n : ℕ) :
    μ n ^ 2 = ∑ d ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun d => d ^ 2 ∣ n), μ d := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hconv := congr_arg (fun f : ArithmeticFunction ℤ => f n) zeta_mul_moebiusSq_eq_absMoebius
    rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.natCoe_apply,
      absMoebiusAF_apply] at hconv
    have hsq_eq : ((if Squarefree n then (1 : ℕ) else 0 : ℕ) : ℤ) = μ n ^ 2 := by
      rw [ArithmeticFunction.moebius_sq]
      split_ifs <;> rfl
    rw [hsq_eq] at hconv
    rw [← hconv]
    have hfilt :
        ∑ k ∈ n.divisors, moebiusSqAF k =
          ∑ k ∈ n.divisors.filter (fun k => k ≠ 0 ∧ IsSquare k), moebiusSqAF k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [moebiusSqAF_apply]
      split_ifs <;> rfl
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun d _ => d ^ 2) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨hd.2, hn0⟩, pow_ne_zero 2 (Nat.ne_of_gt hd.1.1), ⟨d, sq d⟩⟩
    · intro d₁ _ d₂ _ h
      exact Nat.pow_left_injective two_ne_zero h
    · intro k hk
      simp only [Finset.mem_filter, Nat.mem_divisors] at hk
      obtain ⟨⟨hkdvd, _⟩, hk0, ⟨d, hd_eq⟩⟩ := hk
      have hsq_eq_d : k = d ^ 2 := by rw [hd_eq, sq]
      have hd1 : 1 ≤ d := by
        by_contra! hd0
        have : d = 0 := by omega
        subst this
        simp at hd_eq
        exact hk0 hd_eq
      have hd_le : d ≤ Nat.sqrt n := by
        rw [Nat.le_sqrt, ← sq, ← hsq_eq_d]
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hkdvd
      refine ⟨d, ?_, hsq_eq_d.symm⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd1, hd_le⟩, hsq_eq_d ▸ hkdvd⟩
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      rw [moebiusSqAF_apply, ite_eq_left ⟨pow_ne_zero 2 (Nat.ne_of_gt hd.1.1), ⟨d, sq d⟩⟩,
        sq, Nat.sqrt_eq]


theorem moebius_sq_eq_sum_sq_dvd (n : ℕ) :
    (μ n : ℝ) ^ 2 = ∑ d ∈ (Finset.Icc 1 (Nat.sqrt n)).filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) := by
  have h := congr_arg ((↑) : ℤ → ℝ) (moebius_sq_eq_sum_sq_dvd_int n)
  simpa only [Int.cast_pow, Int.cast_sum] using h


theorem moebius_sq_eq_sum_divisors_sq_dvd (n : ℕ) :
    (μ n : ℝ) ^ 2 = ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) := by
  rw [moebius_sq_eq_sum_sq_dvd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, hdle⟩, hd2n⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [Nat.sqrt_zero] at hdle
      omega
    exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hd2n, hn0⟩, hd2n⟩
  · rintro ⟨⟨_, hn0⟩, hd2n⟩
    have hd0 : 1 ≤ d := by
      by_contra! h
      have : d = 0 := by omega
      subst this
      simp at hd2n
      exact hn0 hd2n
    have hd_le : d ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt, ← sq]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd2n
    exact ⟨⟨hd0, hd_le⟩, hd2n⟩


def squarefreeCount (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2


theorem squarefreeCount_eq_card (x : ℝ) :
    squarefreeCount x = (((Finset.Icc 1 ⌊x⌋₊).filter Squarefree).card : ℝ) := by
  rw [squarefreeCount, Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hsq : (μ n : ℝ) ^ 2 = if Squarefree n then (1 : ℝ) else 0 := by
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
    split_ifs <;> simp
  rw [hsq]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma nat_sqrt_floor_eq_floor_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Nat.sqrt ⌊x⌋₊ = ⌊Real.sqrt x⌋₊ := by
  have hiff : ∀ k : ℕ, k ≤ Nat.sqrt ⌊x⌋₊ ↔ k ≤ ⌊Real.sqrt x⌋₊ := fun k => by
    rw [Nat.le_sqrt, ← sq, Nat.le_floor_iff hx, Nat.le_floor_iff (Real.sqrt_nonneg x),
      Nat.cast_pow, Real.le_sqrt (Nat.cast_nonneg k) hx]
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

private lemma card_Icc_filter_dvd (N k : ℕ) (hk : 1 ≤ k) :
    ((Finset.Icc 1 N).filter (fun n => k ∣ n)).card = N / k := by
  have hcard : ((Finset.Icc 1 N).filter (fun n => k ∣ n)).card = (Finset.Icc 1 (N / k)).card := by
    refine Finset.card_bij (fun n _ => n / k) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn.1.2⟩
      obtain ⟨m, rfl⟩ := hn.2
      rw [Nat.mul_div_cancel_left _ hk]
      by_contra! hm0
      have : m = 0 := by omega
      subst this
      simp at hn
    · intro n₁ hn₁ n₂ hn₂ h
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
      have h1 := Nat.mul_div_cancel' hn₁.2
      have h2 := Nat.mul_div_cancel' hn₂.2
      rw [← h1, ← h2, h]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hmul : k * m ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hk).mp hm.2
      refine ⟨k * m, ?_, Nat.mul_div_cancel_left m hk⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hk hm.1, hmul⟩, ⟨m, rfl⟩⟩
  rw [hcard, Nat.card_Icc, Nat.add_sub_cancel]


theorem squarefreeCount_eq_sum_floor_div_sq (x : ℝ) :
    squarefreeCount x =
      ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) := by
  rcases lt_or_ge x 0 with hx | hx
  · simp [squarefreeCount, Nat.floor_of_nonpos hx.le, Real.sqrt_eq_zero_of_nonpos hx.le]
  · rw [squarefreeCount]
    have hexpand :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) ^ 2 =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ∑ d ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [moebius_sq_eq_sum_sq_dvd, Finset.sum_filter]
      have hsub : Finset.Icc 1 (Nat.sqrt n) ⊆ Finset.Icc 1 ⌊Real.sqrt x⌋₊ := by
        refine Finset.Icc_subset_Icc_right ?_
        rw [← nat_sqrt_floor_eq_floor_sqrt hx]
        exact Nat.sqrt_le_sqrt (Finset.mem_Icc.mp hn).2
      refine Finset.sum_subset hsub fun d _ hd_not => ?_
      have hn0 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [ite_eq_right_iff]
      intro hd2n
      exfalso
      apply hd_not
      simp only [Finset.mem_Icc] at *
      have hd_le_n : d ^ 2 ≤ n := Nat.le_of_dvd hn0 hd2n
      have hd1 : 1 ≤ d := by
        by_contra! h0
        have : d = 0 := by omega
        subst this
        simp at hd2n
        omega
      exact ⟨hd1, Nat.le_sqrt.mpr (by rw [← sq]; exact hd_le_n)⟩
    rw [hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd1
    have hfilter :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (if d ^ 2 ∣ n then (μ d : ℝ) else 0) =
          (μ d : ℝ) * (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => d ^ 2 ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hfilter, card_Icc_filter_dvd ⌊x⌋₊ (d ^ 2) hd2, ← nat_floor_div_nat hx hd2]
    simp


def squarefreeError (x : ℝ) : ℝ :=
  squarefreeCount x - 6 / Real.pi ^ 2 * x


theorem abs_squarefreeError_le {x : ℝ} (hx : 0 ≤ x) :
    |squarefreeError x| ≤ 3 * Real.sqrt x := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · simp [squarefreeError, squarefreeCount]
    · have hcount0 : squarefreeCount x = 0 := by
        rw [squarefreeCount, Nat.floor_eq_zero.mpr hx1]
        simp
      have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
      have hsx1 : Real.sqrt x ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hx1.le
      have hx_le_sqrt : x ≤ Real.sqrt x := by
        have hxsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
        conv_lhs => rw [hxsq]
        exact mul_le_of_le_one_right hsx0 hsx1
      have hpi6 : (6 : ℝ) / Real.pi ^ 2 ≤ 1 := by
        have h1_le_zeta2 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by
          rw [← tsum_one_div_sq]
          have hle := summable_one_div_sq.le_tsum 1
            (fun n _ => div_nonneg zero_le_one (sq_nonneg _))
          simpa using hle
        rw [div_le_one (sq_pos_of_pos Real.pi_pos)]
        linarith
      rw [squarefreeError, hcount0, zero_sub, abs_neg,
        abs_of_nonneg (mul_nonneg (by positivity) hx0.le)]
      calc 6 / Real.pi ^ 2 * x
          ≤ 1 * x := mul_le_mul_of_nonneg_right hpi6 hx0.le
        _ = x := one_mul x
        _ ≤ Real.sqrt x := hx_le_sqrt
        _ ≤ 3 * Real.sqrt x := by linarith
  · have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hsx1 : 1 ≤ Real.sqrt x := sqrt_one_le hx1
    have hsx0 : 0 < Real.sqrt x := zero_lt_one.trans_le hsx1
    have hM1 : 1 ≤ ⌊Real.sqrt x⌋₊ := (Nat.one_le_floor_iff _).mpr hsx1
    let M := ⌊Real.sqrt x⌋₊
    have hsum_floor :
        squarefreeCount x =
          x * (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2) -
            ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2) := by
      rw [squarefreeCount_eq_sum_floor_div_sq]
      have hterm : ∀ d ∈ Finset.Icc 1 M,
          (μ d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) =
            x * ((μ d : ℝ) / (d : ℝ) ^ 2) - (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2) := by
        intro d hd
        have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
        rw [← Int.cast_natCast, Int.natCast_floor_eq_floor (div_nonneg hx0.le (sq_nonneg _))]
        have hf := Int.floor_add_fract (x / (d : ℝ) ^ 2)
        have hfl : (⌊x / (d : ℝ) ^ 2⌋ : ℝ) = x / (d : ℝ) ^ 2 - Int.fract (x / (d : ℝ) ^ 2) := by
          linarith
        rw [hfl]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hdiff :
        squarefreeError x =
          x * (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) -
            ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2) := by
      rw [squarefreeError, hsum_floor]
      ring
    have htail := abs_sum_Icc_moebius_div_sq_sub_le hM1
    have hinv := inv_floor_le_two_div hsx1
    have h1 :
        |x * (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2)| ≤
          2 * Real.sqrt x := by
      rw [abs_mul, abs_of_pos hx0]
      have hxsq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0.le).symm
      calc x * |∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2|
          ≤ x * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_left htail hx0.le
        _ ≤ x * (2 / Real.sqrt x) := mul_le_mul_of_nonneg_left hinv hx0.le
        _ = (Real.sqrt x * Real.sqrt x) * (2 / Real.sqrt x) := by rw [← hxsq]
        _ = 2 * Real.sqrt x := by field_simp [hsx0.ne']
    have h2 :
        |∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2)| ≤ Real.sqrt x := by
      calc |∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2)|
          ≤ ∑ d ∈ Finset.Icc 1 M, |(μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (x / (d : ℝ) ^ 2))]
            have hmu : (|(μ d : ℤ)| : ℝ) ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have hmu' : |(μ d : ℝ)| ≤ 1 := by simpa using hmu
            exact (mul_le_of_le_one_left (Int.fract_nonneg _) hmu').trans (Int.fract_lt_one _).le
        _ = (M : ℝ) := by simp
        _ ≤ Real.sqrt x := Nat.floor_le hsx0.le
    rw [hdiff]
    calc |x * (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2) -
            ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2)|
        ≤ |x * (∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2)| +
            |∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) * Int.fract (x / (d : ℝ) ^ 2)| := abs_sub _ _
      _ ≤ 2 * Real.sqrt x + Real.sqrt x := add_le_add h1 h2
      _ = 3 * Real.sqrt x := by ring


end Gegenbauer1885SquarefreeDensitySixOverPiSquaredProof

open Gegenbauer1885SquarefreeDensitySixOverPiSquaredProof

theorem Conjectures.Goldbach.Gegenbauer1885SquarefreeDensitySixOverPiSquared : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ N : ℕ, 1 ≤ N →
    |(((Finset.Icc 1 N).filter (fun n : ℕ => Squarefree n)).card : ℝ) -
      (6 / ((Real.pi) ^ 2)) * (N : ℝ)| ≤
      C * Real.sqrt (N : ℝ)) := by
  classical
  refine ⟨3, by norm_num, ?_⟩
  intro N _
  have h := abs_squarefreeError_le (x := (N : ℝ)) (by positivity)
  simp only [squarefreeError, squarefreeCount_eq_card, Nat.floor_natCast] at h
  rw [@Finset.filter_congr_decidable ℕ (Finset.Icc 1 N) Squarefree (fun _ => Classical.propDecidable _) Nat.instDecidablePredSquarefree]
  exact h
