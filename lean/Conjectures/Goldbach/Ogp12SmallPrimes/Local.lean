import Conjectures.Goldbach.Ogp12SmallPrimes.Counts
import Conjectures.Goldbach.Ogp12SmallPrimes.Disk

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux

open Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (prime_range tau unit_square_fiber one_le_tau totient_bound)
noncomputable section

def roots (b p : ℕ) := (range p).filter fun v => form b 1 v % p = 0

def factor (b p : ℕ) := (1 - ((roots b p).card : ℝ) / p) / (1 - 1 / (p : ℝ))

def trunc (b q N : ℕ) := ∏ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q), factor b p

def psi (b q : ℕ) := limUnder atTop (trunc b q)

def conic (b q c : ℕ) := (range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form b z.1 z.2 % q = c % q

def density (b q c : ℕ) := if c.Coprime q then
  psi b q / (q.totient : ℝ) ^ 2 * (conic b q c).card else 0

def scale (b q c : ℕ) := density b q c / Real.sqrt b

def model (b : ℕ) (y : ℝ) (q c : ℕ) := scale b q c * Gaussian.unweightedIntegral y

def error (b : ℕ) (y : ℝ) (q c : ℕ) := |primeLog b y q c - model b y q c|

def integral (b : ℕ) (y : ℝ) := (∫ u in Set.Ici (2 : ℝ), ∫ v : ℝ,
  let w := ((1 : ℕ) : ℝ) * u ^ 2 + b * v ^ 2
  if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0) / 2

lemma integral_scale (b : ℕ) (y : ℝ) : integral b y = Gaussian.primeIntegral y / Real.sqrt b := by
  rw [integral, Gaussian.primeIntegral, div_right_comm]
  conv_rhs => lhs; rw [← integral_div]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ici fun u _ => ?_
  let g := fun v : ℝ =>
    let w := u ^ 2 + v ^ 2
    if 3 ≤ w ∧ w ≤ y then 1 / (Real.log u * Real.log w) else 0
  have hs := MeasureTheory.Measure.integral_comp_mul_left g (Real.sqrt b)
  rw [smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div] at hs
  simpa only [g, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b), Nat.cast_one, one_mul] using hs

lemma root_bound (b : ℕ) {p : ℕ} (hp : p.Prime) :
    2 * (roots b p).card ≤ p + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he (v : ℕ) (hv : v ∈ roots b p) : (b : ZMod p) * (v : ZMod p) ^ 2 = -1 := by
    have hv' := Nat.dvd_iff_mod_eq_zero.mpr (mem_filter.mp hv).2
    rw [← ZMod.natCast_eq_zero_iff] at hv'
    simpa only [form, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, one_pow,
      one_mul, add_comm, ← eq_neg_iff_add_eq_zero] using hv'
  rcases (roots b p).eq_empty_or_nonempty with hz | ⟨r, hr⟩
  · rw [hz, card_empty]; omega
  have hb : (b : ZMod p) ≠ 0 := by
    intro h
    have := he r hr
    simp [h] at this
  have hcard : (roots b p).card ≤ 2 := by
    refine (card_le_card_of_injOn (t := ({(r : ZMod p), -(r : ZMod p)} : Finset _))
      (fun v : ℕ => (v : ZMod p)) ?_ ?_).trans card_le_two
    · intro v hv
      have hs := mul_left_cancel₀ hb ((he v hv).trans (he r hr).symm)
      exact mem_insert.mpr ((sq_eq_sq_iff_eq_or_eq_neg.mp hs).imp_right mem_singleton.mpr)
    · intro v hv w hw heq
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp heq).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hv).1) (mem_range.mp (mem_filter.mp hw).1)
  by_cases ht : p = 2
  · subst p
    have hsub : roots b 2 ⊆ {1} := by
      intro v hv
      have hlt := mem_range.mp (mem_filter.mp hv).1
      have hn : v ≠ 0 := by
        intro h
        have := he v hv
        simp [h] at this
      exact mem_singleton.mpr (by omega)
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  · have := hp.two_le
    omega

lemma factor_lb (b : ℕ) {p : ℕ} (hp : p.Prime) : 1 / 2 ≤ factor b p := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr : (2 : ℝ) * (roots b p).card ≤ p + 1 := by exact_mod_cast root_bound b hp
  rw [factor, le_div_iff₀ (sub_pos.mpr (div_lt_self zero_lt_one hp1))]
  field_simp
  linarith

def omitted (b q : ℕ) := ∏ p ∈ q.primeFactors, factor b p

theorem deletion (b : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∀ᶠ N in atTop, trunc b q N * omitted b q = trunc b 1 N := by
  filter_upwards [eventually_ge_atTop q] with N hN
  let S := (range (N + 1)).filter Nat.Prime
  have hkeep : S.filter (fun p => ¬ p ∣ q) = (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q) := by
    ext p
    simp only [S, mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨⟨hn, hp⟩, hd⟩ => ⟨⟨hp.two_le, by omega⟩, hp, hd⟩,
      fun ⟨⟨_, hn⟩, hp, hd⟩ => ⟨⟨by omega, hp⟩, hd⟩⟩
  have hdrop : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, mem_filter, mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, hd⟩ => ⟨hp, hd, by omega⟩,
      fun ⟨hp, hd, _⟩ => ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hq hd).trans hN), hp⟩, hd⟩⟩
  rw [trunc, omitted, trunc, ← hkeep, ← hdrop, mul_comm, prod_filter_mul_prod_filter_not,
    ← prime_range]

theorem psi_bound (b : ℕ) {q : ℕ} (hq : 1 ≤ q) : |psi b q| ≤ |psi b 1| * tau q := by
  have hpos : 0 < omitted b q := prod_pos fun _ hp =>
    lt_of_lt_of_le (by norm_num) (factor_lb b (Nat.prime_of_mem_primeFactors hp))
  have hone : 1 ≤ tau q * omitted b q := by
    rw [omitted, tau, Nat.card_divisors (by omega : q ≠ 0), Nat.cast_prod, ← prod_mul_distrib]
    refine one_le_prod₀ fun p hp => ?_
    obtain ⟨hprime, hd, hne⟩ := Nat.mem_primeFactors.mp hp
    have ht : (2 : ℝ) ≤ (↑(q.factorization p + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hprime.factorization_pos_of_dvd hne hd)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2))
      (mul_le_mul ht (factor_lb b hprime) (by norm_num) (by positivity))
  by_cases ht : ∃ x, Tendsto (trunc b q) atTop (𝓝 x)
  · have h := ((tendsto_nhds_limUnder ht).mul_const (omitted b q)).congr' (deletion b hq)
    unfold psi
    rw [h.limUnder_eq, abs_mul, abs_of_pos hpos, mul_assoc, mul_comm (omitted b q)]
    exact le_mul_of_one_le_right (abs_nonneg _) hone
  · have hn : ¬ ∃ x, Tendsto (trunc b 1) atTop (𝓝 x) := by
      rintro ⟨x, hx⟩
      refine ht ⟨_, (hx.div_const (omitted b q)).congr' ?_⟩
      exact (deletion b hq).mono fun _ he => (div_eq_iff hpos.ne').mpr he.symm
    unfold psi
    rw [limUnder_of_not_tendsto ht, limUnder_of_not_tendsto hn]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_tau hq)

theorem conic_bound (b c : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    (conic b q c).card ≤ q * (2 * q.divisors.card) := by
  let S := conic b q c
  have hm : ∀ z ∈ S, z.2 ∈ range q := fun _ hz => (mem_product.mp (mem_filter.mp hz).1).2
  refine (card_eq_sum_card_fiberwise hm).trans_le ?_
  refine le_trans (b := ∑ _v ∈ range q, 2 * q.divisors.card) ?_ (by simp)
  refine sum_le_sum fun v _ => ?_
  refine unit_square_fiber _ Prod.fst hq ?_ ?_ ?_ ?_
  · intro z hz w hw he
    exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
  · exact fun _ hz => mem_range.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  · exact fun _ hz => (mem_filter.mp (mem_filter.mp hz).1).2.1
  · intro z hz w hw
    obtain ⟨hz, hv⟩ := mem_filter.mp hz
    obtain ⟨hw, hv'⟩ := mem_filter.mp hw
    have h : Nat.ModEq q (form b z.1 z.2) (form b w.1 w.2) :=
      (mem_filter.mp hz).2.2.trans (mem_filter.mp hw).2.2.symm
    simp only [form, one_mul, hv, hv'] at h
    exact Nat.ModEq.add_right_cancel' _ h

lemma model_one (b : ℕ) (X : ℝ) : model b X 1 0 = psi b 1 / Real.sqrt b * Gaussian.unweightedIntegral X := by
  have he : conic b 1 0 = {(0, 0)} := by
    ext ⟨u, v⟩
    simp [conic, range_one, Nat.mod_one]
  simp [model, scale, density, he]

theorem model_bound (b c : ℕ) (X : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    |model b X q c| ≤ |model b X 1 0| * (2 * tau q ^ 4 / q) := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht : 0 ≤ tau q := zero_le_one.trans (one_le_tau hq)
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hd : |density b q c| ≤ |psi b 1| * (2 * tau q ^ 4 / q) := by
    unfold density
    split
    · rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hφ), Nat.abs_cast]
      have hc : ((conic b q c).card : ℝ) ≤ q * (2 * tau q) := by
        unfold tau; exact_mod_cast conic_bound b c hq
      refine (mul_le_mul (div_le_div_of_nonneg_right (psi_bound b hq) (sq_nonneg _)) hc
        (by positivity) (by positivity)).trans ?_
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq'.le (totient_bound hq) 2)
        (by positivity : 0 ≤ |psi b 1| * tau q ^ 2)]
    · rw [abs_zero]; positivity
  rw [model_one, model, scale, abs_mul, abs_div, abs_mul, abs_div]
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux
