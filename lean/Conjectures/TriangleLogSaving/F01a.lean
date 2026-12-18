import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TriangleF01a

private lemma ratio_bound (x : ℝ) (hx : 2 ≤ x) :
    (x / (x - 1)) ^ 4 ≤ 16 ∧ |(x / (x - 1)) ^ 4 - 1| ≤ 30 / x := by
  have hx' : 0 < x - 1 := by linarith
  have xp : 0 < x := by linarith
  let r := x / (x - 1)
  have h1 : 1 ≤ r := (le_div_iff₀ hx').2 (by linarith)
  have h2 : r ≤ 2 := (div_le_iff₀ hx').2 (by linarith)
  have h3 : r - 1 ≤ 2 / x := by
    dsimp [r]
    field_simp
    linarith
  have h4 : r ^ 2 ≤ 4 := by nlinarith
  change r ^ 4 ≤ 16 ∧ |r ^ 4 - 1| ≤ 30 / x
  constructor
  · nlinarith [sq_nonneg (r ^ 2 - 4), mul_nonneg (sub_nonneg.mpr h4)
      (show 0 ≤ 4 + r ^ 2 by positivity)]
  rw [abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ h1))]
  calc
    r ^ 4 - 1 = (r - 1) * (r + 1) * (r ^ 2 + 1) := by ring
    _ ≤ (2 / x) * 3 * (4 + 1) := by
      have hr : 0 ≤ r := by linarith
      have hr' : 0 ≤ r - 1 := by linarith
      gcongr
      linarith
    _ = 30 / x := by ring

private lemma divisor_budget (a : ℕ) (ha : 0 < a) (s : Finset ℕ) :
    (∏ p ∈ s, ((a.factorization p : ℝ) + 1)) ≤ (a.divisors.card : ℝ) := by
  rw [Nat.card_divisors ha.ne', Nat.cast_prod]
  push_cast
  let d := fun p => (a.factorization p : ℝ) + 1
  calc
    _ ≤ ∏ p ∈ s ∪ a.primeFactors, d p := by
      apply prod_le_prod_of_subset_of_one_le₀ (subset_union_left ..)
      · intros; positivity
      · intros; simp
    _ = _ := by
      symm
      apply prod_subset (subset_union_right ..)
      intro p _ hp
      have hz : a.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases h : Nat.Prime p
        · exact Or.inr (Or.inl fun hd => hp (Nat.mem_primeFactors.mpr ⟨h, hd, ha.ne'⟩))
        · exact Or.inl h
      simp [hz]

private lemma series_bound (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (h1 : w 1 = 1) (hm : ∀ {m n : ℕ}, m.Coprime n → w (m * n) = w m * w n)
    (hfin : ∀ {p : ℕ}, p.Prime → ∀ k ≥ 3, w (p ^ k) = 0)
    (a : ℕ) (ha : 0 < a) (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hs : Summable u)
    (hb : ∀ p : ℕ, p.Prime → 1 + w p + w (p ^ 2) ≤
      Real.exp (u p) * ((a.factorization p : ℝ) + 1)) :
    Summable (fun n => w (n + 1)) ∧
    (∑' n, w (n + 1)) ≤ Real.exp (∑' p, u p) * (a.divisors.card : ℝ) := by
  have hpp {p : ℕ} (hp : p.Prime) :
      HasSum (fun k : ℕ => w (p ^ k)) (1 + w p + w (p ^ 2)) := by
    have H : HasSum (fun k : ℕ => w (p ^ k)) (∑ k ∈ range 3, w (p ^ k)) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => hfin hp k (by simpa using hk))
    simpa [sum_range_succ, h1] using H
  have hsum {p : ℕ} (hp : p.Prime) : Summable (fun k : ℕ => ‖w (p ^ k)‖) :=
    (hpp hp).summable.norm
  have bound (N : ℕ) : ∑ i ∈ range N, w (i + 1) ≤
      Real.exp (∑' p, u p) * (a.divisors.card : ℝ) := by
    have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      h1 hm hsum (N + 1)).2
    let emb : ↥(range N) → ↥(Nat.smoothNumbers (N + 1)) := fun i =>
      ⟨i.val + 1, Nat.mem_smoothNumbers_of_lt (by omega)
        (Nat.succ_lt_succ (mem_range.mp i.property))⟩
    have hinj : Function.Injective emb := by
      intro i j hij
      exact Subtype.ext (Nat.succ.inj (congrArg Subtype.val hij))
    calc
      _ = ∑ m ∈ (range N).attach.image emb, w m.val := by
        rw [sum_image hinj.injOn]
        exact (sum_attach (range N) (fun i => w (i + 1))).symm
      _ ≤ ∏ p ∈ (N + 1).primesBelow, ∑' k : ℕ, w (p ^ k) := by
        rw [← H.tsum_eq]
        exact H.summable.sum_le_tsum _ (fun m _ => hw _)
      _ ≤ ∏ p ∈ (N + 1).primesBelow, Real.exp (u p) * ((a.factorization p : ℝ) + 1) := by
        apply prod_le_prod₀ (fun p _ => tsum_nonneg (fun _ => hw _))
        intro p hp
        have prime := (Nat.mem_primesBelow.mp hp).2
        rw [(hpp prime).tsum_eq]
        exact hb p prime
      _ ≤ _ := by
        rw [prod_mul_distrib, ← Real.exp_sum]
        exact mul_le_mul (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun p _ => hu p)))
          (divisor_budget a ha _) (prod_nonneg (fun _ _ => by positivity)) (Real.exp_pos _).le
  have summ := summable_of_sum_range_le (fun i => hw (i + 1)) bound
  exact ⟨summ, summ.tsum_le_of_sum_range_le bound⟩

end TriangleF01a

open TriangleF01a

set_option maxHeartbeats 1600000 in
theorem Conjectures.TriangleLogSaving.F01a : (∀ σ : ℝ, 1 / 2 < σ → ∃ B : ℝ, 0 < B ∧ ∀ a : ℕ, 0 < a →
  let g : ℕ → ℝ := fun q =>
    if q = 0 then 0
    else (if Squarefree q then 1 else 0) *
      ((q : ℝ) / (Nat.totient q : ℝ)) ^ 4 *
      (if Nat.Coprime q a then 1 else 0)
  let h : ℕ → ℝ := fun n =>
    ∑ d ∈ Nat.divisors n, g d * (ArithmeticFunction.moebius (n / d) : ℝ)
  Summable (fun n : ℕ => |h (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ σ) ∧
  (∑' n : ℕ, |h (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ σ) ≤
    B * ((Nat.divisors a).card : ℝ)) := by
  intro σ hσ
  have hs : 0 < σ := by linarith
  let u : ℕ → ℝ := fun n =>
    30 * (1 / (n : ℝ) ^ (1 + σ)) + 16 * (1 / (n : ℝ) ^ (2 * σ))
  have hu (n : ℕ) : 0 ≤ u n := by dsimp [u]; positivity
  have su : Summable u :=
    ((Real.summable_one_div_nat_rpow.mpr (show 1 < 1 + σ by linarith)).mul_left 30).add
      ((Real.summable_one_div_nat_rpow.mpr (show 1 < 2 * σ by linarith)).mul_left 16)
  refine ⟨Real.exp (∑' n, u n), Real.exp_pos _, ?_⟩
  intro a ha g h
  let G : ArithmeticFunction ℝ := ⟨g, by simp [g]⟩
  let H : ArithmeticFunction ℝ := G * (↑μ : ArithmeticFunction ℝ)
  have hG : G.IsMultiplicative := by
    apply IsMultiplicative.iff_ne_zero.mpr
    constructor
    · change g 1 = 1
      simp [g]
    intro m n hm hn hmn
    change g (m * n) = g m * g n
    simp only [g, ite_eq_right hm, ite_eq_right hn, ite_eq_right (mul_ne_zero hm hn),
      Nat.totient_mul hmn, Nat.squarefree_mul hmn, Nat.coprime_mul_iff_left,
      Nat.cast_mul, mul_div_mul_comm, mul_pow]
    simp only [ite_and, mul_ite, ite_mul, zero_mul, mul_zero, one_mul, mul_one]
    split_ifs <;> ring
  have hH : H.IsMultiplicative := hG.mul isMultiplicative_moebius.intCast
  have eqH (n : ℕ) : H n = h n := by
    rw [show H = G * (↑μ : ArithmeticFunction ℝ) by rfl, ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal (fun d e => g d * (moebius e : ℝ))
  have powH {p : ℕ} (hp : p.Prime) (k : ℕ) :
      H (p ^ (k + 1)) = g (p ^ (k + 1)) - g (p ^ k) := by
    have S (l : ℕ) : g (p ^ l) = ∑ j ∈ range (l + 1), H (p ^ j) := by
      have eq : H * (↑ζ : ArithmeticFunction ℝ) = G := by
        dsimp only [H]
        rw [mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
      change G (p ^ l) = _
      rw [← eq, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    rw [S (k + 1), S k, sum_range_succ]
    ring
  have zg {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 2 ≤ k) : g (p ^ k) = 0 := by
    have hsq : ¬Squarefree (p ^ k) := by
      rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
      simp [show k ≠ 1 by omega]
    simp [g, hsq]
  let w := fun n : ℕ => |H n| / (n : ℝ) ^ σ
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have h1 : w 1 = 1 := by simp [w, hH.map_one]
  have hm {m n : ℕ} (hcop : m.Coprime n) : w (m * n) = w m * w n := by
    dsimp only [w]
    rw [hH.map_mul_of_coprime hcop, abs_mul, Nat.cast_mul,
      Real.mul_rpow (by positivity) (by positivity), div_mul_div_comm]
  have hfin {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 3 ≤ k) : w (p ^ k) = 0 := by
    cases k with
    | zero => omega
    | succ k =>
      simp only [w, powH hp, zg hp (show 2 ≤ k + 1 by omega), zg hp (show 2 ≤ k by omega),
        sub_zero, abs_zero, zero_div]
  simp_rw [← eqH]
  apply series_bound w hw h1 hm hfin a ha u hu su
  intro p hp
  have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p : ℝ) := by linarith
  have H1 : H p = g p - 1 := by
    simpa [show g 1 = 1 from hG.map_one] using powH hp 0
  have H2 : H (p ^ 2) = -g p := by
    simpa [zg hp (show 2 ≤ 2 by decide)] using powH hp 1
  have gp : g p = if p ∣ a then 0 else ((p : ℝ) / (p - 1 : ℝ)) ^ 4 := by
    simp [g, hp.ne_zero, hp.prime.squarefree, hp.coprime_iff_not_dvd, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, mul_ite]
  dsimp only [w]
  rw [H1, H2, abs_neg, Nat.cast_pow, ← Real.rpow_natCast_mul hp0.le]
  push_cast
  by_cases hpa : p ∣ a
  · rw [gp, ite_eq_left hpa]
    have hpow := Real.one_le_rpow (show 1 ≤ (p : ℝ) by linarith) hs.le
    have hd : 1 ≤ (a.factorization p : ℝ) := by
      exact_mod_cast hp.factorization_pos_of_dvd ha.ne' hpa
    have hex : 1 ≤ Real.exp (u p) := Real.one_le_exp (hu p)
    simp only [zero_sub, abs_neg, abs_one, abs_zero, zero_div, add_zero]
    have : 1 / (p : ℝ) ^ σ ≤ 1 := one_div_le_one_div_of_le (by norm_num) hpow |>.trans (by norm_num)
    nlinarith
  · rw [gp, ite_eq_right hpa, Nat.factorization_eq_zero_of_not_dvd hpa, Nat.cast_zero,
      zero_add, mul_one, abs_of_nonneg (by positivity : 0 ≤ ((p : ℝ) / (p - 1 : ℝ)) ^ 4)]
    have hr := ratio_bound p hp2
    refine le_trans ?_ (Real.add_one_le_exp (u p))
    dsimp only [u]
    rw [Real.rpow_add hp0, Real.rpow_one]
    have b1 := div_le_div_of_nonneg_right hr.2 (Real.rpow_pos_of_pos hp0 σ).le
    have b2 := div_le_div_of_nonneg_right hr.1 (Real.rpow_pos_of_pos hp0 (2 * σ)).le
    rw [div_div] at b1
    rw [mul_one_div, mul_one_div, add_assoc, add_comm 1]
    exact add_le_add_left (add_le_add b1 b2) 1
