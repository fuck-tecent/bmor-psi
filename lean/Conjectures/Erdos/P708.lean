import Mathlib
import Conjectures.Erdos.P708.Part046

/-
Erdős 708 · 区间内整除乘积所需的元素数

上界：John Tripodo，Two sites per input，Apache-2.0。
https://github.com/jjtripodo-lgtm/erdos-708-unrestricted/tree/4d3cbb35f8f42a0c0bc2720d5f7fafd251a838aa
同名目录 Part 分卷移植自 Erdos708/Unrestricted708.lean 及其依赖。按依赖关系合并，
调整证明、实例和局部选项以适配 4.36.0。Part015 用递推生成四列数表，Part026
保留每十二行的起点并按筛法递推补全中间行，全部数值仍经原始整数不等式逐项核验。
Erdos708.Unrestricted.signed 已覆盖有符号区间，取 W = max A 即得两项上界。
Erdos708/DeepMind708Spec.lean 的原始声明沿用 Formal Conjectures PR 8104，
版本 6933d7724cac36e49cf9d49e8863f6652ed52c00。
Copyright 2026 The Formal Conjectures Authors. 许可全文见仓库根目录 LICENSE。

精确基数的障碍：取相近素数的两两积，令区间中心为全部素数乘积的平方。
除中心外每个位置对这些素数的总赋值至多为一。由此得到的下界超过短区间长度。
-/

namespace WindowLower

open Finset

theorem cluster (k : ℕ) : ∃ N : ℕ, 2 ≤ N ∧ ∃ P : Finset ℕ, P.card = k ∧
    ∀ p ∈ P, Nat.Prime p ∧ N < p ∧ 3 * p ≤ 4 * N := by
  by_contra no_cluster
  let weight := Set.indicator {p : ℕ | Nat.Prime p} (fun p : ℕ => (1 : ℝ) / p)
  have nonneg : ∀ p, 0 ≤ weight p := fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _
  let total (bound : ℕ) := ∑ p ∈ range bound, weight p
  have partial_sum (bound : ℕ) : total bound + 8 * (k : ℝ) / bound ≤ total 8 + 8 * k := by
    induction bound using Nat.strong_induction_on with
    | ind bound induct =>
      by_cases short : bound < 8
      · refine add_le_add (sum_le_sum_of_subset_of_nonneg (range_mono short.le)
          (fun p _ _ => nonneg p)) ?_
        rcases bound.eq_zero_or_pos with zero | positive
        · rw [zero, Nat.cast_zero, div_zero]
          positivity
        exact div_le_self (by positivity) (by exact_mod_cast positive)
      let splitAt := (3 * bound + 4) / 4
      have enough : 3 ≤ splitAt := by unfold splitAt; omega
      have rate : 8 * splitAt ≤ 7 * bound := by unfold splitAt; omega
      have split_lt : splitAt < bound := by omega
      let tail := range bound \ range splitAt
      let primes := tail.filter Nat.Prime
      have count : primes.card ≤ k := by
        by_contra! many
        obtain ⟨subset, inside, size⟩ := exists_subset_card_eq many.le
        refine no_cluster ⟨splitAt - 1, by omega, subset, size, ?_⟩
        intro p member
        obtain ⟨in_tail, prime⟩ := mem_filter.mp (inside member)
        simp only [tail, mem_sdiff, mem_range] at in_tail
        refine ⟨prime, by omega, ?_⟩
        unfold splitAt at *
        omega
      have tail_bound : (∑ p ∈ tail, weight p) ≤ (k : ℝ) / splitAt := by
        calc
          _ = ∑ p ∈ primes, (1 : ℝ) / p := by
            rw [show primes = tail.filter Nat.Prime from rfl, sum_filter]
            refine sum_congr rfl ?_
            intro p _
            by_cases prime : Nat.Prime p <;> simp [weight, prime]
          _ ≤ ∑ _p ∈ primes, (1 : ℝ) / splitAt := by
            apply sum_le_sum
            intro p member
            have lower := (mem_sdiff.mp (mem_filter.mp member).1).2
            have lower' : splitAt ≤ p := Nat.le_of_not_gt (fun lt => lower (mem_range.mpr lt))
            exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < splitAt by omega))
              (by exact_mod_cast lower')
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
            exact div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
      have split_pos : (0 : ℝ) < splitAt := by exact_mod_cast (show 0 < splitAt by omega)
      have bound_pos : (0 : ℝ) < bound := by exact_mod_cast (show 0 < bound by omega)
      have reserve : (k : ℝ) / splitAt + 8 * k / bound ≤ 8 * k / splitAt := by
        have ratio : 8 * (splitAt : ℝ) ≤ 7 * bound := by exact_mod_cast rate
        field_simp
        nlinarith [mul_le_mul_of_nonneg_left ratio (Nat.cast_nonneg (α := ℝ) k)]
      have combine : (∑ p ∈ tail, weight p) + total splitAt = total bound :=
        sum_sdiff (range_mono split_lt.le)
      linarith only [combine, tail_bound, reserve, induct splitAt split_lt]
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := total 8 + 8 * k) nonneg ?_
  exact fun bound => (le_add_of_nonneg_right (by positivity)).trans (partial_sum bound)

end WindowLower

namespace WindowLower

theorem products (n N : ℕ) (P : Finset ℕ) (hn : 100 ≤ n) (hc : P.card = n / 3)
    (hN : 2 ≤ N) (hp : ∀ p ∈ P, Nat.Prime p ∧ N < p ∧ 3 * p ≤ 4 * N) :
    ∃ (A : Finset ℕ) (M : ℕ), A.card = n ∧ (∀ a ∈ A, 2 ≤ a) ∧
      IsGreatest (A : Set ℕ) M ∧ M ≤ 2 * N ^ 2 ∧
      ∀ a ∈ A, ∃ p ∈ P, ∃ q ∈ P, a = p * q := by
  obtain ⟨S, hS, hfour⟩ := Finset.exists_subset_card_eq (show 4 ≤ P.card by omega)
  let pairs := S ×ˢ (P \ S)
  let mul : ℕ × ℕ → ℕ := fun pair => pair.1 * pair.2
  have hinj : Set.InjOn mul ↑pairs := by
    rintro ⟨p, q⟩ hpair ⟨r, s⟩ hother heq
    obtain ⟨hpS, _⟩ := Finset.mem_product.mp hpair
    obtain ⟨hrS, hs⟩ := Finset.mem_product.mp hother
    obtain ⟨hsP, hsS⟩ := Finset.mem_sdiff.mp hs
    have hprime := (hp p (hS hpS)).1
    change p * q = r * s at heq
    have hdvd : p ∣ r * s := heq ▸ dvd_mul_right p q
    rcases hprime.dvd_mul.mp hdvd with hpr | hps
    · have hpr' := (Nat.prime_dvd_prime_iff_eq hprime (hp r (hS hrS)).1).mp hpr
      subst r
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hprime.pos heq)
    · have hps' := (Nat.prime_dvd_prime_iff_eq hprime (hp s hsP).1).mp hps
      exact False.elim (hsS (hps' ▸ hpS))
  have hcount : n ≤ (pairs.image mul).card := by
    rw [Finset.card_image_of_injOn hinj, show pairs = S ×ˢ (P \ S) from rfl,
      Finset.card_product, Finset.card_sdiff_of_subset hS, hfour, hc]
    omega
  obtain ⟨A, hsub, hcard⟩ := Finset.exists_subset_card_eq hcount
  have hprod : ∀ a ∈ A, ∃ p ∈ P, ∃ q ∈ P, a = p * q := by
    intro a ha
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp (hsub ha)
    obtain ⟨hpS, hq⟩ := Finset.mem_product.mp hpq
    exact ⟨p, hS hpS, q, (Finset.mem_sdiff.mp hq).1, rfl⟩
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨A, A.max' hne, hcard, ?_, A.isGreatest_max' hne, ?_, hprod⟩
  · intro a ha
    obtain ⟨p, hpP, q, hqP, rfl⟩ := hprod a ha
    exact le_trans (show 2 * 1 ≤ p * q from
      Nat.mul_le_mul (hN.trans (hp p hpP).2.1.le) (hp q hqP).1.pos) le_rfl
  · obtain ⟨p, hpP, q, hqP, heq⟩ := hprod _ (A.max'_mem hne)
    rw [heq]
    nlinarith only [Nat.mul_le_mul (hp p hpP).2.2 (hp q hqP).2.2, sq_nonneg N]

end WindowLower

namespace WindowLower

private def weight (P : Finset ℕ) (n : ℕ) : ℕ := ∑ p ∈ P, n.factorization p

private theorem weight_prime (P : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) (hmem : p ∈ P) :
    weight P p = 1 := by
  simp [weight, hp.factorization, Finsupp.single_apply, hmem]

private theorem weight_mul (P : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight P (a * b) = weight P a + weight P b := by
  simp only [weight, Nat.factorization_mul ha hb, Finsupp.add_apply, Finset.sum_add_distrib]

private theorem weight_prod {α : Type} (P : Finset ℕ) {S : Finset α} {f : α → ℕ}
    (h : ∀ a ∈ S, f a ≠ 0) : weight P (∏ a ∈ S, f a) = ∑ a ∈ S, weight P (f a) := by
  simp only [weight, Nat.factorization_prod_apply h]
  exact Finset.sum_comm

private theorem weight_zero (P : Finset ℕ) {n : ℕ} (h : ∀ p ∈ P, ¬ p ∣ n) :
    weight P n = 0 := by
  exact Finset.sum_eq_zero fun p hp => Nat.factorization_eq_zero_of_not_dvd (h p hp)

private theorem weight_le_one (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : n ≠ 0) (h : ∀ p ∈ P, ∀ q ∈ P, ¬ p * q ∣ n) : weight P n ≤ 1 := by
  by_cases hex : ∃ p ∈ P, p ∣ n
  · obtain ⟨p, hmem, d, rfl⟩ := hex
    have hd : ∀ q ∈ P, ¬ q ∣ d := fun q hq hdiv =>
      h p hmem q hq (mul_dvd_mul_left p hdiv)
    rw [weight_mul P (hp p hmem).ne_zero (right_ne_zero_of_mul hn),
      weight_prime P (hp p hmem) hmem, weight_zero P hd, Nat.add_zero]
  · rw [weight_zero P (fun p hmem hdiv => hex ⟨p, hmem, hdiv⟩)]
    exact Nat.zero_le _

theorem obstruct (P A : Finset ℕ) (N M : ℕ) (hp : ∀ p ∈ P, Nat.Prime p ∧ N < p)
    (hN : 2 ≤ N) (hM : M ≤ 2*N^2) (ha : ∀ a ∈ A, ∃ p ∈ P, ∃ q ∈ P, a = p*q) :
    ∃ t : ℤ, ∀ B : Finset ℤ, B ⊆ Finset.Ico t (t+M) →
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b → 2*A.card ≤ B.card + 2*P.card := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a, haA⟩
  · exact ⟨0, fun B _ _ => by simp [hA]⟩
  let base := ∏ p ∈ P, p
  let center := base * base
  have hpos : ∀ p ∈ P, p ≠ 0 := fun p h => (hp p h).1.ne_zero
  have hb : base ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hpair (p : ℕ) (hpm : p ∈ P) (q : ℕ) (hqm : q ∈ P) :
      N ^ 2 < p*q ∧ p*q ∣ center := by
    constructor
    · have hp' := (hp p hpm).2
      have hq' := (hp q hqm).2
      nlinarith
    · exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun p => p) hpm)
        (Finset.dvd_prod_of_mem (fun p => p) hqm)
  have hlarge : N ^ 2 < center := by
    obtain ⟨p, hpm, q, hqm, _⟩ := ha a haA
    exact (hpair p hpm q hqm).1.trans_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero hb hb)) (hpair p hpm q hqm).2)
  have hcenter : weight P center = 2 * P.card := by
    have hbase : weight P base = P.card := by
      rw [show base = ∏ p ∈ P, p from rfl, weight_prod P (f := fun p => p) hpos]
      exact (Finset.sum_congr rfl (fun p hp' => weight_prime P (hp p hp').1 hp')).trans
        (by simp)
    rw [show center = base * base from rfl, weight_mul P hb hb, hbase, two_mul]
  have hap : ∀ a ∈ A, a ≠ 0 := by
    intro x hx
    obtain ⟨p, hpm, q, hqm, rfl⟩ := ha x hx
    exact mul_ne_zero (hpos p hpm) (hpos q hqm)
  have hleft : weight P (∏ a ∈ A, a) = 2 * A.card := by
    rw [weight_prod P (f := fun a => a) hap]
    calc
      _ = ∑ _a ∈ A, (2 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        obtain ⟨p, hpm, q, hqm, rfl⟩ := ha x hx
        rw [weight_mul P (hpos p hpm) (hpos q hqm), weight_prime P (hp p hpm).1 hpm,
          weight_prime P (hp q hqm).1 hqm]
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨(center : ℤ) - (↑(N^2) : ℤ), ?_⟩
  intro B hB hdiv
  have hdist (b : ℤ) (hmem : b ∈ B) : (b - (center : ℤ)).natAbs ≤ N^2 := by
    have hint := Finset.mem_Ico.mp (hB hmem)
    omega
  have hbp : ∀ b ∈ B, b.natAbs ≠ 0 := by
    intro b hmem
    have hd := hdist b hmem
    omega
  have hnat : (∏ a ∈ A, a) ∣ ∏ b ∈ B, b.natAbs := by
    simpa only [Int.natAbs_prod, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv
  have hmono := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr hap) (Finset.prod_ne_zero_iff.mpr hbp)).mpr hnat
  calc
    2 * A.card = weight P (∏ a ∈ A, a) := hleft.symm
    _ ≤ weight P (∏ b ∈ B, b.natAbs) := Finset.sum_le_sum fun p _ => hmono p
    _ = ∑ b ∈ B, weight P b.natAbs := weight_prod P hbp
    _ ≤ ∑ b ∈ B, (1 + if b = (center : ℤ) then 2 * P.card else 0) := by
      refine Finset.sum_le_sum ?_
      intro b hmem
      by_cases hc : b = (center : ℤ)
      · rw [ite_eq_left hc, hc, Int.natAbs_natCast, hcenter]
        omega
      rw [ite_eq_right hc, Nat.add_zero]
      apply weight_le_one P (fun p h => (hp p h).1) (hbp b hmem)
      intro p hpm q hqm hdvd
      obtain ⟨hlt, hdc⟩ := hpair p hpm q hqm
      have hdint : ((p*q : ℕ) : ℤ) ∣ b := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd)
      have hsub := dvd_sub hdint (Int.natCast_dvd_natCast.mpr hdc)
      apply hc
      exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hsub (by
        rw [Int.natAbs_natCast]
        exact (hdist b hmem).trans_lt hlt))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' B (center : ℤ) (fun _ => 2 * P.card)]
      simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]
      split <;> omega

end WindowLower

theorem Conjectures.Erdos.P708 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let cover (n : ℕ) (budget : ℕ → Prop) := ∀ (A : Finset ℕ) (M : ℕ),
  A.card=n → (∀ a ∈ A, 2 ≤ a) → IsGreatest (A : Set ℕ) M → ∀ t : ℤ,
    ∃ B : Finset ℤ, B ⊆ Finset.Ico t (t+M) ∧ budget B.card ∧
      (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b;
(∀ᶠ n : ℕ in atTop, ¬ ∃ g : ℕ, cover n (fun b => b=g)) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, cover n (fun b => (b : ℝ) ≤ (2+ε)*n)) ∧
  ∀ n : ℕ, 1 ≤ n → cover n (fun b => b ≤ 2*n)
)) := by
  have upper (n : ℕ) (A : Finset ℕ) (M : ℕ) (hcard : A.card = n)
      (hmin : ∀ a ∈ A, 2 ≤ a) (hmax : IsGreatest (A : Set ℕ) M) (t : ℤ) :
      ∃ B : Finset ℤ, B ⊆ Finset.Ico t (t + M) ∧ B.card ≤ 2 * n ∧
        (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b := by
    have rangeBound : ∀ a ∈ A, 0 < a ∧ a ≤ M :=
      fun a ha => ⟨lt_of_lt_of_le (by norm_num) (hmin a ha), hmax.2 ha⟩
    simpa only [hcard, Nat.cast_prod] using Erdos708.Unrestricted.signed A t M rangeBound
  refine ⟨Filter.eventually_atTop.2 ⟨100, ?_⟩, ?_, fun n _ => upper n⟩
  · intro n hn
    rintro ⟨g, uniform⟩
    have short : IsGreatest (↑(Finset.Icc 2 (n+1)) : Set ℕ) (n+1) := by
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, fun _ ha => (Finset.mem_Icc.mp ha).2⟩
    obtain ⟨small, hsmall, hsize, _⟩ := uniform (Finset.Icc 2 (n+1)) (n+1)
      (by rw [Nat.card_Icc]; omega) (fun _ ha => (Finset.mem_Icc.mp ha).1) short 0
    have limit : g ≤ n+1 := by
      rw [← hsize]
      simpa using Finset.card_le_card hsmall
    obtain ⟨N, hN, P, hcount, hp⟩ := WindowLower.cluster (n / 3)
    obtain ⟨A, M, hcard, hmin, hmax, hwidth, hpairs⟩ :=
      WindowLower.products n N P hn hcount hN hp
    obtain ⟨t, cost⟩ := WindowLower.obstruct P A N M
      (fun p hmem => ⟨(hp p hmem).1, (hp p hmem).2.1⟩) hN hwidth hpairs
    obtain ⟨B, hB, hg, hdvd⟩ := uniform A M hcard hmin hmax t
    have lower := cost B hB hdvd
    omega
  · intro ε hε
    refine Filter.Eventually.of_forall ?_
    intro n A M hcard hmin hmax t
    obtain ⟨B, hB, hsize, hdvd⟩ := upper n A M hcard hmin hmax t
    refine ⟨B, hB, ?_, hdvd⟩
    calc
      (B.card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hsize
      _ ≤ (2 + ε) * n := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity)
