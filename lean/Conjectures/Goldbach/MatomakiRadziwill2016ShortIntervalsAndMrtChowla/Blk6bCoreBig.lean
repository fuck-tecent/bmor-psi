import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Base
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk2Scales
import Conjectures.Goldbach.MatomakiRadziwill2016ShortIntervalsAndMrtChowla.Blk6aRamare

namespace Mr2016
noncomputable section
open Real Finset

/-! # Block 6, part b (helper h_e2): MR Lemma 13 without Shiu and the `J ≥ 2` core

MR 2016 Lemma 13 is proved by iterating one Cauchy--Schwarz step on the coefficients of
`Q(s) ^ l A(s)`; together with MR Lemma 12 (`blk6_lemma12`) at every scale `j ≤ J`, the
measurable partition `D_1, ..., D_J` of `T₀ < |t| ≤ T` by the first scale on which all block
prime polynomials are small, and the moment trick of MR section 8.2, this gives
`blk6_core_big`.  The top scale `J` is small everywhere on `T₀ < |t| ≤ T` by `G3Hyp`, so the
set `U` of MR section 8.3 is empty.  Parameters: `alpha j = 1/4 - 1/(8 j)`,
`H j = j ^ 2 * P₁ ^ (1/50)`, `P₀ = exp 1000`. -/

/-! ### MR Lemma 13 without Shiu

The coefficients of `Q(s) ^ l * A(s)` are controlled by iterating one Cauchy--Schwarz step on the
prime factor that is split off.  The weight `(w + 1) ... (w + l)` is at most `l! 2 ^ l 2 ^ w`,
and the mean of `2 ^ w(m)` over `m > M` (with `w(m)` the number of primes of the window dividing
`m`) is bounded by an Euler product over that window.  No Shiu bound is needed. -/

/-- Number of elements of `S` dividing `n`. -/
private def blk6b_om (S : Finset ℕ) (n : ℕ) : ℕ := (S.filter (fun p => p ∣ n)).card

/-- Coefficients of `(∑_{p ∈ S} c p p^(-s)) * (∑_n b n n^(-s))`. -/
private def blk6b_conv (S : Finset ℕ) (c b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ S, if p ∣ n then c p * b (n / p) else 0

private def blk6b_iter (S : Finset ℕ) (c a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => a
  | k + 1 => blk6b_conv S c (blk6b_iter S c a k)

/-- The weight `(x + 1) (x + 2) ... (x + k)`. -/
private def blk6b_F (k x : ℕ) : ℝ := ∏ i ∈ Finset.range k, ((x : ℝ) + 1 + (i : ℝ))

private theorem blk6b_cont_sum (s : Finset ℕ) (g : ℕ → ℂ) :
    Continuous fun t : ℝ => ∑ n ∈ s, g n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) := by
  refine continuous_finsetSum _ (fun n _ => continuous_const.mul ?_)
  refine Continuous.const_cpow ?_ (Or.inr ?_)
  · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  · intro t h
    have h2 := congrArg Complex.re h
    simp at h2

private theorem blk6b_conv_supp {S : Finset ℕ} {c b : ℕ → ℂ} {N K : ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ K) (hb : ∀ n, n ∉ Finset.Icc 1 N → b n = 0) :
    ∀ n, n ∉ Finset.Icc 1 (N * K) → blk6b_conv S c b n = 0 := by
  intro n hn
  unfold blk6b_conv
  refine Finset.sum_eq_zero (fun p hp => ?_)
  split_ifs with hpn
  · obtain ⟨hp1, hpK⟩ := hS p hp
    obtain ⟨k, rfl⟩ := hpn
    rw [Nat.mul_div_cancel_left k (by omega)]
    have hk : k ∉ Finset.Icc 1 N := by
      intro hk
      apply hn
      rw [Finset.mem_Icc] at hk ⊢
      refine ⟨le_trans (by norm_num) (Nat.mul_le_mul hp1 hk.1), ?_⟩
      calc p * k ≤ K * N := Nat.mul_le_mul hpK hk.2
        _ = N * K := Nat.mul_comm K N
    rw [hb k hk, mul_zero]
  · rfl

private theorem blk6b_conv_mul (S : Finset ℕ) (c b : ℕ → ℂ) (N K : ℕ) (s : ℂ)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ K) (hb : ∀ n, n ∉ Finset.Icc 1 N → b n = 0) :
    (∑ p ∈ S, c p * (p : ℂ) ^ (-s)) * GoldbachMV74.dirichletPoly b N s =
      GoldbachMV74.dirichletPoly (blk6b_conv S c b) (N * K) s := by
  unfold GoldbachMV74.dirichletPoly blk6b_conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  obtain ⟨hp1, hpK⟩ := hS p hp
  have hp0 : 0 < p := by omega
  have hsub : (Finset.Icc 1 N).image (fun m => p * m) ⊆ Finset.Icc 1 (N * K) := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    rw [Finset.mem_Icc] at hm ⊢
    refine ⟨le_trans (by norm_num) (Nat.mul_le_mul hp1 hm.1), ?_⟩
    calc p * m ≤ K * N := Nat.mul_le_mul hpK hm.2
      _ = N * K := Nat.mul_comm K N
  have hzero : ∀ n ∈ Finset.Icc 1 (N * K), n ∉ (Finset.Icc 1 N).image (fun m => p * m) →
      (if p ∣ n then c p * b (n / p) else 0) * (n : ℂ) ^ (-s) = 0 := by
    intro n _ hnot
    split_ifs with hpn
    · obtain ⟨m, rfl⟩ := hpn
      rw [Nat.mul_div_cancel_left m hp0]
      have hm : m ∉ Finset.Icc 1 N := fun hm => hnot (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      rw [hb m hm, mul_zero, zero_mul]
    · rw [zero_mul]
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hp0 h)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [show p ∣ p * m from Dvd.intro m rfl, ↓reduceIte]
  rw [Nat.mul_div_cancel_left m hp0, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  ring

private theorem blk6b_iter_supp {S : Finset ℕ} {c a : ℕ → ℂ} {N K : ℕ}
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ K) (ha : ∀ n, n ∉ Finset.Icc 1 N → a n = 0) (k : ℕ) :
    ∀ n, n ∉ Finset.Icc 1 (N * K ^ k) → blk6b_iter S c a k n = 0 := by
  induction k with
  | zero => simpa [blk6b_iter] using ha
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact blk6b_conv_supp hS ih

private theorem blk6b_iter_poly (S : Finset ℕ) (c a : ℕ → ℂ) (N K : ℕ) (s : ℂ)
    (hS : ∀ p ∈ S, 1 ≤ p ∧ p ≤ K) (ha : ∀ n, n ∉ Finset.Icc 1 N → a n = 0) (k : ℕ) :
    (∑ p ∈ S, c p * (p : ℂ) ^ (-s)) ^ k * GoldbachMV74.dirichletPoly a N s =
      GoldbachMV74.dirichletPoly (blk6b_iter S c a k) (N * K ^ k) s := by
  induction k with
  | zero => simp [blk6b_iter]
  | succ k ih =>
    rw [pow_succ, mul_comm ((∑ p ∈ S, c p * (p : ℂ) ^ (-s)) ^ k), mul_assoc, ih,
      blk6b_conv_mul S c _ _ K s hS (blk6b_iter_supp hS ha k), pow_succ, ← mul_assoc]
    rfl

private theorem blk6b_om_mul_le {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p : ℕ} (hp : p.Prime)
    (m : ℕ) : blk6b_om S (p * m) ≤ blk6b_om S m + 1 := by
  unfold blk6b_om
  calc (S.filter (fun q => q ∣ p * m)).card ≤ (insert p (S.filter (fun q => q ∣ m))).card := by
        refine Finset.card_le_card (fun q hq => ?_)
        rw [Finset.mem_filter] at hq
        rw [Finset.mem_insert, Finset.mem_filter]
        rcases (Nat.Prime.dvd_mul (hS q hq.1)).mp hq.2 with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq (hS q hq.1) hp).mp h)
        · exact Or.inr ⟨hq.1, h⟩
    _ ≤ (S.filter (fun q => q ∣ m)).card + 1 := Finset.card_insert_le _ _

private theorem blk6b_conv_sq_le (S : Finset ℕ) (c b : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (n : ℕ) :
    ‖blk6b_conv S c b n‖ ^ 2 ≤
      (blk6b_om S n : ℝ) * ∑ p ∈ S, if p ∣ n then ‖b (n / p)‖ ^ 2 else 0 := by
  have h1 : blk6b_conv S c b n = ∑ p ∈ S.filter (fun p => p ∣ n), c p * b (n / p) := by
    unfold blk6b_conv
    rw [Finset.sum_filter]
  have h2 : (∑ p ∈ S, if p ∣ n then ‖b (n / p)‖ ^ 2 else 0) =
      ∑ p ∈ S.filter (fun p => p ∣ n), ‖b (n / p)‖ ^ 2 := by
    rw [Finset.sum_filter]
  rw [h1, h2]
  have h3 : ‖∑ p ∈ S.filter (fun p => p ∣ n), c p * b (n / p)‖ ≤
      ∑ p ∈ S.filter (fun p => p ∣ n), ‖b (n / p)‖ := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun p _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc p)
  have h4 := sq_sum_le_card_mul_sum_sq (s := S.filter (fun p => p ∣ n))
    (f := fun p => ‖b (n / p)‖)
  calc ‖∑ p ∈ S.filter (fun p => p ∣ n), c p * b (n / p)‖ ^ 2
      ≤ (∑ p ∈ S.filter (fun p => p ∣ n), ‖b (n / p)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ ≤ _ := h4

private theorem blk6b_cs_step {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (c b : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hwm : ∀ p m, w (p * m) = w p * w m) (F : ℕ → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hFm : Monotone F)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, F (blk6b_om S n) * w n * ‖blk6b_conv S c b n‖ ^ 2 ≤
      (∑ p ∈ S, w p) * ∑ m ∈ Finset.Icc 1 N,
        F (blk6b_om S m + 1) * ((blk6b_om S m : ℝ) + 1) * w m * ‖b m‖ ^ 2 := by
  have step1 : ∑ n ∈ Finset.Icc 1 N, F (blk6b_om S n) * w n * ‖blk6b_conv S c b n‖ ^ 2 ≤
      ∑ p ∈ S, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then
        F (blk6b_om S n) * (blk6b_om S n : ℝ) * w n * ‖b (n / p)‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have h1 := blk6b_conv_sq_le S c b hc n
    have h2 : 0 ≤ F (blk6b_om S n) * w n := mul_nonneg (hF0 _) (hw0 n)
    calc F (blk6b_om S n) * w n * ‖blk6b_conv S c b n‖ ^ 2
        ≤ F (blk6b_om S n) * w n * ((blk6b_om S n : ℝ) *
            ∑ p ∈ S, if p ∣ n then ‖b (n / p)‖ ^ 2 else 0) := mul_le_mul_of_nonneg_left h1 h2
      _ = ∑ p ∈ S, if p ∣ n then
            F (blk6b_om S n) * (blk6b_om S n : ℝ) * w n * ‖b (n / p)‖ ^ 2 else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          split_ifs <;> ring
  refine le_trans step1 ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun p hp => ?_)
  have hpp := hS p hp
  have hp0 : 0 < p := hpp.pos
  rw [← Finset.sum_filter]
  have hsub : (Finset.Icc 1 N).filter (fun n => p ∣ n) ⊆
      (Finset.Icc 1 N).image (fun m => p * m) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩ := hn
    refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
    rw [Finset.mem_Icc]
    constructor
    · rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        simp at hn1
      · exact h
    · exact le_trans (Nat.le_mul_of_pos_left m hp0) hnN
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n),
        F (blk6b_om S n) * (blk6b_om S n : ℝ) * w n * ‖b (n / p)‖ ^ 2
      ≤ ∑ n ∈ (Finset.Icc 1 N).image (fun m => p * m),
          F (blk6b_om S n) * (blk6b_om S n : ℝ) * w n * ‖b (n / p)‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ?_)
        have := hF0 (blk6b_om S n)
        have := hw0 n
        positivity
    _ = ∑ m ∈ Finset.Icc 1 N, F (blk6b_om S (p * m)) * (blk6b_om S (p * m) : ℝ) * w (p * m) *
          ‖b (p * m / p)‖ ^ 2 := by
        rw [Finset.sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hp0 h)]
    _ ≤ ∑ m ∈ Finset.Icc 1 N, w p * (F (blk6b_om S m + 1) * ((blk6b_om S m : ℝ) + 1) * w m *
          ‖b m‖ ^ 2) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [Nat.mul_div_cancel_left m hp0, hwm]
        have h1 := blk6b_om_mul_le hS hpp m
        have h2 : F (blk6b_om S (p * m)) ≤ F (blk6b_om S m + 1) := hFm h1
        have h3 : (blk6b_om S (p * m) : ℝ) ≤ (blk6b_om S m : ℝ) + 1 := by exact_mod_cast h1
        have h4 : 0 ≤ F (blk6b_om S (p * m)) := hF0 _
        have h5 : 0 ≤ w p * w m * ‖b m‖ ^ 2 := by
          have := hw0 p
          have := hw0 m
          positivity
        have h6 : (0 : ℝ) ≤ (blk6b_om S (p * m) : ℝ) := Nat.cast_nonneg _
        calc F (blk6b_om S (p * m)) * (blk6b_om S (p * m) : ℝ) * (w p * w m) * ‖b m‖ ^ 2
            = (F (blk6b_om S (p * m)) * (blk6b_om S (p * m) : ℝ)) * (w p * w m * ‖b m‖ ^ 2) := by
              ring
          _ ≤ (F (blk6b_om S m + 1) * ((blk6b_om S m : ℝ) + 1)) * (w p * w m * ‖b m‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ h5
              exact mul_le_mul h2 h3 h6 (le_trans h4 h2)
          _ = _ := by ring
    _ = w p * ∑ m ∈ Finset.Icc 1 N,
          F (blk6b_om S m + 1) * ((blk6b_om S m : ℝ) + 1) * w m * ‖b m‖ ^ 2 := by
        rw [Finset.mul_sum]

private theorem blk6b_F_nonneg (k x : ℕ) : 0 ≤ blk6b_F k x := by
  unfold blk6b_F
  exact Finset.prod_nonneg (fun i _ => by positivity)

private theorem blk6b_F_zero (x : ℕ) : blk6b_F 0 x = 1 := by
  simp [blk6b_F]

private theorem blk6b_F_mono (k : ℕ) : Monotone (blk6b_F k) := by
  intro x y hxy
  unfold blk6b_F
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
  have : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  linarith

private theorem blk6b_F_succ (k x : ℕ) :
    blk6b_F k (x + 1) * ((x : ℝ) + 1) = blk6b_F (k + 1) x := by
  unfold blk6b_F
  rw [Finset.prod_range_succ' (fun i => (x : ℝ) + 1 + (i : ℝ)) k]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    ring
  · push_cast
    ring

private theorem blk6b_F_le (k x : ℕ) : blk6b_F k x ≤ (k.factorial : ℝ) * 2 ^ k * 2 ^ x := by
  have h1 : blk6b_F k x = (((x + 1).ascFactorial k : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    unfold blk6b_F
    refine Finset.prod_congr rfl (fun i _ => ?_)
    push_cast
    ring
  rw [h1, Nat.ascFactorial_eq_factorial_mul_choose]
  have h2 : (x + k).choose k ≤ 2 ^ (x + k) := Nat.choose_le_two_pow _ _
  have h3 : (((x + k).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (x + k) := by exact_mod_cast h2
  push_cast
  calc (k.factorial : ℝ) * ((x + k).choose k : ℝ) ≤ (k.factorial : ℝ) * (2 : ℝ) ^ (x + k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (k.factorial : ℝ) * 2 ^ k * 2 ^ x := by rw [pow_add]; ring

private theorem blk6b_iter_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (c a : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hwm : ∀ p m, w (p * m) = w p * w m) (N k : ℕ) : ∀ j : ℕ,
    ∑ n ∈ Finset.Icc 1 N, blk6b_F j (blk6b_om S n) * w n * ‖blk6b_iter S c a k n‖ ^ 2 ≤
      (∑ p ∈ S, w p) ^ k *
        ∑ m ∈ Finset.Icc 1 N, blk6b_F (j + k) (blk6b_om S m) * w m * ‖a m‖ ^ 2 := by
  induction k with
  | zero => intro j; simp [blk6b_iter]
  | succ k ih =>
    intro j
    have hW : 0 ≤ ∑ p ∈ S, w p := Finset.sum_nonneg (fun p _ => hw0 p)
    have hstep := blk6b_cs_step hS c (blk6b_iter S c a k) hc w hw0 hwm (blk6b_F j)
      (blk6b_F_nonneg j) (blk6b_F_mono j) N
    have heq : ∑ m ∈ Finset.Icc 1 N, blk6b_F j (blk6b_om S m + 1) * ((blk6b_om S m : ℝ) + 1) *
        w m * ‖blk6b_iter S c a k m‖ ^ 2 =
        ∑ m ∈ Finset.Icc 1 N, blk6b_F (j + 1) (blk6b_om S m) * w m *
          ‖blk6b_iter S c a k m‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← blk6b_F_succ]
    calc ∑ n ∈ Finset.Icc 1 N, blk6b_F j (blk6b_om S n) * w n *
          ‖blk6b_iter S c a (k + 1) n‖ ^ 2
        ≤ (∑ p ∈ S, w p) * ∑ m ∈ Finset.Icc 1 N, blk6b_F (j + 1) (blk6b_om S m) * w m *
            ‖blk6b_iter S c a k m‖ ^ 2 := by
          rw [← heq]
          exact hstep
      _ ≤ (∑ p ∈ S, w p) * ((∑ p ∈ S, w p) ^ k *
            ∑ m ∈ Finset.Icc 1 N, blk6b_F (j + 1 + k) (blk6b_om S m) * w m * ‖a m‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (ih (j + 1)) hW
      _ = _ := by
          rw [show j + 1 + k = j + (k + 1) by omega, pow_succ]
          ring

private theorem blk6b_sum_mult (d A B : ℕ) (hd : 0 < d) :
    ∑ m ∈ (Finset.Ioc A B).filter (fun m => d ∣ m), ((m : ℝ) ^ 2)⁻¹ ≤
      2 / ((d : ℝ) * ((A : ℝ) + 1)) := by
  have hsub : (Finset.Ioc A B).filter (fun m => d ∣ m) ⊆
      (Finset.Ioc (A / d) B).image (fun k => d * k) := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Ioc] at hm
    obtain ⟨⟨hAm, hmB⟩, ⟨k, rfl⟩⟩ := hm
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    rw [Finset.mem_Ioc]
    constructor
    · by_contra h
      push Not at h
      have : d * k ≤ A := le_trans (Nat.mul_le_mul_left d h) (Nat.mul_div_le A d)
      omega
    · exact le_trans (Nat.le_mul_of_pos_left k hd) hmB
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : (0 : ℝ) < ((A / d : ℕ) : ℝ) + 1 := by positivity
  have hle : (A : ℝ) + 1 ≤ (d : ℝ) * (((A / d : ℕ) : ℝ) + 1) := by
    have h0 : A < d * (A / d + 1) := Nat.lt_mul_div_succ A hd
    have h1 : A + 1 ≤ d * (A / d + 1) := h0
    exact_mod_cast h1
  calc ∑ m ∈ (Finset.Ioc A B).filter (fun m => d ∣ m), ((m : ℝ) ^ 2)⁻¹
      ≤ ∑ m ∈ (Finset.Ioc (A / d) B).image (fun k => d * k), ((m : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ = ∑ k ∈ Finset.Ioc (A / d) B, (((d * k : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [Finset.sum_image (by intro x _ y _ h; exact Nat.eq_of_mul_eq_mul_left hd h)]
    _ = ((d : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.Ioc (A / d) B, ((k : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        push_cast
        rw [mul_pow, mul_inv]
    _ ≤ ((d : ℝ) ^ 2)⁻¹ * (2 / (((A / d : ℕ) : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc ∑ k ∈ Finset.Ioc (A / d) B, ((k : ℝ) ^ 2)⁻¹
            ≤ ∑ k ∈ Finset.Ioo (A / d) (B + 1), ((k : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
                (fun k _ _ => by positivity)
              rw [Finset.mem_Ioc] at hk
              rw [Finset.mem_Ioo]
              omega
          _ ≤ 2 / (((A / d : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
    _ = 2 / ((d : ℝ) * ((d : ℝ) * (((A / d : ℕ) : ℝ) + 1))) := by
        field_simp
    _ ≤ 2 / ((d : ℝ) * ((A : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hle hd0.le

private theorem blk6b_sum_two_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (A B : ℕ) :
    ∑ m ∈ Finset.Ioc A B, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹ ≤
      2 / ((A : ℝ) + 1) * Real.exp (∑ p ∈ S, ((p : ℝ))⁻¹) := by
  have h1 : ∀ m : ℕ, (2 : ℝ) ^ blk6b_om S m =
      ∑ t ∈ S.powerset, ∏ p ∈ t, (if p ∣ m then (1 : ℝ) else 0) := by
    intro m
    rw [← Finset.prod_one_add]
    have h : ∀ p ∈ S, (1 : ℝ) + (if p ∣ m then 1 else 0) = if p ∣ m then 2 else 1 := by
      intro p _
      split_ifs <;> norm_num
    rw [Finset.prod_congr rfl h, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
      mul_one]
    rfl
  have h2 : ∀ t ∈ S.powerset, ∑ m ∈ Finset.Ioc A B,
      (∏ p ∈ t, (if p ∣ m then (1 : ℝ) else 0)) * ((m : ℝ) ^ 2)⁻¹ ≤
        2 / ((A : ℝ) + 1) * ∏ p ∈ t, ((p : ℝ))⁻¹ := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have htp : ∀ p ∈ t, p.Prime := fun p hp => hS p (ht hp)
    have hd0 : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (htp p hp).pos)
    calc ∑ m ∈ Finset.Ioc A B, (∏ p ∈ t, (if p ∣ m then (1 : ℝ) else 0)) * ((m : ℝ) ^ 2)⁻¹
        ≤ ∑ m ∈ (Finset.Ioc A B).filter (fun m => (∏ p ∈ t, p) ∣ m), ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [Finset.prod_boole]
          split_ifs with hall hdm hdm
          · simp
          · exact absurd (Finset.prod_primes_dvd m (fun p hp => (htp p hp).prime) hall) hdm
          · rw [zero_mul]
            positivity
          · rw [zero_mul]
      _ ≤ 2 / (((∏ p ∈ t, p : ℕ) : ℝ) * ((A : ℝ) + 1)) := blk6b_sum_mult _ A B hd0
      _ = 2 / ((A : ℝ) + 1) * ∏ p ∈ t, ((p : ℝ))⁻¹ := by
          rw [Finset.prod_inv_distrib, Nat.cast_prod]
          field_simp
  calc ∑ m ∈ Finset.Ioc A B, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹
      = ∑ t ∈ S.powerset, ∑ m ∈ Finset.Ioc A B,
          (∏ p ∈ t, (if p ∣ m then (1 : ℝ) else 0)) * ((m : ℝ) ^ 2)⁻¹ := by
        simp_rw [h1, Finset.sum_mul]
        rw [Finset.sum_comm]
    _ ≤ ∑ t ∈ S.powerset, 2 / ((A : ℝ) + 1) * ∏ p ∈ t, ((p : ℝ))⁻¹ := Finset.sum_le_sum h2
    _ = 2 / ((A : ℝ) + 1) * ∏ p ∈ S, (1 + ((p : ℝ))⁻¹) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]
    _ ≤ 2 / ((A : ℝ) + 1) * Real.exp (∑ p ∈ S, ((p : ℝ))⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.prod_one_add_le_exp_sum S (fun p => by positivity)

private theorem blk6b_rpow_neg_two (n : ℕ) : (n : ℝ) ^ (-2 * (1 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ := by
  rw [show (-2 * (1 : ℝ)) = -(2 : ℝ) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem blk6b_prime_sums {Y Y' : ℝ} (hY : 1 ≤ Y) (hY' : Y' ≤ 2 * Y) :
    ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, ((p : ℝ))⁻¹ ≤ 2 ∧
    ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / Y := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hcard : (((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card : ℝ) ≤ Y + 1 := by
    have h1 : ((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card ≤ ⌊Y'⌋₊ - ⌊Y⌋₊ := by
      calc ((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card ≤ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).card :=
            Finset.card_filter_le _ _
        _ = ⌊Y'⌋₊ - ⌊Y⌋₊ := Nat.card_Ioc _ _
    have hfl1 : (⌊Y'⌋₊ : ℝ) ≤ 2 * Y := by
      calc (⌊Y'⌋₊ : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast Nat.floor_mono hY'
        _ ≤ 2 * Y := Nat.floor_le (by linarith)
    have hfl2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h2 : ((⌊Y'⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) ≤ Y + 1 := by
      rcases le_total ⌊Y⌋₊ ⌊Y'⌋₊ with h | h
      · rw [Nat.cast_sub h]
        linarith
      · rw [Nat.sub_eq_zero_of_le h]
        push_cast
        linarith
    calc (((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card : ℝ)
        ≤ ((⌊Y'⌋₊ - ⌊Y⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ Y + 1 := h2
  have hp : ∀ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, Y ≤ (p : ℝ) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 : ⌊Y⌋₊ + 1 ≤ p := hp.1.1
    have h2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [Nat.lt_floor_add_one Y]
  constructor
  · calc ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, ((p : ℝ))⁻¹
        ≤ ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, Y⁻¹ :=
          Finset.sum_le_sum (fun p hpm => inv_anti₀ hY0 (hp p hpm))
      _ = (((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card : ℝ) * Y⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y + 1) * Y⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 := by
          rw [← div_eq_mul_inv, div_le_iff₀ hY0]
          linarith
  · calc ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, ((p : ℝ) ^ 2)⁻¹
        ≤ ∑ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, (Y ^ 2)⁻¹ :=
          Finset.sum_le_sum (fun p hpm => inv_anti₀ (by positivity)
            (pow_le_pow_left₀ hY0.le (hp p hpm) 2))
      _ = (((Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime).card : ℝ) * (Y ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y + 1) * (Y ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ 2 / Y := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hY0]
          nlinarith

private theorem blk6b_iter_final {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (c a : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hwm : ∀ p m, w (p * m) = w p * w m) (A B N ℓ : ℕ) (hBN : B ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, w n *
        ‖blk6b_iter S c (fun m => if m ∈ Finset.Ioc A B then a m else 0) ℓ n‖ ^ 2 ≤
      (∑ p ∈ S, w p) ^ ℓ * ∑ m ∈ Finset.Ioc A B, blk6b_F ℓ (blk6b_om S m) * w m := by
  have h := blk6b_iter_bound hS c (fun m => if m ∈ Finset.Ioc A B then a m else 0) hc w hw0
    hwm N ℓ 0
  simp only [blk6b_F_zero, one_mul, zero_add] at h
  refine le_trans h (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg (Finset.sum_nonneg (fun p _ => hw0 p)) _))
  have hsub : Finset.Ioc A B ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_le_sum (fun m hm => ?_)
    simp only [hm, ↓reduceIte]
    have h1 : ‖a m‖ ^ 2 ≤ 1 := by
      have := ha m
      have := norm_nonneg (a m)
      nlinarith
    have h2 : 0 ≤ blk6b_F ℓ (blk6b_om S m) * w m := mul_nonneg (blk6b_F_nonneg _ _) (hw0 m)
    calc blk6b_F ℓ (blk6b_om S m) * w m * ‖a m‖ ^ 2 ≤ blk6b_F ℓ (blk6b_om S m) * w m * 1 :=
          mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  · intro m _ hm
    simp only [hm, ↓reduceIte, norm_zero]
    ring

private theorem blk6b_l13_core {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {Y : ℝ} (hY : 1 ≤ Y)
    (hS1 : ∑ p ∈ S, ((p : ℝ))⁻¹ ≤ 2) (hS2 : ∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹ ≤ 2 / Y) {K : ℕ}
    (hK : 1 ≤ K) (hSK : ∀ p ∈ S, 1 ≤ p ∧ p ≤ K) (c a : ℕ → ℂ) (M M' T : ℝ) (ℓ : ℕ)
    (hM : 0 < M) (hM' : M' ≤ 3 * M) (hT : 0 ≤ T)
    (hc : ∀ n, ‖c n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t in (-T)..T, ‖(∑ p ∈ S, c p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) ^ ℓ *
        ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) ≤
      1000 * (ℓ.factorial : ℝ) * 4 ^ ℓ * (T / (Y ^ ℓ * M) + 1) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℕ → ℂ,
      a₀ = fun m => if m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ then a m else 0 := ⟨_, rfl⟩
  have ha₀supp : ∀ n, n ∉ Finset.Icc 1 ⌊M'⌋₊ → a₀ n = 0 := by
    intro n hn
    rw [ha₀]
    dsimp only
    split_ifs with hmem
    · exfalso
      apply hn
      rw [Finset.mem_Ioc] at hmem
      rw [Finset.mem_Icc]
      omega
    · rfl
  have hpoly : ∀ t : ℝ, (∑ p ∈ S, c p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) ^ ℓ *
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
      GoldbachMV74.dirichletPoly (blk6b_iter S c a₀ ℓ) (⌊M'⌋₊ * K ^ ℓ)
        (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    have hA : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
        GoldbachMV74.dirichletPoly a₀ ⌊M'⌋₊ (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      unfold GoldbachMV74.dirichletPoly
      have hsub : Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊ ⊆ Finset.Icc 1 ⌊M'⌋₊ := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Icc]
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun m hm => ?_)
        rw [ha₀]
        simp only [hm, ↓reduceIte, Complex.ofReal_one]
      · intro m _ hm
        rw [ha₀]
        simp only [hm, ↓reduceIte, zero_mul]
    rw [hA]
    have h := blk6b_iter_poly S c a₀ ⌊M'⌋₊ K (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) hSK ha₀supp ℓ
    rw [← h]
    simp only [Complex.ofReal_one]
  have hfun : (fun t : ℝ => ‖(∑ p ∈ S, c p * (p : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))) ^ ℓ *
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) =
      fun t : ℝ => ‖GoldbachMV74.dirichletPoly (blk6b_iter S c a₀ ℓ) (⌊M'⌋₊ * K ^ ℓ)
        (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 := by
    funext t
    rw [hpoly t]
  rw [hfun]
  have hmv := GoldbachMV74.weighted_dirichletPoly_mean_square (blk6b_iter S c a₀ ℓ)
    (⌊M'⌋₊ * K ^ ℓ) 1 (-T) T
  have hmain := (abs_le.mp hmv).2
  have hBN : ⌊M'⌋₊ ≤ ⌊M'⌋₊ * K ^ ℓ := Nat.le_mul_of_pos_right _ (pow_pos hK _)
  have hX2 := blk6b_iter_final hS c a hc ha (fun n => ((n : ℝ) ^ 2)⁻¹)
    (fun n => by positivity) (fun p m => by push_cast; rw [mul_pow, mul_inv])
    ⌊M⌋₊ ⌊M'⌋₊ (⌊M'⌋₊ * K ^ ℓ) ℓ hBN
  have hX1 := blk6b_iter_final hS c a hc ha (fun n => ((n : ℝ))⁻¹)
    (fun n => by positivity) (fun p m => by push_cast; rw [mul_inv])
    ⌊M⌋₊ ⌊M'⌋₊ (⌊M'⌋₊ * K ^ ℓ) ℓ hBN
  rw [← ha₀] at hX2 hX1
  have hs2 : ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ),
      ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)) =
      ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ) ^ 2)⁻¹ * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [blk6b_rpow_neg_two, mul_comm]
  have hs1 : ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ),
      (n : ℝ) * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 * (n : ℝ) ^ (-2 * (1 : ℝ)) =
      ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ))⁻¹ * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [blk6b_rpow_neg_two]
    have hn0 : (n : ℝ) ≠ 0 := by
      rw [Finset.mem_Icc] at hn
      exact Nat.cast_ne_zero.mpr (by omega)
    have h1 : (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ = ((n : ℝ))⁻¹ := by
      rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    calc (n : ℝ) * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 * ((n : ℝ) ^ 2)⁻¹
        = ((n : ℝ) * ((n : ℝ) ^ 2)⁻¹) * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 := by ring
      _ = ((n : ℝ))⁻¹ * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 := by rw [h1]
  rw [hs2, hs1] at hmain
  have hFsum : ∀ (w : ℕ → ℝ), (∀ n, 0 ≤ w n) →
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, blk6b_F ℓ (blk6b_om S m) * w m ≤
        (ℓ.factorial : ℝ) * 2 ^ ℓ *
          ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (2 : ℝ) ^ blk6b_om S m * w m := by
    intro w hw
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun m _ => ?_)
    have h := blk6b_F_le ℓ (blk6b_om S m)
    calc blk6b_F ℓ (blk6b_om S m) * w m
        ≤ ((ℓ.factorial : ℝ) * 2 ^ ℓ * 2 ^ blk6b_om S m) * w m :=
          mul_le_mul_of_nonneg_right h (hw m)
      _ = _ := by ring
  have hE : Real.exp (∑ p ∈ S, ((p : ℝ))⁻¹) ≤ 8 := by
    calc Real.exp (∑ p ∈ S, ((p : ℝ))⁻¹) ≤ Real.exp 2 := Real.exp_le_exp.mpr hS1
      _ ≤ 8 := by
        have h := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]
          norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
  have hT2 := blk6b_sum_two_pow hS ⌊M⌋₊ ⌊M'⌋₊
  have hMfl : M ≤ (⌊M⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one M).le
  have h2M : 2 / ((⌊M⌋₊ : ℝ) + 1) ≤ 2 / M := div_le_div_of_nonneg_left (by norm_num) hM hMfl
  have hW2 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹ ≤
      16 / M := by
    calc _ ≤ 2 / ((⌊M⌋₊ : ℝ) + 1) * Real.exp (∑ p ∈ S, ((p : ℝ))⁻¹) := hT2
      _ ≤ 2 / M * 8 := mul_le_mul h2M hE (by positivity) (by positivity)
      _ = 16 / M := by ring
  have hW1 : ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ))⁻¹ ≤ 48 := by
    calc ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ))⁻¹
        ≤ ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (3 * M) * ((2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          rw [Finset.mem_Ioc] at hm
          have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
          have hM'0 : 0 ≤ M' := by
            by_contra h
            push Not at h
            have := Nat.floor_of_nonpos h.le
            omega
          have hm3 : (m : ℝ) ≤ 3 * M := by
            have h1 : (m : ℝ) ≤ (⌊M'⌋₊ : ℝ) := by exact_mod_cast hm.2
            have h2 : (⌊M'⌋₊ : ℝ) ≤ M' := Nat.floor_le hM'0
            linarith
          have h1 : ((m : ℝ))⁻¹ = (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
            rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
          rw [h1]
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹ := by positivity
          calc (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) * ((m : ℝ) ^ 2)⁻¹)
              = (m : ℝ) * ((2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹) := by ring
            _ ≤ (3 * M) * ((2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_right hm3 h2
      _ = 3 * M * ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, (2 : ℝ) ^ blk6b_om S m * ((m : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ 3 * M * (16 / M) := mul_le_mul_of_nonneg_left hW2 (by positivity)
      _ = 48 := by field_simp; ring
  have hS2l : (∑ p ∈ S, ((p : ℝ) ^ 2)⁻¹) ^ ℓ ≤ (2 / Y) ^ ℓ :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => by positivity)) hS2 ℓ
  have hS1l : (∑ p ∈ S, ((p : ℝ))⁻¹) ^ ℓ ≤ 2 ^ ℓ :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ => by positivity)) hS1 ℓ
  have hX2' : ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ) ^ 2)⁻¹ *
      ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 ≤ (2 / Y) ^ ℓ * ((ℓ.factorial : ℝ) * 2 ^ ℓ * (16 / M)) := by
    refine le_trans hX2 ?_
    refine mul_le_mul hS2l ?_ (Finset.sum_nonneg (fun m _ =>
      mul_nonneg (blk6b_F_nonneg _ _) (by positivity))) (by positivity)
    refine le_trans (hFsum _ (fun n => by positivity)) ?_
    exact mul_le_mul_of_nonneg_left hW2 (by positivity)
  have hX1' : ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ))⁻¹ *
      ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 ≤ 2 ^ ℓ * ((ℓ.factorial : ℝ) * 2 ^ ℓ * 48) := by
    refine le_trans hX1 ?_
    refine mul_le_mul hS1l ?_ (Finset.sum_nonneg (fun m _ =>
      mul_nonneg (blk6b_F_nonneg _ _) (by positivity))) (by positivity)
    refine le_trans (hFsum _ (fun n => by positivity)) ?_
    exact mul_le_mul_of_nonneg_left hW1 (by positivity)
  have hW : 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant ≤ 18 := by
    have := AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant_lt
    linarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYl : 0 < Y ^ ℓ := pow_pos hY0 ℓ
  have hPhi : (0 : ℝ) < (ℓ.factorial : ℝ) * 4 ^ ℓ := by positivity
  have h4 : (4 : ℝ) ^ ℓ = 2 ^ ℓ * 2 ^ ℓ := by
    rw [← mul_pow]
    norm_num
  have key1 : (T - -T) * ((2 / Y) ^ ℓ * ((ℓ.factorial : ℝ) * 2 ^ ℓ * (16 / M))) =
      32 * ((ℓ.factorial : ℝ) * 4 ^ ℓ) * (T / (Y ^ ℓ * M)) := by
    rw [div_pow, h4]
    field_simp
    ring
  have key2 : 2 ^ ℓ * ((ℓ.factorial : ℝ) * 2 ^ ℓ * 48) = 48 * ((ℓ.factorial : ℝ) * 4 ^ ℓ) := by
    rw [h4]
    ring
  have hTR : 0 ≤ T / (Y ^ ℓ * M) := by positivity
  have hb1 : (T - -T) * ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ) ^ 2)⁻¹ *
      ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 ≤ 32 * ((ℓ.factorial : ℝ) * 4 ^ ℓ) * (T / (Y ^ ℓ * M)) := by
    rw [← key1]
    exact mul_le_mul_of_nonneg_left hX2' (by linarith)
  have hb2 : 4 * AnalyticNumberTheory.AnalyticTools.weightedHilbertConstant *
      ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ))⁻¹ * ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 ≤
      18 * (48 * ((ℓ.factorial : ℝ) * 4 ^ ℓ)) := by
    rw [← key2]
    have hnn : 0 ≤ ∑ n ∈ Finset.Icc 1 (⌊M'⌋₊ * K ^ ℓ), ((n : ℝ))⁻¹ *
        ‖blk6b_iter S c a₀ ℓ n‖ ^ 2 := Finset.sum_nonneg (fun n _ => by positivity)
    exact mul_le_mul hW hX1' hnn (by norm_num)
  have hfin : 32 * ((ℓ.factorial : ℝ) * 4 ^ ℓ) * (T / (Y ^ ℓ * M)) +
      18 * (48 * ((ℓ.factorial : ℝ) * 4 ^ ℓ)) ≤
      1000 * (ℓ.factorial : ℝ) * 4 ^ ℓ * (T / (Y ^ ℓ * M) + 1) := by
    nlinarith [mul_nonneg hPhi.le hTR]
  linarith [hmain, hb1, hb2, hfin]

/-- MR 2016 Lemma 13 without Shiu, in the normalisation used here: `Q` runs over the primes of
`(Y, Y']` with `Y' ≤ 2 Y`, and `A` over `m ∈ (M, M']` with `M' ≤ 3 M`. -/
private theorem blk6b_lemma13 (c a : ℕ → ℂ) (Y Y' M M' T : ℝ) (ℓ : ℕ)
    (hY : 1 ≤ Y) (hY' : Y' ≤ 2 * Y) (hM : 0 < M) (hM' : M' ≤ 3 * M) (hT : 0 ≤ T)
    (hc : ∀ n, ‖c n‖ ≤ 1) (ha : ∀ n, ‖a n‖ ≤ 1) :
    (∫ t in (-T)..T, ‖primePoly c Y Y' t ^ ℓ *
        ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊M'⌋₊, a m * (m : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ^ 2) ≤
      1000 * (ℓ.factorial : ℝ) * 4 ^ ℓ * (T / (Y ^ ℓ * M) + 1) := by
  obtain ⟨hS1, hS2⟩ := blk6b_prime_sums hY hY'
  have hSp : ∀ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, p.Prime :=
    fun p hp => (Finset.mem_filter.mp hp).2
  have hSK : ∀ p ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y'⌋₊).filter Nat.Prime, 1 ≤ p ∧ p ≤ ⌊Y'⌋₊ + 1 := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2.one_lt.le, by omega⟩
  have h := blk6b_l13_core hSp hY hS1 hS2 (by omega) hSK c a M M' T ℓ hM hM' hT hc ha
  unfold primePoly
  exact h

/-! ### Parameters of the `J ≥ 2` branch and the scale inequalities -/

/-- Block length `H_j = j ^ 2 P₁ ^ (1/50)`. -/
private def blk6b_H (P₁ : ℝ) (j : ℕ) : ℝ := (j : ℝ) ^ 2 * Real.exp (Real.log P₁ / 50)

/-- Smallness exponents `alpha_j = 1/4 - 1/(8 j)`. -/
private def blk6b_al (j : ℕ) : ℝ := 1 / 4 - 1 / (8 * (j : ℝ))

private theorem blk6b_logP (P₁ Q₁ : ℝ) (j : ℕ) :
    Real.log (mrP P₁ Q₁ j) = (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
  unfold mrP
  exact Real.log_exp _

private theorem blk6b_logQ (P₁ Q₁ : ℝ) (j : ℕ) :
    Real.log (mrQ P₁ Q₁ j) = (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
  unfold mrQ
  exact Real.log_exp _

private theorem blk6b_logP_ge {P₁ Q₁ : ℝ} (hL : 1 ≤ Real.log Q₁) (hl : 0 ≤ Real.log P₁) {j : ℕ}
    (hj : 1 ≤ j) : (j : ℝ) ^ 4 * Real.log P₁ ≤ Real.log (mrP P₁ Q₁ j) := by
  rw [blk6b_logP]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) := pow_le_pow_right₀ hj1 (by omega)
  have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ hL
  have h3 : (j : ℝ) ^ 4 ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by
    calc (j : ℝ) ^ 4 = (j : ℝ) ^ 4 * 1 := (mul_one _).symm
      _ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) :=
          mul_le_mul h1 h2 (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_right h3 hl

private theorem blk6b_logQ_ge {P₁ Q₁ : ℝ} (hlL : Real.log P₁ ≤ Real.log Q₁)
    (hL : 1 ≤ Real.log Q₁) {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ 2 * Real.log P₁ ≤ Real.log (mrQ P₁ Q₁ i) := by
  rw [blk6b_logQ]
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : (i : ℝ) ^ 2 ≤ (i : ℝ) ^ (4 * i + 2) := pow_le_pow_right₀ hi1 (by omega)
  have h2 : Real.log Q₁ ≤ Real.log Q₁ ^ i := by
    calc Real.log Q₁ = Real.log Q₁ ^ 1 := (pow_one _).symm
      _ ≤ Real.log Q₁ ^ i := pow_le_pow_right₀ hL hi
  calc (i : ℝ) ^ 2 * Real.log P₁ ≤ (i : ℝ) ^ 2 * Real.log Q₁ :=
        mul_le_mul_of_nonneg_left hlL (by positivity)
    _ ≤ (i : ℝ) ^ (4 * i + 2) * Real.log Q₁ ^ i := mul_le_mul h1 h2 (by linarith) (by positivity)

private theorem blk6b_logP_succ_ge {P₁ Q₁ : ℝ} (hl : 0 ≤ Real.log P₁) (hL : 0 ≤ Real.log Q₁)
    (i : ℕ) : ((i : ℝ) + 1) ^ 2 * Real.log P₁ * Real.log (mrQ P₁ Q₁ i) ≤
      Real.log (mrP P₁ Q₁ (i + 1)) := by
  rw [blk6b_logP, blk6b_logQ]
  have e1 : 4 * (i + 1) = 2 + (4 * i + 2) := by ring
  have e2 : i + 1 - 1 = i := by omega
  rw [e1, e2]
  push_cast
  rw [pow_add ((i : ℝ) + 1) 2 (4 * i + 2)]
  have h3 : 0 ≤ Real.log Q₁ ^ i := pow_nonneg hL i
  calc ((i : ℝ) + 1) ^ 2 * Real.log P₁ * ((i : ℝ) ^ (4 * i + 2) * Real.log Q₁ ^ i)
      = ((i : ℝ) + 1) ^ 2 * (i : ℝ) ^ (4 * i + 2) * Real.log Q₁ ^ i * Real.log P₁ := by ring
    _ ≤ ((i : ℝ) + 1) ^ 2 * ((i : ℝ) + 1) ^ (4 * i + 2) * Real.log Q₁ ^ i * Real.log P₁ := by
        gcongr
        linarith

private theorem blk6b_logQ_le {P₁ Q₁ : ℝ} (hL0 : 0 < Real.log Q₁)
    (hLl : Real.log (Real.log Q₁) ≤ Real.log P₁ / 800) {j : ℕ} (hj : 1 ≤ j) :
    Real.log (mrQ P₁ Q₁ j) ≤
      Real.exp ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1) + (j : ℝ) * (Real.log P₁ / 800)) := by
  rw [blk6b_logQ]
  have h1 : (j : ℝ) ≤ Real.exp ((j : ℝ) - 1) := by
    have := Real.add_one_le_exp ((j : ℝ) - 1)
    linarith
  have h2 : (j : ℝ) ^ (4 * j + 2) ≤ Real.exp ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1)) := by
    calc (j : ℝ) ^ (4 * j + 2) ≤ Real.exp ((j : ℝ) - 1) ^ (4 * j + 2) :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ = Real.exp (((4 * j + 2 : ℕ) : ℝ) * ((j : ℝ) - 1)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1)) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h3 : Real.log Q₁ ≤ Real.exp (Real.log P₁ / 800) := by
    calc Real.log Q₁ = Real.exp (Real.log (Real.log Q₁)) := (Real.exp_log hL0).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLl
  have h4 : Real.log Q₁ ^ j ≤ Real.exp ((j : ℝ) * (Real.log P₁ / 800)) := by
    calc Real.log Q₁ ^ j ≤ Real.exp (Real.log P₁ / 800) ^ j := pow_le_pow_left₀ hL0.le h3 _
      _ = _ := (Real.exp_nat_mul _ _).symm
  calc (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j
      ≤ Real.exp ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1)) *
          Real.exp ((j : ℝ) * (Real.log P₁ / 800)) :=
        mul_le_mul h2 h4 (by positivity) (by positivity)
    _ = _ := (Real.exp_add _ _).symm

private theorem blk6b_scale_mono {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) :
    mrP P₁ Q₁ i ≤ mrP P₁ Q₁ j ∧ mrQ P₁ Q₁ i ≤ mrQ P₁ Q₁ j := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨le_refl _, le_refl _⟩
  | succ k hik ih =>
    obtain ⟨-, h1, h2, -⟩ := mr_scale_order hP hPQ k (le_trans hi hik)
    obtain ⟨-, h3, -, -⟩ := mr_scale_order hP hPQ (k + 1) (by omega)
    exact ⟨le_trans ih.1 (le_trans h1 h2.le), le_trans ih.2 (le_trans h2.le h3)⟩

private theorem blk6b_scale_sep {P₁ Q₁ : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : mrQ P₁ Q₁ i < mrP P₁ Q₁ j := by
  obtain ⟨-, -, h2, -⟩ := mr_scale_order hP hPQ i hi
  exact lt_of_lt_of_le h2 (blk6b_scale_mono hP hPQ (by omega) hij).1

/-! ### The sets `B_j` and the measurable partition `D_1, ..., D_J` -/

/-- `B_j`: every block prime polynomial of scale `j` is small at `1 + it`. -/
private def blk6b_B (f : ℕ → ℂ) (P₁ Q₁ : ℝ) (j : ℕ) : Set ℝ :=
  ⋂ v ∈ blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j),
    {t : ℝ | ‖blk6_Q f (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j) v t‖ ≤
      Real.exp (-(blk6b_al j) * (v : ℝ) / blk6b_H P₁ j)}

/-- `D_j`: the frequencies `T₀ < |t| ≤ T` for which `j` is the first small scale. -/
private def blk6b_D (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (j : ℕ) : Set ℝ :=
  ((Set.Ioc T₀ T ∪ Set.Ioc (-T) (-T₀)) ∩ blk6b_B f P₁ Q₁ j) ∩
    ⋂ k ∈ Finset.Ico 1 j, (blk6b_B f P₁ Q₁ k)ᶜ

private theorem blk6b_Q_cont (c : ℕ → ℂ) (P Q H : ℝ) (v : ℕ) :
    Continuous fun t : ℝ => blk6_Q c P Q H v t := by
  unfold blk6_Q primePoly
  exact blk6b_cont_sum _ c

private theorem blk6b_R_cont (b : ℕ → ℂ) (P Q H : ℝ) (Z v : ℕ) :
    Continuous fun t : ℝ => blk6_R b P Q H Z v t := by
  unfold blk6_R
  exact blk6b_cont_sum _ _

private theorem blk6b_B_meas (f : ℕ → ℂ) (P₁ Q₁ : ℝ) (j : ℕ) :
    MeasurableSet (blk6b_B f P₁ Q₁ j) := by
  unfold blk6b_B
  refine Finset.measurableSet_biInter _ (fun v _ => ?_)
  exact measurableSet_le (blk6b_Q_cont f _ _ _ v).norm.measurable measurable_const

private theorem blk6b_D_meas (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (j : ℕ) :
    MeasurableSet (blk6b_D f P₁ Q₁ T₀ T j) := by
  unfold blk6b_D
  refine ((measurableSet_Ioc.union measurableSet_Ioc).inter (blk6b_B_meas f P₁ Q₁ j)).inter ?_
  exact Finset.measurableSet_biInter _ (fun k _ => (blk6b_B_meas f P₁ Q₁ k).compl)

private theorem blk6b_D_sub (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (hT₀ : 0 ≤ T₀) (j : ℕ) :
    blk6b_D f P₁ Q₁ T₀ T j ⊆ Set.Icc (-T) T := by
  intro t ht
  unfold blk6b_D at ht
  rcases ht.1.1 with h | h
  · rw [Set.mem_Ioc] at h
    rw [Set.mem_Icc]
    constructor <;> linarith
  · rw [Set.mem_Ioc] at h
    rw [Set.mem_Icc]
    constructor <;> linarith

private theorem blk6b_D_disj (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (J : ℕ) :
    Set.Pairwise ((Finset.Icc 1 J : Finset ℕ) : Set ℕ)
      (Function.onFun Disjoint (blk6b_D f P₁ Q₁ T₀ T)) := by
  intro j hj k hk hjk
  rw [Finset.coe_Icc, Set.mem_Icc] at hj hk
  rw [Function.onFun, Set.disjoint_left]
  intro t htj htk
  unfold blk6b_D at htj htk
  rcases lt_or_gt_of_ne hjk with h | h
  · have hmem : j ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hj.1, h⟩
    have h2 := htk.2
    rw [Set.mem_iInter₂] at h2
    exact h2 j hmem htj.1.2
  · have hmem : k ∈ Finset.Ico 1 j := Finset.mem_Ico.mpr ⟨hk.1, h⟩
    have h2 := htj.2
    rw [Set.mem_iInter₂] at h2
    exact h2 k hmem htk.1.2

private theorem blk6b_D_union (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (J : ℕ) (hJ : 1 ≤ J)
    (hcov : ∀ t ∈ Set.Ioc T₀ T ∪ Set.Ioc (-T) (-T₀), t ∈ blk6b_B f P₁ Q₁ J) :
    Set.Ioc T₀ T ∪ Set.Ioc (-T) (-T₀) = ⋃ j ∈ Finset.Icc 1 J, blk6b_D f P₁ Q₁ T₀ T j := by
  classical
  ext t
  constructor
  · intro ht
    have hex : ∃ j : ℕ, 1 ≤ j ∧ t ∈ blk6b_B f P₁ Q₁ j := ⟨J, hJ, hcov t ht⟩
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ J := Nat.find_min' hex ⟨hJ, hcov t ht⟩
    rw [Set.mem_iUnion₂]
    refine ⟨Nat.find hex, Finset.mem_Icc.mpr ⟨hspec.1, hle⟩, ?_⟩
    unfold blk6b_D
    refine ⟨⟨ht, hspec.2⟩, ?_⟩
    rw [Set.mem_iInter₂]
    intro k hk hkB
    rw [Finset.mem_Ico] at hk
    exact Nat.find_min hex hk.2 ⟨hk.1, hkB⟩
  · intro ht
    rw [Set.mem_iUnion₂] at ht
    obtain ⟨j, _, htj⟩ := ht
    exact htj.1.1

private theorem blk6b_dpoly_cont (a : ℕ → ℂ) (Z : ℕ) :
    Continuous fun t : ℝ => ‖dpoly a Z t‖ ^ 2 := by
  unfold dpoly
  exact ((blk6b_cont_sum _ a).norm).pow 2

private theorem blk6b_mellin_split (a : ℕ → ℂ) (Z : ℕ) (f : ℕ → ℂ) (P₁ Q₁ T₀ T : ℝ) (J : ℕ)
    (hJ : 1 ≤ J) (hT₀ : 0 < T₀) (hT : T₀ ≤ T)
    (hcov : ∀ t ∈ Set.Ioc T₀ T ∪ Set.Ioc (-T) (-T₀), t ∈ blk6b_B f P₁ Q₁ J) :
    mellinSq a Z T₀ T =
      ∑ j ∈ Finset.Icc 1 J, ∫ t in blk6b_D f P₁ Q₁ T₀ T j, ‖dpoly a Z t‖ ^ 2 := by
  have hcont := blk6b_dpoly_cont a Z
  have hint : ∀ s : Set ℝ, s ⊆ Set.Icc (-T) T →
      MeasureTheory.IntegrableOn (fun t => ‖dpoly a Z t‖ ^ 2) s :=
    fun s hs => (hcont.integrableOn_Icc).mono_set hs
  have hdisj : Disjoint (Set.Ioc T₀ T) (Set.Ioc (-T) (-T₀)) := by
    rw [Set.disjoint_left]
    intro t h1 h2
    rw [Set.mem_Ioc] at h1 h2
    linarith
  have hs1 : Set.Ioc T₀ T ⊆ Set.Icc (-T) T := by
    intro t ht
    rw [Set.mem_Ioc] at ht
    rw [Set.mem_Icc]
    constructor <;> linarith
  have hs2 : Set.Ioc (-T) (-T₀) ⊆ Set.Icc (-T) T := by
    intro t ht
    rw [Set.mem_Ioc] at ht
    rw [Set.mem_Icc]
    constructor <;> linarith
  unfold mellinSq
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le (by linarith),
    ← MeasureTheory.setIntegral_union hdisj measurableSet_Ioc (hint _ hs1) (hint _ hs2),
    blk6b_D_union f P₁ Q₁ T₀ T J hJ hcov]
  exact MeasureTheory.integral_biUnion_finset _ (fun j _ => blk6b_D_meas f P₁ Q₁ T₀ T j)
    (blk6b_D_disj f P₁ Q₁ T₀ T J) (fun j _ => hint _ (blk6b_D_sub f P₁ Q₁ T₀ T hT₀.le j))

/-! ### Applying MR Lemma 12 at scale `j` -/

/-- The constant of MR Lemma 12 (`blk6_lemma12`). -/
private def blk6b_K : ℝ := Classical.choose blk6_lemma12

private theorem blk6b_K_pos : 0 < blk6b_K := (Classical.choose_spec blk6_lemma12).1

open Classical in
/-- `1` if `m` has a prime factor in every window `[P_i, Q_i]` with `i ≤ J` and `i ≠ j`. -/
private def blk6b_indEx (P₁ Q₁ Y : ℝ) (j m : ℕ) : ℝ :=
  if ∀ i ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), i ≠ j →
      ∃ p : ℕ, p.Prime ∧ mrP P₁ Q₁ i ≤ (p : ℝ) ∧ (p : ℝ) ≤ mrQ P₁ Q₁ i ∧ p ∣ m then 1 else 0

private theorem blk6b_ind_norm {x : ℝ} (hx : x = 1 ∨ x = 0) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(x : ℂ) * z‖ ≤ 1 := by
  rcases hx with rfl | rfl
  · simpa using hz
  · simp

private theorem blk6b_mrInd_01 (P₁ Q₁ Y : ℝ) (n : ℕ) :
    mrInd P₁ Q₁ Y n = 1 ∨ mrInd P₁ Q₁ Y n = 0 := by
  unfold mrInd
  split_ifs <;> simp

private theorem blk6b_indEx_01 (P₁ Q₁ Y : ℝ) (j m : ℕ) :
    blk6b_indEx P₁ Q₁ Y j m = 1 ∨ blk6b_indEx P₁ Q₁ Y j m = 0 := by
  unfold blk6b_indEx
  split_ifs <;> simp

private theorem blk6b_factor {P₁ Q₁ Y : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁) {f : ℕ → ℂ}
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) {j : ℕ} (hj : 1 ≤ j)
    (m p : ℕ) (hp : p.Prime) (hPp : mrP P₁ Q₁ j ≤ (p : ℝ)) (hpQ : (p : ℝ) ≤ mrQ P₁ Q₁ j)
    (hpm : ¬ p ∣ m) :
    (mrInd P₁ Q₁ Y (m * p) : ℂ) * f (m * p) = ((blk6b_indEx P₁ Q₁ Y j m : ℂ) * f m) * f p := by
  have hcop : Nat.Coprime m p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  rw [hfm m p hcop]
  have hiff : mrSet P₁ Q₁ Y (m * p) ↔ (∀ i ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), i ≠ j →
      ∃ q : ℕ, q.Prime ∧ mrP P₁ Q₁ i ≤ (q : ℝ) ∧ (q : ℝ) ≤ mrQ P₁ Q₁ i ∧ q ∣ m) := by
    unfold mrSet
    constructor
    · intro h i hi hij
      obtain ⟨q, hq, hPq, hqQ, hqd⟩ := h i hi
      rcases (Nat.Prime.dvd_mul hq).mp hqd with h1 | h1
      · exact ⟨q, hq, hPq, hqQ, h1⟩
      · exfalso
        have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp h1
        subst hqp
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rcases lt_or_gt_of_ne hij with h2 | h2
        · have := blk6b_scale_sep hP hPQ hi1 h2
          linarith
        · have := blk6b_scale_sep hP hPQ hj h2
          linarith
    · intro h i hi
      by_cases hij : i = j
      · subst hij
        exact ⟨p, hp, hPp, hpQ, Dvd.intro_left m rfl⟩
      · obtain ⟨q, hq, hPq, hqQ, hqd⟩ := h i hi hij
        exact ⟨q, hq, hPq, hqQ, Dvd.dvd.mul_right hqd p⟩
  have hind : mrInd P₁ Q₁ Y (m * p) = blk6b_indEx P₁ Q₁ Y j m := by
    unfold mrInd blk6b_indEx
    by_cases h : mrSet P₁ Q₁ Y (m * p)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
    · have h' : ¬ (∀ i ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), i ≠ j →
          ∃ q : ℕ, q.Prime ∧ mrP P₁ Q₁ i ≤ (q : ℝ) ∧ (q : ℝ) ≤ mrQ P₁ Q₁ i ∧ q ∣ m) :=
        fun h'' => h (hiff.mpr h'')
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  rw [hind]
  ring

/-- MR Lemma 12 at scale `j` for `a = 1_S f`, `b = 1_{S_j} f`, `c = f`, over the set `D_j`. -/
private theorem blk6b_apply12 {f : ℕ → ℂ} {P₁ Q₁ Y : ℝ} (hP : Real.exp 1 ≤ P₁)
    (hP2 : 2 ≤ P₁) (hPQ : P₁ ≤ Q₁) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    {Z : ℕ} (hZ : 1 ≤ Z) {T : ℝ} (hT0 : mrT0 P₁ Q₁ Y ≤ T) (hTZ : T ≤ Z)
    {j : ℕ} (hj : j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y)) (hH : 2 ≤ blk6b_H P₁ j) :
    (∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T j,
        ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2) ≤
      blk6b_K * ((blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j)).card : ℝ) *
        (∑ v ∈ blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j),
          ∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T j,
            ‖blk6_Q f (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j) v t *
              blk6_R (fun m => (blk6b_indEx P₁ Q₁ Y j m : ℂ) * f m) (mrP P₁ Q₁ j)
                (mrQ P₁ Q₁ j) (blk6b_H P₁ j) Z v t‖ ^ 2) +
        blk6b_K * (T / (Z : ℝ) + 1) * (1 / blk6b_H P₁ j + 1 / mrP P₁ Q₁ j) := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjJ : j ≤ mrJ P₁ Q₁ Y := (Finset.mem_Icc.mp hj).2
  obtain ⟨hPj, hPQj, -, -⟩ := mr_scale_order hP hPQ j hj1
  have hT0pos : 0 < mrT0 P₁ Q₁ Y := by
    unfold mrT0 mrQ
    exact Real.exp_pos _
  have hQjZ : mrQ P₁ Q₁ j ≤ (Z : ℝ) := by
    have h1 := (blk6b_scale_mono hP hPQ hj1 hjJ).2
    have h2 : mrQ P₁ Q₁ (mrJ P₁ Q₁ Y) = mrT0 P₁ Q₁ Y := rfl
    linarith
  have hspec := (Classical.choose_spec blk6_lemma12).2 Z (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j)
    (blk6b_H P₁ j) T (blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T j)
    (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) (fun m => (blk6b_indEx P₁ Q₁ Y j m : ℂ) * f m) f
    hZ (by linarith) hPQj hQjZ hH (by linarith) (blk6b_D_meas _ _ _ _ _ _)
    (blk6b_D_sub _ _ _ _ _ hT0pos.le _)
    (fun n => blk6b_ind_norm (blk6b_mrInd_01 P₁ Q₁ Y n) (hf1 n))
    (fun n => blk6b_ind_norm (blk6b_indEx_01 P₁ Q₁ Y j n) (hf1 n)) hf1
    (fun m p hp hPp hpQ hpm => blk6b_factor hP hPQ hfm hj1 m p hp hPp hpQ hpm)
    (by
      intro n _ hn
      have hS : mrSet P₁ Q₁ Y n := by
        by_contra hS
        apply hn
        show (mrInd P₁ Q₁ Y n : ℂ) * f n = 0
        unfold mrInd
        simp only [hS, ↓reduceIte, Complex.ofReal_zero, zero_mul]
      exact hS j hj)
  exact hspec

/-! ### Blocks `v ∈ I_j` and the top scale (`G3Hyp` gives `T₀ < |t| ≤ T ⊆ B_J`) -/

private theorem blk6b_exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

private theorem blk6b_idx_facts {P Q H : ℝ} (hP : 1 ≤ P) (hPQ : P ≤ Q) (hH : 2 ≤ H) {v : ℕ}
    (hv : v ∈ blk6_idxSet P Q H) :
    Real.log P - 1 / H < (v : ℝ) / H ∧ (v : ℝ) / H ≤ Real.log Q ∧
    Real.exp ((v : ℝ) / H) ≤ blk6_yLo P H v ∧ 1 ≤ blk6_yLo P H v ∧ blk6_yLo P H v ≤ Q ∧
    blk6_yLo P H v ≤ blk6_yHi Q H v ∧ blk6_yHi Q H v ≤ 2 * blk6_yLo P H v := by
  unfold blk6_idxSet at hv
  rw [Finset.mem_Icc] at hv
  have hH0 : 0 < H := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  have hQ0 : 0 < Q := by linarith
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (le_trans hP hPQ)
  have h1 : H * Real.log P < (v : ℝ) + 1 := by
    have h2 := Nat.lt_floor_add_one (H * Real.log P)
    have h3 : (⌊H * Real.log P⌋₊ : ℝ) ≤ v := by exact_mod_cast hv.1
    linarith
  have h2 : (v : ℝ) ≤ H * Real.log Q := by
    have h3 : (v : ℝ) ≤ (⌊H * Real.log Q⌋₊ : ℝ) := by exact_mod_cast hv.2
    exact le_trans h3 (Nat.floor_le (by positivity))
  have hA : Real.log P < ((v : ℝ) + 1) / H := by
    rw [lt_div_iff₀ hH0]
    linarith
  have hB : (v : ℝ) / H ≤ Real.log Q := by
    rw [div_le_iff₀ hH0]
    linarith
  have hexpQ : Real.exp ((v : ℝ) / H) ≤ Q := by
    calc Real.exp ((v : ℝ) / H) ≤ Real.exp (Real.log Q) := Real.exp_le_exp.mpr hB
      _ = Q := Real.exp_log hQ0
  have hexpP : P ≤ Real.exp (((v : ℝ) + 1) / H) := by
    calc P = Real.exp (Real.log P) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hA.le
  have hmono : Real.exp ((v : ℝ) / H) ≤ Real.exp (((v : ℝ) + 1) / H) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hH0.le
    linarith
  have hlo : blk6_yLo P H v ≤ Q := by
    unfold blk6_yLo
    exact max_le hPQ hexpQ
  refine ⟨?_, hB, le_max_right _ _, le_trans hP (le_max_left _ _), hlo, ?_, ?_⟩
  · have : (v : ℝ) / H = ((v : ℝ) + 1) / H - 1 / H := by ring
    rw [this]
    linarith
  · unfold blk6_yHi
    exact le_min hlo (max_le hexpP hmono)
  · unfold blk6_yHi
    have h3 : Real.exp (((v : ℝ) + 1) / H) = Real.exp ((v : ℝ) / H) * Real.exp (1 / H) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (1 / H) ≤ 2 := by
      calc Real.exp (1 / H) ≤ Real.exp (1 / 2) := by
            apply Real.exp_le_exp.mpr
            exact one_div_le_one_div_of_le (by norm_num) hH
        _ ≤ 2 := blk6b_exp_half_le_two
    have h5 : Real.exp ((v : ℝ) / H) ≤ blk6_yLo P H v := le_max_right _ _
    calc min Q (Real.exp (((v : ℝ) + 1) / H)) ≤ Real.exp (((v : ℝ) + 1) / H) := min_le_right _ _
      _ = Real.exp ((v : ℝ) / H) * Real.exp (1 / H) := h3
      _ ≤ blk6_yLo P H v * 2 :=
          mul_le_mul h5 h4 (by positivity) (by linarith [Real.exp_pos ((v : ℝ) / H)])
      _ = 2 * blk6_yLo P H v := by ring

private theorem blk6b_mem_B {f : ℕ → ℂ} {P₁ Q₁ : ℝ} {j : ℕ} {t : ℝ}
    (ht : t ∈ blk6b_B f P₁ Q₁ j) {v : ℕ}
    (hv : v ∈ blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j)) :
    ‖blk6_Q f (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j) v t‖ ≤
      Real.exp (-(blk6b_al j) * (v : ℝ) / blk6b_H P₁ j) := by
  unfold blk6b_B at ht
  rw [Set.mem_iInter₂] at ht
  exact ht v hv

/-- Under `G3Hyp`, every frequency `T₀ < |t| ≤ T` lies in `B_J`. -/
private theorem blk6b_cover {f : ℕ → ℂ} {P₁ Q₁ Y T : ℝ} (hP : Real.exp 1 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hG3 : G3Hyp f P₁ Q₁ Y) (hTY : T ≤ 10 * Y)
    (hH : 2 ≤ blk6b_H P₁ (mrJ P₁ Q₁ Y)) (hal : blk6b_al (mrJ P₁ Q₁ Y) ≤ 1 / 4) :
    ∀ t ∈ Set.Ioc (mrT0 P₁ Q₁ Y) T ∪ Set.Ioc (-T) (-(mrT0 P₁ Q₁ Y)),
      t ∈ blk6b_B f P₁ Q₁ (mrJ P₁ Q₁ Y) := by
  intro t ht
  obtain ⟨hJ1, -, -⟩ := mrJ_spec (P₁ := P₁) (Q₁ := Q₁) (Y := Y) hP hPQ
  obtain ⟨hPJ, hPQJ, -, -⟩ := mr_scale_order hP hPQ (mrJ P₁ Q₁ Y) hJ1
  have hT0 : mrT0 P₁ Q₁ Y = mrQ P₁ Q₁ (mrJ P₁ Q₁ Y) := rfl
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hP1 : (1 : ℝ) ≤ mrP P₁ Q₁ (mrJ P₁ Q₁ Y) := by linarith
  have habs : mrT0 P₁ Q₁ Y ≤ |t| ∧ |t| ≤ T := by
    rcases ht with h | h
    · rw [Set.mem_Ioc] at h
      have hpos : 0 ≤ t := by linarith
      rw [abs_of_nonneg hpos]
      exact ⟨h.1.le, h.2⟩
    · rw [Set.mem_Ioc] at h
      have hneg : t ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      constructor <;> linarith
  unfold blk6b_B
  rw [Set.mem_iInter₂]
  intro v hv
  show ‖blk6_Q f (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (mrQ P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y))
      v t‖ ≤ Real.exp (-(blk6b_al (mrJ P₁ Q₁ Y)) * (v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y))
  obtain ⟨-, -, hexp, hlo1, hloQ, hlohi, hhi2⟩ := blk6b_idx_facts hP1 hPQJ hH hv
  have hH0 : 0 < blk6b_H P₁ (mrJ P₁ Q₁ Y) := by linarith
  have ht1 : Real.sqrt (blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v) ≤ |t| := by
    have h1 : blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v ≤ |t| := by
      linarith [habs.1]
    have h2 : (1 : ℝ) ≤ |t| := by linarith
    have h3 : blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v ≤ |t| ^ 2 := by
      nlinarith
    calc Real.sqrt (blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v)
        ≤ Real.sqrt (|t| ^ 2) := Real.sqrt_le_sqrt h3
      _ = |t| := Real.sqrt_sq (abs_nonneg t)
  have hT0pos : 0 < mrT0 P₁ Q₁ Y := by
    unfold mrT0 mrQ
    exact Real.exp_pos _
  have hG := hG3 (blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v)
    (blk6_yHi (mrQ P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v) t
    (by unfold blk6_yLo; exact le_max_left _ _) (by linarith) hlohi hhi2 ht1
    (by linarith [habs.2])
  have hrpow : blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v ^ (-(1 / 4 : ℝ)) ≤
      Real.exp ((v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y) * (-(1 / 4 : ℝ))) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hexp (by norm_num)
  have hvH : 0 ≤ (v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y) := by positivity
  have hfin : Real.exp ((v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y) * (-(1 / 4 : ℝ))) ≤
      Real.exp (-(blk6b_al (mrJ P₁ Q₁ Y)) * (v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y)) := by
    apply Real.exp_le_exp.mpr
    have h1 : -(blk6b_al (mrJ P₁ Q₁ Y)) * (v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y) =
        -(blk6b_al (mrJ P₁ Q₁ Y) * ((v : ℝ) / blk6b_H P₁ (mrJ P₁ Q₁ Y))) := by ring
    rw [h1]
    nlinarith
  have hpos : 0 ≤ blk6_yLo (mrP P₁ Q₁ (mrJ P₁ Q₁ Y)) (blk6b_H P₁ (mrJ P₁ Q₁ Y)) v ^
      (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
  unfold blk6_Q
  linarith

/-! ### Mean values of the block products over `D_j` -/

private theorem blk6b_int_le {g h : ℝ → ℝ} {s : Set ℝ} {T : ℝ} (hs : MeasurableSet s)
    (hsT : s ⊆ Set.Icc (-T) T) (hT : 0 ≤ T) (hg : Continuous g) (hh : Continuous h)
    (hh0 : ∀ t, 0 ≤ h t) (hgh : ∀ t ∈ s, g t ≤ h t) :
    ∫ t in s, g t ≤ ∫ t in (-T)..T, h t := by
  have h1 : ∫ t in s, g t ≤ ∫ t in s, h t :=
    MeasureTheory.setIntegral_mono_on (hg.integrableOn_Icc.mono_set hsT)
      (hh.integrableOn_Icc.mono_set hsT) hs hgh
  have h2 : ∫ t in s, h t ≤ ∫ t in Set.Icc (-T) T, h t :=
    MeasureTheory.setIntegral_mono_set hh.integrableOn_Icc
      (MeasureTheory.ae_of_all _ (fun t => hh0 t)) (MeasureTheory.ae_of_all _ (fun x hx => hsT hx))
  have h3 : ∫ t in Set.Icc (-T) T, h t = ∫ t in (-T)..T, h t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
  linarith

private theorem blk6b_coef_norm (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (P Q : ℝ) (m : ℕ) :
    ‖b m / ((blk6_omega P Q m : ℂ) + 1)‖ ≤ 1 := by
  rw [norm_div, ← Nat.cast_succ, Complex.norm_natCast, div_le_one (by positivity)]
  have h1 := hb m
  have h2 : (1 : ℝ) ≤ ((blk6_omega P Q m).succ : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  linarith

private theorem blk6b_R_mv (b : ℕ → ℂ) (hb : ∀ n, ‖b n‖ ≤ 1) (P Q H : ℝ) (Z v : ℕ) (hZ : 1 ≤ Z)
    (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖blk6_R b P Q H Z v t‖ ^ 2 ≤
      1000 * (T / ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) + 1) := by
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have h := blk6b_lemma13 (fun _ => 0) (fun m => b m / ((blk6_omega P Q m : ℂ) + 1)) 1 1
    ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) (3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H)) T 0
    le_rfl (by norm_num) (by positivity) (le_of_eq (by ring)) hT (fun _ => by simp)
    (blk6b_coef_norm b hb P Q)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] at h
  unfold blk6_R
  exact h

private theorem blk6b_QR_mv (c b : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (P Q H P' Q' H' : ℝ) (Z r v : ℕ) (hZ : 1 ≤ Z) (T : ℝ) (hT : 0 ≤ T) (ℓ : ℕ)
    (hY : 1 ≤ blk6_yLo P H r) (hY' : blk6_yHi Q H r ≤ 2 * blk6_yLo P H r) :
    ∫ t in (-T)..T, ‖blk6_Q c P Q H r t ^ ℓ * blk6_R b P' Q' H' Z v t‖ ^ 2 ≤
      1000 * (ℓ.factorial : ℝ) * 4 ^ ℓ *
        (T / (blk6_yLo P H r ^ ℓ * ((Z : ℝ) * Real.exp (-(v : ℝ) / H'))) + 1) := by
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have h := blk6b_lemma13 c (fun m => b m / ((blk6_omega P' Q' m : ℂ) + 1)) (blk6_yLo P H r)
    (blk6_yHi Q H r) ((Z : ℝ) * Real.exp (-(v : ℝ) / H'))
    (3 * (Z : ℝ) * Real.exp (-(v : ℝ) / H')) T ℓ hY hY' (by positivity) (le_of_eq (by ring)) hT
    hc (blk6b_coef_norm b hb P' Q')
  unfold blk6_Q blk6_R
  exact h

/-- Scale-one block: `Q_v` is pointwise small on `s`, and `R_v` is controlled by the mean
value theorem (Lemma 13 with `l = 0`). -/
private theorem blk6b_block_one {f b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1)
    {P Q H α T : ℝ} {Z v : ℕ} (hZ : 1 ≤ Z) (hT : 0 ≤ T) {s : Set ℝ} (hs : MeasurableSet s)
    (hsT : s ⊆ Set.Icc (-T) T)
    (hpt : ∀ t ∈ s, ‖blk6_Q f P Q H v t‖ ≤ Real.exp (-α * (v : ℝ) / H)) :
    ∫ t in s, ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 ≤
      Real.exp (-α * (v : ℝ) / H) ^ 2 *
        (1000 * (T / ((Z : ℝ) * Real.exp (-(v : ℝ) / H)) + 1)) := by
  have hcQ := blk6b_Q_cont f P Q H v
  have hcR := blk6b_R_cont b P Q H Z v
  have hint := blk6b_int_le (g := fun t => ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2)
    (h := fun t => Real.exp (-α * (v : ℝ) / H) ^ 2 * ‖blk6_R b P Q H Z v t‖ ^ 2) hs hsT hT
    ((hcQ.mul hcR).norm.pow 2) (continuous_const.mul (hcR.norm.pow 2))
    (fun t => by positivity)
    (fun t ht => by
      simp only [norm_mul, mul_pow]
      have h1 := hpt t ht
      have h2 : ‖blk6_Q f P Q H v t‖ ^ 2 ≤ Real.exp (-α * (v : ℝ) / H) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact mul_le_mul_of_nonneg_right h2 (by positivity))
  rw [intervalIntegral.integral_const_mul] at hint
  have hR := blk6b_R_mv b hb P Q H Z v hZ T hT
  calc _ ≤ _ := hint
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

/-- Higher-scale block (MR section 8.2): on `s`, `Q_v` is small and some `Q_r` of the previous
scale is large, so `|R_v|^2 ≤ Σ_r (e^{α' r/H'} |Q_r|)^{2 l_r} |R_v|^2`; then Lemma 13. -/
private theorem blk6b_block_big {f b : ℕ → ℂ} (hf1 : ∀ n, ‖f n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    {P Q H P' Q' H' α α' T : ℝ} {Z v : ℕ} (I' : Finset ℕ) (ℓ : ℕ → ℕ) (hZ : 1 ≤ Z)
    (hT : 0 ≤ T) {s : Set ℝ} (hs : MeasurableSet s) (hsT : s ⊆ Set.Icc (-T) T)
    (hpt : ∀ t ∈ s, ‖blk6_Q f P Q H v t‖ ≤ Real.exp (-α * (v : ℝ) / H))
    (hpt' : ∀ t ∈ s, ∃ r ∈ I', Real.exp (-α' * (r : ℝ) / H') < ‖blk6_Q f P' Q' H' r t‖)
    (hY : ∀ r ∈ I', 1 ≤ blk6_yLo P' H' r ∧ blk6_yHi Q' H' r ≤ 2 * blk6_yLo P' H' r) :
    ∫ t in s, ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 ≤
      ∑ r ∈ I', Real.exp (-α * (v : ℝ) / H) ^ 2 * Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
        (1000 * ((ℓ r).factorial : ℝ) * 4 ^ (ℓ r) *
          (T / (blk6_yLo P' H' r ^ (ℓ r) * ((Z : ℝ) * Real.exp (-(v : ℝ) / H))) + 1)) := by
  have hcQ := blk6b_Q_cont f P Q H v
  have hcR := blk6b_R_cont b P Q H Z v
  have hcQ' : ∀ r, Continuous fun t => blk6_Q f P' Q' H' r t := fun r => blk6b_Q_cont f P' Q' H' r
  have hint := blk6b_int_le (g := fun t => ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2)
    (h := fun t => ∑ r ∈ I', Real.exp (-α * (v : ℝ) / H) ^ 2 *
      Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
        ‖blk6_Q f P' Q' H' r t ^ (ℓ r) * blk6_R b P Q H Z v t‖ ^ 2) hs hsT hT
    ((hcQ.mul hcR).norm.pow 2)
    (continuous_finsetSum _ (fun r _ => continuous_const.mul
      ((((hcQ' r).pow (ℓ r)).mul hcR).norm.pow 2)))
    (fun t => Finset.sum_nonneg (fun r _ => by positivity))
    (fun t ht => by
      obtain ⟨r₀, hr₀, hbig⟩ := hpt' t ht
      have hX := hpt t ht
      have he : 1 ≤ Real.exp (α' * (r₀ : ℝ) / H') * ‖blk6_Q f P' Q' H' r₀ t‖ := by
        have h1 : Real.exp (α' * (r₀ : ℝ) / H') * Real.exp (-α' * (r₀ : ℝ) / H') = 1 := by
          rw [← Real.exp_add]
          rw [show α' * (r₀ : ℝ) / H' + -α' * (r₀ : ℝ) / H' = 0 by ring, Real.exp_zero]
        have h2 := mul_lt_mul_of_pos_left hbig (Real.exp_pos (α' * (r₀ : ℝ) / H'))
        linarith
      have he2 : 1 ≤ (Real.exp (α' * (r₀ : ℝ) / H') * ‖blk6_Q f P' Q' H' r₀ t‖) ^ (2 * ℓ r₀) :=
        one_le_pow₀ he
      have hR0 : 0 ≤ ‖blk6_R b P Q H Z v t‖ ^ 2 := by positivity
      have hstep1 : ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2 ≤
          Real.exp (-α * (v : ℝ) / H) ^ 2 * ‖blk6_R b P Q H Z v t‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hX 2) hR0
      have hstep2 : ‖blk6_R b P Q H Z v t‖ ^ 2 ≤
          Real.exp (α' * (r₀ : ℝ) / H') ^ (2 * ℓ r₀) *
            ‖blk6_Q f P' Q' H' r₀ t ^ (ℓ r₀) * blk6_R b P Q H Z v t‖ ^ 2 := by
        have h1 : Real.exp (α' * (r₀ : ℝ) / H') ^ (2 * ℓ r₀) *
            ‖blk6_Q f P' Q' H' r₀ t ^ (ℓ r₀) * blk6_R b P Q H Z v t‖ ^ 2 =
            (Real.exp (α' * (r₀ : ℝ) / H') * ‖blk6_Q f P' Q' H' r₀ t‖) ^ (2 * ℓ r₀) *
              ‖blk6_R b P Q H Z v t‖ ^ 2 := by
          rw [norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, pow_mul]
          ring
        rw [h1]
        calc ‖blk6_R b P Q H Z v t‖ ^ 2 = 1 * ‖blk6_R b P Q H Z v t‖ ^ 2 := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right he2 hR0
      have hstep3 : Real.exp (-α * (v : ℝ) / H) ^ 2 *
            (Real.exp (α' * (r₀ : ℝ) / H') ^ (2 * ℓ r₀) *
              ‖blk6_Q f P' Q' H' r₀ t ^ (ℓ r₀) * blk6_R b P Q H Z v t‖ ^ 2) ≤
          ∑ r ∈ I', Real.exp (-α * (v : ℝ) / H) ^ 2 *
            Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
              ‖blk6_Q f P' Q' H' r t ^ (ℓ r) * blk6_R b P Q H Z v t‖ ^ 2 := by
        rw [← mul_assoc]
        exact Finset.single_le_sum (f := fun r : ℕ => Real.exp (-α * (v : ℝ) / H) ^ 2 *
          Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
            ‖blk6_Q f P' Q' H' r t ^ (ℓ r) * blk6_R b P Q H Z v t‖ ^ 2)
          (fun r _ => by positivity) hr₀
      calc ‖blk6_Q f P Q H v t * blk6_R b P Q H Z v t‖ ^ 2
          ≤ Real.exp (-α * (v : ℝ) / H) ^ 2 * ‖blk6_R b P Q H Z v t‖ ^ 2 := hstep1
        _ ≤ Real.exp (-α * (v : ℝ) / H) ^ 2 *
            (Real.exp (α' * (r₀ : ℝ) / H') ^ (2 * ℓ r₀) *
              ‖blk6_Q f P' Q' H' r₀ t ^ (ℓ r₀) * blk6_R b P Q H Z v t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ ≤ _ := hstep3)
  have hsum : (∫ t in (-T)..T, ∑ r ∈ I', Real.exp (-α * (v : ℝ) / H) ^ 2 *
      Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
        ‖blk6_Q f P' Q' H' r t ^ (ℓ r) * blk6_R b P Q H Z v t‖ ^ 2) =
      ∑ r ∈ I', ∫ t in (-T)..T, Real.exp (-α * (v : ℝ) / H) ^ 2 *
        Real.exp (α' * (r : ℝ) / H') ^ (2 * ℓ r) *
          ‖blk6_Q f P' Q' H' r t ^ (ℓ r) * blk6_R b P Q H Z v t‖ ^ 2 := by
    apply intervalIntegral.integral_finsetSum
    intro r _
    apply Continuous.intervalIntegrable
    exact continuous_const.mul ((((hcQ' r).pow (ℓ r)).mul hcR).norm.pow 2)
  rw [hsum] at hint
  refine le_trans hint (Finset.sum_le_sum (fun r hr => ?_))
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (blk6b_QR_mv f b hf1 hb P' Q' H' P Q H Z r v hZ T hT (ℓ r)
    (hY r hr).1 (hY r hr).2) (by positivity)

/-! ### Numerical facts about the parameters -/

private theorem blk6b_ctx {P₁ Q₁ : ℝ} (hP : Real.exp 1000 ≤ P₁) (hPQ : P₁ ≤ Q₁)
    (hlog : Real.log Q₁ ^ 800 ≤ P₁) :
    1000 ≤ Real.log P₁ ∧ Real.log P₁ ≤ Real.log Q₁ ∧
      Real.log (Real.log Q₁) ≤ Real.log P₁ / 800 ∧ Real.exp 1 ≤ P₁ ∧ 2 ≤ P₁ := by
  have hP0 : 0 < P₁ := lt_of_lt_of_le (Real.exp_pos _) hP
  have hl : 1000 ≤ Real.log P₁ := by
    rw [Real.le_log_iff_exp_le hP0]
    exact hP
  have hlL : Real.log P₁ ≤ Real.log Q₁ := Real.log_le_log hP0 hPQ
  have hL0 : 0 < Real.log Q₁ := by linarith
  have hLl : Real.log (Real.log Q₁) ≤ Real.log P₁ / 800 := by
    have h1 := Real.log_le_log (by positivity) hlog
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have he1 : Real.exp 1 ≤ P₁ := le_trans (Real.exp_le_exp.mpr (by norm_num)) hP
  have h2 : (2 : ℝ) ≤ P₁ := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  exact ⟨hl, hlL, hLl, he1, h2⟩

private theorem blk6b_TZ {P₁ Q₁ T : ℝ} {Z : ℕ} (hP0 : 0 < P₁) (hQ0 : 0 < Q₁) (hZ : 1 ≤ Z)
    (hTs : T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁) :
    T / Z ≤ Real.exp (Real.log P₁ / 50 - Real.log Q₁) := by
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  rw [div_le_iff₀ hZ0]
  have h1 : P₁ ^ (1 / 50 : ℝ) = Real.exp (Real.log P₁ / 50) := by
    rw [Real.rpow_def_of_pos hP0]
    congr 1
    ring
  have h2 : Real.exp (Real.log P₁ / 50 - Real.log Q₁) = Real.exp (Real.log P₁ / 50) / Q₁ := by
    rw [Real.exp_sub, Real.exp_log hQ0]
  rw [h2]
  calc T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁ := hTs
    _ = Real.exp (Real.log P₁ / 50) / Q₁ * Z := by rw [h1]; ring

private theorem blk6b_H_ge {P₁ : ℝ} (hl : 1000 ≤ Real.log P₁) {j : ℕ} (hj : 1 ≤ j) :
    2 ≤ blk6b_H P₁ j := by
  unfold blk6b_H
  have h1 : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj)
  have h2 : (2 : ℝ) ≤ Real.exp (Real.log P₁ / 50) := by
    have := Real.add_one_le_exp (Real.log P₁ / 50)
    linarith
  nlinarith

private theorem blk6b_al_le {j : ℕ} (hj : 1 ≤ j) : blk6b_al j ≤ 1 / 4 := by
  unfold blk6b_al
  have h : 0 < 1 / (8 * (j : ℝ)) := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    positivity
  linarith

private theorem blk6b_al_succ (i : ℕ) :
    blk6b_al (i + 1) - blk6b_al i = 1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1)) := by
  unfold blk6b_al
  push_cast
  ring

private theorem blk6b_sq_le_exp {x : ℝ} (hx : 1 ≤ x) : x ^ 2 ≤ Real.exp (2 * (x - 1)) := by
  have h1 : x ≤ Real.exp (x - 1) := by
    have := Real.add_one_le_exp (x - 1)
    linarith
  calc x ^ 2 ≤ Real.exp (x - 1) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    _ = Real.exp (2 * (x - 1)) := by
        rw [← Real.exp_nat_mul]
        norm_num

private theorem blk6b_card_idx {P₁ Q₁ : ℝ} (hl : 1000 ≤ Real.log P₁)
    (hlL : Real.log P₁ ≤ Real.log Q₁) (hLl : Real.log (Real.log Q₁) ≤ Real.log P₁ / 800)
    {j : ℕ} (hj : 1 ≤ j) :
    ((blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j)).card : ℝ) ≤
      Real.exp (1 + 2 * ((j : ℝ) - 1) + Real.log P₁ / 50 +
        ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1) + (j : ℝ) * (Real.log P₁ / 800))) := by
  have hL0 : 0 < Real.log Q₁ := by linarith
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hB := blk6b_logQ_le hL0 hLl hj
  have hBge := blk6b_logQ_ge hlL (by linarith) hj
  have hB1 : 1 ≤ Real.log (mrQ P₁ Q₁ j) := by
    have : (1 : ℝ) ≤ (j : ℝ) ^ 2 := one_le_pow₀ hj1
    nlinarith
  have hH : blk6b_H P₁ j ≤ Real.exp (2 * ((j : ℝ) - 1)) * Real.exp (Real.log P₁ / 50) := by
    unfold blk6b_H
    exact mul_le_mul_of_nonneg_right (blk6b_sq_le_exp hj1) (by positivity)
  have hH2 : 2 ≤ blk6b_H P₁ j := blk6b_H_ge hl hj
  have hcard : ((blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j)).card : ℝ) ≤
      blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j) + 1 := by
    unfold blk6_idxSet
    rw [Nat.card_Icc]
    have h1 : (⌊blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)⌋₊ : ℝ) ≤
        blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j) := Nat.floor_le (by positivity)
    have h2 : ((⌊blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)⌋₊ + 1 -
        ⌊blk6b_H P₁ j * Real.log (mrP P₁ Q₁ j)⌋₊ : ℕ) : ℝ) ≤
        (⌊blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)⌋₊ : ℝ) + 1 := by
      have h3 : ⌊blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)⌋₊ + 1 -
          ⌊blk6b_H P₁ j * Real.log (mrP P₁ Q₁ j)⌋₊ ≤
          ⌊blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)⌋₊ + 1 := Nat.sub_le _ _
      exact_mod_cast h3
    linarith
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hHB : 2 * 1 ≤ blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j) :=
    mul_le_mul hH2 hB1 (by norm_num) (by linarith)
  calc ((blk6_idxSet (mrP P₁ Q₁ j) (mrQ P₁ Q₁ j) (blk6b_H P₁ j)).card : ℝ)
      ≤ blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j) + 1 := hcard
    _ ≤ 2 * (blk6b_H P₁ j * Real.log (mrQ P₁ Q₁ j)) := by linarith
    _ ≤ Real.exp 1 * ((Real.exp (2 * ((j : ℝ) - 1)) * Real.exp (Real.log P₁ / 50)) *
          Real.exp ((4 * (j : ℝ) + 2) * ((j : ℝ) - 1) + (j : ℝ) * (Real.log P₁ / 800))) := by
        refine mul_le_mul he ?_ (by positivity) (by positivity)
        exact mul_le_mul hH hB (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

private theorem blk6b_num_one {l L y T Z : ℝ} (hl : 1000 ≤ l) (hlL : l ≤ L) (hy1 : l - 1 / 2 < y)
    (hyL : y ≤ L) (hZ : 0 < Z) (hTZ : T / Z ≤ Real.exp (l / 50 - L)) :
    Real.exp (-(1 / 8) * y) ^ 2 * (1000 * (T / (Z * Real.exp (-y)) + 1)) ≤
      2000 * Real.exp (l / 50 - l / 4) := by
  have e1 : Real.exp (-(1 / 8) * y) ^ 2 = Real.exp (-(y / 4)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : T / (Z * Real.exp (-y)) = T / Z * Real.exp y := by
    rw [Real.exp_neg]
    field_simp
  rw [e1, e2]
  have h1 : T / Z * Real.exp y * Real.exp (-(y / 4)) ≤ Real.exp (l / 50 - l / 4) := by
    calc T / Z * Real.exp y * Real.exp (-(y / 4)) = T / Z * Real.exp (3 * y / 4) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
      _ ≤ Real.exp (l / 50 - L) * Real.exp (3 * L / 4) :=
          mul_le_mul hTZ (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
      _ = Real.exp (l / 50 - L / 4) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (l / 50 - l / 4) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(y / 4)) ≤ Real.exp (l / 50 - l / 4) := Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-(y / 4)) * (1000 * (T / Z * Real.exp y + 1))
      = 1000 * (T / Z * Real.exp y * Real.exp (-(y / 4))) + 1000 * Real.exp (-(y / 4)) := by ring
    _ ≤ 1000 * Real.exp (l / 50 - l / 4) + 1000 * Real.exp (l / 50 - l / 4) := by linarith
    _ = 2000 * Real.exp (l / 50 - l / 4) := by ring

/-- The moment-trick exponent: gain `e^{-2 α' y}` against `e^{2 l α u} l! 4^l`. -/
private theorem blk6b_num_pair {a a' y u : ℝ} {ℓ : ℕ} (hu : 0 < u) (hℓ : (ℓ : ℝ) < y / u + 1)
    (h2a : 0 ≤ 2 * a + (a' - a)) (h2a' : 2 * a + (a' - a) ≤ 1)
    (h4ℓ : 4 * (ℓ : ℝ) ≤ Real.exp ((a' - a) * u)) :
    Real.exp (-a' * y) ^ 2 * Real.exp (a * u) ^ (2 * ℓ) * ((ℓ.factorial : ℝ) * 4 ^ ℓ) ≤
      Real.exp (-(a' - a) * y + u) := by
  have hfac : (ℓ.factorial : ℝ) * 4 ^ ℓ ≤ Real.exp ((a' - a) * u * ℓ) := by
    have h1 : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast Nat.factorial_le_pow ℓ
    calc (ℓ.factorial : ℝ) * 4 ^ ℓ ≤ (ℓ : ℝ) ^ ℓ * 4 ^ ℓ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (4 * (ℓ : ℝ)) ^ ℓ := by rw [mul_pow]; ring
      _ ≤ Real.exp ((a' - a) * u) ^ ℓ := pow_le_pow_left₀ (by positivity) h4ℓ ℓ
      _ = Real.exp ((a' - a) * u * ℓ) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hℓu : (ℓ : ℝ) * u < y + u := by
    have h1 : (ℓ : ℝ) - 1 < y / u := by linarith
    rw [lt_div_iff₀ hu] at h1
    linarith
  calc Real.exp (-a' * y) ^ 2 * Real.exp (a * u) ^ (2 * ℓ) * ((ℓ.factorial : ℝ) * 4 ^ ℓ)
      ≤ Real.exp (-a' * y) ^ 2 * Real.exp (a * u) ^ (2 * ℓ) * Real.exp ((a' - a) * u * ℓ) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = Real.exp (-2 * a' * y + (ℓ : ℝ) * u * (2 * a + (a' - a))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp (-(a' - a) * y + u) := by
        apply Real.exp_le_exp.mpr
        have h1 : (ℓ : ℝ) * u * (2 * a + (a' - a)) ≤ (y + u) * (2 * a + (a' - a)) :=
          mul_le_mul_of_nonneg_right hℓu.le h2a
        have h2 : (2 * a + (a' - a)) * u ≤ u := by nlinarith
        nlinarith

/-- The moment `l` is small compared with the gain: `4 l ≤ e^{(α_{i+1} - α_i) u}`. -/
private theorem blk6b_num_ell {l i A B u y : ℝ} {ℓ : ℕ} (hl : 1000 ≤ l) (hi : 1 ≤ i)
    (hA : i ^ 4 * l ≤ A) (hu : A - 1 / 2 < u) (hy : y ≤ B) (hB1 : 1 ≤ B)
    (hB : B ≤ Real.exp ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800)))
    (hℓ : (ℓ : ℝ) < y / u + 1) :
    4 * (ℓ : ℝ) ≤ Real.exp ((1 / (8 * i) - 1 / (8 * (i + 1))) * u) := by
  have hi4 : 1 ≤ i ^ 4 := one_le_pow₀ hi
  have hA1 : 1000 ≤ A := by nlinarith
  have hu0 : A / 2 ≤ u := by linarith
  have hupos : 0 < u := by linarith
  have hyu : y / u ≤ 2 * B := by
    rw [div_le_iff₀ hupos]
    nlinarith
  have hℓB : 4 * (ℓ : ℝ) ≤ 12 * B := by linarith
  have h3 : (12 : ℝ) ≤ Real.exp 3 := by
    have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7.29 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h3]
    nlinarith
  have h12 : 12 * B ≤ Real.exp (3 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800))) := by
    rw [Real.exp_add]
    exact mul_le_mul h3 hB (by linarith) (by positivity)
  have hδ : (1 / (8 * i) - 1 / (8 * (i + 1))) * u = u / (8 * i * (i + 1)) := by
    field_simp
    ring
  have hi2 : i ≤ i ^ 2 := by nlinarith
  have hkey : (3 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800))) * (8 * i * (i + 1)) ≤ u := by
    have hX : 3 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800)) ≤ 13 * i ^ 2 + i * l / 400 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ l) (by linarith : (0 : ℝ) ≤ i - 1)]
    have hY : 8 * i * (i + 1) ≤ 16 * i ^ 2 := by nlinarith
    have hstep : (3 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800))) * (8 * i * (i + 1)) ≤
        (13 * i ^ 2 + i * l / 400) * (16 * i ^ 2) :=
      mul_le_mul hX hY (by positivity) (by positivity)
    have hi4l : i ^ 4 * 1000 ≤ i ^ 4 * l := mul_le_mul_of_nonneg_left hl (by positivity)
    have hi3l : i ^ 3 * l ≤ i ^ 4 * l := by
      have : i ^ 3 ≤ i ^ 4 := pow_le_pow_right₀ hi (by norm_num)
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have hexp : (13 * i ^ 2 + i * l / 400) * (16 * i ^ 2) = 208 * i ^ 4 + i ^ 3 * l / 25 := by
      ring
    nlinarith
  have hkey' : 3 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800)) ≤ u / (8 * i * (i + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    exact hkey
  calc 4 * (ℓ : ℝ) ≤ 12 * B := hℓB
    _ ≤ _ := h12
    _ ≤ Real.exp (u / (8 * i * (i + 1))) := Real.exp_le_exp.mpr hkey'
    _ = _ := by rw [hδ]

/-- The total exponent of scale `i + 1`: the gain `(α_{i+1} - α_i) log P_{i+1}` beats the counts. -/
private theorem blk6b_num_big {l i A' B : ℝ} (hl : 1000 ≤ l) (hi : 1 ≤ i)
    (hBge : i ^ 2 * l ≤ B) (hA' : (i + 1) ^ 2 * l * B ≤ A') :
    2 * (1 + 2 * i + l / 50 + ((4 * (i + 1) + 2) * i + (i + 1) * (l / 800))) +
      (1 + 2 * (i - 1) + l / 50 + ((4 * i + 2) * (i - 1) + i * (l / 800))) +
      (-(1 / (8 * i) - 1 / (8 * (i + 1))) * (A' - 1 / 2) + B) ≤ -(l / 50) - 2 * i := by
  have hδ : 1 / (8 * i) - 1 / (8 * (i + 1)) = 1 / (8 * i * (i + 1)) := by
    field_simp
    ring
  have hδle : 1 / (8 * i * (i + 1)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hB0 : 0 ≤ B := le_trans (by positivity) hBge
  have hδA : l * B / 8 ≤ 1 / (8 * i * (i + 1)) * A' := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    have h1 : i * (i + 1) ≤ (i + 1) ^ 2 := by nlinarith
    have h2 : l * B * (i * (i + 1)) ≤ l * B * (i + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  rw [hδ]
  have hl8 : 0 ≤ l / 8 - 1 := by linarith
  have hgain : (l / 8 - 1) * (i ^ 2 * l) ≤ (l / 8 - 1) * B := mul_le_mul_of_nonneg_left hBge hl8
  have hi2 : i ≤ i ^ 2 := by nlinarith
  have hli2 : 1000 * (i ^ 2 * l) ≤ l * (i ^ 2 * l) :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  have hli : l * i ≤ l * i ^ 2 := mul_le_mul_of_nonneg_left hi2 (by linarith)
  have hl1 : l ≤ l * i := by nlinarith
  have hi2' : 1000 * i ^ 2 ≤ l * i ^ 2 := mul_le_mul_of_nonneg_right hl (by positivity)
  have hδh : 1 / (8 * i * (i + 1)) * (1 / 2) ≤ 1 / 32 := by nlinarith
  nlinarith

private theorem blk6b_num_err {l j P TZ : ℝ} (hl : 1000 ≤ l) (hj : 1 ≤ j)
    (hP : j ^ 2 * l ≤ Real.log P) (hP0 : 0 < P) (hTZ1 : TZ ≤ 1) :
    (TZ + 1) * (1 / (j ^ 2 * Real.exp (l / 50)) + 1 / P) ≤
      4 * Real.exp (-(l / 50)) / j ^ 2 := by
  have hj2 : 0 < j ^ 2 := by positivity
  have h1 : 1 / (j ^ 2 * Real.exp (l / 50)) = Real.exp (-(l / 50)) / j ^ 2 := by
    rw [Real.exp_neg]
    field_simp
  have h2 : 1 / P ≤ Real.exp (-(l / 50)) / j ^ 2 := by
    have hjj := blk6b_sq_le_exp hj
    have hj21 : 1 ≤ j ^ 2 := one_le_pow₀ hj
    have hjj2 : j ≤ j ^ 2 := by nlinarith
    have h3 : j ^ 2 * 1000 ≤ j ^ 2 * l := mul_le_mul_of_nonneg_left hl (by positivity)
    have h4 : l ≤ j ^ 2 * l := by nlinarith
    have hA2 : 2 * (j - 1) + l / 50 ≤ Real.log P := by linarith
    rw [div_le_div_iff₀ hP0 hj2, one_mul]
    calc j ^ 2 ≤ Real.exp (2 * (j - 1)) := hjj
      _ = Real.exp (-(l / 50)) * Real.exp (2 * (j - 1) + l / 50) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-(l / 50)) * Real.exp (Real.log P) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hA2) (by positivity)
      _ = Real.exp (-(l / 50)) * P := by rw [Real.exp_log hP0]
  rw [h1]
  have h3 : 0 ≤ Real.exp (-(l / 50)) / j ^ 2 := by positivity
  calc (TZ + 1) * (Real.exp (-(l / 50)) / j ^ 2 + 1 / P)
      ≤ 2 * (Real.exp (-(l / 50)) / j ^ 2 + Real.exp (-(l / 50)) / j ^ 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by norm_num)
    _ = 4 * Real.exp (-(l / 50)) / j ^ 2 := by ring

/-! ### Scale `j = 1` and scales `j = i + 1 ≥ 2` -/

private theorem blk6b_main_one {f : ℕ → ℂ} {P₁ Q₁ Y : ℝ} (hP : Real.exp 1000 ≤ P₁)
    (hPQ : P₁ ≤ Q₁) (hlog : Real.log Q₁ ^ 800 ≤ P₁) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    {Z : ℕ} (hZ : 1 ≤ Z) {T : ℝ} (hT0 : mrT0 P₁ Q₁ Y ≤ T)
    (hTs : T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁) :
    (∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T 1,
        ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2) ≤
      2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by
  obtain ⟨hl, hlL, hLl, he1, hP2⟩ := blk6b_ctx hP hPQ hlog
  clear hlog
  have hP0 : 0 < P₁ := by linarith
  have hQ0 : 0 < Q₁ := by linarith
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hK := blk6b_K_pos
  obtain ⟨hJ1, -, -⟩ := mrJ_spec (P₁ := P₁) (Q₁ := Q₁) (Y := Y) he1 hPQ
  have hTZe := blk6b_TZ hP0 hQ0 hZ hTs
  have hTZ1 : T / Z ≤ 1 := le_trans hTZe (Real.exp_le_one_iff.mpr (by linarith))
  have hTZ : T ≤ (Z : ℝ) := by rwa [div_le_one hZ0] at hTZ1
  have hT0pos : 0 < mrT0 P₁ Q₁ Y := by
    unfold mrT0 mrQ
    exact Real.exp_pos _
  have hT : 0 ≤ T := by linarith
  have hH2 : 2 ≤ blk6b_H P₁ 1 := blk6b_H_ge hl le_rfl
  have h12 := blk6b_apply12 he1 hP2 hPQ hf1 hfm hZ hT0 hTZ
    (Finset.mem_Icc.mpr ⟨le_rfl, hJ1⟩) hH2
  obtain ⟨hPone, hQone⟩ := mrP_mrQ_one hP0 hQ0
  have hal1 : blk6b_al 1 = 1 / 8 := by
    unfold blk6b_al
    norm_num
  have hv : ∀ v ∈ blk6_idxSet (mrP P₁ Q₁ 1) (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1),
      ∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T 1,
        ‖blk6_Q f (mrP P₁ Q₁ 1) (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1) v t *
          blk6_R (fun m => (blk6b_indEx P₁ Q₁ Y 1 m : ℂ) * f m) (mrP P₁ Q₁ 1)
            (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1) Z v t‖ ^ 2 ≤
        2000 * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4) := by
    intro v hv
    have hb := blk6b_block_one (f := f) (b := fun m => (blk6b_indEx P₁ Q₁ Y 1 m : ℂ) * f m)
      (fun n => blk6b_ind_norm (blk6b_indEx_01 P₁ Q₁ Y 1 n) (hf1 n)) (α := blk6b_al 1)
      hZ hT (blk6b_D_meas _ _ _ _ _ _) (blk6b_D_sub _ _ _ _ _ hT0pos.le _)
      (fun t ht => by
        unfold blk6b_D at ht
        exact blk6b_mem_B ht.1.2 hv)
    refine le_trans hb ?_
    obtain ⟨hy1, hy2, -, -, -, -, -⟩ := blk6b_idx_facts (by rw [hPone]; linarith)
      (by rw [hPone, hQone]; exact hPQ) hH2 hv
    rw [hPone] at hy1
    rw [hQone] at hy2
    have hHinv : 1 / blk6b_H P₁ 1 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hH2
    have hn := blk6b_num_one (l := Real.log P₁) (L := Real.log Q₁)
      (y := (v : ℝ) / blk6b_H P₁ 1) (T := T) (Z := (Z : ℝ)) hl hlL (by linarith) hy2 hZ0 hTZe
    have e1 : Real.exp (-(blk6b_al 1) * (v : ℝ) / blk6b_H P₁ 1) =
        Real.exp (-(1 / 8) * ((v : ℝ) / blk6b_H P₁ 1)) := by
      rw [hal1]
      congr 1
      ring
    have e2 : Real.exp (-(v : ℝ) / blk6b_H P₁ 1) = Real.exp (-((v : ℝ) / blk6b_H P₁ 1)) := by
      congr 1
      ring
    rw [e1, e2]
    exact hn
  obtain ⟨N, hN⟩ : ∃ N : ℝ,
      N = ((blk6_idxSet (mrP P₁ Q₁ 1) (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1)).card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]
    exact Nat.cast_nonneg _
  have hsum : ∑ v ∈ blk6_idxSet (mrP P₁ Q₁ 1) (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1),
      ∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T 1,
        ‖blk6_Q f (mrP P₁ Q₁ 1) (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1) v t *
          blk6_R (fun m => (blk6b_indEx P₁ Q₁ Y 1 m : ℂ) * f m) (mrP P₁ Q₁ 1)
            (mrQ P₁ Q₁ 1) (blk6b_H P₁ 1) Z v t‖ ^ 2 ≤
      N * (2000 * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4)) := by
    rw [hN, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hv
  have hcard := blk6b_card_idx hl hlL hLl (le_refl 1)
  rw [← hN] at hcard
  have hc1 : N ≤ Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) := by
    refine le_trans hcard (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hmain : blk6b_K * N * (N * (2000 * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4))) ≤
      2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by
    have h1 : N * N ≤ Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) *
        Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) :=
      mul_le_mul hc1 hc1 hN0 (by positivity)
    have h2 : Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) *
        Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) *
          Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4) ≤ Real.exp (-(Real.log P₁ / 50)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have h3 : 0 ≤ Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4) := by positivity
    calc blk6b_K * N * (N * (2000 * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4)))
        = 2000 * blk6b_K * (N * N * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4)) := by ring
      _ ≤ 2000 * blk6b_K * (Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) *
            Real.exp (1 + Real.log P₁ / 50 + Real.log P₁ / 800) *
              Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h1 h3
      _ ≤ 2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have herr : blk6b_K * (T / (Z : ℝ) + 1) * (1 / blk6b_H P₁ 1 + 1 / mrP P₁ Q₁ 1) ≤
      4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by
    have h := blk6b_num_err (l := Real.log P₁) (j := 1) (P := mrP P₁ Q₁ 1) (TZ := T / Z) hl
      le_rfl (by rw [hPone]; norm_num) (by rw [hPone]; exact hP0) hTZ1
    have hH : blk6b_H P₁ 1 = (1 : ℝ) ^ 2 * Real.exp (Real.log P₁ / 50) := by
      unfold blk6b_H
      norm_num
    rw [hH]
    calc blk6b_K * (T / (Z : ℝ) + 1) *
          (1 / ((1 : ℝ) ^ 2 * Real.exp (Real.log P₁ / 50)) + 1 / mrP P₁ Q₁ 1)
        = blk6b_K * ((T / (Z : ℝ) + 1) *
            (1 / ((1 : ℝ) ^ 2 * Real.exp (Real.log P₁ / 50)) + 1 / mrP P₁ Q₁ 1)) := by ring
      _ ≤ blk6b_K * (4 * Real.exp (-(Real.log P₁ / 50)) / (1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h hK.le
      _ = 4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by ring
  rw [← hN] at h12
  calc _ ≤ _ := h12
    _ ≤ blk6b_K * N * (N * (2000 * Real.exp (Real.log P₁ / 50 - Real.log P₁ / 4))) +
        4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by
        refine add_le_add ?_ herr
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hK.le hN0)
    _ ≤ 2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) +
        4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by linarith [hmain]
    _ = 2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) := by ring

/-- One block `v` of scale `i + 1`: MR section 8.2 for this block. -/
private theorem blk6b_v_big {f : ℕ → ℂ} {P₁ Q₁ Y : ℝ} (hP : Real.exp 1000 ≤ P₁)
    (hPQ : P₁ ≤ Q₁) (hlog : Real.log Q₁ ^ 800 ≤ P₁) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    {Z : ℕ} (hZ : 1 ≤ Z) {T : ℝ} (hT : 0 ≤ T) (hTZ : T ≤ Z) (hT0 : 0 ≤ mrT0 P₁ Q₁ Y)
    {i : ℕ} (hi : 1 ≤ i) {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) {v : ℕ}
    (hv : v ∈ blk6_idxSet (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1))) :
    ∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T (i + 1),
        ‖blk6_Q f (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1)) v t *
          blk6_R b (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1)) Z v t‖ ^ 2 ≤
      ((blk6_idxSet (mrP P₁ Q₁ i) (mrQ P₁ Q₁ i) (blk6b_H P₁ i)).card : ℝ) *
        (2000 * Real.exp (-(1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1))) *
          (Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2) + Real.log (mrQ P₁ Q₁ i))) := by
  obtain ⟨hl, hlL, hLl, he1, hP2⟩ := blk6b_ctx hP hPQ hlog
  clear hlog
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hL1 : 1 ≤ Real.log Q₁ := by linarith
  have hL0 : 0 < Real.log Q₁ := by linarith
  obtain ⟨hPi, hPQi, -, -⟩ := mr_scale_order he1 hPQ i hi
  obtain ⟨hPj, hPQj, -, -⟩ := mr_scale_order he1 hPQ (i + 1) (by omega)
  have hPi1 : 1 ≤ mrP P₁ Q₁ i := by linarith
  have hPj1 : 1 ≤ mrP P₁ Q₁ (i + 1) := by linarith
  have hHi : 2 ≤ blk6b_H P₁ i := blk6b_H_ge hl hi
  have hHj : 2 ≤ blk6b_H P₁ (i + 1) := blk6b_H_ge hl (by omega)
  obtain ⟨hy1, hy2, -, -, -, -, -⟩ := blk6b_idx_facts hPj1 hPQj hHj hv
  have hAi := blk6b_logP_ge hL1 (by linarith : (0 : ℝ) ≤ Real.log P₁) hi
  have hBj := blk6b_logQ_le hL0 hLl (show 1 ≤ i + 1 by omega)
  have hBj' : Real.log (mrQ P₁ Q₁ (i + 1)) ≤ Real.exp ((4 * ((i : ℝ) + 1) + 2) * (i : ℝ) +
      ((i : ℝ) + 1) * (Real.log P₁ / 800)) := by
    refine le_trans hBj (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have hBj1 : 1 ≤ Real.log (mrQ P₁ Q₁ (i + 1)) := by
    have h1 := blk6b_logQ_ge hlL hL1 (show 1 ≤ i + 1 by omega)
    have h2 : (1 : ℝ) ≤ (((i + 1 : ℕ) : ℝ)) ^ 2 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ i + 1 by omega))
    nlinarith
  have hAj1000 : 1000 ≤ Real.log (mrP P₁ Q₁ (i + 1)) := by
    have h := blk6b_logP_ge hL1 (by linarith : (0 : ℝ) ≤ Real.log P₁) (show 1 ≤ i + 1 by omega)
    have h2 : (1 : ℝ) ≤ (((i + 1 : ℕ) : ℝ)) ^ 4 :=
      one_le_pow₀ (by exact_mod_cast (show 1 ≤ i + 1 by omega))
    nlinarith
  have hAi1000 : 1000 ≤ Real.log (mrP P₁ Q₁ i) := by
    have : (1 : ℝ) ≤ (i : ℝ) ^ 4 := one_le_pow₀ hiR
    nlinarith
  have hδ := blk6b_al_succ i
  have hali : blk6b_al i = 1 / 4 - 1 / (8 * (i : ℝ)) := rfl
  have hi8 : 1 / (8 * (i : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hi8' : 1 / (8 * ((i : ℝ) + 1)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hi8p : 0 < 1 / (8 * ((i : ℝ) + 1)) := by positivity
  have hδpos : 0 < 1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1)) := by
    have : 1 / (8 * ((i : ℝ) + 1)) < 1 / (8 * (i : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  have h2a : 0 ≤ 2 * blk6b_al i + (blk6b_al (i + 1) - blk6b_al i) := by
    rw [hδ, hali]
    linarith
  have h2a' : 2 * blk6b_al i + (blk6b_al (i + 1) - blk6b_al i) ≤ 1 := by
    rw [hδ, hali]
    have : 0 < 1 / (8 * (i : ℝ)) := by positivity
    linarith
  have hblock := blk6b_block_big (f := f) (b := b) hf1 hb (α := blk6b_al (i + 1))
    (α' := blk6b_al i) (blk6_idxSet (mrP P₁ Q₁ i) (mrQ P₁ Q₁ i) (blk6b_H P₁ i))
    (fun r => ⌈((v : ℝ) / blk6b_H P₁ (i + 1)) / ((r : ℝ) / blk6b_H P₁ i)⌉₊) hZ hT
    (blk6b_D_meas _ _ _ _ _ _) (blk6b_D_sub _ _ _ _ _ hT0 _)
    (fun t ht => by
      unfold blk6b_D at ht
      exact blk6b_mem_B ht.1.2 hv)
    (fun t ht => by
      unfold blk6b_D at ht
      have h2 := ht.2
      rw [Set.mem_iInter₂] at h2
      have h3 : t ∉ blk6b_B f P₁ Q₁ i := h2 i (Finset.mem_Ico.mpr ⟨hi, by omega⟩)
      by_contra hcon
      push Not at hcon
      apply h3
      unfold blk6b_B
      rw [Set.mem_iInter₂]
      intro r hr
      exact hcon r hr)
    (fun r hr => by
      obtain ⟨-, -, -, h1, -, -, h2⟩ := blk6b_idx_facts hPi1 hPQi hHi hr
      exact ⟨h1, h2⟩)
  refine le_trans hblock ?_
  have hrhs : ((blk6_idxSet (mrP P₁ Q₁ i) (mrQ P₁ Q₁ i) (blk6b_H P₁ i)).card : ℝ) *
      (2000 * Real.exp (-(1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1))) *
        (Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2) + Real.log (mrQ P₁ Q₁ i))) =
      ∑ r ∈ blk6_idxSet (mrP P₁ Q₁ i) (mrQ P₁ Q₁ i) (blk6b_H P₁ i),
        2000 * Real.exp (-(1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1))) *
          (Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2) + Real.log (mrQ P₁ Q₁ i)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hrhs]
  refine Finset.sum_le_sum (fun r hr => ?_)
  obtain ⟨hu1, hu2, hexpY, hY1, -, -, -⟩ := blk6b_idx_facts hPi1 hPQi hHi hr
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (v : ℝ) / blk6b_H P₁ (i + 1) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (r : ℝ) / blk6b_H P₁ i := ⟨_, rfl⟩
  have e1 : Real.exp (-(blk6b_al (i + 1)) * (v : ℝ) / blk6b_H P₁ (i + 1)) =
      Real.exp (-(blk6b_al (i + 1)) * y) := by
    rw [hy]
    congr 1
    ring
  have e2 : Real.exp (blk6b_al i * (r : ℝ) / blk6b_H P₁ i) = Real.exp (blk6b_al i * u) := by
    rw [hu]
    congr 1
    ring
  have e3 : Real.exp (-(v : ℝ) / blk6b_H P₁ (i + 1)) = Real.exp (-y) := by
    rw [hy]
    congr 1
    ring
  rw [e1, e2, e3, ← hy, ← hu]
  rw [← hy] at hy1 hy2
  rw [← hu] at hu1 hu2 hexpY
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈y / u⌉₊ := ⟨_, rfl⟩
  rw [← hℓ]
  have hHiinv : 1 / blk6b_H P₁ i ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hHi
  have hHjinv : 1 / blk6b_H P₁ (i + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hHj
  have hu0 : 0 < u := by linarith
  have hyA : Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2 ≤ y := by linarith
  have hyu0 : 0 ≤ y / u := div_nonneg (by linarith) hu0.le
  have hℓ1 : y / u ≤ (ℓ : ℝ) := by
    rw [hℓ]
    exact Nat.le_ceil _
  have hℓ2 : (ℓ : ℝ) < y / u + 1 := by
    rw [hℓ]
    exact Nat.ceil_lt_add_one hyu0
  have hell := blk6b_num_ell (l := Real.log P₁) (i := (i : ℝ)) (A := Real.log (mrP P₁ Q₁ i))
    (B := Real.log (mrQ P₁ Q₁ (i + 1))) (u := u) (y := y) (ℓ := ℓ) hl hiR hAi (by linarith)
    hy2 hBj1 hBj' hℓ2
  have hpair := blk6b_num_pair (a := blk6b_al i) (a' := blk6b_al (i + 1)) (y := y) (u := u)
    (ℓ := ℓ) hu0 hℓ2 h2a h2a' (by rw [hδ]; exact hell)
  have hYl : Real.exp y ≤ blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ := by
    have h1 : y ≤ (ℓ : ℝ) * u := by
      have := (div_le_iff₀ hu0).mp hℓ1
      linarith
    calc Real.exp y ≤ Real.exp ((ℓ : ℝ) * u) := Real.exp_le_exp.mpr h1
      _ = Real.exp u ^ ℓ := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hexpY ℓ
  have hYM : (Z : ℝ) ≤
      blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ * ((Z : ℝ) * Real.exp (-y)) := by
    calc (Z : ℝ) = Real.exp y * ((Z : ℝ) * Real.exp (-y)) := by
          rw [Real.exp_neg]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hYl (by positivity)
  have hTYM : T / (blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ * ((Z : ℝ) * Real.exp (-y)))
      ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hTYM0 : 0 ≤ T / (blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ *
      ((Z : ℝ) * Real.exp (-y))) := by
    apply div_nonneg hT
    linarith
  have hfin : -(blk6b_al (i + 1) - blk6b_al i) * y + u ≤
      -(1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1))) * (Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2) +
        Real.log (mrQ P₁ Q₁ i) := by
    rw [hδ]
    have := mul_le_mul_of_nonneg_left hyA hδpos.le
    linarith
  calc Real.exp (-(blk6b_al (i + 1)) * y) ^ 2 * Real.exp (blk6b_al i * u) ^ (2 * ℓ) *
        (1000 * (ℓ.factorial : ℝ) * 4 ^ ℓ *
          (T / (blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ * ((Z : ℝ) * Real.exp (-y))) + 1))
      = 1000 * (Real.exp (-(blk6b_al (i + 1)) * y) ^ 2 * Real.exp (blk6b_al i * u) ^ (2 * ℓ) *
          ((ℓ.factorial : ℝ) * 4 ^ ℓ)) *
          (T / (blk6_yLo (mrP P₁ Q₁ i) (blk6b_H P₁ i) r ^ ℓ * ((Z : ℝ) * Real.exp (-y))) + 1) := by
        ring
    _ ≤ 1000 * Real.exp (-(blk6b_al (i + 1) - blk6b_al i) * y + u) * 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpair (by norm_num)) (by linarith)
          (by linarith) (by positivity)
    _ = 2000 * Real.exp (-(blk6b_al (i + 1) - blk6b_al i) * y + u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hfin) (by norm_num)

private theorem blk6b_main_big {f : ℕ → ℂ} {P₁ Q₁ Y : ℝ} (hP : Real.exp 1000 ≤ P₁)
    (hPQ : P₁ ≤ Q₁) (hlog : Real.log Q₁ ^ 800 ≤ P₁) (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n)
    {Z : ℕ} (hZ : 1 ≤ Z) {T : ℝ} (hT0 : mrT0 P₁ Q₁ Y ≤ T)
    (hTs : T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁) {i : ℕ} (hi : 1 ≤ i)
    (hiJ : i + 1 ≤ mrJ P₁ Q₁ Y) :
    (∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T (i + 1),
        ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2) ≤
      2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by
  obtain ⟨hl, hlL, hLl, he1, hP2⟩ := blk6b_ctx hP hPQ hlog
  have hP0 : 0 < P₁ := by linarith
  have hQ0 : 0 < Q₁ := by linarith
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hK := blk6b_K_pos
  have hTZe := blk6b_TZ hP0 hQ0 hZ hTs
  have hTZ1 : T / Z ≤ 1 := le_trans hTZe (Real.exp_le_one_iff.mpr (by linarith))
  have hTZ : T ≤ (Z : ℝ) := by rwa [div_le_one hZ0] at hTZ1
  have hT0pos : 0 < mrT0 P₁ Q₁ Y := by
    unfold mrT0 mrQ
    exact Real.exp_pos _
  have hT : 0 ≤ T := by linarith
  have hiR : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hL1 : 1 ≤ Real.log Q₁ := by linarith
  have hHj : 2 ≤ blk6b_H P₁ (i + 1) := blk6b_H_ge hl (by omega)
  have h12 := blk6b_apply12 he1 hP2 hPQ hf1 hfm hZ hT0 hTZ
    (Finset.mem_Icc.mpr ⟨by omega, hiJ⟩) hHj
  have hb : ∀ n, ‖(blk6b_indEx P₁ Q₁ Y (i + 1) n : ℂ) * f n‖ ≤ 1 :=
    fun n => blk6b_ind_norm (blk6b_indEx_01 P₁ Q₁ Y (i + 1) n) (hf1 n)
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℝ, N₁ = ((blk6_idxSet (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1))
      (blk6b_H P₁ (i + 1))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ,
      N₀ = ((blk6_idxSet (mrP P₁ Q₁ i) (mrQ P₁ Q₁ i) (blk6b_H P₁ i)).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = -(1 / (8 * (i : ℝ)) - 1 / (8 * ((i : ℝ) + 1))) *
      (Real.log (mrP P₁ Q₁ (i + 1)) - 1 / 2) + Real.log (mrQ P₁ Q₁ i) := ⟨_, rfl⟩
  have hN₁0 : 0 ≤ N₁ := by
    rw [hN₁]
    exact Nat.cast_nonneg _
  have hN₀0 : 0 ≤ N₀ := by
    rw [hN₀]
    exact Nat.cast_nonneg _
  have hsum : ∑ v ∈ blk6_idxSet (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1)),
      ∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T (i + 1),
        ‖blk6_Q f (mrP P₁ Q₁ (i + 1)) (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1)) v t *
          blk6_R (fun m => (blk6b_indEx P₁ Q₁ Y (i + 1) m : ℂ) * f m) (mrP P₁ Q₁ (i + 1))
            (mrQ P₁ Q₁ (i + 1)) (blk6b_H P₁ (i + 1)) Z v t‖ ^ 2 ≤
      N₁ * (N₀ * (2000 * Real.exp g)) := by
    rw [hN₁, hN₀, hg, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun v hv => blk6b_v_big hP hPQ hlog hf1 hZ hT hTZ hT0pos.le hi hb hv)
  clear hlog
  have hcj := blk6b_card_idx hl hlL hLl (show 1 ≤ i + 1 by omega)
  have hci := blk6b_card_idx hl hlL hLl hi
  rw [← hN₁] at hcj
  rw [← hN₀] at hci
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = 1 + 2 * (i : ℝ) + Real.log P₁ / 50 +
      ((4 * ((i : ℝ) + 1) + 2) * (i : ℝ) + ((i : ℝ) + 1) * (Real.log P₁ / 800)) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = 1 + 2 * ((i : ℝ) - 1) + Real.log P₁ / 50 +
      ((4 * (i : ℝ) + 2) * ((i : ℝ) - 1) + (i : ℝ) * (Real.log P₁ / 800)) := ⟨_, rfl⟩
  have hcj' : N₁ ≤ Real.exp c₁ := by
    refine le_trans hcj (le_of_eq ?_)
    rw [hc₁]
    congr 1
    push_cast
    ring
  have hci' : N₀ ≤ Real.exp c₀ := by
    rw [hc₀]
    exact hci
  have hBi := blk6b_logQ_ge hlL hL1 hi
  have hAj := blk6b_logP_succ_ge (by linarith : 0 ≤ Real.log P₁) (by linarith : 0 ≤ Real.log Q₁) i
  have hnum := blk6b_num_big hl hiR hBi hAj
  rw [← hg, ← hc₁, ← hc₀] at hnum
  have hprod : N₁ * (N₁ * (N₀ * Real.exp g)) ≤
      Real.exp (-(Real.log P₁ / 50) - 2 * (i : ℝ)) := by
    have h1 : N₀ * Real.exp g ≤ Real.exp c₀ * Real.exp g :=
      mul_le_mul_of_nonneg_right hci' (by positivity)
    have h2 : N₁ * (N₀ * Real.exp g) ≤ Real.exp c₁ * (Real.exp c₀ * Real.exp g) :=
      mul_le_mul hcj' h1 (mul_nonneg hN₀0 (by positivity)) (by positivity)
    have h3 : N₁ * (N₁ * (N₀ * Real.exp g)) ≤
        Real.exp c₁ * (Real.exp c₁ * (Real.exp c₀ * Real.exp g)) :=
      mul_le_mul hcj' h2 (mul_nonneg hN₁0 (mul_nonneg hN₀0 (by positivity))) (by positivity)
    calc N₁ * (N₁ * (N₀ * Real.exp g)) ≤
          Real.exp c₁ * (Real.exp c₁ * (Real.exp c₀ * Real.exp g)) := h3
      _ = Real.exp (2 * c₁ + c₀ + g) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
      _ ≤ _ := Real.exp_le_exp.mpr hnum
  have hexp2 : Real.exp (-(Real.log P₁ / 50) - 2 * (i : ℝ)) ≤
      Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by
    have hsq := blk6b_sq_le_exp (show (1 : ℝ) ≤ (i : ℝ) + 1 by linarith)
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(Real.log P₁ / 50) - 2 * (i : ℝ)) * ((i : ℝ) + 1) ^ 2
        ≤ Real.exp (-(Real.log P₁ / 50) - 2 * (i : ℝ)) * Real.exp (2 * ((i : ℝ) + 1 - 1)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Real.exp (-(Real.log P₁ / 50)) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hmain : blk6b_K * N₁ * (N₁ * (N₀ * (2000 * Real.exp g))) ≤
      2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by
    calc blk6b_K * N₁ * (N₁ * (N₀ * (2000 * Real.exp g)))
        = 2000 * blk6b_K * (N₁ * (N₁ * (N₀ * Real.exp g))) := by ring
      _ ≤ 2000 * blk6b_K * (Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hprod hexp2) (by positivity)
      _ = 2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by ring
  have herr : blk6b_K * (T / (Z : ℝ) + 1) * (1 / blk6b_H P₁ (i + 1) + 1 / mrP P₁ Q₁ (i + 1)) ≤
      4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by
    have hA4 := blk6b_logP_ge hL1 (by linarith : (0 : ℝ) ≤ Real.log P₁) (show 1 ≤ i + 1 by omega)
    have hj1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
    have hA2 : ((i : ℝ) + 1) ^ 2 * Real.log P₁ ≤ Real.log (mrP P₁ Q₁ (i + 1)) := by
      have h1 : ((i : ℝ) + 1) ^ 2 ≤ ((i : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hj1 (by norm_num)
      push_cast at hA4
      nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ Real.log P₁)]
    have hPj0 : 0 < mrP P₁ Q₁ (i + 1) := by
      unfold mrP
      exact Real.exp_pos _
    have h := blk6b_num_err (l := Real.log P₁) (j := (i : ℝ) + 1) (P := mrP P₁ Q₁ (i + 1))
      (TZ := T / Z) hl hj1 hA2 hPj0 hTZ1
    have hH : blk6b_H P₁ (i + 1) = ((i : ℝ) + 1) ^ 2 * Real.exp (Real.log P₁ / 50) := by
      unfold blk6b_H
      push_cast
      ring
    rw [hH]
    calc blk6b_K * (T / (Z : ℝ) + 1) *
          (1 / (((i : ℝ) + 1) ^ 2 * Real.exp (Real.log P₁ / 50)) + 1 / mrP P₁ Q₁ (i + 1))
        = blk6b_K * ((T / (Z : ℝ) + 1) *
            (1 / (((i : ℝ) + 1) ^ 2 * Real.exp (Real.log P₁ / 50)) + 1 / mrP P₁ Q₁ (i + 1))) := by
          ring
      _ ≤ blk6b_K * (4 * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h hK.le
      _ = 4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by ring
  rw [← hN₁] at h12
  calc _ ≤ _ := h12
    _ ≤ blk6b_K * N₁ * (N₁ * (N₀ * (2000 * Real.exp g))) +
        4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by
        refine add_le_add ?_ herr
        exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hK.le hN₁0)
    _ ≤ 2000 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 +
        4 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by linarith [hmain]
    _ = 2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) / ((i : ℝ) + 1) ^ 2 := by ring

/-- The core estimate for every top index `J` (the hypotheses `2 ≤ J` and
`log Q₁ ≤ (log Y) ^ (1/10)` of the branch below are not needed). -/
private theorem blk6b_core_all {Y P₁ Q₁ : ℝ} (hY : 1 ≤ Y) (hP : Real.exp 1000 ≤ P₁)
    (hPQ : P₁ ≤ Q₁) (hlog : Real.log Q₁ ^ 800 ≤ P₁) {f : ℕ → ℂ} (hf1 : ∀ n, ‖f n‖ ≤ 1)
    (hfm : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) (hG3 : G3Hyp f P₁ Q₁ Y)
    {Z : ℕ} (hZ1 : Y ^ (1 / 2 : ℝ) ≤ Z) (hZ2 : (Z : ℝ) ≤ 3 * Y) {T : ℝ}
    (hT : mrT0 P₁ Q₁ Y ≤ T) (hTs : T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁) :
    mellinSq (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z (mrT0 P₁ Q₁ Y) T ≤
      4008 * blk6b_K * P₁ ^ (-(1 / 50 : ℝ)) := by
  obtain ⟨hl, hlL, hLl, he1, hP2⟩ := blk6b_ctx hP hPQ hlog
  have hP0 : 0 < P₁ := by linarith
  have hQ0 : 0 < Q₁ := by linarith
  have hK := blk6b_K_pos
  have hZpos : (1 : ℝ) ≤ (Z : ℝ) := le_trans (Real.one_le_rpow hY (by norm_num)) hZ1
  have hZnat : 1 ≤ Z := by exact_mod_cast hZpos
  have hZ0 : (0 : ℝ) < Z := by linarith
  have hTZe := blk6b_TZ hP0 hQ0 hZnat hTs
  have hTZ1 : T / Z ≤ 1 := le_trans hTZe (Real.exp_le_one_iff.mpr (by linarith))
  have hTZ : T ≤ (Z : ℝ) := by rwa [div_le_one hZ0] at hTZ1
  have hT0pos : 0 < mrT0 P₁ Q₁ Y := by
    unfold mrT0 mrQ
    exact Real.exp_pos _
  obtain ⟨hJ1, -, -⟩ := mrJ_spec (P₁ := P₁) (Q₁ := Q₁) (Y := Y) he1 hPQ
  have hcov := blk6b_cover (f := f) (T := T) he1 hPQ hG3 (by linarith) (blk6b_H_ge hl hJ1)
    (blk6b_al_le hJ1)
  rw [blk6b_mellin_split _ Z f P₁ Q₁ (mrT0 P₁ Q₁ Y) T (mrJ P₁ Q₁ Y) hJ1 hT0pos hT hcov]
  have hterm : ∀ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
      (∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T j,
        ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2) ≤
        2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) * ((j : ℝ) ^ 2)⁻¹ := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · have hj1 : j = 1 := by omega
      subst hj1
      have h := blk6b_main_one hP hPQ hlog hf1 hfm hZnat hT hTs
      have h1 : (((1 : ℕ) : ℝ) ^ 2)⁻¹ = 1 := by norm_num
      rw [h1, mul_one]
      exact h
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h := blk6b_main_big hP hPQ hlog hf1 hfm hZnat hT hTs (i := i) (by omega) hj.2
      have h1 : (((i + 1 : ℕ) : ℝ) ^ 2)⁻¹ = (((i : ℝ) + 1) ^ 2)⁻¹ := by push_cast; ring
      rw [h1, ← div_eq_mul_inv]
      exact h
  have hsq : ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (mrJ P₁ Q₁ Y + 1)
    have hset : Finset.Ioo 0 (mrJ P₁ Q₁ Y + 1) = Finset.Icc 1 (mrJ P₁ Q₁ Y) := by
      ext n
      simp only [Finset.mem_Ioo, Finset.mem_Icc]
      omega
    rw [hset] at h
    norm_num at h
    exact h
  calc ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), (∫ t in blk6b_D f P₁ Q₁ (mrT0 P₁ Q₁ Y) T j,
        ‖dpoly (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z t‖ ^ 2)
      ≤ ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y),
          2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) * ((j : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = 2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) *
          ∑ j ∈ Finset.Icc 1 (mrJ P₁ Q₁ Y), ((j : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 2004 * blk6b_K * Real.exp (-(Real.log P₁ / 50)) * 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 4008 * blk6b_K * P₁ ^ (-(1 / 50 : ℝ)) := by
        rw [Real.rpow_def_of_pos hP0,
          show Real.log P₁ * (-(1 / 50 : ℝ)) = -(Real.log P₁ / 50) by ring]
        ring

/-- `J ≥ 2` branch of the core (MR section 8.2): MR Lemma 12 at every scale `j ≤ J`, the
partition of `T₀ < |t| ≤ T` by the first small scale, and MR Lemma 13 without Shiu, with
`alpha j = 1/4 - 1/(8 j)`, `H j = j ^ 2 * P₁ ^ (1/50)` and `P₀ = exp 1000`. -/
theorem blk6_core_big :
    ∃ P₀ Y₀ C : ℝ, 10 ≤ P₀ ∧ 0 < C ∧ ∀ Y P₁ Q₁ : ℝ, Y₀ ≤ Y → P₀ ≤ P₁ → P₁ ≤ Q₁ →
      Real.log Q₁ ^ 800 ≤ P₁ → Real.log Q₁ ≤ Real.log Y ^ (1 / 10 : ℝ) → 2 ≤ mrJ P₁ Q₁ Y →
      ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) →
      G3Hyp f P₁ Q₁ Y →
      ∀ Z : ℕ, Y ^ (1 / 2 : ℝ) ≤ Z → (Z : ℝ) ≤ 3 * Y →
      ∀ T : ℝ, mrT0 P₁ Q₁ Y ≤ T → T ≤ (Z : ℝ) * P₁ ^ (1 / 50 : ℝ) / Q₁ →
        mellinSq (fun n => (mrInd P₁ Q₁ Y n : ℂ) * f n) Z (mrT0 P₁ Q₁ Y) T ≤
          C * P₁ ^ (-(1 / 50 : ℝ)) := by
  refine ⟨Real.exp 1000, 1, 4008 * blk6b_K, ?_, by have := blk6b_K_pos; positivity, ?_⟩
  · have := Real.add_one_le_exp (1000 : ℝ)
    linarith
  · intro Y P₁ Q₁ hY hP hPQ hlog _ _ f hf1 hfm hG3 Z hZ1 hZ2 T hT hTs
    exact blk6b_core_all hY hP hPQ hlog hf1 hfm hG3 hZ1 hZ2 hT hTs

end
end Mr2016
