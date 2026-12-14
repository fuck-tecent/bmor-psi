import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.PairSizes
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.FourierTransfer
import Main

/-! The Fourier estimate is used first on the starting interval and then on
the two independent sets of starting points and targets. We follow the
scale conversion of FixedCluster.FourierScaled with a logarithmic weight. -/

noncomputable section
namespace ShortAP.Pairs
open Filter Finset
open FixedCluster (Transfer scale scale_pow)
open scoped BigOperators

variable {X A q a b N₀ : ℕ} {E : Finset ℕ} {ν : ℤ → ℝ}

def err (X n : ℕ) : ℝ := PrimeMid.w n - PrimeMid.model (PrimeMid.radius X) n

def SmallInterval (X : ℕ) : Prop :=
  (X : ℝ) ^ (39/40 : ℝ) * ((Nat.log 2 (3*X) : ℝ) + 2) ≤ (X : ℝ) ^ (98/100 : ℝ)

theorem transfer_eventual : ∀ᶠ X : ℕ in atTop, Transfer X ∧ SmallInterval X :=
  (FixedCluster.transfer_eventually LFunction_eq_zero_re).and FixedCluster.interval_eventually

private theorem interval_raw (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (h : Transfer X) (hi : SmallInterval X) :
    |𝔼 n ∈ I X b, err X n| ≤ 1/4 := by
  have h0 := h.interval (L := X / 3) (U := 2*X / 5) (t := 0) (q := 1)
    (M := 1) (by omega) (W_pos X) b (fun _ => 1) (by decide)
    (fun _ => rfl) (by simp)
  simp only [one_mul, Nat.cast_one, add_zero] at h0
  apply avg_zero (s.I_nonempty r.hH)
  refine h0.trans (hi.trans ?_)
  have hs := r.hs
  have h98 : (X : ℝ) ^ (98/100 : ℝ) = scale X ^ 980 := by rw [scale_pow]; norm_num
  rw [h98]
  calc
    _ ≤ scale X ^ 980 * (scale X * (1/4)) := by
      apply le_mul_of_one_le_right (by positivity)
      linarith only [r.big]
    _ = scale X ^ 981 * (1/4) := by rw [← mul_assoc, ← pow_succ]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hs (by decide : (981:ℕ) ≤ 998)).trans (r.hI s)) (by norm_num)

set_option maxRecDepth 4096 in
theorem first_mean (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (h : Transfer X) (hi : SmallInterval X)
    (hm : |(𝔼 n ∈ I X b, model X n) - 1| ≤ 1/4) :
    c0 / 2 ≤ 𝔼 n ∈ I X b, f X n := by
  have he (n : ℕ) : f X n = c0 * (model X n + err X n / cW X) := by
    rw [f, model, err, Int.toNat_natCast, ← add_div]
    ring
  simp_rw [he]
  rw [← mul_expect, expect_add_distrib, ← expect_div]
  have hminor : -(1/4:ℝ) ≤ (𝔼 n ∈ I X b, err X n) / cW X := by
    rw [le_div_iff₀ (ratio_pos X)]
    linarith only [ratio_one X, (abs_le.mp (interval_raw r s h hi)).1]
  rw [div_eq_mul_one_div c0]
  exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hm).1,hminor]) pos.le

theorem majorized (hν : Sieve X ν) {n : ℕ} (hn : n ∈ I X b) :
    0 ≤ f X n ∧ f X n ≤ ν n ∧ ν n ≤ 40 * (L X:ℝ) :=
  hν.2 _ (admissible hn).1 (admissible hn).2

private theorem weight_sqrt (r : Sizes X A) (hν : Sieve X ν) (b : ℕ) :
    Real.sqrt (∑ n ∈ I X b, f X n ^ 2) ≤
      40 * scale X * Real.sqrt (I X b).card := by
  have hs := r.hs
  have hsum : (∑ n ∈ I X b, f X n ^ 2) ≤ (40 * scale X)^2 * (I X b).card := by
    calc
      _ ≤ ∑ _n ∈ I X b, (40 * scale X)^2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn0,hf,hν'⟩ := majorized hν hn
        exact pow_le_pow_left₀ hn0 (hf.trans (hν'.trans
          (mul_le_mul_of_nonneg_left r.hLscale (by norm_num)))) _
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hh := Real.sqrt_le_sqrt hsum
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hh

set_option maxRecDepth 4096 in
private theorem bilinear_raw (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (h : Transfer X) (hν : Sieve X ν) :
    |𝔼 N ∈ E, 𝔼 n ∈ I X b, f X n * err X (N-n)| ≤ c0/16 := by
  have ht (N : ℕ) (hN : N ∈ E) (n : ℕ) (hn : n ∈ I X b) : n + 0 < N :=
    ordered s hN hn
  have hs := r.hs
  have hraw := h.bilinear s.sub ht (fun n => f X n)
  apply avg_zero₂ s.ne (s.I_nonempty r.hH)
  refine hraw.trans ?_
  have h975 : (X:ℝ)^(39/40:ℝ) = scale X ^ 975 := by rw [scale_pow]; norm_num
  have hprod : scale X ^ 998 ≤ Real.sqrt E.card * Real.sqrt (I X b).card := by
    calc
      _ = Real.sqrt (scale X ^ 998) * Real.sqrt (scale X ^ 998) :=
        (Real.mul_self_sqrt (by positivity)).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (r.hE s)) (Real.sqrt_le_sqrt (r.hI s))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hconst : 40 ≤ c0 / 16 * scale X := by
    have hc := r.hcost
    rw [tol] at hc
    linarith only [hc, hs, pos]
  have hcoeff : (X:ℝ)^(39/40:ℝ) * (40 * scale X) ≤
      c0 / 16 * (Real.sqrt E.card * Real.sqrt (I X b).card) := by
    rw [h975]
    calc
      _ ≤ scale X ^ 975 * (c0 / 16 * scale X * scale X) := by gcongr
      _ = c0 / 16 * scale X ^ 977 := by rw [pow_succ _ 976, pow_succ _ 975]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hs (by decide : (977:ℕ) ≤ 998)).trans hprod)
        (div_nonneg pos.le (by norm_num))
  refine (mul_le_mul_of_nonneg_left (weight_sqrt r hν b) (by positivity)).trans ?_
  calc
    _ = ((X:ℝ)^(39/40:ℝ) * (40 * scale X)) *
        (Real.sqrt E.card * Real.sqrt (I X b).card) := by ring
    _ ≤ (c0 / 16 * (Real.sqrt E.card * Real.sqrt (I X b).card)) *
        (Real.sqrt E.card * Real.sqrt (I X b).card) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by
      rw [mul_assoc (c0/16), ← sq, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), mul_comm]

set_option maxRecDepth 4096 in
theorem transfer_pair (r : Sizes X A) (s : Sample X A q a b N₀ E)
    (h : Transfer X) (hν : Sieve X ν) :
    |𝔼 N ∈ E, 𝔼 n ∈ I X b,
      f X n * (f X ((N:ℤ)-n) - c0 * reflect X N n)| ≤ c0^2 / 16 := by
  have he (N n : ℕ) :
      f X n * (f X ((N:ℤ)-n) - c0 * reflect X N n) =
        c0 / cW X * (f X n * err X (N-n)) := by
    have hz : ((N:ℤ)-n).toNat = N-n := by omega
    simp only [f, reflect, model, err, hz]
    ring
  simp_rw [he, ← mul_expect _ _ (c0/cW X)]
  rw [abs_mul, abs_of_pos (div_pos pos (ratio_pos X))]
  calc
    _ ≤ c0 * (c0 / 16) := mul_le_mul (div_le_self pos.le (ratio_one X))
      (bilinear_raw r s h hν) (abs_nonneg _) pos.le
    _ = _ := by ring

end ShortAP.Pairs
