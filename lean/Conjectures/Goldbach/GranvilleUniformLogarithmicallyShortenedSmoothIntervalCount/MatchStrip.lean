import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs
import Conjectures.Goldbach.GranvilleFejerStripVarianceBudget

namespace Slim
open Finset
noncomputable section

/-- Multiplying by one centered average costs a factor of two. -/
private theorem avg_mul_bound (f : ℕ → Bool) (I : Finset ℕ) (H : ℕ) (w : ℕ → ℂ)
    (d K : ℝ) (hH : 0 < H) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (h0 : ‖∑ n ∈ I, w n‖ ≤ K)
    (h1 : ∀ i ∈ Icc 1 H, ‖∑ n ∈ I, w n * matchBit f true (n + i)‖ ≤ K) :
    ‖∑ n ∈ I, w n * ((matchAvg f H n - d : ℝ) : ℂ)‖ ≤ 2 * K := by
  have hcast (n : ℕ) : (matchAvg f H n : ℂ) =
      (∑ i ∈ Icc 1 H, matchBit f true (n + i)) / (H : ℂ) := by
    simp [matchAvg, matchBit]
  have he : (∑ n ∈ I, w n * ((matchAvg f H n - d : ℝ) : ℂ)) =
      (∑ i ∈ Icc 1 H, ∑ n ∈ I, w n * matchBit f true (n+i)) / (H : ℂ) -
      (∑ n ∈ I, w n) * (d : ℂ) := by
    simp only [Complex.ofReal_sub, hcast, mul_sub, ← mul_div_assoc, Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, Complex.norm_natCast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd, two_mul]
  refine add_le_add ?_ ((mul_le_of_le_one_right (norm_nonneg _) hd').trans h0)
  rw [div_le_iff₀ (Nat.cast_pos.mpr hH)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h1).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

private theorem bit_sq (f : ℕ → Bool) (n : ℕ) :
    matchBit f true n * matchBit f true n = matchBit f true n := by
  cases h : f n <;> simp [matchBit,h]

/-- Apply the one-average estimate twice. A single shift pairs with zero,
and a repeated shift contributes just once because the indicator is idempotent. -/
private theorem variance_mode (f : ℕ → Bool) (N c d K : ℝ) (H : ℕ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hH : 0 < H)
    (hm : MatchModes f N c H K) (k : ℕ) (hk : 1 ≤ k) (hk' : (k:ℝ) ≤ H / c^2) :
    ‖∑ n ∈ matchI (matchY N c H), (((matchAvg f H n - d)^2 : ℝ):ℂ) *
      matchE ((k:ℝ) * (N^2 / (n:ℝ)))‖ ≤ 4*K := by
  let I := matchI (matchY N c H)
  let w (n : ℕ) := matchE ((k:ℝ) * N^2 / (n:ℝ))
  let z (n : ℕ) := ((matchAvg f H n - d : ℝ):ℂ)
  have h0 : ‖∑ n ∈ I, w n‖ ≤ K := by
    simpa only [matchBit, Bool.false_eq_true, ↓reduceIte, one_mul, I, w]
      using hm k 0 1 hk hk' (by decide) hH false false
  have h1 (i : ℕ) (hi : i ∈ Icc 1 H) :
      ‖∑ n ∈ I, w n * matchBit f true (n+i)‖ ≤ K := by
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
    have hf : ∀ n, matchBit f false n = 1 := fun _ => rfl
    simpa only [hf, one_mul, mul_comm (matchBit _ _ _), I, w]
      using hm k 0 i hk hk' hi1 hi2 false true
  have h2 (i : ℕ) (hi : i ∈ Icc 1 H) (j : ℕ) (hj : j ∈ Icc 1 H) :
      ‖∑ n ∈ I, w n * matchBit f true (n+i) * matchBit f true (n+j)‖ ≤ K := by
    rcases lt_trichotomy i j with hij | hij | hij
    · refine le_trans (le_of_eq ?_) (hm k i j hk hk' hij (mem_Icc.mp hj).2 true true)
      congr 1
      exact sum_congr rfl fun n _ => by unfold w; ring
    · subst j
      simp only [mul_assoc, bit_sq]
      exact h1 i hi
    · refine le_trans (le_of_eq ?_) (hm k j i hk hk' hij (mem_Icc.mp hi).2 true true)
      congr 1
      exact sum_congr rfl fun n _ => by unfold w; ring
  have hz0 : ‖∑ n ∈ I, w n * z n‖ ≤ 2 * K :=
    avg_mul_bound f I H w d K hH hd hd' h0 h1
  have hz1 (i : ℕ) (hi : i ∈ Icc 1 H) :
      ‖∑ n ∈ I, w n * z n * matchBit f true (n+i)‖ ≤ 2 * K := by
    simp only [mul_right_comm (w _) (z _)]
    exact avg_mul_bound f I H (fun n => w n * matchBit f true (n+i)) d K hH hd hd'
      (h1 i hi) (h2 i hi)
  have hz := avg_mul_bound f I H (fun n => w n * z n) d (2*K) hH hd hd'
    hz0 hz1
  rw [show 4 * K = 2 * (2 * K) by ring]
  refine le_trans (le_of_eq ?_) hz
  congr 1
  exact sum_congr rfl fun n _ => by unfold z w; rw [← mul_div_assoc, Complex.ofReal_pow]; ring

private theorem strip_cost (N c d₀ K S : ℝ) (H M : ℕ)
    (hN : 3 ≤ N) (hc : 0 < c) (hd₀ : 0 < d₀) (hK : 0 ≤ K)
    (hH : 0 < H) (hM : 0 < M) (hM' : (H:ℝ)/c^2 ≤ 2*M)
    (hS : S ≤ d₀^3 * matchY N c H / 1000) (hk : K ≤ d₀^3 * (c*N)/400) :
    (Real.pi^2 / (4 * (M:ℝ))) * S +
      (Real.pi^2 / 4) * (1 - 1 / (M:ℝ)) * (4 * K) ≤ d₀^3 * (c*N)/12 := by
  have hN0 : 0 < N := by linarith
  have hπ : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hcost : Real.pi^2 / (4 * (M:ℝ)) ≤ 8*c^2/H := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := (div_le_iff₀ (by positivity : 0 < c^2)).mp hM'
    calc
      _ ≤ 16 * (H:ℝ) := by gcongr
      _ ≤ 16 * (2*M*c^2) := by gcongr
      _ = _ := by ring
  have h0 : Real.pi^2 / (4 * (M:ℝ)) * S ≤ 16 * d₀^3 * (c*N) / 1000 := by
    apply (mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ Real.pi^2 / (4 * (M:ℝ)))).trans
    calc
      _ ≤ 8*c^2/H * (d₀^3 * matchY N c H / 1000) :=
        mul_le_mul_of_nonneg_right hcost (by unfold matchY; positivity)
      _ = _ := by unfold matchY; field_simp; ring
  have h1 : Real.pi^2 / 4 * (1 - 1 / (M:ℝ)) * (4 * K) ≤ 16 * K := by
    have hu : 1 - 1 / (M:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    have hu' : Real.pi^2 / 4 * (1 - 1 / (M:ℝ)) ≤ 4 :=
      (mul_le_of_le_one_right (by positivity) hu).trans (by linarith)
    exact (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ 4*K)).trans_eq (by ring)
  have hp : 0 ≤ d₀^3 * (c*N) := by positivity
  linarith only [h0,h1,hk,hp]

/-- The order of the Fejér majorant is the integer part of H / c². -/
theorem match_strip (f : ℕ → Bool) (N c d₀ d K : ℝ) (H : ℕ)
    (hN : 3 ≤ N) (hc : 0 < c) (hc' : c ≤ 1)
    (hd₀ : 0 < d₀) (hd : d₀ ≤ d) (hd' : d ≤ 1) (hK : 0 ≤ K) (hH : 5 ≤ H)
    (hzero : (∑ n ∈ matchI (matchY N c H), (matchAvg f H n - d)^2) ≤
      d₀^3 * matchY N c H / 1000)
    (hm : MatchModes f N c H K) (hk : K ≤ d₀^3 * (c*N)/400) :
    (∑ n ∈ strip N c H, (matchAvg f H n - d)^2) ≤ d₀^3 * (c*N)/12 := by
  let M := ⌊(H:ℝ) / c^2⌋₊
  have hH0 : 0 < H := by omega
  have hc2 : c^2 ≤ 1 := pow_le_one₀ hc.le hc'
  have hgap : 2 ≤ (H:ℝ) / c^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [show (5:ℝ) ≤ H by exact_mod_cast hH]
  have hMfloor : (H:ℝ) / c^2 < (M:ℝ) + 1 := Nat.lt_floor_add_one _
  have hM' : (H:ℝ) / c^2 ≤ 2*M := by linarith
  have hM : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith)
  have hMu : (M:ℝ) ≤ (H:ℝ) / c^2 := Nat.floor_le (by positivity)
  have hwidth : c^2 / (2 * (H:ℝ)) ≤ 1 / (2 * (M:ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [(le_div_iff₀ (by positivity : 0 < c^2)).mp hMu]
  let I := matchI (matchY N c H)
  let z : ℕ → ℝ := fun n => (matchAvg f H n - d)^2
  let u : ℕ → ℝ := fun n => N^2 / (n:ℝ)
  have hF := Conjectures.Goldbach.GranvilleFejerStripVarianceBudget I u z M (4*K)
    hM (by positivity) (fun n _ => sq_nonneg _)
  have hmode : ∀ k : ℕ, 1 ≤ k → k < M →
      ‖∑ n ∈ I, (z n:ℂ) * matchE ((k:ℝ) * u n)‖ ≤ 4*K := by
    intro k hk1 hkl
    exact variance_mode f N c d K H (hd₀.le.trans hd) hd' hH0 hm k hk1
      ((Nat.cast_le.mpr hkl.le).trans hMu)
  refine le_trans ?_ ((hF hmode).trans (strip_cost N c d₀ K _ H M hN hc hd₀ hK hH0 hM hM'
    hzero hk))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans hwidth⟩
  · exact fun n _ _ => sq_nonneg _

end
end Slim
