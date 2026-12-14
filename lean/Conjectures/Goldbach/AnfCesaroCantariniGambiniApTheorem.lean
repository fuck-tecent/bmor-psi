import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Main
import Conjectures.Goldbach.GrhProgressionError

open Finset
open scoped BigOperators

noncomputable section

private theorem isPrimePow_iff_frozen (m : ℕ) :
    IsPrimePow m ↔ ∃ k ∈ Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime := by
  rw [isPrimePow_nat_iff_bounded m]
  constructor
  · rintro ⟨p, _, k, hkm, hp, hk, rfl⟩
    have hmin : (p ^ k).minFac = p := (Nat.pow_minFac hk.ne').trans hp.minFac_eq
    exact ⟨k, mem_Icc.mpr ⟨hk, hkm⟩, by rw [hmin], hmin.symm ▸ hp⟩
  · rintro ⟨k, hk, heq, hp⟩
    have hm : 0 < m := lt_of_lt_of_le (by decide) (mem_Icc.mp hk).1 |>.trans_le (mem_Icc.mp hk).2
    exact ⟨m.minFac, Nat.minFac_le hm, k, (mem_Icc.mp hk).2,
      hp, (mem_Icc.mp hk).1, heq⟩

private theorem transpose_triangle (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 (n - 1), f n a) =
      ∑ a ∈ Icc 1 X, ∑ n ∈ Icc (a + 1) X, f n a := by
  classical
  calc
    _ = ∑ n ∈ Icc 1 X, ∑ a ∈ (Icc 1 X).filter (fun a => a < n), f n a := by
      apply sum_congr rfl
      intro n hn
      have hnX := (mem_Icc.mp hn).2
      have hn₁ := (mem_Icc.mp hn).1
      congr 1
      ext a
      simp only [mem_filter, mem_Icc]
      omega
    _ = ∑ n ∈ Icc 1 X, ∑ a ∈ Icc 1 X, if a < n then f n a else 0 := by
      simp only [sum_filter]
    _ = ∑ a ∈ Icc 1 X, ∑ n ∈ Icc 1 X, if a < n then f n a else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro a _
      rw [← sum_filter]
      congr 1
      ext n
      simp only [mem_filter, mem_Icc]
      omega

private theorem sum_initial_segments (X : ℕ) :
    (∑ n ∈ Icc 1 X, ((n - 1 : ℕ) : ℝ)) = ((X : ℝ) ^ 2 - X) / 2 := by
  induction X with
  | zero => norm_num
  | succ X ih =>
    have hI : Icc 1 (X + 1) = insert (X + 1) (Icc 1 X) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, sum_insert (by simp), ih, Nat.add_sub_cancel]
    push_cast
    ring

private def prefixSum (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, f i

private def primePairConvolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 (n - 1), f a * g (n - a)

private theorem shift_prefix (g : ℕ → ℝ) (a X : ℕ) :
    (∑ n ∈ Icc (a + 1) X, g (n - a)) = prefixSum g (X - a) := by
  unfold prefixSum
  refine sum_bij' (fun n _ => n - a) (fun k _ => a + k) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    omega
  · intro k _
    omega
  · intro n _
    rfl

private theorem prefix_convolution (f g : ℕ → ℝ) (X : ℕ) :
    prefixSum (primePairConvolution f g) X =
      ∑ a ∈ Icc 1 X, f a * prefixSum g (X - a) := by
  unfold prefixSum primePairConvolution
  rw [transpose_triangle]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum, shift_prefix]
  rfl

private theorem prefix_triangular (f : ℕ → ℝ) (X : ℕ) :
    (∑ n ∈ Icc 1 X, prefixSum f (n - 1)) =
      ∑ a ∈ Icc 1 X, f a * ((X - a : ℕ) : ℝ) := by
  unfold prefixSum
  rw [transpose_triangle]
  apply sum_congr rfl
  intro a _
  simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]

/-- Control all pair-count prefixes by the two progression discrepancies. -/
private theorem prefix_convolution_error
    (f g : ℕ → ℝ) (s d : ℝ) (hs : 0 ≤ s) (hd : 0 ≤ d) (hd₁ : d ≤ 1)
    (hf : ∀ a, 0 ≤ f a) (X : ℕ)
    (ha : ∀ m ≤ X, |prefixSum f m - s * (m : ℝ)| ≤ d * (X : ℝ))
    (hb : ∀ m ≤ X, |prefixSum g m - s * (m : ℝ)| ≤ d * (X : ℝ)) :
    ∀ n ≤ X, |prefixSum (fun j => primePairConvolution f g j - s^2 * ((j - 1 : ℕ) : ℝ)) n|
      ≤ (2*s+1)*d*(X : ℝ)^2 := by
  intro n hn
  let W := ∑ a ∈ Icc 1 n, f a * ((n - a : ℕ) : ℝ)
  let M := ((n : ℝ)^2 - n) / 2
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast hn
  have hfn : prefixSum f n ≤ (s + 1) * (X : ℝ) := by
    have h := (le_abs_self _).trans (ha n hn)
    have h₁ := mul_le_mul_of_nonneg_left hnX hs
    have h₂ := mul_le_mul_of_nonneg_right hd₁ hX
    linarith
  have hfirst :
      |prefixSum (primePairConvolution f g) n - s * W| ≤ (s + 1) * (X : ℝ) * (d * (X : ℝ)) := by
    rw [prefix_convolution]
    dsimp only [W]
    rw [mul_sum, ← sum_sub_distrib]
    simp only [mul_left_comm s, ← mul_sub]
    calc
      _ ≤ ∑ a ∈ Icc 1 n, |f a * (prefixSum g (n-a) - s * ((n-a : ℕ) : ℝ))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Icc 1 n, f a * (d * (X : ℝ)) := by
        apply sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg (hf a)]
        exact mul_le_mul_of_nonneg_left (hb _ ((Nat.sub_le _ _).trans hn)) (hf a)
      _ = prefixSum f n * (d * (X : ℝ)) := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hfn (mul_nonneg hd hX)
  have hsecond : |W - s*M| ≤ (X : ℝ) * (d * (X : ℝ)) := by
    dsimp only [W, M]
    rw [← prefix_triangular, ← sum_initial_segments, mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Icc 1 n, |prefixSum f (j-1) - s * ((j-1 : ℕ) : ℝ)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Icc 1 n, d * (X : ℝ) := by
        apply sum_le_sum
        intro j hj
        exact ha _ ((Nat.sub_le _ _).trans ((mem_Icc.mp hj).2.trans hn))
      _ = (n : ℝ) * (d * (X : ℝ)) := by simp [Nat.card_Icc, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hnX (mul_nonneg hd hX)
  have hsplit :
      prefixSum (fun j => primePairConvolution f g j - s^2 * ((j - 1 : ℕ) : ℝ)) n =
        (prefixSum (primePairConvolution f g) n - s*W) + s * (W - s*M) := by
    unfold prefixSum
    rw [sum_sub_distrib, ← mul_sum, sum_initial_segments]
    dsimp only [M]
    ring
  rw [hsplit]
  calc
    _ ≤ |prefixSum (primePairConvolution f g) n - s*W| + s * |W - s*M| := by
      simpa only [abs_mul, abs_of_nonneg hs] using
        (abs_add_le (prefixSum (primePairConvolution f g) n - s*W) (s*(W - s*M)))
    _ ≤ (s + 1) * (X : ℝ) * (d * (X : ℝ)) + s * ((X : ℝ) * (d * (X : ℝ))) :=
      by linarith [hfirst, mul_le_mul_of_nonneg_left hsecond hs]
    _ = _ := by ring

private theorem sum_interval_difference (u : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b + 1) :
    (∑ k ∈ Icc a b, (u k - u (k+1))) = u a - u (b+1) := by
  induction b with
  | zero =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> simp
  | succ b ih =>
    by_cases h : a ≤ b+1
    · have hI : Icc a (b+1) = insert (b+1) (Icc a b) := by
        ext n
        simp only [mem_Icc, mem_insert]
        omega
      rw [hI, sum_insert (by simp), ih h]
      ring
    · have hI : a = b+2 := by omega
      subst a
      have he : Icc (b+2) (b+1) = ∅ := by
        ext n
        simp only [mem_Icc, notMem_empty, iff_false]
        omega
      rw [he, sum_empty, show b + 1 + 1 = b + 2 by omega, sub_self]

/-- Discrete summation by parts with nonnegative differences of the square weight. -/
private theorem cesaro_sum_bound (r : ℕ → ℝ) (X : ℕ) (H : ℝ)
    (h : ∀ n ≤ X, |prefixSum r n| ≤ H) :
    |∑ n ∈ Icc 1 X, r n * ((X : ℝ) - n)^2| ≤ H * (X : ℝ)^2 := by
  let w : ℕ → ℝ := fun k => ((X : ℝ) - k)^2
  have hwX : w X = 0 := by simp [w]
  have swap :
      (∑ n ∈ Icc 1 X, r n * w n) =
        ∑ k ∈ Icc 1 X, prefixSum r (k-1) * (w (k-1) - w k) := by
    have hs := transpose_triangle X (fun k n => r n * (w (k-1) - w k))
    unfold prefixSum
    simp only [← sum_mul, ← mul_sum] at hs
    rw [hs]
    apply sum_congr rfl
    intro n hn
    congr 1
    have hShift :
        (∑ k ∈ Icc (n+1) X, (w (k-1) - w k)) =
          ∑ j ∈ Icc n (X-1), (w j - w (j+1)) := by
      refine sum_bij' (fun k _ => k-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [mem_Icc] at hk ⊢
        omega
      · intro j hj
        have hX := (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
        simp only [mem_Icc] at hj ⊢
        omega
      · intro k hk
        simp only [mem_Icc] at hk
        omega
      · intro j _
        omega
      · intro k hk
        have hk₁ := (mem_Icc.mp hk).1
        rw [show k - 1 + 1 = k by omega]
    have hX := (mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2
    rw [hShift, sum_interval_difference w n (X-1) (by have := (mem_Icc.mp hn).2; omega),
      show X - 1 + 1 = X by omega, hwX, sub_zero]
  change |∑ n ∈ Icc 1 X, r n * w n| ≤ _
  rw [swap]
  have hd : ∀ k ∈ Icc 1 X, 0 ≤ w (k - 1) - w k := by
    intro k hk
    have hkX : (k : ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hk).2
    have hk₁ := (mem_Icc.mp hk).1
    dsimp [w]
    rw [Nat.cast_sub hk₁]
    push_cast
    nlinarith
  have hsum : (∑ k ∈ Icc 1 X, (w (k-1) - w k)) = (X : ℝ)^2 := by
    cases X with
    | zero => simp
    | succ X =>
      have hshift :
          (∑ k ∈ Icc 1 (X+1), (w (k-1) - w k)) =
            ∑ j ∈ Icc 0 X, (w j - w (j+1)) := by
        refine sum_bij' (fun k _ => k-1) (fun j _ => j+1) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [mem_Icc] at hk ⊢
          omega
        · intro j hj
          simp only [mem_Icc] at hj ⊢
          omega
        · intro k hk
          simp only [mem_Icc] at hk
          omega
        · intro j _
          omega
        · intro k hk
          have hk₁ := (mem_Icc.mp hk).1
          rw [show k - 1 + 1 = k by omega]
      rw [hshift, sum_interval_difference w 0 X (by omega), hwX, sub_zero]
      simp [w]
  calc
    _ ≤ ∑ k ∈ Icc 1 X, |prefixSum r (k-1) * (w (k-1) - w k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 X, H * (w (k-1) - w k) := by
      apply sum_le_sum
      intro k hk
      rw [abs_mul, abs_of_nonneg (hd k hk)]
      exact mul_le_mul_of_nonneg_right (h _ ((Nat.sub_le _ _).trans (mem_Icc.mp hk).2)) (hd k hk)
    _ = _ := by rw [← mul_sum, hsum]

private theorem sum_square_cube (X : ℕ) :
    (∑ k ∈ range X, (k : ℝ)^2) = (X : ℝ)*((X : ℝ)-1)*(2*(X : ℝ)-1)/6 ∧
      (∑ k ∈ range X, (k : ℝ)^3) = ((X : ℝ)*((X : ℝ)-1)/2)^2 := by
  induction X with
  | zero => simp
  | succ X ih =>
    constructor
    · rw [sum_range_succ, ih.1]
      push_cast
      ring
    · rw [sum_range_succ, ih.2]
      push_cast
      ring

private theorem weighted_main (X : ℕ) :
    (∑ n ∈ Icc 1 X, ((n-1 : ℕ) : ℝ) * ((X : ℝ) - n)^2) =
      (X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2)/12 := by
  have hShift :
      (∑ n ∈ Icc 1 X, ((n-1 : ℕ) : ℝ) * ((X : ℝ) - n)^2) =
        ∑ k ∈ range X, (((X : ℝ)-1)*(k : ℝ)^2 - (k : ℝ)^3) := by
    refine sum_bij' (fun n _ => X-n) (fun k _ => X-k) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [mem_Icc] at hn
      simp only [mem_range]
      omega
    · intro k hk
      simp only [mem_range] at hk
      simp only [mem_Icc]
      omega
    · intro n hn
      simp only [mem_Icc] at hn
      omega
    · intro k hk
      simp only [mem_range] at hk
      omega
    · intro n hn
      obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
      rw [Nat.cast_sub hn₁, Nat.cast_sub hnX]
      push_cast
      ring
  rw [hShift, sum_sub_distrib, ← mul_sum, (sum_square_cube X).1, (sum_square_cube X).2]
  ring

private theorem main_error (X : ℕ) (hX : 2 ≤ X) :
    |(X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2)/12 - (X : ℝ)^4/12| ≤ (X : ℝ)^3 := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) ≤ X := by positivity
  have hx2 : (0 : ℝ) ≤ (X : ℝ)-2 := by linarith
  have hx1 : (0 : ℝ) ≤ (X : ℝ)-1 := by linarith
  have hsq := pow_le_pow_left₀ hx1 (show (X : ℝ)-1 ≤ X by linarith) 2
  have hprod : (X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2) ≤ (X : ℝ)^4 := by
    calc
      _ ≤ (X : ℝ)*((X : ℝ)^2)*(X : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hx0) (by linarith) hx2 (by positivity)
      _ = _ := by ring
  have hx3 : (X : ℝ) ≤ (X : ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ X by linarith) (by norm_num : 1 ≤ 3)
  rw [abs_of_nonpos (by linarith)]
  nlinarith [sq_nonneg (X : ℝ)]

private theorem cesaro_limiting_transfer
    (f g : ℕ → ℝ) (s : ℝ) (hs : 0 ≤ s) (hf : ∀ a, 0 ≤ f a)
    (est : ∀ d : ℝ, 0 < d → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ X,
      |prefixSum f m - s * (m : ℝ)| ≤ d * (X : ℝ) ∧
      |prefixSum g m - s * (m : ℝ)| ≤ d * (X : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
      |(∑ n ∈ Icc 1 X, primePairConvolution f g n * ((X : ℝ)-n)^2) -
        s^2 * (X : ℝ)^4/12| ≤ ε * (X : ℝ)^4 := by
  intro ε hε
  have hs₁ : 0 < 2*s+1 := by linarith
  let d := min 1 (ε / (2 * (2*s+1)))
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hds : (2*s+1) * d ≤ ε/2 := by
    have hdε : d ≤ ε / (2*(2*s+1)) := min_le_right _ _
    have hh := (le_div_iff₀ (show 0 < 2 * (2*s+1) by positivity)).mp hdε
    linarith
  obtain ⟨Z, hZ⟩ := est d hd
  obtain ⟨Y, hY⟩ := exists_nat_ge (2*s^2/ε)
  refine ⟨max 2 (max Z Y), le_max_left _ _, ?_⟩
  intro X hX
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hZX : Z ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hYX : Y ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hx : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hquad := prefix_convolution_error f g s d hs hd.le hd₁ hf X
    (fun m hm => (hZ X hZX m hm).1) (fun m hm => (hZ X hZX m hm).2)
  have h := cesaro_sum_bound _ X _ hquad
  have hA :
      |(∑ n ∈ Icc 1 X, primePairConvolution f g n * ((X : ℝ)-n)^2) -
        s^2 * ((X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2)/12)| ≤ (ε/2) * (X : ℝ)^4 := by
    rw [← weighted_main, mul_sum, ← sum_sub_distrib]
    simp only [← mul_assoc, ← sub_mul]
    exact h.trans (by
      calc
        _ = ((2*s+1)*d) * ((X : ℝ)^4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hds (by positivity))
  have hYreal : 2*s^2/ε ≤ (X : ℝ) := hY.trans (by exact_mod_cast hYX)
  have hsX : s^2 ≤ (ε/2)*(X : ℝ) := by
    have hh := (div_le_iff₀ hε).mp hYreal
    linarith
  have hB :
      |s^2 * ((X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2)/12) -
        s^2 * (X : ℝ)^4/12| ≤ (ε/2) * (X : ℝ)^4 := by
    rw [show s^2 * (X : ℝ)^4 / 12 = s^2 * ((X : ℝ)^4 / 12) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (main_error X hX₂) (sq_nonneg s)).trans (by
      calc
        _ ≤ ((ε/2)*(X : ℝ))*(X : ℝ)^3 := mul_le_mul_of_nonneg_right hsX (by positivity)
        _ = _ := by ring)
  have hh := abs_sub_le
    (∑ n ∈ Icc 1 X, primePairConvolution f g n * ((X : ℝ)-n)^2)
    (s^2 * ((X : ℝ)*((X : ℝ)-1)^2*((X : ℝ)-2)/12)) (s^2 * (X : ℝ)^4/12)
  exact hh.trans ((add_le_add hA hB).trans (by ring_nf; exact le_rfl))

private def apWeight (q a n : ℕ) : ℝ :=
  if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0

private theorem apWeight_nonneg (q a n : ℕ) : 0 ≤ apWeight q a n := by
  unfold apWeight
  split
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

private theorem prefix_apWeight (q a n : ℕ) :
    prefixSum (apWeight q a) n =
      ∑ k ∈ (range (n+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k := by
  rw [sum_filter]
  change (∑ k ∈ Icc 1 n, apWeight q a k) = ∑ k ∈ range (n+1), apWeight q a k
  apply sum_subset
  · intro k hk
    simp only [mem_Icc] at hk
    simp only [mem_range]
    omega
  · intro k hk hnot
    simp only [mem_Icc, mem_range] at hnot hk
    have : k = 0 := by omega
    subst k
    simp [apWeight]

/-- Make the relative progression error uniform over all prefixes up to the endpoint. -/
private theorem ap_prefix_asymptotic (q : ℕ) (hq : 0 < q) (C : ℝ) (hC : 0 < C)
    (est : ∀ a m : ℕ, Nat.Coprime a q → 2 ≤ m →
      |(∑ k ∈ (range (m+1)).filter (fun k => k % q = a % q), ArithmeticFunction.vonMangoldt k) -
        (m : ℝ) / (q.totient : ℝ)| ≤
          C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ)))^2) :
    ∀ d : ℝ, 0 < d → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ X, ∀ a : ℕ, Nat.Coprime a q →
      |prefixSum (apWeight q a) m - (1 / (q.totient : ℝ)) * (m : ℝ)| ≤ d * (X : ℝ) := by
  let s : ℝ := 1 / (q.totient : ℝ)
  have hs : 0 ≤ s := by positivity
  have hq₂ : (1 : ℝ) ≤ 2 * (q : ℝ) := by
    have h' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let L : ℝ := Real.log (2 * (q : ℝ)) + 8
  have hL : 0 < L := by dsimp [L]; linarith [Real.log_nonneg hq₂]
  let K : ℝ := C * L^2 + s + 1
  have hK : 0 < K := by dsimp [K]; positivity
  intro d hd
  obtain ⟨Y, hY⟩ := exists_nat_ge ((K/d)^4)
  refine ⟨max 2 Y, ?_⟩
  intro X hX m hm a ha
  have hX₂ : 2 ≤ X := (le_max_left _ _).trans hX
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hroot : K/d ≤ (X : ℝ)^(1/4 : ℝ) := by
    have hYX : Y ≤ X := (le_max_right _ _).trans hX
    have hh : (K/d)^4 ≤ (X : ℝ) := hY.trans (by exact_mod_cast hYX)
    have hpow : (K/d) ^ (4 : ℝ) ≤ (X : ℝ) := by
      simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hh
    have h := (Real.le_rpow_inv_iff_of_pos (div_nonneg hK.le hd.le) hXpos.le
      (by norm_num : (0 : ℝ) < 4)).mpr hpow
    simpa only [one_div] using h
  let scale : ℝ := (X : ℝ)^(3/4 : ℝ)
  have hscale₁ : 1 ≤ scale := Real.one_le_rpow hX₁ (by norm_num)
  have hscale : 0 ≤ scale := zero_le_one.trans hscale₁
  have hbudget : K * scale ≤ d * (X : ℝ) := by
    have h' := (div_le_iff₀ hd).mp hroot
    calc
      _ ≤ ((X : ℝ)^(1/4 : ℝ)*d)*scale := mul_le_mul_of_nonneg_right h' hscale
      _ = d * ((X : ℝ)^(1/4 : ℝ)*scale) := by ring
      _ = _ := by
        dsimp [scale]
        rw [← Real.rpow_add hXpos, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one]
  apply le_trans _ hbudget
  by_cases hbig : 2 ≤ m
  · have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_pos : (0 : ℝ) < m := by linarith
    have hmX : (m : ℝ) ≤ X := by exact_mod_cast hm
    have hq_pos : (0 : ℝ) < 2 * (q : ℝ) := by linarith
    have hArg₁ : (1 : ℝ) ≤ 2 * (q : ℝ) * (m : ℝ) := by
      simpa only [one_mul] using mul_le_mul hq₂ hm₁ (by norm_num) hq_pos.le
    have hlog₀ := Real.log_nonneg hArg₁
    let T : ℝ := (X : ℝ)^(1/8 : ℝ)
    have hT : 1 ≤ T := Real.one_le_rpow hX₁ (by norm_num)
    have hlog : Real.log (2 * (q : ℝ) * (m : ℝ)) ≤ L*T := by
      have hlogX := Real.log_le_rpow_div hXpos.le (by norm_num : (0 : ℝ) < 1/8)
      have hlogQ := mul_le_mul_of_nonneg_left hT (Real.log_nonneg hq₂)
      dsimp [T] at hlogQ
      rw [Real.log_mul hq_pos.ne' hm_pos.ne']
      dsimp [L, T]
      linarith [Real.log_le_log hm_pos hmX]
    have hv : Real.sqrt X * T^2 = scale := by
      dsimp [T, scale]
      rw [Real.sqrt_eq_rpow, pow_two, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      norm_num
    have hest := est a m ha hbig
    rw [prefix_apWeight]
    change |(∑ k ∈ (range (m+1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) - s*(m : ℝ)| ≤ _
    have hnorm : s * (m : ℝ) = (m : ℝ) / q.totient := by dsimp [s]; ring
    rw [hnorm]
    calc
      _ ≤ C * Real.sqrt (m : ℝ) * (Real.log (2 * (q : ℝ) * (m : ℝ)))^2 := hest
      _ ≤ C * Real.sqrt (X : ℝ) * (L*T)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmX) hC.le)
          (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _) (by positivity)
      _ = (C*L^2)*scale := by rw [← hv]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hscale
  · have hsmall : m = 0 ∨ m = 1 := by omega
    have hzero : prefixSum (apWeight q a) m = 0 := by
      rcases hsmall with rfl | rfl
      · simp [prefixSum]
      · simp [prefixSum, apWeight, ArithmeticFunction.vonMangoldt_apply_one]
    have hm₁ : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    rw [hzero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hs (Nat.cast_nonneg _))]
    have hKK : s ≤ K := by
      dsimp [K]
      linarith [mul_nonneg hC.le (sq_nonneg L)]
    exact (mul_le_mul_of_nonneg_left hm₁ hs).trans
      (by simpa only [mul_one] using (mul_le_mul hKK hscale₁ zero_le_one hK.le))

private theorem ap_convolution_eq (q a b n : ℕ) :
    (∑ m ∈ (Icc 1 n).filter (fun m => m % q = a % q ∧ (n-m) % q = b % q),
      ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n-m)) =
        primePairConvolution (apWeight q a) (apWeight q b) n := by
  unfold primePairConvolution
  rw [sum_filter]
  have he (m : ℕ) :
      (if m % q = a % q ∧ (n-m) % q = b % q then
        ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n-m) else 0) =
      apWeight q a m * apWeight q b (n-m) := by
    by_cases ha : m % q = a % q <;> by_cases hb : (n-m) % q = b % q <;> simp [apWeight, ha, hb]
  simp_rw [he]
  symm
  apply sum_subset
  · intro m hm
    simp only [mem_Icc] at hm ⊢
    omega
  · intro m hm hm'
    simp only [mem_Icc] at hm hm'
    have : m = n := by omega
    subst m
    simp [apWeight]

private theorem frozen_weight (m : ℕ)
    [Decidable (∃ k ∈ Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime)] :
    (if ∃ k ∈ Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ) else 0) = ArithmeticFunction.vonMangoldt m := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  by_cases h : IsPrimePow m
  · rw [ite_eq_left h, ite_eq_left ((isPrimePow_iff_frozen m).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hp => h ((isPrimePow_iff_frozen m).mpr hp))]

theorem Conjectures.Goldbach.AnfCesaroCantariniGambiniApTheorem : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  exact
    ∀ (q a b : ℕ), 1 ≤ q → Nat.Coprime a q → Nat.Coprime b q →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℕ, 2 ≤ X₀ ∧
          ∀ X : ℕ, X₀ ≤ X →
            |((Finset.Icc 1 X).sum (fun n =>
              (((Finset.Icc 1 n).filter (fun m =>
                m % q = a % q ∧ (n - m) % q = b % q)).sum
                  (fun m => Λ m * Λ (n - m))) * ((X : ℝ) - (n : ℝ)) ^ 2)) -
              (X : ℝ) ^ 4 / (12 * ((Nat.totient q : ℝ) ^ 2))| ≤
                ε * (X : ℝ) ^ 4) := by
  dsimp only
  intro q a b hq ha hb ε hε
  obtain ⟨C, hC, hAP⟩ :=
    Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hq)
  let s : ℝ := 1 / (q.totient : ℝ)
  have hs : 0 ≤ s := by positivity
  have uniform := ap_prefix_asymptotic q hq C hC (fun c m hc hm => hAP q c m hq hc hm)
  have est : ∀ d : ℝ, 0 < d → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ X,
      |prefixSum (apWeight q a) m - s*(m : ℝ)| ≤ d*(X : ℝ) ∧
      |prefixSum (apWeight q b) m - s*(m : ℝ)| ≤ d*(X : ℝ) := by
    intro d hd
    obtain ⟨Y, hY⟩ := uniform d hd
    exact ⟨Y, fun X hX m hm => ⟨hY X hX m hm a ha, hY X hX m hm b hb⟩⟩
  obtain ⟨X₀, hX₀, h⟩ :=
    cesaro_limiting_transfer (apWeight q a) (apWeight q b) s hs (apWeight_nonneg q a) est ε hε
  refine ⟨X₀, hX₀, fun X hX => ?_⟩
  have hMain : s^2 * (X : ℝ)^4 / 12 = (X : ℝ)^4 / (12 * (q.totient : ℝ)^2) := by
    dsimp [s]
    field_simp
  simp only [frozen_weight, ap_convolution_eq]
  exact hMain ▸ h X hX

end
