import Mathlib
import Conjectures.Erdos.EpsMrtMinorArc.Helpers

noncomputable section

open Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MrtMinorArc

/-! ### Section 3: Bilinear Dispersion and Dyadic Prime-Slice Saving (`h = 1`) -/

private def addPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private def dualPhase (z : ℂ) : ℂ := (‖z‖ : ℂ) / z

private lemma dualPhase_norm (z : ℂ) : ‖dualPhase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [dualPhase, hz]
  · simp [dualPhase, norm_ne_zero_iff.mpr hz]

private lemma dualPhase_mul (z : ℂ) : dualPhase z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [dualPhase, hz]
  · exact div_mul_cancel₀ _ hz

private lemma phase_norm (t : ℝ) : ‖addPhase t‖ = 1 := by
  unfold addPhase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_add (a b : ℝ) : addPhase (a + b) = addPhase a * addPhase b := by
  unfold addPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_nat_mul (a : ℝ) (k : ℕ) : addPhase (a * k) = addPhase a ^ k := by
  induction k with
  | zero => simp [addPhase]
  | succ k ih => rw [Nat.cast_succ, mul_add_one, phase_add, ih, pow_succ]

private lemma phase_pair (a b : ℝ) : addPhase a * conj (addPhase b) = addPhase (a - b) := by
  simp only [addPhase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
  congr 1
  ring

private lemma block_abel_bound (A f : ℕ → ℂ) (U : ℕ) {H V B : ℝ}
    (hH : 0 ≤ H) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (ha : ‖A (U - 1)‖ ≤ H) (hv : ∀ i < U - 1, ‖A (i + 1) - A i‖ ≤ V)
    (hp : ∀ n ≤ U, ‖∑ j ∈ range n, f j‖ ≤ B) :
    ‖∑ i ∈ range U, A i * f i‖ ≤ (H + (U : ℝ) * V) * B := by
  have id := sum_range_by_parts A f U
  simp only [smul_eq_mul] at id
  rw [id]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  have he := mul_le_mul ha (hp U le_rfl) (norm_nonneg _) hH
  have herr : ‖∑ i ∈ range (U - 1), (A (i + 1) - A i) * (∑ j ∈ range (i + 1), f j)‖ ≤
      (U : ℝ) * (V * B) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _i ∈ range (U - 1), V * B := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        rw [norm_mul]
        exact mul_le_mul (hv i h) (hp _ (by omega)) (norm_nonneg _) hV
      _ ≤ _ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le U 1) (mul_nonneg hV hB)
  nlinarith only [he, herr]

private lemma geometric_length (z : ℂ) (hz : ‖z‖ = 1) (U : ℕ) :
    ‖∑ i ∈ range U, z ^ i‖ ≤ U := by
  apply (norm_sum_le ..).trans
  simp [norm_pow, hz]

private lemma geometric_reciprocal (z : ℂ) (hz : ‖z‖ = 1) (hne : z ≠ 1) (U : ℕ) :
    ‖∑ i ∈ range U, z ^ i‖ ≤ 2 / ‖z - 1‖ := by
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), ← norm_mul, geom_sum_mul]
  simpa [norm_pow, hz, one_add_one_eq_two] using norm_sub_le (z ^ U) (1 : ℂ)

private lemma chord_lower (t : ℝ) : 4 * |t - round t| ≤ ‖addPhase t - 1‖ := by
  let x := t - round t
  have hint : addPhase (round t) = 1 := by
    unfold addPhase
    convert Complex.exp_int_mul_two_pi_mul_I (round t) using 2
    push_cast
    ring
  have hx : addPhase t = addPhase x := by
    simpa [x, hint] using phase_pair t (round t)
  rw [hx, addPhase, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hπ := Real.pi_pos
  have hangle : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    have h := mul_le_mul_of_nonneg_left (abs_sub_round t) hπ.le
    dsimp [x]
    linarith only [h]
  have hsin := Real.mul_abs_le_abs_sin hangle
  rw [abs_mul, abs_of_pos hπ, ← mul_assoc, div_mul_cancel₀ _ hπ.ne'] at hsin
  change 4 * |x| ≤ _
  rw [show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  linarith only [hsin]

private lemma geometric_nearest_integer (t : ℝ) {n : ℕ} {U : ℝ} (hn : (n : ℝ) ≤ U) :
    ‖∑ i ∈ range n, addPhase t ^ i‖ ≤ truncatedReciprocal U (t - round t) := by
  have hlen := (geometric_length _ (phase_norm t) n).trans hn
  by_cases hz : t - round t = 0
  · simpa [truncatedReciprocal, hz] using hlen
  simp only [truncatedReciprocal, hz, ↓reduceIte, le_min_iff]
  refine ⟨hlen, ?_⟩
  have ha := abs_pos.mpr hz
  have hc := chord_lower t
  have hcpos : 0 < ‖addPhase t - 1‖ := by linarith only [ha, hc]
  apply (geometric_reciprocal _ (phase_norm t) (sub_ne_zero.mp (norm_pos_iff.mp hcpos)) n).trans
  rw [div_le_div_iff₀ hcpos (by positivity)]
  linarith only [hc]

private lemma primePair_abel_block (a b : ℕ → ℂ) (t : ℝ) (n : ℕ) {U H V : ℝ}
    (hNU : (n : ℝ) ≤ U) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (ha : ∀ k, ‖a k‖ ≤ H) (hb : ∀ k, ‖b k‖ ≤ H)
    (hda : ∀ k, ‖a (k + 1) - a k‖ ≤ V) (hdb : ∀ k, ‖b (k + 1) - b k‖ ≤ V) :
    ‖∑ k ∈ range n, (a k * conj (b k)) * addPhase t ^ k‖ ≤
      (H ^ 2 + U * (2 * H * V)) * truncatedReciprocal U (t - round t) := by
  have hU : 0 ≤ U := (Nat.cast_nonneg n).trans hNU
  have hB := trunc_nonneg (x := t - round t) hU
  have hprod (k : ℕ) : ‖a k * conj (b k)‖ ≤ H ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (ha _) (hb _) (norm_nonneg _) hH
  have hdiff (k : ℕ) : ‖a (k + 1) * conj (b (k + 1)) - a k * conj (b k)‖ ≤ 2 * H * V := by
    rw [show a (k + 1) * conj (b (k + 1)) - a k * conj (b k) =
        (a (k + 1) - a k) * conj (b (k + 1)) + a k * conj (b (k + 1) - b k) by rw [map_sub]; ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul, RCLike.norm_conj]
    have h₁ := mul_le_mul (hda k) (hb (k + 1)) (norm_nonneg _) hV
    have h₂ := mul_le_mul (ha k) (hdb k) (norm_nonneg _) hH
    linarith only [h₁, h₂]
  apply (block_abel_bound (fun k => a k * conj (b k)) (fun k => addPhase t ^ k) n
    (sq_nonneg H) (by positivity) hB (hprod _) (fun k _ => hdiff k)
    (fun k hk => geometric_nearest_integer t ((Nat.cast_le.mpr hk).trans hNU))).trans
  gcongr

private lemma primePair_block_energy (S : Finset ℕ) (a : ℕ → ℕ → ℂ) (θ : ℝ)
    (n : ℕ) {U H V : ℝ} (hNU : (n : ℝ) ≤ U) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (ha : ∀ p ∈ S, ∀ k, ‖a p k‖ ≤ H) (hda : ∀ p ∈ S, ∀ k, ‖a p (k + 1) - a p k‖ ≤ V) :
    (∑ k ∈ range n, ‖∑ p ∈ S, a p k * addPhase (θ * p) ^ k‖ ^ 2) ≤
      (H ^ 2 + U * (2 * H * V)) * ∑ p ∈ S, ∑ r ∈ S,
        truncatedReciprocal U (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r))) := by
  let A (p r k : ℕ) := a p k * conj (a r k) * addPhase (θ * ((p : ℝ) - r)) ^ k
  have he (k : ℕ) : ((‖∑ p ∈ S, a p k * addPhase (θ * p) ^ k‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ r ∈ S, A p r k := by
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro r _
    dsimp [A]
    rw [map_mul, map_pow, mul_sub, ← phase_pair, mul_pow]
    ring
  have hgram : ((∑ k ∈ range n, ‖∑ p ∈ S, a p k * addPhase (θ * p) ^ k‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ r ∈ S, ∑ k ∈ range n, A p r k := by
    rw [Complex.ofReal_sum]
    simp_rw [he]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro p _
    rw [Finset.sum_comm]
  calc
    _ = ‖∑ p ∈ S, ∑ r ∈ S, ∑ k ∈ range n, A p r k‖ := by
      rw [← hgram, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ p ∈ S, ∑ r ∈ S, ‖∑ k ∈ range n, A p r k‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      exact sum_le_sum fun p hp => sum_le_sum fun r hr =>
        primePair_abel_block _ _ _ n hNU hH hV (ha p hp) (ha r hr) (hda p hp) (hda r hr)

private lemma weighted_cauchy (S : Finset ℕ) (a b : ℕ → ℂ) (hb : ∀ k ∈ S, ‖b k‖ ≤ 1) :
    ‖∑ k ∈ S, b k * a k‖ ^ 2 ≤ S.card * ∑ k ∈ S, ‖a k‖ ^ 2 := by
  have hab : ‖∑ k ∈ S, b k * a k‖ ≤ ∑ k ∈ S, ‖a k‖ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k hk
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb k hk)
  exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).mpr hab).trans
    (sq_sum_le_card_mul_sum_sq (s := S) (f := fun k => ‖a k‖))

private def primeBlockSum (J S : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℕ → ℂ)
    (a : ℕ → ℕ → ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑ j ∈ J, ∑ k ∈ range (n j), b j k * (∑ p ∈ S, a j p k * addPhase (θ * p) ^ k)

private lemma primePair_bilinear (J S : Finset ℕ) (n : ℕ → ℕ) (b : ℕ → ℕ → ℂ)
    (a : ℕ → ℕ → ℕ → ℂ) (θ : ℝ) {U H V : ℝ} (hU : 0 ≤ U) (hH : 0 ≤ H) (hV : 0 ≤ V)
    (hn : ∀ j ∈ J, (n j : ℝ) ≤ U)
    (hb : ∀ j ∈ J, ∀ k < n j, ‖b j k‖ ≤ 1)
    (ha : ∀ j ∈ J, ∀ p ∈ S, ∀ k, ‖a j p k‖ ≤ H)
    (hda : ∀ j ∈ J, ∀ p ∈ S, ∀ k, ‖a j p (k + 1) - a j p k‖ ≤ V) :
    ‖primeBlockSum J S n b a θ‖ ^ 2 ≤
      (J.card : ℝ) ^ 2 * U * (H ^ 2 + U * (2 * H * V)) *
        ∑ p ∈ S, ∑ r ∈ S, truncatedReciprocal U
          (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r))) := by
  let K := ∑ p ∈ S, ∑ r ∈ S, truncatedReciprocal U
    (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r)))
  let E := (H ^ 2 + U * (2 * H * V)) * K
  let f (j k : ℕ) := ∑ p ∈ S, a j p k * addPhase (θ * p) ^ k
  let row (j : ℕ) := ∑ k ∈ range (n j), b j k * f j k
  have hE : 0 ≤ E := by
    have hK : 0 ≤ K := sum_nonneg fun _ _ => sum_nonneg fun _ _ => trunc_nonneg hU
    dsimp [E]; positivity
  have hrow (j) (hj : j ∈ J) : ‖row j‖ ^ 2 ≤ U * E := by
    have hc := weighted_cauchy (range (n j)) (f j) (b j) (fun k hk => hb j hj k (mem_range.mp hk))
    rw [card_range] at hc
    apply hc.trans
    exact mul_le_mul (hn j hj)
      (primePair_block_energy S (a j) θ (n j) (hn j hj) hH hV (ha j hj) (hda j hj))
      (sum_nonneg fun _ _ => sq_nonneg _) hU
  have hc := weighted_cauchy J row (fun _ => 1) (by simp)
  simp only [one_mul] at hc
  change ‖∑ j ∈ J, row j‖ ^ 2 ≤ _
  apply hc.trans
  calc
    _ ≤ J.card * ∑ _j ∈ J, (U * E) := by gcongr with j hj; exact hrow j hj
    _ = _ := by simp [E, K]; ring

private def integerDualWindow1 (c : ℤ → ℂ) (D : ℕ) (x : ℤ) : ℂ :=
  ∑ k ∈ range D, c (x + (k : ℤ))

private lemma integerDualWindow1_norm (c : ℤ → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (D : ℕ) (x : ℤ) :
    ‖integerDualWindow1 c D x‖ ≤ D := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k ∈ range D, (1 : ℝ) := sum_le_sum fun _ _ => hc _
    _ = _ := by simp

private lemma integerDualWindow1_step (c : ℤ → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (D : ℕ) (x : ℤ) :
    ‖integerDualWindow1 c D (x + 1) - integerDualWindow1 c D x‖ ≤ 2 := by
  let g (k : ℕ) := c (x + (k : ℤ))
  have hs : integerDualWindow1 c D (x + 1) = ∑ k ∈ range D, g (k + 1) := by
    apply sum_congr rfl; intro k _; dsimp [g]; congr 1; ring
  rw [hs]
  change ‖(∑ k ∈ range D, g (k + 1)) - ∑ k ∈ range D, g k‖ ≤ 2
  rw [← sum_sub_distrib, sum_range_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hc _) (hc _)).trans_eq (by norm_num))

private lemma integerDualWindow1_shift (c : ℤ → ℂ) (hc : ∀ x, ‖c x‖ ≤ 1) (p D : ℕ) (x : ℤ) :
    ‖integerDualWindow1 c D (x + (p : ℤ)) - integerDualWindow1 c D x‖ ≤ 2 * p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (integerDualWindow1 c D (x + p)) _).trans
    linarith only [integerDualWindow1_step c hc D (x + p), ih]

private def primeSlice1 (M D : ℕ) (S : Finset ℕ) (θ : ℝ) (fp b : ℕ → ℂ) (c : ℤ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 M, b m * ∑ p ∈ S, fp p * addPhase (θ * p * m) *
      integerDualWindow1 c D ((p : ℤ) * m - (D : ℤ))

private lemma sum_rectangle_unit {E : Type*} [AddCommMonoid E] (a b : ℕ) (f : ℕ → E) :
    ∑ m ∈ range (a * b), f m = ∑ i ∈ range a, ∑ j ∈ range b, f (i * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private lemma block_partition1 {E : Type*} [AddCommMonoid E] (M K : ℕ) (hK : 0 < K) (f : ℕ → E) :
    ∑ m ∈ Icc 1 M, f m =
      ∑ j ∈ range (M / K + 1), ∑ k ∈ range K,
        if 1 + j * K + k ≤ M then f (1 + j * K + k) else 0 := by
  let B := M / K + 1
  have hM : M ≤ B * K := by
    simpa only [B, Nat.mul_comm K] using (Nat.lt_mul_div_succ M hK).le
  let g (m : ℕ) := if 1 + m ≤ M then f (1 + m) else 0
  have hpad : (∑ m ∈ range M, g m) = ∑ m ∈ range (B * K), g m := by
    apply sum_subset (range_subset_range.mpr hM)
    intro m _ hm
    simp only [mem_range, not_lt] at hm
    simp [g, show ¬ 1 + m ≤ M by omega]
  have hpre : (∑ m ∈ Icc 1 M, f m) = ∑ m ∈ range M, g m := by
    rw [← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
    change (∑ m ∈ range M, f (1 + m)) = _
    apply sum_congr rfl; intro m hm
    simp [g, show 1 + m ≤ M by have := mem_range.mp hm; omega]
  rw [hpre, hpad, sum_rectangle_unit]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  dsimp [g]
  rw [Nat.add_assoc]

private lemma normalized_primeSlice1_windows (M D : ℕ) (S : Finset ℕ)
    (θ : ℝ) (fp b : ℕ → ℂ) (c : ℤ → ℂ)
    (hfp : ∀ p ∈ S, ‖fp p‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1) (hc : ∀ x, ‖c x‖ ≤ 1)
    {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (hPD : P ≤ D)
    (hDY : (D : ℝ) ≤ Y) (hM : (M : ℝ) ≤ 2 * Y / P) (hp : ∀ p ∈ S, (p : ℝ) ≤ 2 * P) :
    (‖primeSlice1 M D S θ fp b c‖ / (Y * D)) ^ 2 ≤
      225 / (P * D) * ∑ p ∈ S, ∑ r ∈ S, truncatedReciprocal (D / P)
        (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r))) := by
  let K := ⌊(D : ℝ) / P⌋₊
  let J := range (M / K + 1)
  let base (j : ℕ) := 1 + j * K
  let weights (j k : ℕ) := if base j + k ≤ M then b (base j + k) else 0
  let a (j p k : ℕ) := fp p * addPhase (θ * p * base j) *
    integerDualWindow1 c D ((p : ℤ) * (base j + (k : ℤ)) - (D : ℤ))
  have hDr : (0 : ℝ) < D := hP.trans_le hPD
  have hK : 0 < K := Nat.le_floor (by simpa using (one_le_div hP).mpr hPD)
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hJ : (J.card : ℝ) ≤ 5 * Y / D := by
    simp only [J, card_range]
    have hfloor : (D : ℝ) / P ≤ 2 * K := by
      linarith only [Nat.lt_floor_add_one ((D : ℝ) / P), hKr]
    have hsize : (D : ℝ) ≤ (2 * K) * P := (div_le_iff₀ hP).mp hfloor
    have hdiv : ((M / K : ℕ) : ℝ) * K ≤ M := by exact_mod_cast Nat.div_mul_le_self M K
    have hbudget := (le_div_iff₀ hP).mp hM
    have h₁ := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α := ℝ) (M / K))
    have h₂ := mul_le_mul_of_nonneg_right hdiv hP.le
    rw [le_div_iff₀ hDr]
    push_cast
    linarith only [h₁, h₂, hbudget, hDY]
  have hweights (j : ℕ) (_ : j ∈ J) (k : ℕ) (_ : k < K) : ‖weights j k‖ ≤ 1 := by
    dsimp [weights]; split; · exact hb _
    · simp
  have he : primeSlice1 M D S θ fp b c = primeBlockSum J S (fun _ => K) weights a θ := by
    unfold primeSlice1 primeBlockSum
    rw [block_partition1 M K hK]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro k _
    change (if base j + k ≤ M then _ else 0) = weights j k * _
    dsimp [weights]
    split
    · congr 1
      apply sum_congr rfl; intro p _
      dsimp [a, base]
      push_cast
      have e : θ * p * (1 + (j : ℝ) * K + k) = θ * p * (1 + (j : ℝ) * K) + (θ * p) * k := by ring
      rw [e, phase_add, phase_nat_mul]
      ring
    · simp
  rw [he]
  let Ksum := ∑ p ∈ S, ∑ r ∈ S, truncatedReciprocal (D / P)
    (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r)))
  have hKsum : 0 ≤ Ksum := sum_nonneg fun _ _ => sum_nonneg fun _ _ => trunc_nonneg (by positivity)
  have hbil := primePair_bilinear J S (fun _ => K) weights a θ
    (div_nonneg hDr.le hP.le) hDr.le (by positivity : 0 ≤ 4 * P)
    (fun _ _ => Nat.floor_le (by positivity)) hweights
    (fun j _ p hpS k => by
      dsimp [a]
      rw [norm_mul, norm_mul, phase_norm, mul_one]
      exact (mul_le_mul_of_nonneg_right (hfp p hpS) (norm_nonneg _)).trans
        (by rw [one_mul]; exact integerDualWindow1_norm c hc D _))
    (fun j _ p hpS k => by
      dsimp [a]
      rw [← mul_sub, norm_mul, norm_mul, phase_norm, mul_one]
      let x : ℤ := p * ((base j : ℤ) + (k : ℤ)) - (D : ℤ)
      have hsh : (p : ℤ) * ((base j : ℤ) + ((k : ℤ) + 1)) - (D : ℤ) = x + (p : ℤ) := by
        dsimp [x]; ring
      rw [hsh]
      exact (mul_le_mul_of_nonneg_right (hfp p hpS) (norm_nonneg _)).trans
        (by rw [one_mul]; exact (integerDualWindow1_shift c hc p D x).trans (by linarith only [hp p hpS])))
  rw [div_pow, div_le_iff₀ (by positivity)]
  apply hbil.trans
  change (J.card : ℝ) ^ 2 * _ * _ * Ksum ≤ _ * Ksum * _
  calc
    (J.card : ℝ) ^ 2 * (D / P) * (D ^ 2 + D / P * (2 * D * (4 * P))) * Ksum
      ≤ (5 * Y / D) ^ 2 * (D / P) * (D ^ 2 + D / P * (2 * D * (4 * P))) * Ksum := by gcongr
    _ = 225 / (P * D) * Ksum * (Y * D) ^ 2 := by field_simp; ring

private lemma centeredAbs_neg (x : ℝ) : |-x - round (-x)| = |x - round x| := by
  have f (t : ℝ) : |-t - round (-t)| ≤ |t - round t| := by
    have h := round_le (-t) (-round t)
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm (round t : ℝ)] at h
    exact h
  exact le_antisymm (f x) (by simpa using f (-x))

private lemma reciprocal_signed (U θ : ℝ) (p r : ℕ) :
    truncatedReciprocal U (θ * ((p : ℝ) - r) - round (θ * ((p : ℝ) - r))) =
      truncatedReciprocal U (centeredMultiple θ (Nat.dist p r)) := by
  unfold centeredMultiple
  rcases le_total r p with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, mul_comm θ]
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
    let x := ((r : ℝ) - p) * θ
    change truncatedReciprocal U _ = truncatedReciprocal U (x - round x)
    rw [show θ * ((p : ℝ) - r) = -x by dsimp [x]; ring]
    have he : (-x - round (-x) = 0) ↔ x - round x = 0 := by
      rw [← abs_eq_zero, centeredAbs_neg, abs_eq_zero]
    simp only [truncatedReciprocal, he, centeredAbs_neg]

private lemma one_primeSlice1_saving_mrt (M D P : ℕ) (hP1 : 1 ≤ P) (S : Finset ℕ)
    (hS : S ⊆ Ioc P (2 * P)) (θ : ℝ) (a : ℚ) (ha : |θ - a| ≤ 1 / (a.den : ℝ) ^ 2)
    (fp b : ℕ → ℂ) (c : ℤ → ℂ) (hfp : ∀ p ∈ S, ‖fp p‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hc : ∀ z, ‖c z‖ ≤ 1)
    {Y R : ℝ} (hR : 10 ≤ R) (hY : 0 < Y) (hDY : (D : ℝ) ≤ Y)
    (hM : (M : ℝ) ≤ 2 * Y / P)
    (hP_lo : R ^ 5 ≤ 2 * (P : ℝ)) (hP_hi : (P : ℝ) ≤ Real.exp (R / 4))
    (hPD : (P : ℝ) ≤ (D : ℝ) / R ^ 5)
    (hq_lo : R ^ 5 ≤ (a.den : ℝ)) (hq_hi : (a.den : ℝ) ≤ 2 * (D : ℝ) / R ^ 5) :
    ‖primeSlice1 M D S θ fp b c‖ ≤ 150 * Y * D / R ^ 2 := by
  have hR1 : 1 ≤ R := by linarith only [hR]
  have hRpos : 0 < R := zero_lt_one.trans_le hR1
  have hR5pos : 0 < R ^ 5 := pow_pos hRpos 5
  have hR5_1 : 1 ≤ R ^ 5 := one_le_pow₀ hR1
  have hPp : (0 : ℝ) < P := by exact_mod_cast hP1
  have hPD' : (P : ℝ) ≤ D := hPD.trans (div_le_self (Nat.cast_nonneg D) hR5_1)
  have hDp : (0 : ℝ) < D := hPp.trans_le hPD'
  have hqp : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hz := normalized_primeSlice1_windows M D S θ fp b c hfp hb hc hY hPp hPD' hDY hM
    (fun p hs => by exact_mod_cast (mem_Ioc.mp (hS hs)).2)
  simp_rw [reciprocal_signed] at hz
  have hpairs := dyadic_pair_reciprocal_cap hP1 S hS a (div_nonneg hDp.le hPp.le) ha
  have hlog2P : Real.log (2 * (P : ℝ)) ≤ R := by
    have h2P : 2 * (P : ℝ) ≤ 2 * Real.exp (R / 4) := by linarith only [hP_hi]
    have hl := Real.log_le_log (by positivity) h2P
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hl
    have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hl, hlog2, hR]
  have hlog2P_nn : 0 ≤ Real.log (2 * (P : ℝ)) := by
    have hP1r : (1 : ℝ) ≤ P := by exact_mod_cast hP1
    exact Real.log_nonneg (by linarith only [hP1r])
  have hR4_le_R5 : R ^ 4 ≤ R ^ 5 := by
    have : R ^ 4 * 1 ≤ R ^ 4 * R := mul_le_mul_of_nonneg_left hR1 (by positivity)
    linarith only [this, show R ^ 4 * R = R ^ 5 by ring]
  have hinvP : 1 / (P : ℝ) ≤ 2 / R ^ 4 := by
    rw [div_le_div_iff₀ hPp (by positivity)]
    nlinarith only [hP_lo, hR4_le_R5]
  have hinvq : 1 / (a.den : ℝ) ≤ 1 / R ^ 4 := by
    rw [div_le_div_iff₀ hqp (by positivity)]
    linarith only [hq_lo, hR4_le_R5]
  have hPD_log : (P : ℝ) / D * Real.log (2 * (P : ℝ)) ≤ 1 / R ^ 4 := by
    have hPd : (P : ℝ) / D ≤ 1 / R ^ 5 := by
      rw [div_le_div_iff₀ hDp hR5pos]
      linarith only [(le_div_iff₀ hR5pos).mp hPD]
    calc
      (P : ℝ) / D * Real.log (2 * (P : ℝ)) ≤ (1 / R ^ 5) * R :=
        mul_le_mul hPd hlog2P hlog2P_nn (by positivity)
      _ = 1 / R ^ 4 := by field_simp [hRpos.ne']
  have hqD_log : (a.den : ℝ) / D * Real.log (2 * (P : ℝ)) ≤ 2 / R ^ 4 := by
    have hqd : (a.den : ℝ) / D ≤ 2 / R ^ 5 := by
      rw [div_le_div_iff₀ hDp hR5pos]
      linarith only [(le_div_iff₀ hR5pos).mp hq_hi]
    calc
      (a.den : ℝ) / D * Real.log (2 * (P : ℝ)) ≤ (2 / R ^ 5) * R :=
        mul_le_mul hqd hlog2P hlog2P_nn (by positivity)
      _ = 2 / R ^ 4 := by field_simp [hRpos.ne']
  have hscale :
      ((D : ℝ) / P + 16 * ((P : ℝ) / a.den + 1) * ((D : ℝ) / P + a.den * Real.log (2 * (P : ℝ)))) / D ≤
      98 / R ^ 4 := by
    have hid : ((D : ℝ) / P + 16 * ((P : ℝ) / a.den + 1) *
        ((D : ℝ) / P + a.den * Real.log (2 * (P : ℝ)))) / D =
        1 / P + 16 * (1 / a.den + 1 / P + (P : ℝ) / D * Real.log (2 * (P : ℝ)) +
          (a.den : ℝ) / D * Real.log (2 * (P : ℝ))) := by
      field_simp [hDp.ne', hPp.ne', hqp.ne']
      ring
    rw [hid]
    calc
      1 / (P : ℝ) + 16 * (1 / (a.den : ℝ) + 1 / (P : ℝ) +
          (P : ℝ) / D * Real.log (2 * (P : ℝ)) + (a.den : ℝ) / D * Real.log (2 * (P : ℝ)))
        ≤ 2 / R ^ 4 + 16 * (1 / R ^ 4 + 2 / R ^ 4 + 1 / R ^ 4 + 2 / R ^ 4) := by gcongr
      _ = 98 / R ^ 4 := by ring
  have hsq : (‖primeSlice1 M D S θ fp b c‖ / (Y * D)) ^ 2 ≤ (150 / R ^ 2) ^ 2 := by
    apply hz.trans
    calc
      225 / ((P : ℝ) * D) * ∑ p ∈ S, ∑ r ∈ S,
          truncatedReciprocal (D / P) (centeredMultiple θ (Nat.dist p r))
        ≤ 225 / ((P : ℝ) * D) *
          (P * (D / P + 16 * ((P : ℝ) / a.den + 1) * (D / P + a.den * Real.log (2 * (P : ℝ))))) :=
          mul_le_mul_of_nonneg_left hpairs (by positivity)
      _ = 225 * (((D : ℝ) / P + 16 * ((P : ℝ) / a.den + 1) *
            ((D : ℝ) / P + a.den * Real.log (2 * (P : ℝ)))) / D) := by
          field_simp [hPp.ne', hDp.ne']
      _ ≤ 225 * (98 / R ^ 4) := mul_le_mul_of_nonneg_left hscale (by norm_num)
      _ = 22050 / R ^ 4 := by ring
      _ ≤ 22500 / R ^ 4 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
      _ = (150 / R ^ 2) ^ 2 := by ring
  have hlin := (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hmul := (div_le_iff₀ (mul_pos hY hDp)).mp hlin
  linarith only [hmul, show 150 / R ^ 2 * (Y * D) = 150 * Y * D / R ^ 2 by ring]

private lemma dyadic_index (p : ℕ) (hp : 2 ≤ p) :
    let P := 2 ^ Nat.log 2 (p - 1)
    P < p ∧ p ≤ 2 * P := by
  have h₁ := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega)
  have h₂ := Nat.lt_pow_of_log_lt (b := 2) (x := Nat.log 2 (p - 1) + 1) (by decide)
    (Nat.lt_succ_self (Nat.log 2 (p - 1)))
  rw [pow_succ] at h₂
  dsimp only
  omega

private lemma truncate_slice1 (M D P : ℕ) (S : Finset ℕ) (hp : ∀ p ∈ S, P < p)
    (θ : ℝ) (fp b : ℕ → ℂ) (c : ℤ → ℂ) {Y : ℝ} (hP : 0 < P) (hDY : (D : ℝ) ≤ Y)
    (hsupp : ∀ z : ℤ, Y < z → c z = 0) :
    primeSlice1 M D S θ fp b c = primeSlice1 (min M ⌊2 * Y / P⌋₊) D S θ fp b c := by
  unfold primeSlice1
  symm
  apply sum_subset (Icc_subset_Icc_right (min_le_left ..))
  intro m hm hx
  have hmM := mem_Icc.mp hm
  have hmcut : ⌊2 * Y / P⌋₊ < m := by
    simp only [mem_Icc, le_min_iff] at hx
    omega
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hl : 2 * Y < (m : ℝ) * P := (div_lt_iff₀ hPr).mp (Nat.lt_of_floor_lt hmcut)
  have hh : ∀ p ∈ S, integerDualWindow1 c D ((p : ℤ) * m - (D : ℤ)) = 0 := by
    intro p hpS
    apply sum_eq_zero
    intro k _
    apply hsupp
    push_cast
    have hpm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hp p hpS).le)
      (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hl, hpm, hDY, Nat.cast_nonneg (α := ℝ) k]
  rw [sum_eq_zero (fun p hpS => by rw [hh p hpS, mul_zero]), mul_zero]

private lemma primeWindow_minor_saving_mrt (M D z : ℕ) (hz_pos : 0 < z) (S : Finset ℕ)
    (θ : ℝ) (a : ℚ) (ha : |θ - a| ≤ 1 / (a.den : ℝ) ^ 2)
    (fp b : ℕ → ℂ) (c : ℤ → ℂ) (hfp : ∀ p ∈ S, ‖fp p‖ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ 1) (hc : ∀ z, ‖c z‖ ≤ 1)
    {Y R : ℝ} (hR : 10 ≤ R) (hY : 0 < Y) (hDY : (D : ℝ) ≤ Y)
    (hsupp : ∀ x : ℤ, Y < x → c x = 0)
    (hS : ∀ p ∈ S, R ^ 5 ≤ (p : ℝ) ∧ p ≤ z)
    (hz_hi : (z : ℝ) ≤ Real.exp (R / 4))
    (hzD : (z : ℝ) ≤ (D : ℝ) / R ^ 5)
    (hq_lo : R ^ 5 ≤ (a.den : ℝ)) (hq_hi : (a.den : ℝ) ≤ 2 * (D : ℝ) / R ^ 5) :
    ‖primeSlice1 M D S θ fp b c‖ ≤ 150 * Y * D / R := by
  have hRpos : 0 < R := by linarith only [hR]
  let J := range (Nat.log 2 z + 1)
  let ix (p : ℕ) := Nat.log 2 (p - 1)
  let T (j : ℕ) := S.filter fun p => ix p = j
  have hindex (p) (hp : p ∈ S) : ix p ∈ J :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.sub_le p 1).trans (hS p hp).2)))
  have hsplit : primeSlice1 M D S θ fp b c = ∑ j ∈ J, primeSlice1 M D (T j) θ fp b c := by
    unfold primeSlice1
    rw [sum_comm]
    apply sum_congr rfl; intro m _
    simp only [← Finset.mul_sum]
    congr 1
    exact (sum_fiberwise_of_maps_to hindex _).symm
  have hpiece (j : ℕ) : ‖primeSlice1 M D (T j) θ fp b c‖ ≤ 150 * Y * D / R ^ 2 := by
    rcases (T j).eq_empty_or_nonempty with he | ⟨p, hpt⟩
    · simp [he, primeSlice1]; positivity
    let P := 2 ^ j
    have hP1 : 1 ≤ P := Nat.one_le_two_pow
    have hz {r : ℕ} (hr : r ∈ T j) : P < r ∧ r ≤ 2 * P := by
      obtain ⟨hrs, hrj⟩ := mem_filter.mp hr
      have hpow : (2 : ℝ) ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hR]) 5
      have hr2 : (2 : ℝ) ≤ r := by linarith only [hpow, (hS r hrs).1]
      simpa only [P, ← hrj, ix] using dyadic_index r (by exact_mod_cast hr2)
    have hpt' := (mem_filter.mp hpt).1
    have hPz : (P : ℝ) ≤ z := ((Nat.cast_lt.mpr (hz hpt).1).le).trans (Nat.cast_le.mpr (hS p hpt').2)
    have hP_lo : R ^ 5 ≤ 2 * (P : ℝ) := (hS p hpt').1.trans (by exact_mod_cast (hz hpt).2)
    rw [truncate_slice1 M D P (T j) (fun q hq => (hz hq).1) θ fp b c hP1 hDY hsupp]
    apply one_primeSlice1_saving_mrt _ D P hP1 (T j) (fun r hr => mem_Ioc.mpr (hz hr))
      θ a ha fp b c (fun q hq => hfp q (mem_filter.mp hq).1) hb hc hR hY hDY _
      hP_lo (hPz.trans hz_hi) (hPz.trans hzD) hq_lo hq_hi
    exact (Nat.cast_le.mpr (min_le_right ..)).trans (Nat.floor_le (by positivity))
  have hJ_card : (J.card : ℝ) ≤ R := by
    simp only [J, card_range]
    have h₁ : (2 : ℝ) ^ (Nat.log 2 z) ≤ z := by exact_mod_cast Nat.pow_log_le_self 2 hz_pos.ne'
    have hlog := Real.log_le_log (by positivity) (h₁.trans hz_hi)
    rw [Real.log_pow, Real.log_exp] at hlog
    have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [h]
    push_cast
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 z)), hR]
  rw [hsplit]
  apply (norm_sum_le _ _).trans
  calc
    ∑ j ∈ J, ‖primeSlice1 M D (T j) θ fp b c‖
      ≤ ∑ _j ∈ J, (150 * Y * D / R ^ 2) := sum_le_sum fun j _ => hpiece j
    _ ≤ R * (150 * Y * D / R ^ 2) := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hJ_card (by positivity)
    _ = 150 * Y * D / R := by field_simp [hRpos.ne']

/-! ### Section 4: Ramaré Decoupling for Multiplicative `f` and Error Bounds -/

private def windowDivisors (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter (· ∣ n)

private def ramareWeightMult (f : ℕ → ℂ) (P : Finset ℕ) (m : ℕ) : ℂ :=
  if m = 0 then 0 else f m / (((windowDivisors P m).card : ℝ) + 1 : ℂ)

private def ramareErrorCost (P : Finset ℕ) (n : ℕ) : ℝ :=
  (if windowDivisors P n = ∅ then 1 else 0) + 2 * ((P.filter (fun p => p ^ 2 ∣ n)).card : ℝ)

private lemma ramareWeightMult_norm (f : ℕ → ℂ) (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (P : Finset ℕ) (m : ℕ) : ‖ramareWeightMult f P m‖ ≤ 1 := by
  unfold ramareWeightMult
  split_ifs with hm
  · simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hden_pos : (0 : ℝ) < ((windowDivisors P m).card : ℝ) + 1 := by positivity
    rw [norm_div, show (((windowDivisors P m).card : ℝ) + 1 : ℂ) =
      ((((windowDivisors P m).card : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos, div_le_one hden_pos]
    exact (hfb m hm_pos).trans (by linarith only [Nat.cast_nonneg (α := ℝ) (windowDivisors P m).card])

private lemma windowDivisors_div (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    {n p : ℕ} (hp : p ∈ windowDivisors P n) (hsq : ¬ p ^ 2 ∣ n) :
    windowDivisors P (n / p) = (windowDivisors P n).erase p := by
  obtain ⟨hpP, hpn⟩ := mem_filter.mp hp
  ext q
  simp only [windowDivisors, mem_filter, mem_erase]
  constructor
  · rintro ⟨hqP, hq⟩
    have hprod := (Nat.dvd_div_iff_mul_dvd hpn).mp hq
    refine ⟨?_, hqP, dvd_trans (dvd_mul_left q p) hprod⟩
    rintro rfl
    exact hsq (by simpa [pow_two] using hprod)
  · rintro ⟨hne, hqP, hqn⟩
    refine ⟨hqP, ?_⟩
    exact (Nat.dvd_div_iff_mul_dvd hpn).mpr
      (Nat.Prime.dvd_mul_of_dvd_ne hne.symm (hP p hpP) (hP q hqP) hpn hqn)

private lemma local_error_mult (f : ℕ → ℂ)
    (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hfm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) {n : ℕ} (hn : 0 < n) :
    ‖f n - ∑ p ∈ windowDivisors P n, f p * ramareWeightMult f P (n / p)‖ ≤
      ramareErrorCost P n := by
  let S := windowDivisors P n
  by_cases hS : S = ∅
  · simp only [S] at hS
    simp only [ramareErrorCost, hS, sum_empty, sub_zero, ↓reduceIte]
    exact (hfb n hn).trans (le_add_of_nonneg_right (by positivity))
  · have hgood : S.Nonempty := nonempty_iff_ne_empty.mpr hS
    have hk : 0 < S.card := card_pos.mpr hgood
    have hkr : (1 : ℝ) ≤ S.card := by exact_mod_cast hk
    have hkr_pos : (0 : ℝ) < S.card := zero_lt_one.trans_le hkr
    let a : ℂ := f n / (S.card : ℂ)
    have hsum_a : ∑ _p ∈ S, a = f n := by
      simp only [sum_const, nsmul_eq_mul, a]
      have hne : (S.card : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hne]
    have hdiff_eq : f n - ∑ p ∈ S, f p * ramareWeightMult f P (n / p) =
        ∑ p ∈ S, (a - f p * ramareWeightMult f P (n / p)) := by
      rw [← hsum_a, ← sum_sub_distrib]
    have ha_norm : ‖a‖ ≤ 1 := by
      dsimp only [a]
      rw [norm_div, Complex.norm_natCast, div_le_one hkr_pos]
      exact (hfb n hn).trans hkr
    change ‖f n - ∑ p ∈ S, f p * ramareWeightMult f P (n / p)‖ ≤ _
    rw [hdiff_eq]
    calc
      ‖∑ p ∈ S, (a - f p * ramareWeightMult f P (n / p))‖
        ≤ ∑ p ∈ S, ‖a - f p * ramareWeightMult f P (n / p)‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ S, (if p ^ 2 ∣ n then (2 : ℝ) else 0) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hpP, hdn⟩ := mem_filter.mp hp
          have hprime := hP p hpP
          by_cases hsq : p ^ 2 ∣ n
          · rw [ite_eq_left hsq]
            have hterm : ‖f p * ramareWeightMult f P (n / p)‖ ≤ 1 := by
              rw [norm_mul]
              exact (mul_le_mul (hfb p hprime.pos) (ramareWeightMult_norm f hfb P _)
                (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
            exact (norm_sub_le _ _).trans ((add_le_add ha_norm hterm).trans_eq (by norm_num))
          · rw [ite_eq_right hsq]
            have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdn) hprime.pos
            have hnotdvd : ¬ p ∣ n / p := fun h =>
              hsq (by rw [pow_two]; exact (Nat.dvd_div_iff_mul_dvd hdn).mp h)
            have hcop : Nat.Coprime p (n / p) := hprime.coprime_iff_not_dvd.mpr hnotdvd
            have hmul_f : f p * f (n / p) = f n := by
              rw [← hfm p (n / p) hprime.pos hnp_pos hcop, Nat.mul_div_cancel' hdn]
            have hcard_eq : ((windowDivisors P (n / p)).card : ℝ) + 1 = (S.card : ℝ) := by
              rw [windowDivisors_div P hP hp hsq]
              exact_mod_cast card_erase_add_one hp
            have hcard_eqC : (((windowDivisors P (n / p)).card : ℝ) + 1 : ℂ) = (S.card : ℂ) := by
              exact_mod_cast hcard_eq
            have hval : f p * ramareWeightMult f P (n / p) = a := by
              dsimp only [ramareWeightMult, a]
              rw [ite_eq_right hnp_pos.ne', hcard_eqC, ← mul_div_assoc, hmul_f]
            simp [hval]
      _ = 2 * ((P.filter (fun p => p ^ 2 ∣ n)).card : ℝ) := by
          rw [← sum_filter]
          have hf : S.filter (fun p => p ^ 2 ∣ n) = P.filter (fun p => p ^ 2 ∣ n) := by
            ext p
            simp only [S, windowDivisors, mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
              ⟨⟨h.1, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h.2⟩, h.2⟩⟩
          simp [hf, mul_comm]
      _ ≤ ramareErrorCost P n := by
          simp only [ramareErrorCost, S] at *
          rw [ite_eq_right hS, zero_add]

private def twistedPrefix1 (Y : ℕ) (c : ℕ → ℂ) (α : ℝ) (z : ℤ) : ℂ :=
  if 1 ≤ z ∧ z ≤ Y then c z.toNat * addPhase (-α * z) else 0

private lemma twistedPrefix1_norm {Y : ℕ} (c : ℕ → ℂ) (hc : ∀ v, ‖c v‖ ≤ 1) (α : ℝ) (z : ℤ) :
    ‖twistedPrefix1 Y c α z‖ ≤ 1 := by
  unfold twistedPrefix1
  split
  · rw [norm_mul, phase_norm, mul_one]; exact hc z.toNat
  · simp

private lemma quotient_column1 {Y k p M : ℕ} (hp : 0 < p) (hM : (Y + k) / p ≤ M)
    (b c : ℕ → ℂ) (α : ℝ) :
    (∑ v ∈ (Icc 1 Y).filter (fun v => p ∣ v + k),
      c v * b ((v + k) / p) * addPhase (α * k)) =
    ∑ m ∈ Icc 1 M, b m * addPhase (α * (p * m : ℕ)) *
      twistedPrefix1 Y c α ((p * m : ℕ) - (k : ℕ) : ℤ) := by
  let target := (Icc 1 M).filter (fun m => k < p * m ∧ p * m ≤ Y + k)
  have eq1 {v : ℕ} (hv : v ∈ (Icc 1 Y).filter (fun v => p ∣ v + k)) :
      p * ((v + k) / p) = v + k := Nat.mul_div_cancel' (mem_filter.mp hv).2
  have subTarget : target ⊆ Icc 1 M := filter_subset ..
  rw [← sum_subset subTarget (fun m hm hmt => ?_)]
  · apply sum_nbij' (fun v => (v + k) / p) (fun m => p * m - k)
    · intro v hv
      have hh := mem_Icc.mp (mem_filter.mp hv).1
      have he := eq1 hv
      have hhi := (Nat.div_le_div_right (Nat.add_le_add_right hh.2 k) (c := p)).trans hM
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_, hhi⟩, by omega⟩
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (mem_filter.mp hv).2) hp
    · intro m hm
      obtain ⟨_, hcut⟩ := mem_filter.mp hm
      have he : p * m - k + k = p * m := by omega
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [he]; exact dvd_mul_right p m⟩
    · intro v hv; rw [eq1 hv]; omega
    · intro m hm
      have ht := (mem_filter.mp hm).2
      change (p * m - k + k) / p = m
      rw [Nat.sub_add_cancel ht.1.le, Nat.mul_div_cancel_left _ hp]
    · intro v hv
      have mem := mem_Icc.mp (mem_filter.mp hv).1
      rw [eq1 hv]
      simp only [Nat.cast_add, add_sub_cancel_right]
      have hvZ : (1 : ℤ) ≤ v ∧ (v : ℤ) ≤ Y := by exact_mod_cast mem
      rw [twistedPrefix1, ite_eq_left hvZ, Int.toNat_natCast]
      have hφ : addPhase (α * ((v + k : ℕ) : ℝ)) * addPhase (-α * (v : ℝ)) = addPhase (α * k) := by
        rw [← phase_add]
        congr 1; push_cast; ring
      push_cast
      push_cast at hφ
      rw [← hφ]
      ring
  · have hn : ¬ (k < p * m ∧ p * m ≤ Y + k) := fun ht => hmt (mem_filter.mpr ⟨hm, ht⟩)
    have hz : ¬ ((1 : ℤ) ≤ (p * m : ℕ) - (k : ℕ) ∧ ((p * m : ℕ) - (k : ℕ) : ℤ) ≤ Y) := by omega
    simp only [twistedPrefix1, ite_eq_right hz, mul_zero]

private lemma reverse_window1 (g : ℤ → ℂ) (m p D : ℕ) :
    (∑ k ∈ Icc 1 D, g ((p * m : ℕ) - (k : ℕ) : ℤ)) =
      integerDualWindow1 g D ((p : ℤ) * m - (D : ℤ)) := by
  apply sum_nbij' (fun k => D - k) (fun i => D - i)
  · intro k hk; obtain ⟨_, _⟩ := mem_Icc.mp hk; exact mem_range.mpr (by omega)
  · intro i hi; have := mem_range.mp hi; exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk; have := mem_Icc.mp hk; omega
  · intro i hi; have := mem_range.mp hi; omega
  · intro k hk
    congr 1
    push_cast [Nat.cast_sub (mem_Icc.mp hk).2]
    ring

private lemma ramare_primeSlice1_eq (P : Finset ℕ) (Y D M : ℕ) (α : ℝ)
    (fp b c : ℕ → ℂ) (hp : ∀ p ∈ P, 0 < p) (hm : ∀ p ∈ P, (Y + D) / p ≤ M) :
    (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ∑ p ∈ windowDivisors P (v + k),
      c v * fp p * b ((v + k) / p) * addPhase (α * k)) =
    primeSlice1 M D P α fp b (twistedPrefix1 Y c α) := by
  have hre : (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ∑ p ∈ windowDivisors P (v + k),
      c v * fp p * b ((v + k) / p) * addPhase (α * k)) =
      ∑ m ∈ Icc 1 M, b m * ∑ p ∈ P, fp p * addPhase (α * (p * m : ℕ)) *
        ∑ k ∈ Icc 1 D, twistedPrefix1 Y c α ((p * m : ℕ) - (k : ℕ) : ℤ) := by
    have hL : (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ∑ p ∈ windowDivisors P (v + k),
        c v * fp p * b ((v + k) / p) * addPhase (α * k)) =
        ∑ p ∈ P, ∑ k ∈ Icc 1 D, fp p *
          ∑ v ∈ (Icc 1 Y).filter (fun v => p ∣ v + k), c v * b ((v + k) / p) * addPhase (α * k) := by
      simp_rw [windowDivisors, sum_filter]
      rw [sum_comm]
      conv_lhs => enter [2, k]; rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro v _
      split_ifs <;> ring
    rw [hL]
    have hstep : ∀ p ∈ P, ∀ k ∈ Icc 1 D,
        ∑ v ∈ (Icc 1 Y).filter (fun v => p ∣ v + k), c v * b ((v + k) / p) * addPhase (α * k) =
        ∑ m ∈ Icc 1 M, b m * addPhase (α * (p * m : ℕ)) *
          twistedPrefix1 Y c α ((p * m : ℕ) - (k : ℕ) : ℤ) := by
      intro p hpP k hk
      exact quotient_column1 (hp p hpP)
        ((Nat.div_le_div_right (Nat.add_le_add_left (mem_Icc.mp hk).2 Y)).trans (hm p hpP)) b c α
    calc
      ∑ p ∈ P, ∑ k ∈ Icc 1 D, fp p *
          ∑ v ∈ (Icc 1 Y).filter (fun v => p ∣ v + k), c v * b ((v + k) / p) * addPhase (α * k)
        = ∑ p ∈ P, ∑ k ∈ Icc 1 D, fp p *
            ∑ m ∈ Icc 1 M, b m * addPhase (α * (p * m : ℕ)) *
              twistedPrefix1 Y c α ((p * m : ℕ) - (k : ℕ) : ℤ) :=
          sum_congr rfl fun p hpP => sum_congr rfl fun k hk => by rw [hstep p hpP k hk]
      _ = ∑ m ∈ Icc 1 M, b m * ∑ p ∈ P, fp p * addPhase (α * (p * m : ℕ)) *
            ∑ k ∈ Icc 1 D, twistedPrefix1 Y c α ((p * m : ℕ) - (k : ℕ) : ℤ) := by
          simp_rw [Finset.mul_sum]
          rw [sum_comm]
          conv_lhs => enter [2, k]; rw [sum_comm]
          rw [sum_comm]
          apply sum_congr rfl; intro m _
          rw [sum_comm]
          apply sum_congr rfl; intro p _
          apply sum_congr rfl; intro k _
          ring
  rw [hre]
  unfold primeSlice1
  apply sum_congr rfl; intro m _
  apply congrArg (b m * ·)
  apply sum_congr rfl; intro p _
  rw [reverse_window1, Nat.cast_mul, ← mul_assoc α]

private lemma mult_decoupling (f : ℕ → ℂ)
    (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hfm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)
    (P : Finset ℕ) (Y D M : ℕ) (α : ℝ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hm : ∀ p ∈ P, (Y + D) / p ≤ M) :
    ∃ c : ℕ → ℂ, (∀ v, ‖c v‖ ≤ 1) ∧
      (∑ v ∈ Icc 1 Y, ‖∑ k ∈ Icc 1 D, f (v + k) * addPhase (α * k)‖) ≤
        ‖primeSlice1 M D P α f (ramareWeightMult f P) (twistedPrefix1 Y c α)‖ +
        ∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ramareErrorCost P (v + k) := by
  let F (v : ℕ) := ∑ k ∈ Icc 1 D, f (v + k) * addPhase (α * k)
  let c (v : ℕ) := dualPhase (F v)
  let g (n : ℕ) := ∑ p ∈ windowDivisors P n, f p * ramareWeightMult f P (n / p)
  let mass := ∑ v ∈ Icc 1 Y, ‖F v‖
  let S := primeSlice1 M D P α f (ramareWeightMult f P) (twistedPrefix1 Y c α)
  let R := ∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, c v * (f (v + k) - g (v + k)) * addPhase (α * k)
  refine ⟨c, fun v => dualPhase_norm _, ?_⟩
  have hsum : (mass : ℂ) = ∑ v ∈ Icc 1 Y, c v * F v := by
    simp [mass, c, dualPhase_mul]
  have hs := (ramare_primeSlice1_eq P Y D M α f (ramareWeightMult f P) c
    (fun p hp' => (hp p hp').pos) hm).symm
  have heq : (mass : ℂ) = S + R := by
    rw [hsum]
    dsimp only [S]
    rw [hs]
    simp only [R, F, g, mul_sum, mul_sub, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    ring
  have hR : ‖R‖ ≤ ∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ramareErrorCost P (v + k) := by
    apply (norm_sum_le ..).trans (sum_le_sum fun v hv => ?_)
    apply (norm_sum_le ..).trans (sum_le_sum fun k hk => ?_)
    have hvk : 0 < v + k := by
      have := (mem_Icc.mp hv).1; have := (mem_Icc.mp hk).1; omega
    rw [norm_mul, norm_mul, phase_norm, mul_one]
    exact (mul_le_mul_of_nonneg_right (dualPhase_norm _) (norm_nonneg _)).trans
      (by rw [one_mul]; exact local_error_mult f hfb hfm P hp hvk)
  have hmass : 0 ≤ mass := sum_nonneg fun _ _ => norm_nonneg _
  change mass ≤ ‖S‖ + _
  rw [← Complex.norm_of_nonneg hmass, heq]
  exact (norm_add_le S R).trans (by linarith only [hR])

private lemma bad_window_count1 (P : Finset ℕ) (Y D : ℕ) :
    (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, if windowDivisors P (v + k) = ∅ then (1 : ℝ) else 0) ≤
      (D : ℝ) * (((Icc 1 (Y + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
  rw [sum_comm]
  have hrow (k : ℕ) (hk : k ∈ Icc 1 D) :
      (∑ v ∈ Icc 1 Y, if windowDivisors P (v + k) = ∅ then (1 : ℝ) else 0) ≤
        (((Icc 1 (Y + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (by
      apply card_le_card_of_injOn (fun v => v + k)
      · intro v hv
        obtain ⟨hvI, hve⟩ := mem_filter.mp hv
        obtain ⟨hv1, hvY⟩ := mem_Icc.mp hvI
        obtain ⟨hk1, hkD⟩ := mem_Icc.mp hk
        dsimp only
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        intro p hp hpd
        have : p ∈ windowDivisors P (v + k) := mem_filter.mpr ⟨hp, hpd⟩
        rw [hve] at this
        exact notMem_empty p this
      · intro a _ b _ h; exact Nat.add_right_cancel h)
  calc
    ∑ k ∈ Icc 1 D, ∑ v ∈ Icc 1 Y, (if windowDivisors P (v + k) = ∅ then (1 : ℝ) else 0)
      ≤ ∑ _k ∈ Icc 1 D, (((Icc 1 (Y + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) :=
        sum_le_sum hrow
    _ = (D : ℝ) * (((Icc 1 (Y + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := by
        simp [Nat.card_Icc]

private lemma reciprocal_square_tail (P : Finset ℕ) (K Z : ℕ) (hK : 0 < K)
    (hP : P ⊆ Ioc K Z) : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases h : K ≤ Z
  · have hshift : (∑ p ∈ Ioc K Z, (1 : ℝ) / (p : ℝ) ^ 2) =
        ∑ p ∈ Ico K Z, 1 / (((p : ℝ) + 1) ^ 2) := by
      have hset : Ioc K Z = Ico (K + 1) (Z + 1) := by
        ext p; simp only [mem_Ioc, mem_Ico]; omega
      rw [hset, ← Finset.sum_Ico_add' (fun i : ℕ => (1 : ℝ) / (i : ℝ) ^ 2) K Z 1]
      simp
    calc
      _ ≤ ∑ p ∈ Ioc K Z, (1 : ℝ) / (p : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)
      _ = _ := hshift
      _ ≤ ∑ p ∈ Ico K Z, (1 / (p : ℝ) - 1 / ((p : ℝ) + 1)) := by
          apply sum_le_sum; intro p hp
          have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (hK.trans_le (mem_Ico.mp hp).1)
          have hs := Nat.cast_add_one_pos (α := ℝ) p
          field_simp
          nlinarith only [hp']
      _ = 1 / (K : ℝ) - 1 / (Z : ℝ) := by
          have ht := sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ))) h
          simpa [sub_eq_add_neg, add_comm] using ht
      _ ≤ _ := sub_le_self _ (by positivity)
  · have hempty : P = ∅ := subset_empty.mp (hP.trans (by simp [Nat.le_of_not_ge h]))
    simp [hempty]

private lemma square_divisor_window_bound1 (P : Finset ℕ) (K Z Y D : ℕ) (hK : 0 < K)
    (hP : P ⊆ Ioc K Z) :
    (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ((P.filter (fun p => p ^ 2 ∣ v + k)).card : ℝ)) ≤
      (D : ℝ) * ((Y : ℝ) + D) / K := by
  have hswap : (∑ v ∈ Icc 1 Y, ∑ k ∈ Icc 1 D, ((P.filter (fun p => p ^ 2 ∣ v + k)).card : ℝ)) =
      ∑ p ∈ P, ∑ k ∈ Icc 1 D, (((Icc 1 Y).filter (fun v => p ^ 2 ∣ v + k)).card : ℝ) := by
    let g := fun v k p : ℕ => if p ^ 2 ∣ v + k then (1 : ℝ) else 0
    have heq (v k : ℕ) : ((P.filter (fun p => p ^ 2 ∣ v + k)).card : ℝ) = ∑ p ∈ P, g v k p := by
      simp [g]
    simp_rw [heq]
    conv_lhs => enter [2, v]; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl; intro p _
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    simp [g]
  rw [hswap]
  let X := (Y : ℝ) + D
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hrow (p k : ℕ) (hk : k ∈ Icc 1 D) :
      (((Icc 1 Y).filter (fun v => p ^ 2 ∣ v + k)).card : ℝ) ≤ X * (1 / (p : ℝ) ^ 2) := by
    have hc : ((Icc 1 Y).filter (fun v => p ^ 2 ∣ v + k)).card ≤ (Y + k) / p ^ 2 := by
      rw [← Nat.card_multiples]
      apply card_le_card_of_injOn (fun v => v + k - 1)
      · intro v hv
        obtain ⟨hvI, hdv⟩ := mem_filter.mp hv
        obtain ⟨hv1, hvY⟩ := mem_Icc.mp hvI
        obtain ⟨hk1, _⟩ := mem_Icc.mp hk
        dsimp only
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel (by omega)]⟩
      · intro a ha b hb h
        have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).1
        have hb1 := (mem_Icc.mp (mem_filter.mp hb).1).1
        dsimp only at h
        omega
    calc
      (((Icc 1 Y).filter (fun v => p ^ 2 ∣ v + k)).card : ℝ)
        ≤ (((Y + k) / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ ((Y + k : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ X * (1 / (p : ℝ) ^ 2) := by
          rw [Nat.cast_pow, mul_one_div]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          dsimp only [X]
          exact_mod_cast Nat.add_le_add_left (mem_Icc.mp hk).2 Y
  calc
    ∑ p ∈ P, ∑ k ∈ Icc 1 D, (((Icc 1 Y).filter (fun v => p ^ 2 ∣ v + k)).card : ℝ)
      ≤ ∑ p ∈ P, ∑ _k ∈ Icc 1 D, X * (1 / (p : ℝ) ^ 2) := sum_le_sum fun p _ => sum_le_sum (hrow p)
    _ = ((D : ℝ) * X) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by simp [mul_sum, mul_assoc]
    _ ≤ ((D : ℝ) * X) * (1 / K) :=
        mul_le_mul_of_nonneg_left (reciprocal_square_tail P K Z hK hP) (by positivity)
    _ = (D : ℝ) * ((Y : ℝ) + D) / K := by rw [mul_one_div]

/-! ### Section 5: Continuous Integral Reduction, Scale Assembly, and Main Theorem -/

private lemma integral_floor_step (G : ℕ → ℝ) (N : ℕ) :
    IntervalIntegrable (fun x : ℝ => G ⌊x⌋₊) MeasureTheory.volume 0 (N : ℝ) ∧
    (intervalIntegral (fun x : ℝ => G ⌊x⌋₊) 0 (N : ℝ) MeasureTheory.volume) =
      ∑ v ∈ range N, G v := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hconst : ∀ t ∈ Set.uIoo (N : ℝ) ((N + 1 : ℕ) : ℝ), G N = G ⌊t⌋₊ := by
      intro t ht
      rw [Set.uIoo_of_le (by exact_mod_cast Nat.le_succ N)] at ht
      have hfl : ⌊t⌋₊ = N := by
        rw [Nat.floor_eq_iff (lt_of_le_of_lt (Nat.cast_nonneg N) ht.1).le]
        exact ⟨ht.1.le, by simpa only [Nat.cast_add, Nat.cast_one] using ht.2⟩
      rw [hfl]
    have hstep_int : IntervalIntegrable (fun x : ℝ => G ⌊x⌋₊) MeasureTheory.volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
      (intervalIntegrable_const (c := G N)).congr_uIoo hconst
    have hstep_eq : intervalIntegral (fun x : ℝ => G ⌊x⌋₊) (N : ℝ) ((N + 1 : ℕ) : ℝ) MeasureTheory.volume = G N := by
      rw [← intervalIntegral.integral_congr_uIoo hconst, intervalIntegral.integral_const]
      simp
    refine ⟨ih.1.trans hstep_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hstep_int, ih.2, hstep_eq,
      sum_range_succ]

private lemma window_card_and_diff (f : ℕ → ℂ) (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (α H x : ℝ) (hH : 10 ≤ H) (hx : 0 ≤ x) :
    let F_term : ℕ → ℂ := fun n =>
      f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)
    let A := Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊
    let B := Icc (⌊x⌋₊ + 1) (⌊x⌋₊ + ⌊H⌋₊)
    ‖∑ n ∈ A, F_term n‖ ≤ 2 * H ∧
    ‖∑ n ∈ A, F_term n‖ ≤ ‖∑ n ∈ B, F_term n‖ + 2 := by
  intro F_term A B
  have hterm_norm (n : ℕ) (hn : 0 < n) : ‖F_term n‖ ≤ 1 := by
    dsimp only [F_term]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hfb n hn
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hD_le : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
  have hv_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hceil_le : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)
  have hfloor_le_ceil : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have hhi_ge : ⌊x⌋₊ + ⌊H⌋₊ ≤ ⌊x + H⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hv_le, hD_le]
  have hhi_le : ⌊x + H⌋₊ ≤ ⌊x⌋₊ + ⌊H⌋₊ + 1 := by
    have hlt : x + H < ((⌊x⌋₊ + ⌊H⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast
      linarith only [Nat.lt_floor_add_one x, Nat.lt_floor_add_one H]
    have := Nat.floor_lt (by linarith only [hx, hH0] : 0 ≤ x + H) |>.mpr hlt
    omega
  have hBsub : B ⊆ A := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hdiff_sub : A \ B ⊆ {⌊x⌋₊, ⌊x⌋₊ + ⌊H⌋₊ + 1} := by
    intro n hn
    obtain ⟨hnA, hnB⟩ := mem_sdiff.mp hn
    obtain ⟨hn1, hn2⟩ := mem_Icc.mp hnA
    simp only [B, mem_Icc] at hnB
    simp only [mem_insert, mem_singleton]
    omega
  have hA_card : (A.card : ℝ) ≤ 2 * H := by
    have hsub : A ⊆ Icc ⌊x⌋₊ (⌊x⌋₊ + ⌊H⌋₊ + 1) := by
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hc : A.card ≤ ⌊H⌋₊ + 2 := (card_le_card hsub).trans (by simp; omega)
    have hcr : (A.card : ℝ) ≤ (⌊H⌋₊ : ℝ) + 2 := by exact_mod_cast hc
    linarith only [hcr, hD_le, hH]
  constructor
  · calc
      ‖∑ n ∈ A, F_term n‖ ≤ ∑ n ∈ A, ‖F_term n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A, (1 : ℝ) := sum_le_sum fun n hn =>
          hterm_norm n (lt_of_lt_of_le (by omega : 0 < max 1 ⌈x⌉₊) (mem_Icc.mp hn).1)
      _ = (A.card : ℝ) := by simp
      _ ≤ 2 * H := hA_card
  · rw [← sum_sdiff hBsub]
    apply (norm_add_le _ _).trans
    rw [add_comm]
    gcongr
    calc
      ‖∑ n ∈ A \ B, F_term n‖ ≤ ∑ n ∈ A \ B, ‖F_term n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ A \ B, (1 : ℝ) := sum_le_sum fun n hn =>
          hterm_norm n (lt_of_lt_of_le (by omega : 0 < max 1 ⌈x⌉₊) (mem_Icc.mp (mem_sdiff.mp hn).1).1)
      _ = ((A \ B).card : ℝ) := by simp
      _ ≤ 2 := by
          have hc : (A \ B).card ≤ 2 := (card_le_card hdiff_sub).trans card_le_two
          exact_mod_cast hc

private lemma shifted_window_norm_eq (f : ℕ → ℂ) (α : ℝ) (v D : ℕ) :
    ‖∑ n ∈ Icc (v + 1) (v + D),
        f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖ =
      ‖∑ k ∈ Icc 1 D, f (v + k) * addPhase (α * k)‖ := by
  have hrew : ∑ n ∈ Icc (v + 1) (v + D),
      f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I) =
      addPhase (α * v) * ∑ k ∈ Icc 1 D, f (v + k) * addPhase (α * k) := by
    rw [Finset.mul_sum]
    apply sum_nbij' (fun n => n - v) (fun k => v + k)
    · intro n hn; obtain ⟨_, _⟩ := mem_Icc.mp hn; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk; obtain ⟨_, _⟩ := mem_Icc.mp hk; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro n hn; have := (mem_Icc.mp hn).1; omega
    · intro k _; omega
    · intro n hn
      have hnv : v + (n - v) = n := by have := (mem_Icc.mp hn).1; omega
      have hphase : Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I) =
          addPhase (α * v) * addPhase (α * ((n - v : ℕ) : ℝ)) := by
        rw [← phase_add]
        unfold addPhase
        apply congrArg Complex.exp
        apply congrArg (· * Complex.I)
        apply congrArg Complex.ofReal
        have hnr : (n : ℝ) = (v : ℝ) + ((n - v : ℕ) : ℝ) := by exact_mod_cast hnv.symm
        simp only [Int.cast_natCast]
        rw [hnr]
        ring
      rw [hnv, hphase]
      ring
  rw [hrew, norm_mul, phase_norm, one_mul]

private lemma integral_F_bounds (X H : ℝ) (hH : 10 ≤ H) (hHX : H ≤ X)
    (f : ℕ → ℂ) (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) (α : ℝ) :
    let F : ℝ → ℝ := fun x =>
      ‖∑ n ∈ Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊,
        f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I)‖
    (intervalIntegral F 0 X MeasureTheory.volume ≤ 2 * H * X) ∧
    (intervalIntegral F 0 X MeasureTheory.volume ≤
      3 * X + ∑ v ∈ Icc 1 ⌊X⌋₊, ‖∑ k ∈ Icc 1 ⌊H⌋₊, f (v + k) * addPhase (α * k)‖) := by
  intro F
  have hX0 : 0 ≤ X := by linarith only [hH, hHX]
  have hH0 : 0 ≤ H := by linarith only [hH]
  by_cases hInt : IntervalIntegrable F MeasureTheory.volume 0 X
  · constructor
    · calc
        intervalIntegral F 0 X MeasureTheory.volume
          ≤ intervalIntegral (fun _ => 2 * H) 0 X MeasureTheory.volume :=
            intervalIntegral.integral_mono_on hX0 hInt intervalIntegrable_const
              (fun x hx => (window_card_and_diff f hfb α H x hH hx.1).1)
        _ = 2 * H * X := by simp; ring
    · let G (v : ℕ) : ℝ := ‖∑ k ∈ Icc 1 ⌊H⌋₊, f (v + k) * addPhase (α * k)‖
      have hG_nn (v : ℕ) : 0 ≤ G v := norm_nonneg _
      have hN := integral_floor_step G (⌊X⌋₊ + 1)
      have hX_le_N : X ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact (Nat.lt_floor_add_one X).le
      have hG_int_X : IntervalIntegrable (fun x : ℝ => G ⌊x⌋₊) MeasureTheory.volume 0 X :=
        hN.1.mono_set (by
          rw [Set.uIcc_of_le hX0, Set.uIcc_of_le (hX0.trans hX_le_N)]
          exact Set.Icc_subset_Icc_right hX_le_N)
      have hG_int_le : intervalIntegral (fun x : ℝ => G ⌊x⌋₊) 0 X MeasureTheory.volume ≤
          intervalIntegral (fun x : ℝ => G ⌊x⌋₊) 0 ((⌊X⌋₊ + 1 : ℕ) : ℝ) MeasureTheory.volume :=
        intervalIntegral.integral_mono_interval le_rfl hX0 hX_le_N
          (Filter.Eventually.of_forall fun x => hG_nn ⌊x⌋₊) hN.1
      have hstep1 : intervalIntegral F 0 X MeasureTheory.volume ≤
          intervalIntegral (fun x : ℝ => G ⌊x⌋₊ + 2) 0 X MeasureTheory.volume :=
        intervalIntegral.integral_mono_on hX0 hInt (hG_int_X.add intervalIntegrable_const)
          (fun x hx => by
            have h2 := (window_card_and_diff f hfb α H x hH hx.1).2
            rwa [shifted_window_norm_eq f α ⌊x⌋₊ ⌊H⌋₊] at h2)
      rw [intervalIntegral.integral_add hG_int_X intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hstep1
      have hG0 : G 0 ≤ H := by
        dsimp only [G]
        calc
          ‖∑ k ∈ Icc 1 ⌊H⌋₊, f (0 + k) * addPhase (α * k)‖
            ≤ ∑ k ∈ Icc 1 ⌊H⌋₊, ‖f (0 + k) * addPhase (α * k)‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ Icc 1 ⌊H⌋₊, (1 : ℝ) := sum_le_sum fun k hk => by
              rw [norm_mul, phase_norm, mul_one]
              exact hfb (0 + k) (by have := (mem_Icc.mp hk).1; omega)
          _ = (⌊H⌋₊ : ℝ) := by simp
          _ ≤ H := Nat.floor_le hH0
      have hsplit_range : ∑ v ∈ range (⌊X⌋₊ + 1), G v = G 0 + ∑ v ∈ Icc 1 ⌊X⌋₊, G v := by
        have hset : range (⌊X⌋₊ + 1) = insert 0 (Icc 1 ⌊X⌋₊) := by
          ext v; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hset, sum_insert (by simp)]
      linarith only [hstep1, hG_int_le, hN.2, hsplit_range, hG0, hHX]
  · rw [intervalIntegral.integral_undef hInt]
    refine ⟨by positivity, add_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)⟩

private lemma exp_quarter_ge_hundred_pow5 {R : ℝ} (hR : 10000 ≤ R) :
    100 * R ^ 5 ≤ Real.exp (R / 4) := by
  have h1 : R / 40 ≤ Real.exp (R / 40) := by linarith only [Real.add_one_le_exp (R / 40)]
  have hpow : (R / 40) ^ 10 ≤ Real.exp (R / 40) ^ 10 :=
    pow_le_pow_left₀ (by linarith only [hR]) h1 10
  have hexp : Real.exp (R / 40) ^ 10 = Real.exp (R / 4) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hexp] at hpow
  have h6 : (6 : ℝ) ≤ R / 1600 := by linarith only [hR]
  have h6pow : (6 : ℝ) ^ 5 ≤ (R / 1600) ^ 5 := pow_le_pow_left₀ (by norm_num) h6 5
  have hfac : (R / 40) ^ 10 = R ^ 5 * (R / 1600) ^ 5 := by ring
  have h7776 : (100 : ℝ) ≤ (6 : ℝ) ^ 5 := by norm_num
  have hR5 : 0 ≤ R ^ 5 := by positivity
  calc
    100 * R ^ 5 ≤ (6 : ℝ) ^ 5 * R ^ 5 := mul_le_mul_of_nonneg_right h7776 hR5
    _ ≤ (R / 1600) ^ 5 * R ^ 5 := mul_le_mul_of_nonneg_right h6pow hR5
    _ = (R / 40) ^ 10 := by rw [hfac, mul_comm]
    _ ≤ Real.exp (R / 4) := hpow

private lemma mrt_minor_arc_large_R (X H : ℝ) (hH : 10 ≤ H) (hHX : H ≤ X)
    (f : ℕ → ℂ) (hfb : ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1)
    (hfm : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b)
    (α Q R : ℝ)
    (hQ_pos : 0 < Q) (hR_pos : 0 < R) (hR5_eq_Q : R ^ 5 = Q)
    (hR_le_logH : R ≤ Real.log H) (hR_big : 10000 ≤ R)
    (hminor : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ℤ, Q / H < |α - (a : ℝ) / (q : ℝ)|) :
    (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
        (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
      (0 : ℝ) X MeasureTheory.volume) ≤
      4962 * H * X * (Real.log R / R) := by
  have hHpos : 0 < H := by linarith only [hH]
  have hXpos : 0 < X := lt_of_lt_of_le hHpos hHX
  have hR10 : 10 ≤ R := by linarith only [hR_big]
  have hR1 : 1 ≤ R := by linarith only [hR_big]
  have hlogR_ge1 : 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR_pos]
    linarith only [Real.exp_one_lt_d9, hR_big]
  have hP2_ge : 100 * Q ≤ Real.exp (R / 4) := by
    rw [← hR5_eq_Q]; exact exp_quarter_ge_hundred_pow5 hR_big
  have hP2_4_le_H : Real.exp (R / 4) ^ 4 ≤ H := by
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (R / 4) = R by ring]
    exact (Real.exp_le_exp.mpr hR_le_logH).trans_eq (Real.exp_log hHpos)
  have hP2_ge1 : 1 ≤ Real.exp (R / 4) := Real.one_le_exp (by positivity)
  have hQ_ge2 : 2 ≤ Q := by
    rw [← hR5_eq_Q]
    have : (2 : ℝ) ^ 5 ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hR_big]) 5
    linarith only [this]
  have hP2_sq_le_H : Real.exp (R / 4) ^ 2 * (100 * Q) ≤ H := by
    have h1 : Real.exp (R / 4) ^ 2 * (100 * Q) ≤ Real.exp (R / 4) ^ 2 * Real.exp (R / 4) :=
      mul_le_mul_of_nonneg_left hP2_ge (by positivity)
    have h2 : Real.exp (R / 4) ^ 2 * Real.exp (R / 4) ≤ Real.exp (R / 4) ^ 4 := by
      have : Real.exp (R / 4) ^ 3 * 1 ≤ Real.exp (R / 4) ^ 3 * Real.exp (R / 4) :=
        mul_le_mul_of_nonneg_left hP2_ge1 (by positivity)
      linarith only [this, show Real.exp (R / 4) ^ 2 * Real.exp (R / 4) = Real.exp (R / 4) ^ 3 by ring,
        show Real.exp (R / 4) ^ 3 * Real.exp (R / 4) = Real.exp (R / 4) ^ 4 by ring]
    exact h1.trans (h2.trans hP2_4_le_H)
  let D := ⌊H⌋₊
  let N_X := ⌊X⌋₊
  have hD_le_H : (D : ℝ) ≤ H := Nat.floor_le hHpos.le
  have hH_le_2D : H ≤ 2 * (D : ℝ) := by
    have hD10 : (10 : ℝ) ≤ D := by exact_mod_cast (Nat.le_floor hH)
    linarith only [Nat.lt_floor_add_one H, hD10]
  have hNX_le_X : (N_X : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hD_le_X : (D : ℝ) ≤ X := hD_le_H.trans hHX
  have hHQ_ge1 : 1 ≤ H / Q := by
    rw [one_le_div hQ_pos]
    have hQ_le_P2 : Q ≤ Real.exp (R / 4) := by linarith only [hP2_ge, hQ_pos]
    have hP2_le_P24 : Real.exp (R / 4) ≤ Real.exp (R / 4) ^ 4 := by
      have := pow_le_pow_right₀ hP2_ge1 (by decide : 1 ≤ 4); simpa using this
    linarith only [hP2_4_le_H, hQ_le_P2, hP2_le_P24]
  have hNdir_pos : 0 < ⌊H / Q⌋₊ := Nat.floor_pos.mpr hHQ_ge1
  obtain ⟨a, ha_err, ha_den⟩ := Real.exists_rat_abs_sub_le_and_den_le α hNdir_pos
  have ha_den_le : (a.den : ℝ) ≤ H / Q :=
    (Nat.cast_le.mpr ha_den).trans (Nat.floor_le (by positivity))
  have ha_den_gt_Q : Q < (a.den : ℝ) := by
    by_contra hle
    push Not at hle
    have hmin := hminor a.den a.pos hle a.num
    rw [← Rat.cast_def a] at hmin
    have hden1 : (1 : ℝ) ≤ a.den := by exact_mod_cast a.pos
    have hlt1 : H / Q < ((⌊H / Q⌋₊ : ℝ) + 1) * (a.den : ℝ) := by
      have hfl := Nat.lt_floor_add_one (H / Q)
      nlinarith only [hfl, hden1]
    have hlt2 : 1 / (((⌊H / Q⌋₊ : ℝ) + 1) * (a.den : ℝ)) < Q / H := by
      rw [div_lt_div_iff₀ (by positivity) hHpos]
      have := (div_lt_iff₀ hQ_pos).mp hlt1
      linarith only [this]
    linarith only [hmin, ha_err, hlt2]
  have ha_sq : |α - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2 := by
    apply ha_err.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hden_le_n : (a.den : ℝ) ≤ (⌊H / Q⌋₊ : ℝ) + 1 := by
      have : (a.den : ℝ) ≤ ⌊H / Q⌋₊ := by exact_mod_cast ha_den
      linarith only [this]
    nlinarith only [mul_le_mul_of_nonneg_right hden_le_n (Nat.cast_nonneg (α := ℝ) a.den)]
  have ha_hi : (a.den : ℝ) ≤ 2 * (D : ℝ) / R ^ 5 := by
    rw [hR5_eq_Q]
    exact ha_den_le.trans (div_le_div_of_nonneg_right hH_le_2D hQ_pos.le)
  let w := ⌊Q⌋₊
  let z := ⌊Real.exp (R / 4)⌋₊
  let P := z.primesLE \ w.primesLE
  have hw2 : 2 ≤ w := Nat.le_floor hQ_ge2
  have hw_le_Q : (w : ℝ) ≤ Q := Nat.floor_le hQ_pos.le
  have hQ_le_2w : Q ≤ 2 * (w : ℝ) := by
    have hw2r : (2 : ℝ) ≤ w := by exact_mod_cast hw2
    linarith only [Nat.lt_floor_add_one Q, hw2r]
  have hz_le_P2 : (z : ℝ) ≤ Real.exp (R / 4) := Nat.floor_le (Real.exp_pos _).le
  have hwz : w ≤ z := Nat.floor_le_floor (by linarith only [hP2_ge, hQ_pos])
  have hz_pos : 0 < z := by omega
  have hzD : (z : ℝ) ≤ (D : ℝ) / R ^ 5 := by
    rw [hR5_eq_Q, le_div_iff₀ hQ_pos]
    have h1 : (z : ℝ) * Q ≤ Real.exp (R / 4) ^ 2 * (100 * Q) / 2 := by
      have hP2_le_sq : Real.exp (R / 4) ≤ Real.exp (R / 4) ^ 2 := by nlinarith only [hP2_ge1]
      have hmid : Real.exp (R / 4) * Q ≤ Real.exp (R / 4) ^ 2 * (50 * Q) := by
        nlinarith only [hP2_le_sq, hQ_pos]
      have hzQ : (z : ℝ) * Q ≤ Real.exp (R / 4) * Q := mul_le_mul_of_nonneg_right hz_le_P2 hQ_pos.le
      linarith only [hzQ, hmid]
    linarith only [h1, hP2_sq_le_H, hH_le_2D]
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hP_range : ∀ p ∈ P, R ^ 5 ≤ (p : ℝ) ∧ p ≤ z := by
    intro p hp
    obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
    have hlt : w < p := by
      by_contra hle; push Not at hle
      exact hpw (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hpz⟩)
    have hQ_lt : Q < (p : ℝ) := (Nat.lt_floor_add_one Q).trans_le (by exact_mod_cast hlt)
    exact ⟨hR5_eq_Q ▸ hQ_lt.le, Nat.le_of_mem_primesLE hpz⟩
  obtain ⟨c, hc, hdec⟩ := mult_decoupling f hfb hfm P N_X D (N_X + D) α hP_prime
    (fun _ _ => Nat.div_le_self ..)
  have hsupp (y : ℤ) (hy : X < (y : ℝ)) : twistedPrefix1 N_X c α y = 0 := by
    have hNX_lt : (N_X : ℝ) < (y : ℝ) := hNX_le_X.trans_lt hy
    have hn : ¬ y ≤ (N_X : ℤ) := by exact_mod_cast hNX_lt.not_ge
    simp [twistedPrefix1, hn]
  have hslice := primeWindow_minor_saving_mrt (N_X + D) D z hz_pos P α a ha_sq
    f (ramareWeightMult f P) (twistedPrefix1 N_X c α)
    (fun p hp => hfb p (hP_prime p hp).pos)
    (ramareWeightMult_norm f hfb P)
    (twistedPrefix1_norm c hc α)
    hR10 hXpos hD_le_X hsupp hP_range hz_le_P2 hzD
    (hR5_eq_Q ▸ ha_den_gt_Q.le) ha_hi
  have hslice_HX : ‖primeSlice1 (N_X + D) D P α f
      (ramareWeightMult f P) (twistedPrefix1 N_X c α)‖ ≤ 150 * H * X / R := by
    apply hslice.trans
    have : 150 * X * (D : ℝ) ≤ 150 * H * X := by
      nlinarith only [mul_le_mul_of_nonneg_left hD_le_H (by positivity : 0 ≤ 150 * X)]
    exact div_le_div_of_nonneg_right this hR_pos.le
  have hbad_cnt := bad_window_count1 P N_X D
  have hselb := selberg_window_upper_bound (N := N_X + D) hw2 hwz
  dsimp only at hselb
  have hlogw_le : Real.log (w : ℝ) ≤ 5 * Real.log R := by
    have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have h1 := Real.log_le_log hwpos hw_le_Q
    rw [← hR5_eq_Q, Real.log_pow] at h1
    simpa using h1
  have hlogz1_ge : R / 4 ≤ Real.log (z + 1 : ℕ) := by
    have h1 : Real.exp (R / 4) ≤ ((z + 1 : ℕ) : ℝ) := by
      push_cast; exact (Nat.lt_floor_add_one _).le
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_ratio : Real.log (w : ℝ) / Real.log (z + 1 : ℕ) ≤ 20 * (Real.log R / R) := by
    have hlogz_pos : 0 < Real.log (z + 1 : ℕ) := lt_of_lt_of_le (by positivity) hlogz1_ge
    rw [div_le_iff₀ hlogz_pos]
    have hmul := mul_le_mul_of_nonneg_left hlogz1_ge
      (by positivity : 0 ≤ 20 * (Real.log R / R))
    have heq : 20 * (Real.log R / R) * (R / 4) = 5 * Real.log R := by
      field_simp [hR_pos.ne']; ring
    linarith only [hmul, heq, hlogw_le]
  have hz2_le : (z : ℝ) ^ 2 ≤ X / R := by
    have hz2_le_P2 : (z : ℝ) ^ 2 ≤ Real.exp (R / 4) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_P2 2
    have hQ_ge_R : R ≤ 100 * Q := by
      rw [← hR5_eq_Q]
      have hR_le_R5 : R ≤ R ^ 5 := by
        have := pow_le_pow_right₀ hR1 (by decide : 1 ≤ 5); simpa using this
      linarith only [hR_le_R5, hR_pos]
    rw [le_div_iff₀ hR_pos]
    calc
      (z : ℝ) ^ 2 * R ≤ Real.exp (R / 4) ^ 2 * (100 * Q) :=
        mul_le_mul hz2_le_P2 hQ_ge_R hR_pos.le (by positivity)
      _ ≤ H := hP2_sq_le_H
      _ ≤ X := hHX
  have hsieve_err : (∑ v ∈ Icc 1 N_X, ∑ k ∈ Icc 1 D,
      if windowDivisors P (v + k) = ∅ then (1 : ℝ) else 0) ≤
      4801 * H * X * (Real.log R / R) := by
    have hNXD : ((N_X + D : ℕ) : ℝ) ≤ 2 * X := by
      push_cast; linarith only [hNX_le_X, hD_le_X]
    have hselb' : (((Icc 1 (N_X + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) ≤
        4801 * X * (Real.log R / R) := by
      have h1 : 120 * ((N_X + D : ℕ) : ℝ) * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) ≤
          120 * (2 * X) * (20 * (Real.log R / R)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNXD (by norm_num)) hlog_ratio
          (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ w by omega)))
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ z + 1 by omega)))) (by positivity)
      have h2 : (z : ℝ) ^ 2 ≤ X * (Real.log R / R) := by
        apply hz2_le.trans
        rw [show X / R = X * (1 / R) by ring]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogR_ge1 hR_pos.le) hXpos.le
      calc
        (((Icc 1 (N_X + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ)
          ≤ 120 * ((N_X + D : ℕ) : ℝ) * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) + (z : ℝ) ^ 2 := hselb
        _ ≤ 120 * (2 * X) * (20 * (Real.log R / R)) + X * (Real.log R / R) := add_le_add h1 h2
        _ = 4801 * X * (Real.log R / R) := by ring
    calc
      _ ≤ (D : ℝ) * (((Icc 1 (N_X + D)).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) := hbad_cnt
      _ ≤ H * (4801 * X * (Real.log R / R)) :=
          mul_le_mul hD_le_H hselb' (Nat.cast_nonneg _) hHpos.le
      _ = 4801 * H * X * (Real.log R / R) := by ring
  have hP_sub_Ioc : P ⊆ Ioc w z := by
    intro p hp
    obtain ⟨hpz, hpw⟩ := mem_sdiff.mp hp
    have hlt : w < p := by
      by_contra hle; push Not at hle
      exact hpw (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hpz⟩)
    exact mem_Ioc.mpr ⟨hlt, Nat.le_of_mem_primesLE hpz⟩
  have hsq_err : 2 * (∑ v ∈ Icc 1 N_X, ∑ k ∈ Icc 1 D,
      ((P.filter (fun p => p ^ 2 ∣ v + k)).card : ℝ)) ≤ 8 * H * X / R := by
    have hsq := square_divisor_window_bound1 P w z N_X D (by omega) hP_sub_Ioc
    have hND : (N_X : ℝ) + D ≤ 2 * X := by linarith only [hNX_le_X, hD_le_X]
    have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hinvw : 1 / (w : ℝ) ≤ 2 / R := by
      have hR_le_Q : R ≤ Q := by
        rw [← hR5_eq_Q]; have := pow_le_pow_right₀ hR1 (by decide : 1 ≤ 5); simpa using this
      rw [div_le_div_iff₀ hwpos hR_pos]
      linarith only [hQ_le_2w, hR_le_Q]
    calc
      2 * (∑ v ∈ Icc 1 N_X, ∑ k ∈ Icc 1 D, ((P.filter (fun p => p ^ 2 ∣ v + k)).card : ℝ))
        ≤ 2 * ((D : ℝ) * ((N_X : ℝ) + D) / w) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 2 * ((D : ℝ) * ((N_X : ℝ) + D)) * (1 / (w : ℝ)) := by ring
      _ ≤ 2 * (H * (2 * X)) * (2 / R) :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (mul_le_mul hD_le_H hND (by positivity) hHpos.le) (by norm_num))
            hinvw (by positivity) (by positivity)
      _ = 8 * H * X / R := by ring
  have herr_total : ∑ v ∈ Icc 1 N_X, ∑ k ∈ Icc 1 D, ramareErrorCost P (v + k) ≤
      4801 * H * X * (Real.log R / R) + 8 * H * X / R := by
    simp only [ramareErrorCost, sum_add_distrib, ← mul_sum]
    exact add_le_add hsieve_err hsq_err
  have h3X : 3 * X ≤ 3 * H * X / R := by
    have hR_le_H : R ≤ H := hR_le_logH.trans (by linarith only [Real.log_le_sub_one_of_pos hHpos])
    rw [le_div_iff₀ hR_pos]
    nlinarith only [mul_le_mul_of_nonneg_right hR_le_H hXpos.le]
  have h1R_le : H * X / R ≤ H * X * (Real.log R / R) := by
    rw [show H * X / R = H * X * (1 / R) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogR_ge1 hR_pos.le) (by positivity)
  have hbounds := (integral_F_bounds X H hH hHX f hfb α).2
  have hcomb := hbounds.trans (add_le_add_right (hdec.trans (add_le_add hslice_HX herr_total)) (3 * X))
  have hrew : 3 * H * X / R + (150 * H * X / R + (4801 * H * X * (Real.log R / R) + 8 * H * X / R)) =
      4801 * H * X * (Real.log R / R) + 161 * (H * X / R) := by ring
  linarith only [hcomb, h3X, hrew, mul_le_mul_of_nonneg_left h1R_le (by norm_num : (0 : ℝ) ≤ 161)]

private theorem mrt_minor_arc_core :
    ∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
      f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
      ∀ α : ℝ,
        let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
        (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ℤ, Q / H < |α - (a : ℝ) / (q : ℝ)|) →
        (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
            (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
          (0 : ℝ) X MeasureTheory.volume) ≤
          B * H * X * (Real.log (Real.log H) / Real.log H +
            1 / (Real.log X) ^ (1 / 700 : ℝ)) := by
  refine ⟨60000, by norm_num, ?_⟩
  intro X H hH hHX f _hf1 hfb hfm α Q hminor
  have hHpos : 0 < H := by linarith only [hH]
  have hXpos : 0 < X := lt_of_lt_of_le hHpos hHX
  have hlogH_gt2 : 2 < Real.log H := by
    rw [Real.lt_log_iff_exp_lt hHpos]
    have he1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he2]
    nlinarith only [he1, Real.exp_pos 1, hH]
  have hlogH_pos : 0 < Real.log H := by linarith only [hlogH_gt2]
  have hlogX_ge_logH : Real.log H ≤ Real.log X := Real.log_le_log hHpos hHX
  have hlogX_gt2 : 2 < Real.log X := lt_of_lt_of_le hlogH_gt2 hlogX_ge_logH
  have hlogX_pos : 0 < Real.log X := by linarith only [hlogX_gt2]
  have hloglogH_ge_half : (1 / 2 : ℝ) ≤ Real.log (Real.log H) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hlog2.trans (Real.log_le_log (by norm_num) hlogH_gt2.le)
  have hQ_pos : 0 < Q := lt_min (Real.rpow_pos_of_pos hlogX_pos _) (pow_pos hlogH_pos 5)
  let R : ℝ := Q ^ (1 / 5 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hQ_pos _
  have hR5_eq_Q : R ^ 5 = Q := by
    dsimp only [R]
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hQ_pos.le]
    norm_num
  have hR_le_logH : R ≤ Real.log H := by
    have h1 : Q ≤ (Real.log H) ^ 5 := min_le_right _ _
    have h2 := Real.rpow_le_rpow hQ_pos.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hlogH_pos.le] at h2
    norm_num at h2
    exact h2
  have hR_cases : R = (Real.log X) ^ (1 / 625 : ℝ) ∨ R = Real.log H := by
    rcases min_choice ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5) with h | h
    · left
      dsimp only [R, Q]
      rw [h, ← Real.rpow_mul hlogX_pos.le]
      norm_num
    · right
      dsimp only [R, Q]
      rw [h, ← Real.rpow_natCast _ 5, ← Real.rpow_mul hlogH_pos.le]
      norm_num
  let E_rhs : ℝ := Real.log (Real.log H) / Real.log H + 1 / (Real.log X) ^ (1 / 700 : ℝ)
  have hE1_nn : 0 ≤ Real.log (Real.log H) / Real.log H :=
    div_nonneg (by linarith only [hloglogH_ge_half]) hlogH_pos.le
  have hE2_nn : 0 ≤ 1 / (Real.log X) ^ (1 / 700 : ℝ) := by positivity
  by_cases hR_big : 10000 ≤ R
  · have hLHS_le_R := mrt_minor_arc_large_R X H hH hHX f hfb hfm α Q R
      hQ_pos hR_pos hR5_eq_Q hR_le_logH hR_big hminor
    have hlogR_E : Real.log R / R ≤ 10 * E_rhs := by
      rcases hR_cases with hRX | hRH
      · have hlog_rpow := Real.log_le_rpow_div hR_pos.le (by norm_num : (0 : ℝ) < 3 / 28)
        have hstep : Real.log R / R ≤ 10 * (1 / R ^ (25 / 28 : ℝ)) := by
          have h1 : Real.log R ≤ 10 * R ^ (3 / 28 : ℝ) := by
            have : R ^ (3 / 28 : ℝ) / (3 / 28 : ℝ) = (28 / 3 : ℝ) * R ^ (3 / 28 : ℝ) := by ring
            rw [this] at hlog_rpow
            have hnn : 0 ≤ R ^ (3 / 28 : ℝ) := by positivity
            linarith only [hlog_rpow, hnn]
          rw [div_le_iff₀ hR_pos]
          have hpow_add : R ^ (3 / 28 : ℝ) * R ^ (25 / 28 : ℝ) = R := by
            rw [← Real.rpow_add hR_pos]; norm_num
          have h2 : 10 * (1 / R ^ (25 / 28 : ℝ)) * R = 10 * R ^ (3 / 28 : ℝ) := by
            have hne : R ^ (25 / 28 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR_pos _).ne'
            field_simp [hne]
            linarith only [hpow_add]
          linarith only [h1, h2]
        have hR25 : R ^ (25 / 28 : ℝ) = (Real.log X) ^ (1 / 700 : ℝ) := by
          rw [hRX, ← Real.rpow_mul hlogX_pos.le]
          congr 1; norm_num
        rw [hR25] at hstep
        dsimp only [E_rhs]
        linarith only [hstep, hE1_nn]
      · rw [hRH]
        dsimp only [E_rhs]
        linarith only [hE1_nn, hE2_nn]
    calc
      _ ≤ 4962 * H * X * (Real.log R / R) := hLHS_le_R
      _ ≤ 4962 * H * X * (10 * E_rhs) := mul_le_mul_of_nonneg_left hlogR_E (by positivity)
      _ = 49620 * H * X * E_rhs := by ring
      _ ≤ 60000 * H * X * E_rhs :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hHpos, hXpos]) (add_nonneg hE1_nn hE2_nn)
  · push Not at hR_big
    have hE_ge : (1 / 20000 : ℝ) ≤ E_rhs := by
      rcases hR_cases with hRX | hRH
      · have hlogX_lt : (Real.log X) ^ (1 / 700 : ℝ) ≤ 10000 := by
          have h1 : (Real.log X) ^ (1 / 700 : ℝ) ≤ (Real.log X) ^ (1 / 625 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_gt2]) (by norm_num)
          linarith only [h1, hRX, hR_big]
        have hinv : (1 / 10000 : ℝ) ≤ 1 / (Real.log X) ^ (1 / 700 : ℝ) :=
          one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) hlogX_lt
        dsimp only [E_rhs]
        linarith only [hinv, hE1_nn]
      · have hinv : (1 / 20000 : ℝ) ≤ Real.log (Real.log H) / Real.log H := by
          rw [div_le_div_iff₀ (by norm_num) hlogH_pos]
          linarith only [hloglogH_ge_half, hRH, hR_big]
        dsimp only [E_rhs]
        linarith only [hinv, hE2_nn]
    have htriv := (integral_F_bounds X H hH hHX f hfb α).1
    calc
      _ ≤ 2 * H * X := htriv
      _ = 40000 * H * X * (1 / 20000 : ℝ) := by ring
      _ ≤ 40000 * H * X * E_rhs := mul_le_mul_of_nonneg_left hE_ge (by positivity)
      _ ≤ 60000 * H * X * E_rhs :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hHpos, hXpos]) (add_nonneg hE1_nn hE2_nn)

end MrtMinorArc

theorem Conjectures.Erdos.EpsMrtMinorArc : (letI := Classical.propDecidable;
∃ B : ℝ, 0 < B ∧ ∀ (X H : ℝ), 10 ≤ H → H ≤ X → ∀ f : ℕ → ℂ,
  f 1 = 1 → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) →
  (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a * b) = f a * f b) →
  ∀ α : ℝ,
    let Q : ℝ := min ((Real.log X) ^ (1 / 125 : ℝ)) ((Real.log H) ^ 5)
    (∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Q → ∀ a : ℤ, Q / H < |α - (a : ℝ) / (q : ℝ)|) →
    (intervalIntegral (fun x : ℝ => ‖Finset.sum (Finset.Icc (max 1 ⌈x⌉₊) ⌊x + H⌋₊)
        (fun n : ℕ => f n * Complex.exp (((2 * Real.pi * α * (n : ℤ) : ℝ) : ℂ) * Complex.I))‖)
      (0 : ℝ) X MeasureTheory.volume) ≤
      B * H * X * (Real.log (Real.log H) / Real.log H +
        1 / (Real.log X) ^ (1 / 700 : ℝ))) :=
  MrtMinorArc.mrt_minor_arc_core
