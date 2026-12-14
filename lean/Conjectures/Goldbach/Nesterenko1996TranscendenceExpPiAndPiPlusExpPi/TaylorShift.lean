import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.SiegelPoly

/-!
# Weighted Power-Series Norms, Integer Ramanujan Derivation `D12`, and Taylor Shift at `q₀ = exp(-2π)`

Provides:
1. Weighted `ℓ¹` norm `psNorm r f := ∑' n, |coeff n f| * r^n` on `PowerSeries ℤ`, submultiplicativity,
   and `psNorm r Pser/Qser/Rser ≤ 362880 / (1 - r)^7` for `0 ≤ r < 1`.
2. Integer Ramanujan derivation `D12` on `MvPolynomial (Fin 4) ℤ` satisfying
   `evalZ4 (D12 F) = 12 * thetaOp (evalZ4 F)`, `totalDegree (D12 F) ≤ totalDegree F + 1`, and
   `l1Norm (D12 F) ≤ 12 * F.totalDegree * l1Norm F`.
3. Elementary binomial-Fubini Taylor shift at `q0 = exp(-2π)` producing `k₀ < S = O(N log N)` such that
   `B_N := homog3 (evalX3Zero ((D12^[k₀]) A_N))` satisfies all hypotheses of
   `CriterionMain.nesterenko_transcendence_criterion`.
-/

namespace Nesterenko1996.Siegel

open MvPolynomial Nesterenko1996 Nesterenko1996.Criterion

section WeightedPowerSeriesNorm

/-- Recursive binomial-convolution sequence `convSeq k n` satisfying `∑' n, convSeq k n * r^n = (1 - r)^(-(k+1))`. -/
def convSeq : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => ∑ m ∈ Finset.range (n + 1), convSeq k m

lemma pow_succ_le_factorial_mul_convSeq (k : ℕ) :
    ∀ n : ℕ, (n + 1) ^ k ≤ k.factorial * convSeq k n := by
  induction k with
  | zero => intro n; simp [convSeq]
  | succ k ih =>
    intro n
    have hstep : (n + 1) ^ (k + 1) ≤ (k + 1) * ∑ m ∈ Finset.range (n + 1), (m + 1) ^ k := by
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, mul_add]
        have hdiff : (n + 1 + 1) ^ (k + 1) ≤ (n + 1) ^ (k + 1) + (k + 1) * (n + 1 + 1) ^ k := by
          have hgeom : ∀ a b : ℕ, b ≤ a → a ^ (k + 1) ≤ b ^ (k + 1) + (k + 1) * (a - b) * a ^ k := by
            intro a b hba
            have hident : a ^ (k + 1) - b ^ (k + 1) =
                (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) := by
              zify [hba, Nat.pow_le_pow_left hba (k + 1)]
              have := geom_sum₂_mul (a : ℤ) (b : ℤ) (k + 1)
              have hcomm : ∑ i ∈ Finset.range (k + 1), (a : ℤ) ^ i * (b : ℤ) ^ (k - i) =
                  ∑ i ∈ Finset.range (k + 1), (a : ℤ) ^ i * (b : ℤ) ^ (k + 1 - 1 - i) := by rfl
              rw [hcomm]; linarith
            have hsum_le : ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i) ≤ (k + 1) * a ^ k := by
              calc ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
                  ≤ ∑ i ∈ Finset.range (k + 1), a ^ k := Finset.sum_le_sum fun i hi => by
                      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                      calc a ^ i * b ^ (k - i) ≤ a ^ i * a ^ (k - i) :=
                            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba _)
                        _ = a ^ (i + (k - i)) := (pow_add a i (k - i)).symm
                        _ = a ^ k := by congr 1; omega
                _ = (k + 1) * a ^ k := by simp
            have hle : a ^ (k + 1) - b ^ (k + 1) ≤ (k + 1) * (a - b) * a ^ k := by
              rw [hident]
              calc (a - b) * ∑ i ∈ Finset.range (k + 1), a ^ i * b ^ (k - i)
                  ≤ (a - b) * ((k + 1) * a ^ k) := Nat.mul_le_mul_left _ hsum_le
                _ = (k + 1) * (a - b) * a ^ k := by ring
            have hpow : b ^ (k + 1) ≤ a ^ (k + 1) := Nat.pow_le_pow_left hba (k + 1)
            omega
          have h1 := hgeom (n + 1 + 1) (n + 1) (by omega)
          have hsub : n + 1 + 1 - (n + 1) = 1 := by omega
          rw [hsub, mul_one] at h1
          exact h1
        omega
    calc (n + 1) ^ (k + 1)
        ≤ (k + 1) * ∑ m ∈ Finset.range (n + 1), (m + 1) ^ k := hstep
      _ ≤ (k + 1) * ∑ m ∈ Finset.range (n + 1), (k.factorial * convSeq k m) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun m _ => ih m)
      _ = (k + 1) * k.factorial * ∑ m ∈ Finset.range (n + 1), convSeq k m := by
          rw [← Finset.mul_sum]; ring
      _ = (k + 1).factorial * convSeq (k + 1) n := by rw [Nat.factorial_succ]; rfl

lemma hasSum_convSeq (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => (convSeq k n : ℝ) * r ^ n) ((1 - r)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simpa [convSeq] using hasSum_geometric_of_lt_one hr0 hr1
  | succ k ih =>
    have h0 : HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
    have h0n : Summable fun n : ℕ => ‖r ^ n‖ :=
      h0.summable.congr fun n => (Real.norm_of_nonneg (pow_nonneg hr0 n)).symm
    have hkn : Summable fun n : ℕ => ‖(convSeq k n : ℝ) * r ^ n‖ :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
    have hconv := summable_sum_mul_antidiagonal_of_summable_norm' h0n h0.summable hkn ih.summable
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h0n hkn
    rw [h0.tsum_eq, ih.tsum_eq, ← pow_succ'] at htsum
    have hhs : HasSum (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, r ^ p.1 * ((convSeq k p.2 : ℝ) * r ^ p.2))
        ((1 - r)⁻¹ ^ (k + 2)) := htsum ▸ hconv.hasSum
    refine hhs.congr_fun fun n => ?_
    have hsum_eq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, r ^ p.1 * ((convSeq k p.2 : ℝ) * r ^ p.2) =
        (∑ m ∈ Finset.range (n + 1), (convSeq k m : ℝ)) * r ^ n := by
      have hbij : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, r ^ p.1 * ((convSeq k p.2 : ℝ) * r ^ p.2) =
          ∑ m ∈ Finset.range (n + 1), r ^ (n - m) * ((convSeq k m : ℝ) * r ^ m) := by
        symm
        refine Finset.sum_bij (fun m _ => (n - m, m)) ?_ ?_ ?_ ?_
        · intro m hm
          have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
        · intro m₁ _ m₂ _ h
          exact (Prod.mk.inj h).2
        · intro p hp
          have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          refine ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
        · intro _ _; rfl
      rw [hbij, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow : r ^ (n - m) * r ^ m = r ^ n := by rw [← pow_add]; congr 1; omega
      calc r ^ (n - m) * ((convSeq k m : ℝ) * r ^ m)
          = (convSeq k m : ℝ) * (r ^ (n - m) * r ^ m) := by ring
        _ = (convSeq k m : ℝ) * r ^ n := by rw [hpow]
    rw [hsum_eq]; simp [convSeq, Nat.cast_sum]

lemma tsum_succ_pow_mul_geom_le (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ k) * r ^ n ≤ (k.factorial : ℝ) * (1 - r)⁻¹ ^ (k + 1) := by
  have hs1 := summable_succ_pow_mul_geom k hr0 hr1
  have hs2 := (hasSum_convSeq k hr0 hr1).mul_left (k.factorial : ℝ)
  rw [← hs2.tsum_eq]
  refine hs1.tsum_le_tsum (fun n => ?_) hs2.summable
  have hnat : ((n + 1 : ℝ) ^ k) ≤ (k.factorial : ℝ) * (convSeq k n : ℝ) := by
    exact_mod_cast pow_succ_le_factorial_mul_convSeq k n
  calc ((n + 1 : ℝ) ^ k) * r ^ n
      ≤ ((k.factorial : ℝ) * (convSeq k n : ℝ)) * r ^ n := mul_le_mul_of_nonneg_right hnat (pow_nonneg hr0 n)
    _ = (k.factorial : ℝ) * ((convSeq k n : ℝ) * r ^ n) := by ring

/-- Weighted `ℓ¹` norm of an integer power series at radius `r ≥ 0`. -/
noncomputable def psNorm (r : ℝ) (f : PowerSeries ℤ) : ℝ :=
  ∑' n : ℕ, |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n

/-- Summability predicate for `psNorm r f`. -/
def PSNormSummable (r : ℝ) (f : PowerSeries ℤ) : Prop :=
  Summable fun n : ℕ => |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n

lemma psNorm_nonneg {r : ℝ} (hr0 : 0 ≤ r) (f : PowerSeries ℤ) : 0 ≤ psNorm r f :=
  tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)

lemma psNorm_mul_le {r : ℝ} (hr0 : 0 ≤ r) {f g : PowerSeries ℤ}
    (hf : PSNormSummable r f) (hg : PSNormSummable r g) :
    PSNormSummable r (f * g) ∧ psNorm r (f * g) ≤ psNorm r f * psNorm r g := by
  have hfn : Summable fun n => ‖|((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n‖ :=
    hf.congr fun n => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))).symm
  have hgn : Summable fun n => ‖|((PowerSeries.coeff n g : ℤ) : ℝ)| * r ^ n‖ :=
    hg.congr fun n => (Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))).symm
  have hconv := summable_sum_mul_antidiagonal_of_summable_norm' hfn hf hgn hg
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  have hle_pt : ∀ n : ℕ, |((PowerSeries.coeff n (f * g) : ℤ) : ℝ)| * r ^ n ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (|((PowerSeries.coeff p.1 f : ℤ) : ℝ)| * r ^ p.1) *
        (|((PowerSeries.coeff p.2 g : ℤ) : ℝ)| * r ^ p.2) := fun n => by
    rw [PowerSeries.coeff_mul, Int.cast_sum]
    have h1 : |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g : ℤ) : ℝ)| ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |((PowerSeries.coeff p.1 f : ℤ) : ℝ)| * |((PowerSeries.coeff p.2 g : ℤ) : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Int.cast_mul, abs_mul]
    calc |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g : ℤ) : ℝ)| * r ^ n
        ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, |((PowerSeries.coeff p.1 f : ℤ) : ℝ)| * |((PowerSeries.coeff p.2 g : ℤ) : ℝ)|) * r ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (|((PowerSeries.coeff p.1 f : ℤ) : ℝ)| * r ^ p.1) *
            (|((PowerSeries.coeff p.2 g : ℤ) : ℝ)| * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring
  have hfg : PSNormSummable r (f * g) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)) hle_pt hconv
  refine ⟨hfg, ?_⟩
  dsimp only [psNorm]
  rw [htsum]
  exact hfg.tsum_le_tsum hle_pt hconv

lemma psNorm_PQR_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (PSNormSummable r Pser ∧ psNorm r Pser ≤ 362880 * (1 - r)⁻¹ ^ 7) ∧
    (PSNormSummable r Qser ∧ psNorm r Qser ≤ 362880 * (1 - r)⁻¹ ^ 7) ∧
    (PSNormSummable r Rser ∧ psNorm r Rser ≤ 362880 * (1 - r)⁻¹ ^ 7) := by
  have hgen : ∀ f : PowerSeries ℤ, (∀ n, |PowerSeries.coeff n f| ≤ (504 * (n + 1) ^ 6 : ℤ)) →
      PSNormSummable r f ∧ psNorm r f ≤ 362880 * (1 - r)⁻¹ ^ 7 := fun f hf => by
    have hdom := (summable_succ_pow_mul_geom 6 hr0 hr1).mul_left (504 : ℝ)
    have hpt : ∀ n : ℕ, |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n ≤ 504 * (((n + 1 : ℝ) ^ 6) * r ^ n) := fun n => by
      have h1 : |((PowerSeries.coeff n f : ℤ) : ℝ)| ≤ 504 * ((n + 1 : ℝ) ^ 6) := by
        rw [← Int.cast_abs]; exact_mod_cast hf n
      calc |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n
          ≤ (504 * ((n + 1 : ℝ) ^ 6)) * r ^ n := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)
        _ = 504 * (((n + 1 : ℝ) ^ 6) * r ^ n) := by ring
    have hs : PSNormSummable r f :=
      Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)) hpt hdom
    refine ⟨hs, ?_⟩
    calc psNorm r f ≤ ∑' n : ℕ, 504 * (((n + 1 : ℝ) ^ 6) * r ^ n) := hs.tsum_le_tsum hpt hdom
      _ = 504 * ∑' n : ℕ, ((n + 1 : ℝ) ^ 6) * r ^ n := tsum_mul_left
      _ ≤ 504 * ((Nat.factorial 6 : ℝ) * (1 - r)⁻¹ ^ 7) :=
          mul_le_mul_of_nonneg_left (tsum_succ_pow_mul_geom_le 6 hr0 hr1) (by norm_num)
      _ = 362880 * (1 - r)⁻¹ ^ 7 := by
          rw [show (Nat.factorial 6 : ℝ) = 720 by norm_num [Nat.factorial]]; ring
  exact ⟨hgen Pser (fun n => (abs_coeff_PQR_le n).1),
    hgen Qser (fun n => (abs_coeff_PQR_le n).2.1),
    hgen Rser (fun n => (abs_coeff_PQR_le n).2.2)⟩

lemma psNorm_add_le {r : ℝ} (hr0 : 0 ≤ r) {f g : PowerSeries ℤ}
    (hf : PSNormSummable r f) (hg : PSNormSummable r g) :
    PSNormSummable r (f + g) ∧ psNorm r (f + g) ≤ psNorm r f + psNorm r g := by
  have hpt : ∀ n : ℕ, |((PowerSeries.coeff n (f + g) : ℤ) : ℝ)| * r ^ n ≤
      |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n + |((PowerSeries.coeff n g : ℤ) : ℝ)| * r ^ n := fun n => by
    rw [map_add, Int.cast_add]
    have h1 := abs_add_le ((PowerSeries.coeff n f : ℤ) : ℝ) ((PowerSeries.coeff n g : ℤ) : ℝ)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 n)
    linarith
  have hs : PSNormSummable r (f + g) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)) hpt (hf.add hg)
  refine ⟨hs, ?_⟩
  dsimp only [psNorm]
  rw [← hf.tsum_add hg]
  exact hs.tsum_le_tsum hpt (hf.add hg)

lemma psNorm_C_mul {r : ℝ} (_hr0 : 0 ≤ r) (c : ℤ) {f : PowerSeries ℤ} (hf : PSNormSummable r f) :
    PSNormSummable r (PowerSeries.C c * f) ∧ psNorm r (PowerSeries.C c * f) = |(c : ℝ)| * psNorm r f := by
  have heq : (fun n : ℕ => |((PowerSeries.coeff n (PowerSeries.C c * f) : ℤ) : ℝ)| * r ^ n) =
      fun n : ℕ => |(c : ℝ)| * (|((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n) := by
    funext n
    rw [PowerSeries.coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  refine ⟨?_, ?_⟩
  · dsimp only [PSNormSummable]; rw [heq]; exact hf.mul_left _
  · dsimp only [psNorm]; rw [heq, tsum_mul_left]

lemma psNorm_X_pow {r : ℝ} (_hr0 : 0 ≤ r) (a : ℕ) :
    PSNormSummable r ((PowerSeries.X : PowerSeries ℤ) ^ a) ∧
    psNorm r ((PowerSeries.X : PowerSeries ℤ) ^ a) = r ^ a := by
  have heq : (fun n : ℕ => |((PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℤ) ^ a) : ℤ) : ℝ)| * r ^ n) =
      fun n : ℕ => if n = a then r ^ a else 0 := by
    funext n
    rw [PowerSeries.coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · simp
  refine ⟨?_, ?_⟩
  · dsimp only [PSNormSummable]; rw [heq]; exact (hasSum_ite_eq a (r ^ a)).summable
  · dsimp only [psNorm]; rw [heq, tsum_ite_eq]

lemma psNorm_pow_le {r : ℝ} (hr0 : 0 ≤ r) {f : PowerSeries ℤ} (hf : PSNormSummable r f) (k : ℕ) :
    PSNormSummable r (f ^ k) ∧ psNorm r (f ^ k) ≤ (psNorm r f) ^ k := by
  induction k with
  | zero =>
    obtain ⟨hs, heq⟩ := psNorm_X_pow hr0 0
    rw [pow_zero] at hs heq
    rw [pow_zero, pow_zero]
    exact ⟨hs, heq.le⟩
  | succ k ih =>
    rw [pow_succ, pow_succ]
    obtain ⟨hs, hle⟩ := psNorm_mul_le hr0 ih.1 hf
    exact ⟨hs, hle.trans (mul_le_mul_of_nonneg_right ih.2 (psNorm_nonneg hr0 f))⟩

/-- Weighted `ℓ¹` norm bound for `evalZ4 A` when every monomial `e ∈ A.support` has `e i ≤ N`. -/
lemma psNorm_evalZ4_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ}
    {A : MvPolynomial (Fin 4) ℤ} (hA : ∀ e ∈ A.support, ∀ i : Fin 4, e i ≤ N) :
    PSNormSummable r (evalZ4 A) ∧
    psNorm r (evalZ4 A) ≤ l1Norm (A.map (Int.castRingHom ℂ)) * (362880 * (1 - r)⁻¹ ^ 7) ^ (3 * N) := by
  set U : ℝ := 362880 * (1 - r)⁻¹ ^ 7
  have h1r : 1 ≤ (1 - r)⁻¹ := one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have hU1 : 1 ≤ U := by dsimp only [U]; have : 1 ≤ (1 - r)⁻¹ ^ 7 := one_le_pow₀ h1r; linarith
  obtain ⟨⟨hPs, hP⟩, ⟨hQs, hQ⟩, ⟨hRs, hR⟩⟩ := psNorm_PQR_le hr0 hr1
  have hmon : ∀ e ∈ A.support,
      PSNormSummable r (evalZ4 (MvPolynomial.monomial e (A.coeff e))) ∧
      psNorm r (evalZ4 (MvPolynomial.monomial e (A.coeff e))) ≤ ‖(A.coeff e : ℂ)‖ * U ^ (3 * N) := by
    intro e he
    rw [evalZ4, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    obtain ⟨hs0, h0⟩ := psNorm_X_pow hr0 (e 0)
    obtain ⟨hs1, h1⟩ := psNorm_pow_le hr0 hPs (e 1)
    obtain ⟨hs2, h2⟩ := psNorm_pow_le hr0 hQs (e 2)
    obtain ⟨hs3, h3⟩ := psNorm_pow_le hr0 hRs (e 3)
    obtain ⟨hs01, h01⟩ := psNorm_mul_le hr0 hs0 hs1
    obtain ⟨hs012, h012⟩ := psNorm_mul_le hr0 hs01 hs2
    obtain ⟨hs0123, h0123⟩ := psNorm_mul_le hr0 hs012 hs3
    obtain ⟨hC, hCeq⟩ := psNorm_C_mul hr0 (A.coeff e) hs0123
    refine ⟨hC, ?_⟩
    rw [hCeq, Complex.norm_intCast]
    have hr_le1 : r ^ e 0 ≤ 1 := pow_le_one₀ hr0 hr1.le
    have h1' : psNorm r (Pser ^ e 1) ≤ U ^ e 1 := h1.trans (pow_le_pow_left₀ (psNorm_nonneg hr0 _) hP _)
    have h2' : psNorm r (Qser ^ e 2) ≤ U ^ e 2 := h2.trans (pow_le_pow_left₀ (psNorm_nonneg hr0 _) hQ _)
    have h3' : psNorm r (Rser ^ e 3) ≤ U ^ e 3 := h3.trans (pow_le_pow_left₀ (psNorm_nonneg hr0 _) hR _)
    have hprod_le : psNorm r (PowerSeries.X ^ e 0 * Pser ^ e 1 * Qser ^ e 2 * Rser ^ e 3) ≤ U ^ (3 * N) := by
      have hA1 : psNorm r (PowerSeries.X ^ e 0 * Pser ^ e 1) ≤ U ^ e 1 := by
        refine h01.trans ?_; rw [h0]; exact (mul_le_mul hr_le1 h1' (psNorm_nonneg hr0 _) zero_le_one).trans (by rw [one_mul])
      have hA2 : psNorm r (PowerSeries.X ^ e 0 * Pser ^ e 1 * Qser ^ e 2) ≤ U ^ (e 1 + e 2) := by
        refine h012.trans ?_; rw [pow_add]
        exact mul_le_mul hA1 h2' (psNorm_nonneg hr0 _) (by positivity)
      have hA3 : psNorm r (PowerSeries.X ^ e 0 * Pser ^ e 1 * Qser ^ e 2 * Rser ^ e 3) ≤ U ^ (e 1 + e 2 + e 3) := by
        refine h0123.trans ?_; rw [pow_add]
        exact mul_le_mul hA2 h3' (psNorm_nonneg hr0 _) (by positivity)
      have hdeg : e 1 + e 2 + e 3 ≤ 3 * N := by
        have := hA e he 1; have := hA e he 2; have := hA e he 3; omega
      exact hA3.trans (pow_le_pow_right₀ hU1 hdeg)
    exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
  have hsum : ∀ s : Finset (Fin 4 →₀ ℕ), (∀ e ∈ s, e ∈ A.support) →
      PSNormSummable r (∑ e ∈ s, evalZ4 (MvPolynomial.monomial e (A.coeff e))) ∧
      psNorm r (∑ e ∈ s, evalZ4 (MvPolynomial.monomial e (A.coeff e))) ≤
        ∑ e ∈ s, ‖(A.coeff e : ℂ)‖ * U ^ (3 * N) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty]
      refine ⟨by dsimp only [PSNormSummable]; simp, ?_⟩
      dsimp only [psNorm]; simp
    | @insert e s he ih =>
      intro hs
      rw [Finset.sum_insert he, Finset.sum_insert he]
      obtain ⟨hs1, hle1⟩ := hmon e (hs e (Finset.mem_insert_self e s))
      obtain ⟨hs2, hle2⟩ := ih (fun e' he' => hs e' (Finset.mem_insert_of_mem he'))
      obtain ⟨hsa, hlea⟩ := psNorm_add_le hr0 hs1 hs2
      exact ⟨hsa, hlea.trans (add_le_add hle1 hle2)⟩
  obtain ⟨hs_tot, hle_tot⟩ := hsum A.support (fun _ h => h)
  have hA_eq : evalZ4 A = ∑ e ∈ A.support, evalZ4 (MvPolynomial.monomial e (A.coeff e)) := by
    conv_lhs => rw [A.as_sum]
    rw [map_sum]
  rw [hA_eq]
  refine ⟨hs_tot, hle_tot.trans ?_⟩
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hsupp_eq : (A.map (Int.castRingHom ℂ)).support = A.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  dsimp only [l1Norm]; rw [hsupp_eq]
  refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
  rw [MvPolynomial.coeff_map]; rfl

end WeightedPowerSeriesNorm

section IntegerDerivationD12

/-- Integer Ramanujan derivation `D12` on `ℤ[X₀, X₁, X₂, X₃]` satisfying `evalZ4 (D12 F) = 12 * thetaOp (evalZ4 F)`. -/
noncomputable def D12 : Derivation ℤ (MvPolynomial (Fin 4) ℤ) (MvPolynomial (Fin 4) ℤ) :=
  MvPolynomial.mkDerivation ℤ
    ![12 * MvPolynomial.X 0,
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2,
      4 * (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3),
      6 * (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2)]

lemma D12_X0 : D12 (MvPolynomial.X 0) = 12 * MvPolynomial.X 0 := by simp [D12]
lemma D12_X1 : D12 (MvPolynomial.X 1) = MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 := by simp [D12]
lemma D12_X2 : D12 (MvPolynomial.X 2) = 4 * (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 3) := by simp [D12]
lemma D12_X3 : D12 (MvPolynomial.X 3) = 6 * (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 2 ^ 2) := by simp [D12]

lemma evalZ4_D12 (F : MvPolynomial (Fin 4) ℤ) :
    evalZ4 (D12 F) = 12 * thetaOp (evalZ4 F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have h0 : D12 (MvPolynomial.C a) = 0 := by
      change D12 (algebraMap ℤ (MvPolynomial (Fin 4) ℤ) a) = 0
      exact Derivation.map_algebraMap D12 a
    rw [h0, map_zero, evalZ4, MvPolynomial.eval₂Hom_C, thetaOp_C, mul_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, thetaOp_add, mul_add, hp, hq]
  | mul_X p i hp =>
    have hXi : evalZ4 (D12 (MvPolynomial.X i)) = 12 * thetaOp (evalZ4 (MvPolynomial.X i)) := by
      have h0 : evalZ4 (MvPolynomial.X 0) = PowerSeries.X := by simp [evalZ4]
      have h1 : evalZ4 (MvPolynomial.X 1) = Pser := by simp [evalZ4]
      have h2 : evalZ4 (MvPolynomial.X 2) = Qser := by simp [evalZ4]
      have h3 : evalZ4 (MvPolynomial.X 3) = Rser := by simp [evalZ4]
      fin_cases i
      · change evalZ4 (D12 (MvPolynomial.X 0)) = 12 * thetaOp (evalZ4 (MvPolynomial.X 0))
        rw [D12_X0, map_mul, map_ofNat, h0, thetaOp_X]
      · change evalZ4 (D12 (MvPolynomial.X 1)) = 12 * thetaOp (evalZ4 (MvPolynomial.X 1))
        rw [D12_X1, map_sub, map_pow, h1, h2, ← ramanujan_ode_Pser]
      · change evalZ4 (D12 (MvPolynomial.X 2)) = 12 * thetaOp (evalZ4 (MvPolynomial.X 2))
        rw [D12_X2, map_mul, map_ofNat, map_sub, map_mul, h1, h2, h3, ← ramanujan_ode_Qser]; ring
      · change evalZ4 (D12 (MvPolynomial.X 3)) = 12 * thetaOp (evalZ4 (MvPolynomial.X 3))
        rw [D12_X3, map_mul, map_ofNat, map_sub, map_mul, map_pow, h1, h2, h3, ← ramanujan_ode_Rser]; ring
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      thetaOp_mul, hp, hXi]
    ring

lemma evalZ4_D12_iterate (F : MvPolynomial (Fin 4) ℤ) (k : ℕ) :
    evalZ4 ((D12^[k]) F) = 12 ^ k * (thetaOp^[k]) (evalZ4 F) := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (D12 F), evalZ4_D12]
    have h12 : ∀ (m : ℕ) (f : PowerSeries ℤ), (thetaOp^[m]) (12 * f) = 12 * (thetaOp^[m]) f := by
      intro m
      induction m with
      | zero => intro f; rfl
      | succ m ihm =>
        intro f
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm f]
        ext n; simp [thetaOp]; ring
    rw [h12 k, Function.iterate_succ_apply, pow_succ]; ring

lemma coeff_thetaOp_iterate (f : PowerSeries ℤ) (k n : ℕ) :
    PowerSeries.coeff n ((thetaOp^[k]) f) = (n : ℤ) ^ k * PowerSeries.coeff n f := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (thetaOp f)]
    simp only [thetaOp, PowerSeries.coeff_mk]
    rw [pow_succ]; ring

lemma totalDegree_C_mul_le' (c : ℤ) (p : MvPolynomial (Fin 4) ℤ) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])

lemma totalDegree_D12_X (i : Fin 4) : (D12 (MvPolynomial.X i)).totalDegree ≤ 2 := by
  fin_cases i
  · change (D12 (MvPolynomial.X 0)).totalDegree ≤ 2
    rw [D12_X0, show (12 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 12 from rfl]
    exact (totalDegree_C_mul_le' _ _).trans (by rw [MvPolynomial.totalDegree_X]; norm_num)
  · change (D12 (MvPolynomial.X 1)).totalDegree ≤ 2
    rw [D12_X1]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X])
    · rw [MvPolynomial.totalDegree_X]; norm_num
  · change (D12 (MvPolynomial.X 2)).totalDegree ≤ 2
    rw [D12_X2, show (4 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 4 from rfl]
    refine (totalDegree_C_mul_le' _ _).trans ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
    · rw [MvPolynomial.totalDegree_X]; norm_num
  · change (D12 (MvPolynomial.X 3)).totalDegree ≤ 2
    rw [D12_X3, show (6 : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C 6 from rfl]
    refine (totalDegree_C_mul_le' _ _).trans ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X])

lemma l1Norm_D12_X (i : Fin 4) : l1Norm ((D12 (MvPolynomial.X i)).map (Int.castRingHom ℂ)) ≤ 12 := by
  have hX : ∀ k : Fin 4, l1Norm (MvPolynomial.X k : MvPolynomial (Fin 4) ℂ) = 1 := fun k => by
    rw [MvPolynomial.X, l1Norm_monomial, norm_one]
  have hX2 : ∀ j k : Fin 4, l1Norm ((MvPolynomial.X j : MvPolynomial (Fin 4) ℂ) * MvPolynomial.X k) ≤ 1 := fun j k => by
    exact (l1Norm_mul_le _ _).trans (by rw [hX, hX, mul_one])
  fin_cases i
  · change l1Norm ((D12 (MvPolynomial.X 0)).map (Int.castRingHom ℂ)) ≤ 12
    rw [D12_X0, map_mul, map_ofNat, MvPolynomial.map_X,
      show (12 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C 12 from rfl,
      l1Norm_C_mul, hX, mul_one]; norm_num
  · change l1Norm ((D12 (MvPolynomial.X 1)).map (Int.castRingHom ℂ)) ≤ 12
    rw [D12_X1, map_sub, map_pow, MvPolynomial.map_X, MvPolynomial.map_X, pow_two]
    exact (l1Norm_sub_le _ _).trans (by linarith [hX2 1 1, hX 2])
  · change l1Norm ((D12 (MvPolynomial.X 2)).map (Int.castRingHom ℂ)) ≤ 12
    rw [D12_X2, map_mul, map_ofNat, map_sub, map_mul, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X,
      show (4 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C 4 from rfl, l1Norm_C_mul]
    have h1 : l1Norm ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) * MvPolynomial.X 2 - MvPolynomial.X 3) ≤ 2 :=
      (l1Norm_sub_le _ _).trans (by linarith [hX2 1 2, hX 3])
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]; linarith
  · change l1Norm ((D12 (MvPolynomial.X 3)).map (Int.castRingHom ℂ)) ≤ 12
    rw [D12_X3, map_mul, map_ofNat, map_sub, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_X, MvPolynomial.map_X,
      pow_two, show (6 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.C 6 from rfl, l1Norm_C_mul]
    have h1 : l1Norm ((MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) * MvPolynomial.X 3 - MvPolynomial.X 2 * MvPolynomial.X 2) ≤ 2 :=
      (l1Norm_sub_le _ _).trans (by linarith [hX2 1 3, hX2 2 2])
    have : ‖(6 : ℂ)‖ = 6 := by norm_num
    rw [this]; linarith

lemma totalDegree_D12_le (F : MvPolynomial (Fin 4) ℤ) : (D12 F).totalDegree ≤ F.totalDegree + 1 := by
  have hpow : ∀ (i : Fin 4) (k : ℕ), (D12 (MvPolynomial.X i ^ k)).totalDegree ≤ k + 1 := fun i k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (MvPolynomial.X i ^ k : MvPolynomial (Fin 4) ℤ).totalDegree ≤ k :=
          (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)
        have h2 := totalDegree_D12_X i; omega
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_X]; omega
  have hmon : ∀ e : Fin 4 →₀ ℕ,
      (D12 (MvPolynomial.monomial e (F.coeff e))).totalDegree ≤ (∑ i : Fin 4, e i) + 1 := fun e => by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    have hC : D12 (MvPolynomial.C (F.coeff e)) = 0 := Derivation.map_algebraMap D12 (F.coeff e)
    rw [Derivation.leibniz, hC, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    refine (totalDegree_C_mul_le' _ _).trans ?_
    have hXpow : ∀ (i : Fin 4) (k : ℕ), (MvPolynomial.X i ^ k : MvPolynomial (Fin 4) ℤ).totalDegree ≤ k := fun i k =>
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; simp)
    have hmul : ∀ (p q : MvPolynomial (Fin 4) ℤ) (a b : ℕ),
        p.totalDegree ≤ a → q.totalDegree ≤ b →
        (D12 p).totalDegree ≤ a + 1 → (D12 q).totalDegree ≤ b + 1 →
        (D12 (p * q)).totalDegree ≤ a + b + 1 := fun p q a b hp hq hDp hDq => by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · refine (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have h23 : (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3 : MvPolynomial (Fin 4) ℤ).totalDegree ≤ e 2 + e 3 :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hXpow 2 _) (hXpow 3 _))
    have hD23 : (D12 (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3)).totalDegree ≤ e 2 + e 3 + 1 :=
      hmul _ _ _ _ (hXpow 2 _) (hXpow 3 _) (hpow 2 _) (hpow 3 _)
    have h123 : (MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3) : MvPolynomial (Fin 4) ℤ).totalDegree ≤ e 1 + (e 2 + e 3) :=
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hXpow 1 _) h23)
    have hD123 : (D12 (MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3))).totalDegree ≤ e 1 + (e 2 + e 3) + 1 :=
      hmul _ _ _ _ (hXpow 1 _) h23 (hpow 1 _) hD23
    have hD0123 := hmul _ _ (e 0) (e 1 + (e 2 + e 3)) (hXpow 0 (e 0)) h123 (hpow 0 (e 0)) hD123
    rw [Fin.sum_univ_four]
    simpa [mul_assoc, add_assoc] using hD0123
  have hsum_td : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 4) ℤ) (B : ℕ),
      (∀ e ∈ s, (g e).totalDegree ≤ B) → (∑ e ∈ s, g e).totalDegree ≤ B := fun s g B => by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert e s he ih =>
      intro h
      rw [Finset.sum_insert he]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (h e (Finset.mem_insert_self e s))
        (ih fun e' he' => h e' (Finset.mem_insert_of_mem he')))
  conv_lhs => rw [F.as_sum, map_sum]
  refine hsum_td F.support _ (F.totalDegree + 1) fun e he => ?_
  have hle : ∑ i : Fin 4, e i ≤ F.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  exact (hmon e).trans (by omega)

lemma totalDegree_D12_iterate_le (F : MvPolynomial (Fin 4) ℤ) (k : ℕ) :
    ((D12^[k]) F).totalDegree ≤ F.totalDegree + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (totalDegree_D12_le _).trans (by omega)

lemma l1Norm_D12_le (F : MvPolynomial (Fin 4) ℤ) :
    l1Norm ((D12 F).map (Int.castRingHom ℂ)) ≤
      12 * (F.totalDegree : ℝ) * l1Norm (F.map (Int.castRingHom ℂ)) := by
  have hX : ∀ i : Fin 4, l1Norm ((MvPolynomial.X i : MvPolynomial (Fin 4) ℤ).map (Int.castRingHom ℂ)) = 1 := fun i => by
    rw [MvPolynomial.map_X, MvPolynomial.X, l1Norm_monomial, norm_one]
  have hXpow : ∀ (i : Fin 4) (k : ℕ),
      l1Norm (((MvPolynomial.X i : MvPolynomial (Fin 4) ℤ) ^ k).map (Int.castRingHom ℂ)) ≤ 1 := fun i k => by
    induction k with
    | zero => rw [pow_zero, map_one, show (1 : MvPolynomial (Fin 4) ℂ) = MvPolynomial.monomial 0 1 from rfl, l1Norm_monomial, norm_one]
    | succ k ih =>
      rw [pow_succ, map_mul]
      exact (l1Norm_mul_le _ _).trans (by rw [hX i, mul_one]; exact ih)
  have hDpow : ∀ (i : Fin 4) (k : ℕ),
      l1Norm ((D12 (MvPolynomial.X i ^ k)).map (Int.castRingHom ℂ)) ≤ 12 * (k : ℝ) := fun i k => by
    induction k with
    | zero => simp [l1Norm_zero]
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      refine (l1Norm_add_le _ _).trans ?_
      have h1 : l1Norm ((MvPolynomial.X i ^ k).map (Int.castRingHom ℂ) * (D12 (MvPolynomial.X i)).map (Int.castRingHom ℂ)) ≤ 12 :=
        (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow i k) (l1Norm_D12_X i) (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
      have h2 : l1Norm ((MvPolynomial.X i).map (Int.castRingHom ℂ) * (D12 (MvPolynomial.X i ^ k)).map (Int.castRingHom ℂ)) ≤ 12 * (k : ℝ) :=
        (l1Norm_mul_le _ _).trans (by rw [hX i, one_mul]; exact ih)
      push_cast; linarith
  have hDmul : ∀ (p q : MvPolynomial (Fin 4) ℤ) (a b : ℝ),
      l1Norm (p.map (Int.castRingHom ℂ)) ≤ 1 → l1Norm (q.map (Int.castRingHom ℂ)) ≤ 1 →
      l1Norm ((D12 p).map (Int.castRingHom ℂ)) ≤ a → l1Norm ((D12 q).map (Int.castRingHom ℂ)) ≤ b →
      0 ≤ a → 0 ≤ b →
      l1Norm ((D12 (p * q)).map (Int.castRingHom ℂ)) ≤ a + b := fun p q a b hp hq hDp hDq ha hb => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, add_comm a b]
    refine (l1Norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (l1Norm_mul_le _ _).trans ((mul_le_mul hp hDq (l1Norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
    · exact (l1Norm_mul_le _ _).trans ((mul_le_mul hq hDp (l1Norm_nonneg _) zero_le_one).trans (by rw [one_mul]))
  have hmon : ∀ e ∈ F.support,
      l1Norm ((D12 (MvPolynomial.monomial e (F.coeff e))).map (Int.castRingHom ℂ)) ≤
        12 * (F.totalDegree : ℝ) * ‖(F.coeff e : ℂ)‖ := fun e he => by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four]
    have hC : D12 (MvPolynomial.C (F.coeff e)) = 0 := Derivation.map_algebraMap D12 (F.coeff e)
    rw [Derivation.leibniz, hC, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, map_mul, MvPolynomial.map_C,
      l1Norm_C_mul, eq_intCast]
    have h23 : l1Norm ((MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3 : MvPolynomial (Fin 4) ℤ).map (Int.castRingHom ℂ)) ≤ 1 := by
      rw [map_mul]; exact (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow 2 _) (hXpow 3 _) (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
    have hD23 := hDmul _ _ (12 * (e 2 : ℝ)) (12 * (e 3 : ℝ)) (hXpow 2 _) (hXpow 3 _) (hDpow 2 _) (hDpow 3 _) (by positivity) (by positivity)
    have h123 : l1Norm ((MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3) : MvPolynomial (Fin 4) ℤ).map (Int.castRingHom ℂ)) ≤ 1 := by
      rw [map_mul]; exact (l1Norm_mul_le _ _).trans ((mul_le_mul (hXpow 1 _) h23 (l1Norm_nonneg _) zero_le_one).trans (by norm_num))
    have hD123 := hDmul _ _ (12 * (e 1 : ℝ)) (12 * (e 2 : ℝ) + 12 * (e 3 : ℝ)) (hXpow 1 _) h23 (hDpow 1 _) hD23 (by positivity) (by positivity)
    have hD0123 := hDmul _ _ (12 * (e 0 : ℝ)) (12 * (e 1 : ℝ) + (12 * (e 2 : ℝ) + 12 * (e 3 : ℝ))) (hXpow 0 _) h123 (hDpow 0 _) hD123 (by positivity) (by positivity)
    have hdeg_le : (e 0 : ℝ) + (e 1 : ℝ) + (e 2 : ℝ) + (e 3 : ℝ) ≤ (F.totalDegree : ℝ) := by
      have h1 := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four] at h1
      exact_mod_cast h1
    have hprod_le : l1Norm ((D12 (MvPolynomial.X 0 ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3)).map (Int.castRingHom ℂ)) ≤
        12 * (F.totalDegree : ℝ) := by
      have heq : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ e 0 * MvPolynomial.X 1 ^ e 1 * MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3 =
          MvPolynomial.X 0 ^ e 0 * (MvPolynomial.X 1 ^ e 1 * (MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3)) := by ring
      rw [heq]; linarith
    have hmul := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg (F.coeff e : ℂ))
    linarith [show ‖(F.coeff e : ℂ)‖ * (12 * (F.totalDegree : ℝ)) = 12 * (F.totalDegree : ℝ) * ‖(F.coeff e : ℂ)‖ by ring]
  conv_lhs => rw [F.as_sum, map_sum, map_sum]
  refine (l1Norm_sum_le F.support _).trans ((Finset.sum_le_sum fun e he => hmon e he).trans ?_)
  rw [← Finset.mul_sum]
  refine le_of_eq (congrArg (12 * (F.totalDegree : ℝ) * ·) ?_)
  have hsupp_eq : (F.map (Int.castRingHom ℂ)).support = F.support := by
    ext e; simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
  dsimp only [l1Norm]; rw [hsupp_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.coeff_map]; rfl

lemma l1Norm_D12_iterate_le (F : MvPolynomial (Fin 4) ℤ) (k : ℕ) :
    l1Norm (((D12^[k]) F).map (Int.castRingHom ℂ)) ≤
      (12 * ((F.totalDegree + k : ℕ) : ℝ)) ^ k * l1Norm (F.map (Int.castRingHom ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 := l1Norm_D12_le ((D12^[k]) F)
    have hdeg : (((D12^[k]) F).totalDegree : ℝ) ≤ ((F.totalDegree + (k + 1) : ℕ) : ℝ) := by
      have := totalDegree_D12_iterate_le F k
      exact_mod_cast (this.trans (Nat.le_succ _))
    have hbase : (12 * ((F.totalDegree + k : ℕ) : ℝ)) ^ k ≤ (12 * ((F.totalDegree + (k + 1) : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by
        have : ((F.totalDegree + k : ℕ) : ℝ) ≤ ((F.totalDegree + (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        linarith) k
    have h2 : l1Norm (((D12^[k]) F).map (Int.castRingHom ℂ)) ≤
        (12 * ((F.totalDegree + (k + 1) : ℕ) : ℝ)) ^ k * l1Norm (F.map (Int.castRingHom ℂ)) :=
      ih.trans (mul_le_mul_of_nonneg_right hbase (l1Norm_nonneg _))
    calc l1Norm ((D12 ((D12^[k]) F)).map (Int.castRingHom ℂ))
        ≤ 12 * (((D12^[k]) F).totalDegree : ℝ) * l1Norm (((D12^[k]) F).map (Int.castRingHom ℂ)) := h1
      _ ≤ 12 * ((F.totalDegree + (k + 1) : ℕ) : ℝ) *
            ((12 * ((F.totalDegree + (k + 1) : ℕ) : ℝ)) ^ k * l1Norm (F.map (Int.castRingHom ℂ))) :=
          mul_le_mul (by linarith) h2 (l1Norm_nonneg _) (by positivity)
      _ = (12 * ((F.totalDegree + (k + 1) : ℕ) : ℝ)) ^ (k + 1) * l1Norm (F.map (Int.castRingHom ℂ)) := by
          rw [pow_succ']; ring

end IntegerDerivationD12

section EvaluationAndBinomialShift

/-- On the open unit disk `‖q‖ < 1`, evaluating `F ∈ ℤ[X₀..X₃]` at `![q, Pfun q, Qfun q, Rfun q]`
equals the absolutely convergent power series `∑' n, coeff n (evalZ4 F) * q^n`. -/
lemma eval_complex_eq_tsum_evalZ4 (F : MvPolynomial (Fin 4) ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 F) : ℤ) : ℂ) * q ^ n‖) ∧
    MvPolynomial.eval₂ (Int.castRingHom ℂ) ![q, Pfun q, Qfun q, Rfun q] F =
      ∑' n : ℕ, ((PowerSeries.coeff n (evalZ4 F) : ℤ) : ℂ) * q ^ n := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have heq : (fun n : ℕ => ((PowerSeries.coeff n (evalZ4 (MvPolynomial.C a)) : ℤ) : ℂ) * q ^ n) =
        fun n : ℕ => if n = 0 then (a : ℂ) else 0 := by
      funext n; rw [evalZ4, MvPolynomial.eval₂Hom_C, PowerSeries.coeff_C]
      rcases n with _ | n <;> simp
    refine ⟨?_, ?_⟩
    · have hnorm : (fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 (MvPolynomial.C a)) : ℤ) : ℂ) * q ^ n‖) =
          fun n : ℕ => if n = 0 then ‖(a : ℂ)‖ else 0 := by
        funext n; rw [congrFun heq n]; split_ifs <;> simp
      rw [hnorm]; exact (hasSum_ite_eq 0 ‖(a : ℂ)‖).summable
    · rw [heq, tsum_ite_eq, MvPolynomial.eval₂_C]; rfl
  | add p₁ p₂ hp₁ hp₂ =>
    have hpt : ∀ n : ℕ, ‖((PowerSeries.coeff n (evalZ4 (p₁ + p₂)) : ℤ) : ℂ) * q ^ n‖ ≤
        ‖((PowerSeries.coeff n (evalZ4 p₁) : ℤ) : ℂ) * q ^ n‖ +
        ‖((PowerSeries.coeff n (evalZ4 p₂) : ℤ) : ℂ) * q ^ n‖ := fun n => by
      rw [map_add, map_add, Int.cast_add, add_mul]; exact norm_add_le _ _
    have hs : Summable fun n => ‖((PowerSeries.coeff n (evalZ4 (p₁ + p₂)) : ℤ) : ℂ) * q ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hp₁.1.add hp₂.1)
    refine ⟨hs, ?_⟩
    rw [MvPolynomial.eval₂_add, hp₁.2, hp₂.2, ← hp₁.1.of_norm.tsum_add hp₂.1.of_norm]
    refine tsum_congr fun n => by rw [map_add, map_add, Int.cast_add, add_mul]
  | mul_X p i hp =>
    have hXi : Summable (fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 (MvPolynomial.X i)) : ℤ) : ℂ) * q ^ n‖) ∧
        (![q, Pfun q, Qfun q, Rfun q] i) =
          ∑' n : ℕ, ((PowerSeries.coeff n (evalZ4 (MvPolynomial.X i)) : ℤ) : ℂ) * q ^ n := by
      obtain ⟨⟨hPs, _⟩, ⟨hQs, _⟩, ⟨hRs, _⟩⟩ := psNorm_PQR_le (norm_nonneg q) hq
      have hconv_s : ∀ f : PowerSeries ℤ, PSNormSummable ‖q‖ f →
          Summable (fun n : ℕ => ‖((PowerSeries.coeff n f : ℤ) : ℂ) * q ^ n‖) := fun f hf =>
        hf.congr fun n => by rw [norm_mul, norm_pow, Complex.norm_intCast]
      fin_cases i
      · refine ⟨?_, ?_⟩
        · change Summable fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 (MvPolynomial.X 0)) : ℤ) : ℂ) * q ^ n‖
          have h1 : (fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 (MvPolynomial.X 0)) : ℤ) : ℂ) * q ^ n‖) =
              fun n : ℕ => if n = 1 then ‖q‖ else 0 := by
            funext n; simp only [evalZ4, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, PowerSeries.coeff_X]
            split_ifs with h <;> simp [h]
          rw [h1]; exact (hasSum_ite_eq 1 ‖q‖).summable
        · change q = ∑' n : ℕ, ((PowerSeries.coeff n (evalZ4 (MvPolynomial.X 0)) : ℤ) : ℂ) * q ^ n
          have h1 : (fun n : ℕ => ((PowerSeries.coeff n (evalZ4 (MvPolynomial.X 0)) : ℤ) : ℂ) * q ^ n) =
              fun n : ℕ => if n = 1 then q else 0 := by
            funext n; simp only [evalZ4, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, PowerSeries.coeff_X]
            split_ifs with h <;> simp [h]
          rw [h1, tsum_ite_eq]
      · exact ⟨by simpa [evalZ4] using hconv_s Pser hPs, by simp [evalZ4, Pfun]⟩
      · exact ⟨by simpa [evalZ4] using hconv_s Qser hQs, by simp [evalZ4, Qfun]⟩
      · exact ⟨by simpa [evalZ4] using hconv_s Rser hRs, by simp [evalZ4, Rfun]⟩
    have hprod_s := summable_sum_mul_antidiagonal_of_summable_norm' hp.1 hp.1.of_norm hXi.1 hXi.1.of_norm
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp.1 hXi.1
    have hterm_eq : ∀ n : ℕ,
        ((PowerSeries.coeff n (evalZ4 (p * MvPolynomial.X i)) : ℤ) : ℂ) * q ^ n =
        ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
          (((PowerSeries.coeff ab.1 (evalZ4 p) : ℤ) : ℂ) * q ^ ab.1) *
          (((PowerSeries.coeff ab.2 (evalZ4 (MvPolynomial.X i)) : ℤ) : ℂ) * q ^ ab.2) := fun n => by
      rw [map_mul, PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, Int.cast_mul, pow_add]; ring
    have hnorm_s : Summable (fun n : ℕ => ‖((PowerSeries.coeff n (evalZ4 (p * MvPolynomial.X i)) : ℤ) : ℂ) * q ^ n‖) := by
      have hdom := summable_sum_mul_antidiagonal_of_summable_norm'
        (f := fun n => ‖((PowerSeries.coeff n (evalZ4 p) : ℤ) : ℂ) * q ^ n‖)
        (g := fun n => ‖((PowerSeries.coeff n (evalZ4 (MvPolynomial.X i)) : ℤ) : ℂ) * q ^ n‖)
        (hp.1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm) hp.1
        (hXi.1.congr fun _ => (Real.norm_of_nonneg (norm_nonneg _)).symm) hXi.1
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
      rw [hterm_eq n]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => by rw [norm_mul])
    refine ⟨hnorm_s, ?_⟩
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, hp.2, hXi.2, hprod_eq]
    exact tsum_congr fun n => (hterm_eq n).symm

/-- Elementary bound `q0 = exp(-2π) < 1 / 100`. -/
lemma q0_lt_inv100 : q0 < 1 / 100 := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h6 : 6 < 2 * Real.pi := by linarith
  have hexp5 : (100 : ℝ) < Real.exp 6 := by
    have h2 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h6e : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6e]
    calc (100 : ℝ) < (5 / 2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
  have hlt : Real.exp 6 < Real.exp (2 * Real.pi) := Real.exp_lt_exp.mpr h6
  dsimp only [q0]
  rw [show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.exp_neg, one_div]
  exact inv_strictAnti₀ (by norm_num) (lt_trans hexp5 hlt)

set_option maxHeartbeats 800000 in
/-- **Elementary Binomial-Fubini Shift Theorem at `q0 = exp(-2π)`**:
Given `f : PowerSeries ℤ` vanishing to exact order `M ≥ 4` (`coeff M f ≠ 0`), with
`psNorm (1 - 1 / M) f ≤ K_bnd` (`1 ≤ K_bnd`) and `S ≥ 1` satisfying `18 * K_bnd * (2 * q0)^S < 1 / 2`:
1. For EVERY `k : ℕ`:
   `‖∑' n, (n^k * coeff n f) * q0^n‖ ≤ 9 * K_bnd * Real.exp 1 * k! * (2 * M)^k * q0^M`.
2. There EXISTS `k₀ < S`:
   `q0^M / (2 * S * (2 * M + S)^S) ≤ ‖∑' n, (n^k₀ * coeff n f) * q0^n‖`. -/
theorem binomial_shift_bounds {f : PowerSeries ℤ} {M S : ℕ} (hM : 4 ≤ M) (hS : 1 ≤ S)
    {K_bnd : ℝ} (hK : 1 ≤ K_bnd)
    (hf_van : ∀ n < M, PowerSeries.coeff n f = 0)
    (hf_ne : PowerSeries.coeff M f ≠ 0)
    (hf_sum : PSNormSummable (1 - 1 / (M : ℝ)) f)
    (hf_norm : psNorm (1 - 1 / (M : ℝ)) f ≤ K_bnd)
    (hS_tail : 18 * K_bnd * (2 * q0) ^ S < 1 / 2) :
    (∀ k : ℕ, ‖∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n‖ ≤
      9 * K_bnd * Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) ∧
    (∃ k₀ < S,
      q0 ^ M / (2 * (S : ℝ) * (2 * (M : ℝ) + (S : ℝ)) ^ S) ≤
        ‖∑' n : ℕ, (((n : ℤ) ^ k₀ * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n‖) := by
  set r : ℝ := 1 - 1 / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hr_ge : (3 / 4 : ℝ) ≤ r := by
    dsimp only [r]
    have : 1 / (M : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hM4
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    have h1M : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith
  have hq0_pos : 0 < q0 := q0_pos
  have hq0_100 : q0 < 1 / 100 := q0_lt_inv100
  -- 1. Shifted sequence `b m := coeff (M + m) f` satisfies `∑' m, |b m| * r^m ≤ 9 * K_bnd`!
  let b : ℕ → ℤ := fun m => PowerSeries.coeff (M + m) f
  have hb0_ge1 : (1 : ℝ) ≤ ‖(b 0 : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by simpa [b] using hf_ne)
  have hr_inv_pow : r⁻¹ ^ M ≤ 9 := by
    have hr_inv_eq : r⁻¹ = 1 + 1 / ((M : ℝ) - 1) := by
      dsimp only [r]; field_simp [show (M : ℝ) - 1 ≠ 0 by linarith, hM_pos.ne']; ring
    have h1 : r⁻¹ ≤ Real.exp (1 / ((M : ℝ) - 1)) := by
      rw [hr_inv_eq, add_comm]; exact Real.add_one_le_exp _
    have h2 : r⁻¹ ^ M ≤ Real.exp ((M : ℝ) * (1 / ((M : ℝ) - 1))) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h1 M
    have h3 : (M : ℝ) * (1 / ((M : ℝ) - 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have he2 : Real.exp 2 ≤ 9 := by
      have he : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (Real.exp 1) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
        _ = 9 := by norm_num
    exact h2.trans ((Real.exp_le_exp.mpr h3).trans he2)
  have hb_sum : Summable (fun m : ℕ => |(b m : ℝ)| * r ^ m) := by
    have hshift : Summable (fun m : ℕ => |((PowerSeries.coeff (m + M) f : ℤ) : ℝ)| * r ^ (m + M)) :=
      (summable_nat_add_iff M).mpr hf_sum
    have hmul := hshift.mul_left (r⁻¹ ^ M)
    refine hmul.congr fun m => ?_
    dsimp only [b]; rw [add_comm M m]
    calc r⁻¹ ^ M * (|((PowerSeries.coeff (m + M) f : ℤ) : ℝ)| * r ^ (m + M))
        = |((PowerSeries.coeff (m + M) f : ℤ) : ℝ)| * ((r⁻¹ * r) ^ M * r ^ m) := by rw [pow_add, mul_pow]; ring
      _ = |((PowerSeries.coeff (m + M) f : ℤ) : ℝ)| * r ^ m := by rw [inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
  have hb_norm_le : ∑' m : ℕ, |(b m : ℝ)| * r ^ m ≤ 9 * K_bnd := by
    have hshift_le : ∑' m : ℕ, |(b m : ℝ)| * r ^ (M + m) ≤ psNorm r f := by
      have heq : ∑' n : ℕ, |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n =
          (∑ n ∈ Finset.range M, |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n) +
          ∑' m : ℕ, |((PowerSeries.coeff (m + M) f : ℤ) : ℝ)| * r ^ (m + M) :=
        (hf_sum.sum_add_tsum_nat_add M).symm
      have h0 : ∑ n ∈ Finset.range M, |((PowerSeries.coeff n f : ℤ) : ℝ)| * r ^ n = 0 :=
        Finset.sum_eq_zero fun n hn => by rw [hf_van n (Finset.mem_range.mp hn)]; simp
      dsimp only [psNorm, b]; rw [heq, h0, zero_add]
      exact le_of_eq (tsum_congr fun m => by rw [add_comm M m])
    have heq_b : ∑' m : ℕ, |(b m : ℝ)| * r ^ m = r⁻¹ ^ M * ∑' m : ℕ, |(b m : ℝ)| * r ^ (M + m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have h1 : r⁻¹ ^ M * (|(b m : ℝ)| * r ^ (M + m)) = |(b m : ℝ)| * r ^ m := by
        calc r⁻¹ ^ M * (|(b m : ℝ)| * r ^ (M + m))
            = |(b m : ℝ)| * ((r⁻¹ * r) ^ M * r ^ m) := by rw [pow_add, mul_pow]; ring
          _ = |(b m : ℝ)| * r ^ m := by rw [inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
      exact h1.symm
    rw [heq_b]
    exact mul_le_mul hr_inv_pow (hshift_le.trans hf_norm)
      (tsum_nonneg fun m => mul_nonneg (abs_nonneg _) (pow_nonneg hr_pos.le _)) (by norm_num)
  -- Helper: pointwise norm bound for `n^k * coeff n f * q0^n`
  have hpt_k : ∀ k m : ℕ,
      ‖(((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)‖ ≤
        (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) * (|(b m : ℝ)| * r ^ m) := by
    intro k m
    rw [norm_mul, norm_pow, Complex.norm_intCast, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow,
      Complex.norm_real, Real.norm_of_nonneg hq0_pos.le, pow_add]
    have hMm_pos : (0 : ℝ) ≤ (M : ℝ) + (m : ℝ) := by positivity
    have hMm_abs : |((M + m : ℤ) : ℝ)| = (M : ℝ) + (m : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; push_cast; rfl
    rw [hMm_abs]
    have hMm_le : (M : ℝ) + (m : ℝ) ≤ 2 * (M : ℝ) * ((m : ℝ) + 1) := by nlinarith
    have hpow_Mm : ((M : ℝ) + (m : ℝ)) ^ k ≤ (2 * (M : ℝ)) ^ k * ((m : ℝ) + 1) ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hMm_pos hMm_le k
    have hfac_exp : ((m : ℝ) + 1) ^ k ≤ (k.factorial : ℝ) * Real.exp ((m : ℝ) + 1) := by
      have h1 := Real.pow_div_factorial_le_exp ((m : ℝ) + 1) (by positivity) k
      exact ((div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k)).mp h1).trans_eq (mul_comm _ _)
    have heq_e : Real.exp ((m : ℝ) + 1) * q0 ^ m = Real.exp 1 * (Real.exp 1 * q0) ^ m := by
      rw [Real.exp_add, mul_pow, ← Real.exp_nat_mul, mul_one]; ring
    have heq_q_le : (Real.exp 1 * q0) ^ m ≤ r ^ m := by
      have h1 : Real.exp 1 * q0 ≤ r := by
        have he : Real.exp 1 ≤ 3 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
        nlinarith
      exact pow_le_pow_left₀ (by positivity) h1 m
    have hcomb : ((M : ℝ) + (m : ℝ)) ^ k * q0 ^ m ≤
        Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * r ^ m := by
      calc ((M : ℝ) + (m : ℝ)) ^ k * q0 ^ m
          ≤ ((2 * (M : ℝ)) ^ k * ((k.factorial : ℝ) * Real.exp ((m : ℝ) + 1))) * q0 ^ m :=
            mul_le_mul_of_nonneg_right (hpow_Mm.trans (mul_le_mul_of_nonneg_left hfac_exp (by positivity))) (by positivity)
        _ = (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * (Real.exp ((m : ℝ) + 1) * q0 ^ m) := by ring
        _ = Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * (Real.exp 1 * q0) ^ m := by rw [heq_e]; ring
        _ ≤ Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * r ^ m :=
            mul_le_mul_of_nonneg_left heq_q_le (by positivity)
    calc ((M : ℝ) + (m : ℝ)) ^ k * |(b m : ℝ)| * (q0 ^ M * q0 ^ m)
        = (((M : ℝ) + (m : ℝ)) ^ k * q0 ^ m) * (|(b m : ℝ)| * q0 ^ M) := by ring
      _ ≤ (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * r ^ m) * (|(b m : ℝ)| * q0 ^ M) :=
          mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) * (|(b m : ℝ)| * r ^ m) := by ring
  -- Helper: shifted sum for `n^k * coeff n f * q0^n`
  have hshift_k : ∀ k : ℕ,
      Summable (fun m : ℕ => ‖(((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)‖) ∧
      (∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n) =
        ∑' m : ℕ, (((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m) := by
    intro k
    have hs_m : Summable fun m : ℕ => ‖(((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hpt_k k) (hb_sum.mul_left _)
    refine ⟨hs_m, ?_⟩
    have hs_n : Summable fun n : ℕ => (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n := by
      rw [← summable_nat_add_iff M]
      exact hs_m.of_norm.congr (fun m => by dsimp only [b]; rw [add_comm m M]; push_cast; rfl)
    rw [← hs_n.sum_add_tsum_nat_add M]
    have h0 : ∑ n ∈ Finset.range M, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n = 0 :=
      Finset.sum_eq_zero fun n hn => by rw [hf_van n (Finset.mem_range.mp hn)]; simp
    rw [h0, zero_add]
    exact tsum_congr (fun m => by dsimp only [b]; rw [add_comm m M]; push_cast; rfl)
  -- Part 1: Upper bound for every `k`!
  constructor
  · intro k
    obtain ⟨hs_m, heq_k⟩ := hshift_k k
    rw [heq_k]
    refine (norm_tsum_le_tsum_norm hs_m).trans ?_
    calc ∑' m : ℕ, ‖(((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)‖
        ≤ ∑' m : ℕ, (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) * (|(b m : ℝ)| * r ^ m) :=
          hs_m.tsum_le_tsum (hpt_k k) (hb_sum.mul_left _)
      _ = (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) * ∑' m : ℕ, |(b m : ℝ)| * r ^ m :=
          tsum_mul_left
      _ ≤ (Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M) * (9 * K_bnd) :=
          mul_le_mul_of_nonneg_left hb_norm_le (by positivity)
      _ = 9 * K_bnd * Real.exp 1 * (k.factorial : ℝ) * (2 * (M : ℝ)) ^ k * q0 ^ M := by ring
  -- Part 2: Lower bound via Binomial-Fubini shift + falling-factorial polynomial!
  · let T_val : ℕ → ℂ := fun j => ∑' m : ℕ, ((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m
    have hchoose_le : ∀ j m : ℕ, (Nat.choose m j : ℝ) * q0 ^ m ≤ (2 * q0) ^ j * r ^ m := fun j m => by
      by_cases hjm : j ≤ m
      · have hbin : (Nat.choose m j : ℝ) * (1 / 2 : ℝ) ^ j * q0 ^ (m - j) ≤ (1 / 2 + q0) ^ m := by
          rw [add_pow]
          have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjm)
          have h1 := Finset.single_le_sum
            (f := fun i => (1 / 2 : ℝ) ^ i * q0 ^ (m - i) * (Nat.choose m i : ℝ))
            (fun i _ => by positivity) hmem
          linarith
        have hhalf_r : (1 / 2 + q0) ^ m ≤ r ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        have hmul := mul_le_mul_of_nonneg_left (hbin.trans hhalf_r) (show 0 ≤ (2 * q0) ^ j by positivity)
        have hlhs : (2 * q0) ^ j * ((Nat.choose m j : ℝ) * (1 / 2 : ℝ) ^ j * q0 ^ (m - j)) =
            (Nat.choose m j : ℝ) * q0 ^ m := by
          have hpowq : q0 ^ j * q0 ^ (m - j) = q0 ^ m := by rw [← pow_add, Nat.add_sub_cancel' hjm]
          have hpow2 : (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
          calc (2 * q0) ^ j * ((Nat.choose m j : ℝ) * (1 / 2 : ℝ) ^ j * q0 ^ (m - j))
              = (Nat.choose m j : ℝ) * ((2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * (q0 ^ j * q0 ^ (m - j)) := by rw [mul_pow]; ring
            _ = (Nat.choose m j : ℝ) * q0 ^ m := by rw [hpow2, hpowq, mul_one]
        rwa [hlhs] at hmul
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]; positivity
    have hprod_sum : Summable (fun p : ℕ × ℕ => ‖(-1 : ℂ) ^ p.1 * (((Nat.choose p.2 p.1 : ℕ) : ℂ) * (b p.2 : ℂ) * (q0 : ℂ) ^ p.2)‖) := by
      have hdom : Summable fun p : ℕ × ℕ => ((2 * q0) ^ p.1) * (|(b p.2 : ℝ)| * r ^ p.2) :=
        Summable.mul_of_nonneg (f := fun j : ℕ => (2 * q0) ^ j) (g := fun m : ℕ => |(b m : ℝ)| * r ^ m)
          (summable_geometric_of_lt_one (by positivity) (by linarith)) hb_sum
          (fun _ => by positivity) (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr_pos.le _))
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_intCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0_pos.le]
      calc (Nat.choose p.2 p.1 : ℝ) * |(b p.2 : ℝ)| * q0 ^ p.2
          = ((Nat.choose p.2 p.1 : ℝ) * q0 ^ p.2) * |(b p.2 : ℝ)| := by ring
        _ ≤ ((2 * q0) ^ p.1 * r ^ p.2) * |(b p.2 : ℝ)| := mul_le_mul_of_nonneg_right (hchoose_le p.1 p.2) (abs_nonneg _)
        _ = (2 * q0) ^ p.1 * (|(b p.2 : ℝ)| * r ^ p.2) := by ring
    have hTj_norm : ∀ j : ℕ, ‖T_val j‖ ≤ 9 * K_bnd * (2 * q0) ^ j := fun j => by
      have hsj : Summable fun m : ℕ => ‖((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m‖ := by
        refine (hprod_sum.prod_factor j).congr fun m => ?_
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      refine (norm_tsum_le_tsum_norm hsj).trans ?_
      have hpt : ∀ m : ℕ, ‖((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m‖ ≤
          (2 * q0) ^ j * (|(b m : ℝ)| * r ^ m) := fun m => by
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_intCast, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hq0_pos.le]
        calc (Nat.choose m j : ℝ) * |(b m : ℝ)| * q0 ^ m
            = ((Nat.choose m j : ℝ) * q0 ^ m) * |(b m : ℝ)| := by ring
          _ ≤ ((2 * q0) ^ j * r ^ m) * |(b m : ℝ)| := mul_le_mul_of_nonneg_right (hchoose_le j m) (abs_nonneg _)
          _ = (2 * q0) ^ j * (|(b m : ℝ)| * r ^ m) := by ring
      calc ∑' m : ℕ, ‖((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m‖
          ≤ ∑' m : ℕ, (2 * q0) ^ j * (|(b m : ℝ)| * r ^ m) := hsj.tsum_le_tsum hpt (hb_sum.mul_left _)
        _ = (2 * q0) ^ j * ∑' m : ℕ, |(b m : ℝ)| * r ^ m := tsum_mul_left
        _ ≤ (2 * q0) ^ j * (9 * K_bnd) := mul_le_mul_of_nonneg_left hb_norm_le (by positivity)
        _ = 9 * K_bnd * (2 * q0) ^ j := by ring
    -- Fubini identity: `∑' j, (-1)^j * T_val j = b 0`!
    have hFubini : ∑' j : ℕ, (-1 : ℂ) ^ j * T_val j = (b 0 : ℂ) := by
      have hlhs : ∑' j : ℕ, (-1 : ℂ) ^ j * T_val j =
          ∑' j : ℕ, ∑' m : ℕ, (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m) :=
        tsum_congr fun j => (tsum_mul_left).symm
      rw [hlhs, ← Summable.tsum_comm'
        (f := fun j m : ℕ => (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m))
        hprod_sum.of_norm (fun j => (hprod_sum.prod_factor j).of_norm)
        (fun m => ((hprod_sum.comp_injective (Equiv.prodComm ℕ ℕ).injective).prod_factor m).of_norm)]
      have hinner : ∀ m : ℕ,
          (∑' j : ℕ, (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m)) =
          if m = 0 then (b 0 : ℂ) else 0 := fun m => by
        have hfin : (∑' j : ℕ, (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m)) =
            ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m) := by
          refine tsum_eq_sum fun j hj => ?_
          rw [Finset.mem_range, not_lt] at hj
          rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        rw [hfin]
        have hfact : ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (((Nat.choose m j : ℕ) : ℂ) * (b m : ℂ) * (q0 : ℂ) ^ m) =
            ((b m : ℂ) * (q0 : ℂ) ^ m) * ∑ j ∈ Finset.range (m + 1), (-1 : ℂ) ^ j * (1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfact, ← add_pow, neg_add_cancel]
        rcases m with _ | m <;> simp
      simp_rw [hinner]
      rw [tsum_ite_eq]
    -- Find `j₀ < S` with `1 / (2 * S) ≤ ‖T_val j₀‖`!
    have hT_sum_n : Summable fun j : ℕ => ‖(-1 : ℂ) ^ j * T_val j‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => by rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; exact hTj_norm j)
        ((summable_geometric_of_lt_one (show 0 ≤ 2 * q0 by positivity) (by linarith)).mul_left (9 * K_bnd))
    have htail_lt : ‖∑' j : ℕ, (-1 : ℂ) ^ (j + S) * T_val (j + S)‖ < 1 / 2 := by
      have hs_tail : Summable fun j : ℕ => ‖(-1 : ℂ) ^ (j + S) * T_val (j + S)‖ :=
        (summable_nat_add_iff S).mpr hT_sum_n
      refine (norm_tsum_le_tsum_norm hs_tail).trans_lt ?_
      have hdom := (summable_geometric_of_lt_one (show 0 ≤ 2 * q0 by positivity) (by linarith)).mul_left (9 * K_bnd * (2 * q0) ^ S)
      have hpt : ∀ j : ℕ, ‖(-1 : ℂ) ^ (j + S) * T_val (j + S)‖ ≤ (9 * K_bnd * (2 * q0) ^ S) * (2 * q0) ^ j := fun j => by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, add_comm j S]
        exact (hTj_norm (S + j)).trans (le_of_eq (by rw [pow_add]; ring))
      have hle := hs_tail.tsum_le_tsum hpt hdom
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)] at hle
      have hinv2 : (1 - 2 * q0)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have hmul := mul_le_mul_of_nonneg_left hinv2 (show 0 ≤ 9 * K_bnd * (2 * q0) ^ S by positivity)
      linarith
    have hhead_ge : 1 / 2 ≤ ∑ j ∈ Finset.range S, ‖T_val j‖ := by
      have hsplit := hT_sum_n.of_norm.sum_add_tsum_nat_add S
      rw [hFubini] at hsplit
      have htri : ‖(b 0 : ℂ)‖ ≤ ‖∑ j ∈ Finset.range S, (-1 : ℂ) ^ j * T_val j‖ +
          ‖∑' j : ℕ, (-1 : ℂ) ^ (j + S) * T_val (j + S)‖ := hsplit ▸ norm_add_le _ _
      have hsum_le : ‖∑ j ∈ Finset.range S, (-1 : ℂ) ^ j * T_val j‖ ≤ ∑ j ∈ Finset.range S, ‖T_val j‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      linarith
    have hex_j0 : ∃ j₀ < S, 1 / (2 * (S : ℝ)) ≤ ‖T_val j₀‖ := by
      by_contra hall; push Not at hall
      have hne : (Finset.range S).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
      have hlt : ∑ j ∈ Finset.range S, ‖T_val j‖ < ∑ _j ∈ Finset.range S, (1 / (2 * (S : ℝ))) :=
        Finset.sum_lt_sum_of_nonempty hne fun j hj => hall j (Finset.mem_range.mp hj)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
      have hS_ne : (S : ℝ) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
      have heq : (S : ℝ) * (1 / (2 * (S : ℝ))) = 1 / 2 := by field_simp
      rw [heq] at hlt; linarith
    obtain ⟨j₀, hj₀_lt, hj₀_ge⟩ := hex_j0
    -- Falling factorial polynomial `P_fall := ∏ i < j₀, (X - C (M + i))`!
    let P_fall : Polynomial ℤ := ∏ i ∈ Finset.range j₀, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))
    have hP_deg : P_fall.natDegree ≤ j₀ := by
      have hgen : ∀ t : ℕ, (∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))).natDegree ≤ t := fun t => by
        induction t with
        | zero => simp
        | succ t iht =>
          rw [Finset.prod_range_succ]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [Polynomial.natDegree_X_sub_C]; omega
      exact hgen j₀
    have hP_l1 : ∑ k ∈ Finset.range (j₀ + 1), |(P_fall.coeff k : ℝ)| ≤ (2 * (M : ℝ) + (S : ℝ)) ^ S := by
      have hgen : ∀ t : ℕ, t ≤ S →
          ∑ k ∈ Finset.range (t + 1), |((∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))).coeff k : ℝ)| ≤
            (2 * (M : ℝ) + (S : ℝ)) ^ t := fun t ht => by
        induction t with
        | zero => simp
        | succ t iht =>
          set Q : Polynomial ℤ := ∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))
          have hQdeg : Q.natDegree ≤ t := by
            have h1 : ∀ u : ℕ, (∏ i ∈ Finset.range u, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))).natDegree ≤ u := fun u => by
              induction u with
              | zero => simp
              | succ u ihu => rw [Finset.prod_range_succ]; exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
            exact h1 t
          rw [Finset.prod_range_succ]
          have hcoeff : ∀ k : ℕ, |((Q * (Polynomial.X - Polynomial.C ((M + t : ℕ) : ℤ))).coeff k : ℝ)| ≤
              (if k = 0 then 0 else |(Q.coeff (k - 1) : ℝ)|) + ((M + t : ℕ) : ℝ) * |(Q.coeff k : ℝ)| := fun k => by
            rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
            have h1R : |((Q * Polynomial.X).coeff k : ℝ) - (Q.coeff k : ℝ) * ((M + t : ℕ) : ℝ)| ≤
                |((Q * Polynomial.X).coeff k : ℝ)| + ((M + t : ℕ) : ℝ) * |(Q.coeff k : ℝ)| := by
              refine (abs_sub _ _).trans ?_
              rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ ((M + t : ℕ) : ℝ) by positivity),
                mul_comm |(Q.coeff k : ℝ)|]
            cases k with
            | zero => simpa [Polynomial.coeff_mul_X_zero] using h1R
            | succ k => simpa [Polynomial.coeff_mul_X] using h1R
          have hsum1 : ∑ k ∈ Finset.range (t + 2), (if k = 0 then (0 : ℝ) else |(Q.coeff (k - 1) : ℝ)|) =
              ∑ k ∈ Finset.range (t + 1), |(Q.coeff k : ℝ)| := by
            rw [Finset.sum_range_succ']; simp
          have hsum2 : ∑ k ∈ Finset.range (t + 2), ((M + t : ℕ) : ℝ) * |(Q.coeff k : ℝ)| =
              ((M + t : ℕ) : ℝ) * ∑ k ∈ Finset.range (t + 1), |(Q.coeff k : ℝ)| := by
            rw [← Finset.mul_sum, Finset.sum_range_succ,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < t + 1)]
            simp
          have htot : ∑ k ∈ Finset.range (t + 2), |((Q * (Polynomial.X - Polynomial.C ((M + t : ℕ) : ℤ))).coeff k : ℝ)| ≤
              (1 + ((M + t : ℕ) : ℝ)) * ∑ k ∈ Finset.range (t + 1), |(Q.coeff k : ℝ)| := by
            refine (Finset.sum_le_sum fun k _ => hcoeff k).trans ?_
            rw [Finset.sum_add_distrib, hsum1, hsum2]; linarith
          have hMt : 1 + ((M + t : ℕ) : ℝ) ≤ 2 * (M : ℝ) + (S : ℝ) := by
            have : t ≤ S := by omega
            have hR : (t : ℝ) ≤ (S : ℝ) := by exact_mod_cast this
            push_cast; linarith
          calc ∑ k ∈ Finset.range (t + 2), |((Q * (Polynomial.X - Polynomial.C ((M + t : ℕ) : ℤ))).coeff k : ℝ)|
              ≤ (1 + ((M + t : ℕ) : ℝ)) * ∑ k ∈ Finset.range (t + 1), |(Q.coeff k : ℝ)| := htot
            _ ≤ (2 * (M : ℝ) + (S : ℝ)) * (2 * (M : ℝ) + (S : ℝ)) ^ t :=
                mul_le_mul hMt (iht (by omega)) (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
            _ = (2 * (M : ℝ) + (S : ℝ)) ^ (t + 1) := by rw [pow_succ']
      exact (hgen j₀ hj₀_lt.le).trans (pow_le_pow_right₀ (by linarith) hj₀_lt.le)
    have hP_eval : ∀ m : ℕ, P_fall.eval ((M + m : ℕ) : ℤ) = (j₀.factorial : ℤ) * (Nat.choose m j₀ : ℤ) := fun m => by
      dsimp only [P_fall]
      rw [Polynomial.eval_prod]
      have hterm : ∀ i ∈ Finset.range j₀,
          (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ)).eval ((M + m : ℕ) : ℤ) = (m : ℤ) - (i : ℤ) := fun i _ => by
        simp
      rw [Finset.prod_congr rfl hterm]
      by_cases hjm : j₀ ≤ m
      · have hnat : ∏ i ∈ Finset.range j₀, ((m : ℤ) - (i : ℤ)) = ((m.descFactorial j₀ : ℕ) : ℤ) := by
          have h1 : ∀ t : ℕ, t ≤ m → ∏ i ∈ Finset.range t, ((m : ℤ) - (i : ℤ)) = ((m.descFactorial t : ℕ) : ℤ) := fun t ht => by
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Finset.prod_range_succ, iht (by omega), Nat.descFactorial_succ, Nat.cast_mul,
                Nat.cast_sub (by omega : t ≤ m)]
              ring
          exact h1 j₀ hjm
        rw [hnat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < j₀)) (sub_self (m : ℤ))
    -- Linear combination identity: `(j₀!) * q0^M * T_val j₀ = ∑_{k ≤ j₀} coeff k P_fall * θ^k f(q0)`!
    have hlin_id : ((j₀.factorial : ℕ) : ℂ) * (q0 : ℂ) ^ M * T_val j₀ =
        ∑ k ∈ Finset.range (j₀ + 1), ((P_fall.coeff k : ℤ) : ℂ) *
          (∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n) := by
      have hrhs_shift : ∀ k ∈ Finset.range (j₀ + 1),
          ((P_fall.coeff k : ℤ) : ℂ) *
            (∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n) =
          ∑' m : ℕ, ((P_fall.coeff k : ℤ) : ℂ) * ((((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)) := fun k _ => by
        rw [(hshift_k k).2, ← tsum_mul_left]
      have htsum_sum : ∀ (s : Finset ℕ) (g : ℕ → ℕ → ℂ), (∀ k ∈ s, Summable (g k)) →
          (∑ k ∈ s, ∑' m : ℕ, g k m) = ∑' m : ℕ, ∑ k ∈ s, g k m := fun s g => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert k s hk ih =>
          intro hs
          rw [Finset.sum_insert hk, ih (fun k' hk' => hs k' (Finset.mem_insert_of_mem hk')),
            ← (hs k (Finset.mem_insert_self k s)).tsum_add (summable_sum fun k' hk' => hs k' (Finset.mem_insert_of_mem hk'))]
          exact tsum_congr fun m => (Finset.sum_insert hk).symm
      rw [Finset.sum_congr rfl hrhs_shift, htsum_sum _ _ (fun k _ => ((hshift_k k).1.of_norm.mul_left _))]
      dsimp only [T_val]
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      have heval_sum : ((P_fall.eval ((M + m : ℕ) : ℤ) : ℤ) : ℂ) =
          ∑ k ∈ Finset.range (j₀ + 1), ((P_fall.coeff k : ℤ) : ℂ) * ((M + m : ℤ) : ℂ) ^ k := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg), Int.cast_sum]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      have hfac_m : ∑ k ∈ Finset.range (j₀ + 1),
            ((P_fall.coeff k : ℤ) : ℂ) * ((((M + m : ℤ) ^ k * b m : ℤ) : ℂ) * (q0 : ℂ) ^ (M + m)) =
          ((P_fall.eval ((M + m : ℕ) : ℤ) : ℤ) : ℂ) * ((b m : ℂ) * (q0 : ℂ) ^ (M + m)) := by
        rw [heval_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hfac_m, hP_eval m, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, pow_add]; ring
    -- Pigeonhole on `k ≤ j₀ < S`!
    by_contra hall; push Not at hall
    have hlhs_ge : q0 ^ M / (2 * (S : ℝ)) ≤ ‖((j₀.factorial : ℕ) : ℂ) * (q0 : ℂ) ^ M * T_val j₀‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0_pos.le]
      have hfac1 : (1 : ℝ) ≤ (j₀.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j₀
      have hqM_nn : 0 ≤ q0 ^ M := pow_nonneg hq0_pos.le M
      calc q0 ^ M / (2 * (S : ℝ)) = 1 * q0 ^ M * (1 / (2 * (S : ℝ))) := by ring
        _ ≤ (j₀.factorial : ℝ) * q0 ^ M * ‖T_val j₀‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hfac1 hqM_nn) hj₀_ge (by positivity) (by positivity)
    have hrhs_lt : ‖((j₀.factorial : ℕ) : ℂ) * (q0 : ℂ) ^ M * T_val j₀‖ < q0 ^ M / (2 * (S : ℝ)) := by
      rw [hlin_id]
      have htri := norm_sum_le (Finset.range (j₀ + 1))
        (fun k => ((P_fall.coeff k : ℤ) : ℂ) * (∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n))
      refine htri.trans_lt ?_
      have hne_P : ∃ k ∈ Finset.range (j₀ + 1), P_fall.coeff k ≠ 0 := by
        refine ⟨j₀, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
        have hmonic : P_fall.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
        have hdeg_eq : P_fall.natDegree = j₀ := by
          have h1 : ∀ t : ℕ, (∏ i ∈ Finset.range t, (Polynomial.X - Polynomial.C ((M + i : ℕ) : ℤ))).natDegree = t := fun t => by
            induction t with
            | zero => simp
            | succ t iht =>
              rw [Finset.prod_range_succ, Polynomial.Monic.natDegree_mul (Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _)
                (Polynomial.monic_X_sub_C _), iht, Polynomial.natDegree_X_sub_C]
          exact h1 j₀
        have hc : P_fall.coeff j₀ = 1 := by rw [← hdeg_eq]; exact hmonic.leadingCoeff
        rw [hc]; norm_num
      obtain ⟨k_pos, hk_pos_mem, hk_pos_ne⟩ := hne_P
      have hstrict : ∑ k ∈ Finset.range (j₀ + 1),
            ‖((P_fall.coeff k : ℤ) : ℂ) * (∑' n : ℕ, (((n : ℤ) ^ k * PowerSeries.coeff n f : ℤ) : ℂ) * (q0 : ℂ) ^ n)‖ <
          ∑ k ∈ Finset.range (j₀ + 1),
            |(P_fall.coeff k : ℝ)| * (q0 ^ M / (2 * (S : ℝ) * (2 * (M : ℝ) + (S : ℝ)) ^ S)) := by
        refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k_pos, hk_pos_mem, ?_⟩
        · rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (hall k (by have := Finset.mem_range.mp hk; omega)).le (abs_nonneg _)
        · rw [norm_mul, Complex.norm_intCast]
          have hpos : (0 : ℝ) < |(P_fall.coeff k_pos : ℝ)| := abs_pos.mpr (by exact_mod_cast hk_pos_ne)
          exact mul_lt_mul_of_pos_left (hall k_pos (by have := Finset.mem_range.mp hk_pos_mem; omega)) hpos
      refine hstrict.trans_le ?_
      rw [← Finset.sum_mul]
      have hmul := mul_le_mul_of_nonneg_right hP_l1 (show 0 ≤ q0 ^ M / (2 * (S : ℝ) * (2 * (M : ℝ) + (S : ℝ)) ^ S) by positivity)
      have hden_ne : (2 * (M : ℝ) + (S : ℝ)) ^ S ≠ 0 := by positivity
      have heq : (2 * (M : ℝ) + (S : ℝ)) ^ S * (q0 ^ M / (2 * (S : ℝ) * (2 * (M : ℝ) + (S : ℝ)) ^ S)) =
          q0 ^ M / (2 * (S : ℝ)) := by field_simp
      rwa [heq] at hmul
    linarith

end EvaluationAndBinomialShift

end Nesterenko1996.Siegel
