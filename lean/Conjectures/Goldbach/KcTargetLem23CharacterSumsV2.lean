import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

open Filter Complex ArithmeticFunction
open scoped Topology BigOperators

namespace GoldbachProgression
open GoldbachSmoothing

theorem sharp_twisted_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate hGRH
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

end GoldbachProgression


theorem Conjectures.Goldbach.AbelTotalVariation :
    ∀ (N : ℕ) (A g : ℕ → ℂ) (e : ℝ), A 0=0 → (∀ k≤N, ‖A k‖≤e) → ‖Finset.sum (Finset.range N) (fun k => (A (k+1)-A k)*g k)‖ ≤ e*(‖g N‖+Finset.sum (Finset.range N) (fun k => ‖g (k+1)-g k‖)) := by
  intro N A g e hzero hbound
  let correction (k : ℕ) := A (k + 1) * (g (k + 1) - g k)
  have abel (n : ℕ) :
      ∑ k ∈ Finset.range n, (A (k + 1) - A k) * g k =
        A n * g n - ∑ k ∈ Finset.range n, correction k := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      simp only [Finset.sum_range_succ, ih, correction]
      ring
  have hvar : ‖∑ k ∈ Finset.range N, correction k‖ ≤
      e * ∑ k ∈ Finset.range N, ‖g (k + 1) - g k‖ := by
    calc
      ‖∑ k ∈ Finset.range N, correction k‖ ≤
          ∑ k ∈ Finset.range N, ‖correction k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, e * ‖g (k + 1) - g k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        simpa only [correction, norm_mul] using
          mul_le_mul_of_nonneg_right (hbound (k + 1) hkN) (norm_nonneg (g (k + 1) - g k))
      _ = _ := by rw [Finset.mul_sum]
  rw [abel N, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hvar)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound N le_rfl) (norm_nonneg (g N))

namespace KcCharacterSums

noncomputable def thetaTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  ∑ n ∈ (Finset.range (X+1)).filter Nat.Prime, χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ)

theorem mangoldt_theta_difference {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X : ℕ} (hX : 2 ≤ X) :
    ‖GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X‖ ≤
      2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  classical
  have heq : GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X =
      ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n),
        χ (n : ZMod q) * (vonMangoldt n : ℂ) := by
    simp only [GoldbachProgression.twistedVonMangoldt, thetaTwist, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : Nat.Prime n
    · simp [hp, vonMangoldt_apply_prime]
    · simp [hp]
  rw [heq]
  calc
    _ ≤ ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n),
        ‖χ (n : ZMod q) * (vonMangoldt n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.range (X+1)).filter (fun n => ¬Nat.Prime n), vonMangoldt n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
    _ = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      simp only [Finset.sum_filter]
      symm
      apply Finset.sum_subset
      · intro n hn
        exact Finset.mem_range.mpr (by have := Finset.mem_Ioc.mp hn; omega)
      · intro n hn hnot
        have hzero : n = 0 := by
          have := Finset.mem_range.mp hn
          simp only [Finset.mem_Ioc, not_and, not_lt] at hnot
          omega
        subst n
        simp
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ X by omega))


theorem log_ge_one {q X : ℕ} [NeZero q] (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 : Real.exp 1 ≤ 2 * (q : ℝ) * (X : ℝ) := by
    nlinarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr h4

set_option maxHeartbeats 800000 in
theorem theta_twisted_grh (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ X : ℕ, 2 ≤ X →
        ‖thetaTwist χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := GoldbachProgression.sharp_twisted_grh hGRH
  refine ⟨C + 2, by linarith, ?_⟩
  intro q hq χ hχ X hX
  have hmain := hb q χ X hX
  simp only [GoldbachProgression.principalMainTerm, if_neg hχ, sub_zero] at hmain
  have hdiff := mangoldt_theta_difference χ hX
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog : Real.log (X : ℝ) ≤ (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
    have hl := log_ge_one (q := q) hX
    have hxlog := Real.log_le_log (by positivity : (0 : ℝ) < X)
      (show (X : ℝ) ≤ 2 * (q : ℝ) * X by nlinarith)
    nlinarith
  calc
    _ ≤ ‖GoldbachProgression.twistedVonMangoldt χ X‖ +
        ‖GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X‖ :=
      by simpa only [sub_sub_cancel] using (norm_sub_le
        (GoldbachProgression.twistedVonMangoldt χ X)
        (GoldbachProgression.twistedVonMangoldt χ X - thetaTwist χ X))
    _ ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 +
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := add_le_add hmain hdiff
    _ ≤ (C + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * Real.sqrt (X : ℝ) by positivity)]

theorem log_nat_step {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ∧
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log hn0 (by linarith))
  · rw [← Real.log_div (by linarith) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < n + 1) hn0)
    convert h using 1 <;> field_simp <;> ring

noncomputable def phase (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t * Real.log (n : ℝ) : ℝ) : ℂ))

theorem phase_norm (n : ℕ) (t : ℝ) : ‖phase n t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, Real.exp_zero]

theorem phase_step {n : ℕ} (hn : 3 ≤ n) (t : ℝ) :
    ‖phase (n+1) t - phase n t‖ ≤ |t| / (n : ℝ) := by
  have heq : phase (n+1) t - phase n t = phase n t *
      (Complex.exp (Complex.I * ((t * (Real.log ((n : ℝ)+1) - Real.log (n : ℝ)) : ℝ) : ℂ)) - 1) := by
    simp only [phase]
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, norm_mul, phase_norm, one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le
    (x := t * (Real.log ((n : ℝ)+1) - Real.log (n : ℝ)))
  have hs := log_nat_step hn
  have hh : ‖t * (Real.log ((n : ℝ)+1) - Real.log (n : ℝ))‖ ≤ |t| / (n : ℝ) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1, div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg t)
  exact h.trans hh


theorem abel_bound (a g : ℕ → ℂ) (n : ℕ) (B : ℝ)
    (hb : ∀ k ≤ n, ‖∑ j ∈ Finset.range k, a j‖ ≤ B) :
    ‖∑ k ∈ Finset.range n, a k * g k‖ ≤
      B * (‖g n‖ + ∑ k ∈ Finset.range n, ‖g (k+1)-g k‖) := by
  have h := Conjectures.Goldbach.AbelTotalVariation n
    (fun k => ∑ j ∈ Finset.range k, a j) g B (by simp) hb
  simpa only [Finset.sum_range_succ, add_sub_cancel_left] using h

theorem real_antitone_variation (g : ℕ → ℝ) (n : ℕ)
    (hg : ∀ k ≤ n, 0 ≤ g k) (hstep : ∀ k < n, g (k+1) ≤ g k) :
    (∑ k ∈ Finset.range n, ‖((g (k+1) : ℝ) : ℂ) - (g k : ℂ)‖) ≤ g 0 := by
  have htel (m : ℕ) : (∑ k ∈ Finset.range m, (g k - g (k+1))) = g 0 - g m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ = ∑ k ∈ Finset.range n, (g k - g (k+1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr (hstep k (Finset.mem_range.mp hk)))]
      ring
    _ = g 0 - g n := htel n
    _ ≤ g 0 := sub_le_self _ (hg n le_rfl)

noncomputable def thetaCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if Nat.Prime n then χ (n : ZMod q) * (Real.log (n : ℝ) : ℂ) else 0

noncomputable def primeCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if Nat.Prime n then χ (n : ZMod q) else 0

set_option maxHeartbeats 800000 in
theorem unweight_range {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (u n : ℕ) (hu : 3 ≤ u) (B : ℝ)
    (hb : ∀ k ≤ n, ‖∑ j ∈ Finset.range (u+k), thetaCoeff χ j‖ ≤ B) :
    ‖∑ k ∈ Finset.range n, primeCoeff χ (u+k)‖ ≤ 4 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 (Nat.zero_le _))
  let g : ℕ → ℝ := fun k => 1 / Real.log ((u+k : ℕ) : ℝ)
  have hl (k : ℕ) : 1 ≤ Real.log ((u+k : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ ((u+k : ℕ) : ℝ) := by
      have hu3 : (3 : ℝ) ≤ u := by exact_mod_cast hu
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      push_cast
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr he
  have hg (k : ℕ) : 0 ≤ g k := by dsimp [g]; positivity [hl k]
  have hg1 (k : ℕ) : g k ≤ 1 := by
    dsimp [g]
    exact (div_le_one (by linarith [hl k])).mpr (hl k)
  have hgstep (k : ℕ) (_hk : k < n) : g (k+1) ≤ g k := by
    dsimp [g]
    apply one_div_le_one_div_of_le (by linarith [hl k])
    apply Real.log_le_log
    · have : (0 : ℕ) < u+k := by omega
      exact_mod_cast this
    · exact_mod_cast (show u+k ≤ u+(k+1) by omega)
  have hvar := real_antitone_variation g n (fun k _ => hg k) hgstep
  have hloc (k : ℕ) (hk : k ≤ n) :
      ‖∑ j ∈ Finset.range k, thetaCoeff χ (u+j)‖ ≤ 2 * B := by
    have heq : (∑ j ∈ Finset.range k, thetaCoeff χ (u+j)) =
        (∑ j ∈ Finset.range (u+k), thetaCoeff χ j) -
          (∑ j ∈ Finset.range u, thetaCoeff χ j) := by
      rw [Finset.sum_range_add]
      simp only [add_sub_cancel_left]
    rw [heq]
    have hz := hb 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at hz
    exact (norm_sub_le _ _).trans (by linarith [hb k hk])
  have h := abel_bound (fun j => thetaCoeff χ (u+j))
    (fun k => ((g k : ℝ) : ℂ)) n (2*B) hloc
  have heq : (∑ k ∈ Finset.range n, thetaCoeff χ (u+k) * (g k : ℂ)) =
      ∑ k ∈ Finset.range n, primeCoeff χ (u+k) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hnlog : Real.log ((u+k : ℕ) : ℝ) ≠ 0 := by linarith [hl k]
    simp only [thetaCoeff, primeCoeff]
    split_ifs with hp
    · simp only [g, Complex.ofReal_div, Complex.ofReal_one]
      rw [mul_one_div, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hnlog)]
    · simp
  rw [heq] at h
  have hnorm : ‖((g n : ℝ) : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg n)] using hg1 n
  have hg01 := hg1 0
  nlinarith


set_option maxHeartbeats 800000 in
theorem prime_interval_twist (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ P : ℝ, 3 ≤ P → ∀ u v : ℕ,
        u ≤ v → P ≤ (u : ℝ) → (v : ℝ) ≤ 2*P → ∀ t : ℝ,
          ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
            χ (p : ZMod q) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
            C * Real.sqrt (3*P) * (Real.log (6*(q:ℝ)*P))^2 * (1+|t|) := by
  classical
  obtain ⟨C, hC, hb⟩ := theta_twisted_grh hGRH
  refine ⟨8*C, by positivity, ?_⟩
  intro q hq χ hχ P hP u v huv hPu hvP t
  have hu : 3 ≤ u := by exact_mod_cast (show (3 : ℝ) ≤ u by linarith)
  have hP0 : 0 < P := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let n := v-u+1
  let B := C * Real.sqrt (3*P) * (Real.log (6*(q:ℝ)*P))^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hglobal (k : ℕ) (hk : k ≤ n) :
      ‖∑ j ∈ Finset.range (u+k), thetaCoeff χ j‖ ≤ B := by
    have hX : 2 ≤ u+k-1 := by omega
    have hX2P : ((u+k-1 : ℕ) : ℝ) ≤ 3*P := by
      have huvk : u+k-1 ≤ v := by dsimp [n] at hk; omega
      have : ((u+k-1 : ℕ) : ℝ) ≤ v := by exact_mod_cast huvk
      linarith
    have hx0 : (0 : ℝ) < (u+k-1 : ℕ) := by exact_mod_cast (show 0 < u+k-1 by omega)
    have hsum : (∑ j ∈ Finset.range (u+k), thetaCoeff χ j) = thetaTwist χ (u+k-1) := by
      simp only [thetaTwist, Finset.sum_filter, thetaCoeff]
      rw [Nat.sub_add_cancel (show 1 ≤ u+k by omega)]
    rw [hsum]
    apply (hb q χ hχ (u+k-1) hX).trans
    have hs := Real.sqrt_le_sqrt hX2P
    have hl : Real.log (2*(q:ℝ)*(u+k-1 : ℕ)) ≤ Real.log (6*(q:ℝ)*P) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hl0 := log_ge_one (q := q) hX
    dsimp [B]
    gcongr
  have hlocal (k : ℕ) (hk : k ≤ n) :
      ‖∑ j ∈ Finset.range k, primeCoeff χ (u+j)‖ ≤ 4*B :=
    unweight_range χ u k hu B (fun j hj => hglobal j (hj.trans hk))
  have hvar : (∑ k ∈ Finset.range n, ‖phase (u+(k+1)) t - phase (u+k) t‖) ≤ 2*|t| := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, |t|/P := by
        apply Finset.sum_le_sum
        intro k hk
        have huk : 3 ≤ u+k := by omega
        have hstep := phase_step huk t
        rw [show u+k+1 = u+(k+1) by omega] at hstep
        apply hstep.trans
        apply div_le_div_of_nonneg_left (abs_nonneg t) hP0
        have : (u : ℝ) ≤ ((u+k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right u k)
        linarith
      _ = (n : ℝ) * (|t|/P) := by simp [nsmul_eq_mul]
      _ ≤ 2*|t| := by
        have hn : (n : ℝ) ≤ 2*P := by
          have hnv : n ≤ v := by dsimp [n]; omega
          have : (n : ℝ) ≤ v := by exact_mod_cast hnv
          linarith
        calc
          _ ≤ (2*P) * (|t|/P) := mul_le_mul_of_nonneg_right hn (by positivity)
          _ = 2*|t| := by field_simp
  have hab := abel_bound (fun j => primeCoeff χ (u+j))
    (fun k => phase (u+k) t) n (4*B) hlocal
  simp only [phase_norm] at hab
  have hbound : ‖∑ k ∈ Finset.range n, primeCoeff χ (u+k) * phase (u+k) t‖ ≤
      (8*C) * Real.sqrt (3*P) * (Real.log (6*(q:ℝ)*P))^2 * (1+|t|) := by
    have hle : 4*B*(1+∑ k ∈ Finset.range n, ‖phase (u+(k+1)) t-phase (u+k) t‖) ≤
        8*B*(1+|t|) := by nlinarith
    exact hab.trans (hle.trans_eq (by dsimp [B]; ring))
  convert hbound using 1
  congr 1
  rw [Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun k _ => u+k)
  · intro k hk
    have := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [n] at this; omega⟩
  · intro a ha b hb heq
    omega
  · intro b hb
    have hb' := Finset.mem_Icc.mp hb
    refine ⟨b-u, Finset.mem_range.mpr (by dsimp [n]; omega), by omega⟩
  · intro k hk
    simp only [primeCoeff]
    split_ifs with hp
    · congr 1
      dsimp [phase]
      congr 1
      push_cast
      ring
    · simp

end KcCharacterSums




open Filter
open scoped Topology

namespace KcCharacterFinal

set_option maxHeartbeats 800000 in
theorem scalar_bound {C K L P A ell T : ℝ}
    (hC : 0 < C) (hK : 0 < K) (hL : 5 ≤ L) (hA : 0 < A)
    (hconst : 4*C*K^2 ≤ L^2) (hP : L^(4*A+8) ≤ P)
    (hell0 : 0 ≤ ell) (hell : ell ≤ K*L)
    (hT0 : 0 ≤ T) (hT : T ≤ L^A) :
    C * Real.sqrt (3*P) * ell^2 * (1+T) ≤ P * L^(-A) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hP0 : 0 < P := (Real.rpow_pos_of_pos hL0 _).trans_le hP
  have hpow : (L^(2*A+4))^2 = L^(4*A+8) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hs : L^(2*A+4) ≤ Real.sqrt P := by
    have hr := Real.sq_sqrt hP0.le
    have hp0 := Real.rpow_pos_of_pos hL0 (2*A+4)
    nlinarith [Real.sqrt_nonneg P]
  have hmargin : 4*C*K^2 * L^(2*A+2) ≤ Real.sqrt P := by
    calc
      _ ≤ L^2 * L^(2*A+2) := mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hL0.le _)
      _ = L^(2*A+4) := by
        rw [← Real.rpow_two, ← Real.rpow_add hL0]
        congr 1
        ring
      _ ≤ _ := hs
  have hdone : 4*C*K^2 * Real.sqrt P * L^(A+2) ≤ P*L^(-A) := by
    have h := mul_le_mul_of_nonneg_right hmargin
      (mul_nonneg (Real.sqrt_nonneg P) (Real.rpow_nonneg hL0.le (-A)))
    have he1 : 4*C*K^2 * L^(2*A+2) * (Real.sqrt P * L^(-A)) =
        4*C*K^2 * Real.sqrt P * L^(A+2) := by
      calc
        _ = 4*C*K^2 * Real.sqrt P * (L^(2*A+2) * L^(-A)) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 2; ring
    have he2 : Real.sqrt P * (Real.sqrt P * L^(-A)) = P*L^(-A) := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt hP0.le]
    rwa [he1, he2] at h
  have hsq3 : Real.sqrt (3*P) ≤ 2*Real.sqrt P := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 3*P by positivity), Real.sq_sqrt hP0.le,
      Real.sqrt_nonneg (3*P), Real.sqrt_nonneg P]
  have hAp : 1 ≤ L^A := Real.one_le_rpow hL1 hA.le
  have hfreq : 1+T ≤ 2*L^A := by linarith
  have hellsq : ell^2 ≤ (K*L)^2 := pow_le_pow_left₀ hell0 hell 2
  calc
    _ ≤ C * (2*Real.sqrt P) * (K*L)^2 * (2*L^A) := by gcongr
    _ = 4*C*K^2 * Real.sqrt P * L^(A+2) := by
      rw [Real.rpow_add hL0, Real.rpow_two]
      ring
    _ ≤ _ := hdone

set_option maxHeartbeats 800000 in
theorem parameter_bounds {β A₀ A₁ θ L N P lam κ : ℝ}
    (hβ : β < 1) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁) (hθ : θ < 1/2)
    (hL : 5 ≤ L) (hN : 0 < N) (hLN : Real.log N = L)
    (hlamlo : (A₁+4)/(1-max ((1+β)/2) (5/6)) * Real.log L ≤ lam)
    (hlamhi : lam ≤ L^θ)
    (hPlo : Real.exp lam / 2 ≤ P) (hPhi : P ≤ Real.exp (2*lam))
    (hκ : 1 ≤ κ) (hκhi : κ ≤ L^A₀) :
    L^(4*A₁+8) ≤ P ∧ 3 ≤ P ∧ P ≤ N ∧
      0 ≤ Real.log (6*(N*κ)*P) ∧ Real.log (6*(N*κ)*P) ≤ (A₀+4)*L := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hb1 : max ((1+β)/2) (5/6) < 1 := max_lt (by linarith) (by norm_num)
  have hb2 : 5/6 ≤ max ((1+β)/2) (5/6) := le_max_right _ _
  have hden : 0 < 1-max ((1+β)/2) (5/6) := by linarith
  have hbcoef : 6*(A₁+4) ≤ (A₁+4)/(1-max ((1+β)/2) (5/6)) := by
    apply (le_div_iff₀ hden).mpr
    nlinarith
  have hlam : (6*A₁+24)*Real.log L ≤ lam := by
    have hmul := mul_le_mul_of_nonneg_right hbcoef hlogL
    nlinarith
  have hpowlo : L^(6*A₁+24) / 2 ≤ P := by
    apply le_trans _ hPlo
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hbig : L^(4*A₁+8) ≤ P := by
    calc
      _ ≤ L^(4*A₁+8) * L := le_mul_of_one_le_right (Real.rpow_nonneg hL0.le _) hL1
      _ = L^(4*A₁+9) := by rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
      _ ≤ L^(6*A₁+24) / 2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        calc
          L^(4*A₁+9)*2 ≤ L^(4*A₁+9)*L := mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hL0.le _)
          _ = L^(4*A₁+10) := by rw [← Real.rpow_add_one hL0.ne']; congr 1; ring
          _ ≤ L^(6*A₁+24) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ P := hpowlo
  have hP3 : 3 ≤ P := by
    have he : L^(1:ℝ) ≤ L^(4*A₁+8) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_one] at he
    linarith
  have hP0 : 0 < P := by linarith
  have hhalf : L^θ ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hθ.le
  have hsL : 2*Real.sqrt L ≤ L := by
    nlinarith [Real.sq_sqrt hL0.le, Real.sqrt_nonneg L]
  have hPN : P ≤ N := by
    apply hPhi.trans
    rw [← Real.exp_log hN]
    apply Real.exp_le_exp.mpr
    rw [hLN]
    linarith
  have hq0 : 0 < N*κ := mul_pos hN (by linarith)
  have hNbig : 1 ≤ N := by
    apply (Real.log_nonneg_iff hN).mp
    rw [hLN]
    linarith
  have harg0 : 0 < 6*(N*κ)*P := by positivity
  have hlog0 : 0 ≤ Real.log (6*(N*κ)*P) :=
    Real.log_nonneg (by nlinarith)
  have hqhi : N*κ ≤ N*L^A₀ := mul_le_mul_of_nonneg_left hκhi hN.le
  have hloghi : Real.log (6*(N*κ)*P) ≤ Real.log (6*N^2*L^A₀) := by
    apply Real.log_le_log harg0
    calc
      _ ≤ 6*(N*L^A₀)*N := by gcongr
      _ = _ := by ring
  have hlog6 : Real.log 6 ≤ 5 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6); linarith
  have hlogself : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
  have hlogeq : Real.log (6*N^2*L^A₀) = Real.log 6 + 2*L + A₀*Real.log L := by
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hL0 _).ne',
      Real.log_mul (by norm_num) (pow_ne_zero _ hN.ne'), Real.log_pow, hLN,
      Real.log_rpow hL0]
    norm_num
  refine ⟨hbig, hP3, hPN, hlog0, ?_⟩
  rw [hlogeq] at hloghi
  nlinarith [mul_le_mul_of_nonneg_left hlogself hA₀.le]

end KcCharacterFinal



theorem Conjectures.Goldbach.KcTargetLem23CharacterSumsV2 :
∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
∀ (A₀ A₁ θ₂ : ℝ), 0 < A₀ → 0 < A₁ → 0 < θ₂ → θ₂ < 1 / 2 →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 3 ≤ N →
    let L := Real.log (N : ℝ);
    ∀ lam : ℝ, (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam → lam ≤ L ^ θ₂ →
      ∀ κ : ℕ, 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ →
        ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
          ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P : ℝ, Real.exp lam / 2 ≤ P → P ≤ Real.exp (2 * lam) →
            ∀ u v : ℕ, u ≤ v → P ≤ (u : ℝ) → (v : ℝ) < 2 * P →
              ‖∑ p ∈ (Finset.Icc u v).filter (fun p : ℕ => Nat.Prime p),
                (χ (p : ZMod (N * κ))) * Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤ P * L ^ (-A₁) := by
  classical
  intro β hβ hnon A₀ A₁ θ hA₀ hA₁ hθ0 hθ
  have hGRH : Goldbach.GRH := by
    intro q hq χ s hs0 hs1 hz
    exact LFunction_eq_zero_re q χ s hs0 hs1 hz
  obtain ⟨C, hC, hb⟩ := KcCharacterSums.prime_interval_twist hGRH
  let K := A₀+4
  let D := 4*C*K^2
  have hK : 0 < K := by dsimp [K]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have he : ∀ᶠ N : ℕ in atTop, max 5 (Real.sqrt D) ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  refine ⟨N₀, ?_⟩
  intro N hN hN3
  dsimp only
  intro lam hlamlo hlamhi κ hκ hκhi hq χ hχ t ht P hPlo hPhi u v huv hPu hvP
  have hL5 : 5 ≤ Real.log (N:ℝ) := (le_max_left _ _).trans (hN₀ N hN)
  have hsD : Real.sqrt D ≤ Real.log (N:ℝ) := (le_max_right _ _).trans (hN₀ N hN)
  have hconst : 4*C*K^2 ≤ (Real.log (N:ℝ))^2 := by
    have hh := Real.sq_sqrt hD
    dsimp [D] at hsD hh
    nlinarith [Real.sqrt_nonneg (4*C*K^2)]
  have hNpos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkreal : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  have hp := KcCharacterFinal.parameter_bounds hβ hA₀ hA₁ hθ hL5 hNpos rfl
    hlamlo hlamhi hPlo hPhi hkreal hκhi
  have hell0 : 0 ≤ Real.log (6*((N*κ:ℕ):ℝ)*P) := by
    simpa only [Nat.cast_mul] using hp.2.2.2.1
  have hell : Real.log (6*((N*κ:ℕ):ℝ)*P) ≤ K*Real.log (N:ℝ) := by
    simpa only [Nat.cast_mul, K] using hp.2.2.2.2
  exact (hb (N*κ) χ hχ P hp.2.1 u v huv hPu hvP.le t).trans
    (KcCharacterFinal.scalar_bound hC hK hL5 hA₁ hconst hp.1 hell0 hell (abs_nonneg t) ht)


