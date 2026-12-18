import Mathlib
import Conjectures.ArxivProblems.CycleNoMixing.OddChords
import Conjectures.ArxivProblems.CycleNoMixing.NewtonObstruction
import Conjectures.ArxivProblems.CycleNoMixing.TrdegPrincipal

/-!
# No Exact Uniform Mixing on Cycles `C_n` for `n ≥ 5`

Proves `Conjectures.ArxivProblems.CycleNoMixing` (Ahmadi–Belk–Tamon–Wendler Conjecture 1):
for every `n ≥ 5` and every `t > 0`, the continuous-time quantum walk
`U(t) = exp(-i t · (1/2) A(C_n))` starting at vertex `0` is never exactly uniform.

## Proof Architecture
1. **DFT Diagonalization (`cycle_dft_entry`)**: Diagonalizes `(1/2) A(C_n)` by the unnormalized
   Fourier matrix `F_{j,r} = ζ^{jr}` (`ζ = e^{2πi/n}`), expressing the uniformity condition as
   `‖∑_r ζ^{jr} u_r‖² = n` for all `j : Fin n`, where `u_r = exp(-i t cos(2π r/n))`.
2. **Even `n ≥ 6` (`no_mixing_even`)**: Half-shift symmetry `u_{r+n/2} = star(u_r)` forces
   `S_j² = (-1)^j n`, making every `S_j` and (by inverse DFT) every `u_r` algebraic over `ℚ`.
   - For `n = 6`, direct evaluation of `S_0` and `S_2` in terms of `cos(t/2)` yields an
     immediate polynomial contradiction.
   - For even `n ≥ 8`, `cos(2π/n)` is irrational and algebraic, contradicting
     `schanuel_not_both_alg` (`TrdegPrincipal.lean`, via `Conjectures.Goldbach.OaiDec12B19Schanuel`).
3. **Odd `n ≥ 5` (`no_mixing_odd`)**: Inverse DFT turns uniformity into autocorrelation vanishing
   `∑_r u_{r+m} u_r⁻¹ = 0` for all nonzero `m : ZMod n`. Writing `cos(2π r/n) = ∑_a c_{r,a} β_a`
   in a cleared-denominator `ℚ`-basis `β : Fin d → ℝ` (`d ≥ 2`), Schanuel's conjecture gives
   `trdeg_ℚ ℚ(w_1,…,w_d) ≥ d - 1` (`schanuel_trdeg_ge_sub_one`), forcing a single non-monomial
   polynomial `Q` to divide all cleared autocorrelation polynomials (`exists_irred_nonmonomial_dvd_all`).
   Together with `no_parallel_chords_odd` (`OddChords.lean`), this contradicts
   `newton_obstruction_odd` (`NewtonObstruction.lean`).
-/

noncomputable section

namespace CycleNoMixing

open scoped BigOperators Matrix

/-! ### Section 1: DFT Diagonalization of `SimpleGraph.cycleGraph n` -/

private lemma geom_sum_fin_eq_zero {n : ℕ} {w : ℂ} (hwn : w ^ n = 1) (hw1 : w ≠ 1) :
    ∑ r : Fin n, w ^ r.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => w ^ k), geom_sum_eq hw1, hwn, sub_self, zero_div]

private lemma exp_two_pi_mul_add_inv {n : ℕ} (r : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    ζ ^ r + (ζ ^ r)⁻¹ = ((2 * Real.cos (2 * Real.pi * (r : ℝ) / n) : ℝ) : ℂ) := by
  intro ζ
  let x : ℝ := 2 * Real.pi * (r : ℝ) / n
  have h1 : ζ ^ r = Complex.exp ((x : ℂ) * Complex.I) := by
    simp only [ζ, x, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h2 : (ζ ^ r)⁻¹ = Complex.exp (-(x : ℂ) * Complex.I) := by
    rw [h1, ← Complex.exp_neg]; congr 1; ring
  rw [h2, h1, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  ring

private lemma pow_mod_eq_pow_of_pow_eq_one {z : ℂ} {n : ℕ} (hzn : z ^ n = 1) (k : ℕ) :
    z ^ (k % n) = z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hzn, one_pow, one_mul]

/-- Exact DFT formula for column `0` of `exp((-i t) • (2⁻¹ • adjMatrix (cycleGraph n)))`. -/
lemma cycle_dft_entry {n : ℕ} (hn5 : 5 ≤ n) (t : ℝ) (j : Fin n) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ)))
        j ⟨0, by omega⟩ =
      (n : ℂ)⁻¹ * ∑ r : Fin n,
        (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
          Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ)) := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  let F : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => ζ ^ (a.val * b.val)
  let F_inv : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b => (n : ℂ)⁻¹ * (ζ ^ (a.val * b.val))⁻¹
  have hFF : F * F_inv = 1 := by
    ext a b
    simp only [Matrix.mul_apply, F, F_inv, Matrix.of_apply, Matrix.one_apply]
    have hpull : ∑ r : Fin n, ζ ^ (a.val * r.val) * ((n : ℂ)⁻¹ * (ζ ^ (r.val * b.val))⁻¹) =
        (n : ℂ)⁻¹ * ∑ r : Fin n, (ζ ^ a.val * (ζ ^ b.val)⁻¹) ^ r.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← pow_mul, inv_pow, ← pow_mul, mul_comm r.val b.val]; ring
    rw [hpull]
    by_cases hab : a = b
    · subst hab
      simp only [mul_inv_cancel₀ (pow_ne_zero _ hζ_ne), one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
      exact inv_mul_cancel₀ hn_ne
    · simp only [hab, ↓reduceIte]
      have hw1 : ζ ^ a.val * (ζ ^ b.val)⁻¹ ≠ 1 := by
        intro h
        have heq : ζ ^ a.val = ζ ^ b.val := by
          have := congrArg (· * ζ ^ b.val) h
          simpa [inv_mul_cancel_right₀ (pow_ne_zero _ hζ_ne)] using this
        have hval := hprim.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) heq
        exact hab (Fin.ext hval)
      have hwn : (ζ ^ a.val * (ζ ^ b.val)⁻¹) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a.val n, mul_comm b.val n,
          pow_mul, pow_mul, hζn, one_pow, one_pow, inv_one, mul_one]
      rw [geom_sum_fin_eq_zero hwn hw1, mul_zero]
  have hF'F : F_inv * F = 1 := by
    ext a b
    simp only [Matrix.mul_apply, F, F_inv, Matrix.of_apply, Matrix.one_apply]
    have hpull : ∑ k : Fin n, (n : ℂ)⁻¹ * (ζ ^ (a.val * k.val))⁻¹ * ζ ^ (k.val * b.val) =
        (n : ℂ)⁻¹ * ∑ k : Fin n, ((ζ ^ a.val)⁻¹ * ζ ^ b.val) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm k.val b.val]; ring
    rw [hpull]
    by_cases hab : a = b
    · subst hab
      simp only [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_pow, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
      exact inv_mul_cancel₀ hn_ne
    · simp only [hab, ↓reduceIte]
      have hw1 : (ζ ^ a.val)⁻¹ * ζ ^ b.val ≠ 1 := by
        intro h
        have heq : ζ ^ b.val = ζ ^ a.val := by
          have := congrArg (ζ ^ a.val * ·) h
          simpa [mul_inv_cancel_left₀ (pow_ne_zero _ hζ_ne)] using this
        have hval := hprim.injOn_pow
          (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt)) heq
        exact hab (Fin.ext hval.symm)
      have hwn : ((ζ ^ a.val)⁻¹ * ζ ^ b.val) ^ n = 1 := by
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm a.val n, mul_comm b.val n,
          pow_mul, pow_mul, hζn, one_pow, one_pow, inv_one, mul_one]
      rw [geom_sum_fin_eq_zero hwn hw1, mul_zero]
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨F, F_inv, hFF, hF'F⟩
  let lam : Fin n → ℂ := fun r => (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ)
  have hAF : ((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ) * F = F * Matrix.diagonal lam := by
    have : NeZero n := ⟨hn_pos.ne'⟩
    ext a r
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
      F, Matrix.of_apply, lam]
    have h1val : (1 : Fin n).val = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hfilt : (Finset.univ.filter fun k : Fin n => (SimpleGraph.cycleGraph n).Adj a k) =
        {a + 1, a - 1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.cycleGraph_adj']
      constructor
      · rintro (h | h)
        · right
          have h1 : a - k = 1 := Fin.ext (by rw [h, h1val])
          calc k = a - (a - k) := by abel
            _ = a - 1 := by rw [h1]
        · left
          have h1 : k - a = 1 := Fin.ext (by rw [h, h1val])
          calc k = (k - a) + a := by abel
            _ = a + 1 := by rw [h1, add_comm]
      · rintro (rfl | rfl)
        · right; rw [add_sub_cancel_left, h1val]
        · left; rw [sub_sub_cancel, h1val]
    have hne_pm : a + 1 ≠ a - 1 := by
      intro h
      have h2 : (1 : Fin n) + 1 = 0 := by
        rw [← add_right_inj a]
        calc a + ((1 : Fin n) + 1) = (a + 1) + 1 := by abel
          _ = (a - 1) + 1 := by rw [h]
          _ = a + 0 := by abel
      have h2v : ((1 : Fin n) + 1).val = 2 := by
        rw [Fin.val_add, h1val]; exact Nat.mod_eq_of_lt (by omega)
      rw [h2, Fin.val_zero] at h2v
      omega
    have hsum : ∑ k : Fin n, (2 : ℂ)⁻¹ * (if (SimpleGraph.cycleGraph n).Adj a k then (1 : ℂ) else 0) *
          ζ ^ (k.val * r.val) =
        (2 : ℂ)⁻¹ * (ζ ^ ((a + 1).val * r.val) + ζ ^ ((a - 1).val * r.val)) := by
      have hpull : ∑ k : Fin n, (2 : ℂ)⁻¹ * (if (SimpleGraph.cycleGraph n).Adj a k then (1 : ℂ) else 0) *
            ζ ^ (k.val * r.val) =
          (2 : ℂ)⁻¹ * ∑ k : Fin n, if (SimpleGraph.cycleGraph n).Adj a k then ζ ^ (k.val * r.val) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hpull, ← Finset.sum_filter, hfilt, Finset.sum_pair hne_pm]
    rw [hsum]
    have hplus : ζ ^ ((a + 1).val * r.val) = ζ ^ (a.val * r.val) * ζ ^ r.val := by
      have hv : (a + 1).val = (a.val + 1) % n := by rw [Fin.val_add, h1val]
      rw [hv, ← pow_mod_eq_pow_of_pow_eq_one hζn, Nat.mod_mul_mod,
        pow_mod_eq_pow_of_pow_eq_one hζn, add_mul, one_mul, pow_add]
    have hminus : ζ ^ ((a - 1).val * r.val) = ζ ^ (a.val * r.val) * (ζ ^ r.val)⁻¹ := by
      have ha_eq : (a - 1) + 1 = a := sub_add_cancel a 1
      have hv : ((a - 1).val + 1) % n = a.val := by
        have h := congrArg Fin.val ha_eq
        rwa [Fin.val_add, h1val] at h
      have hmul : ζ ^ ((a - 1).val * r.val) * ζ ^ r.val = ζ ^ (a.val * r.val) := by
        rw [← pow_add, show (a - 1).val * r.val + r.val = ((a - 1).val + 1) * r.val by ring,
          ← pow_mod_eq_pow_of_pow_eq_one hζn, ← Nat.mod_mul_mod, hv,
          pow_mod_eq_pow_of_pow_eq_one hζn]
      apply mul_right_cancel₀ (pow_ne_zero r.val hζ_ne)
      rw [hmul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero r.val hζ_ne), mul_one]
    rw [hplus, hminus]
    have hcos := exp_two_pi_mul_add_inv (n := n) r.val
    dsimp only at hcos
    have hcos' : ζ ^ r.val + (ζ ^ r.val)⁻¹ = 2 * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ) := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using hcos
    calc (2 : ℂ)⁻¹ * (ζ ^ (a.val * r.val) * ζ ^ r.val + ζ ^ (a.val * r.val) * (ζ ^ r.val)⁻¹)
        = (2 : ℂ)⁻¹ * (ζ ^ (a.val * r.val) * (ζ ^ r.val + (ζ ^ r.val)⁻¹)) := by ring
      _ = (2 : ℂ)⁻¹ * (ζ ^ (a.val * r.val) * (2 * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))) := by
            rw [hcos']
      _ = ζ ^ (a.val * r.val) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ) := by ring
  have hconj : (-Complex.I * (t : ℂ)) • ((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun r : Fin n => (-Complex.I * (t : ℂ)) * lam r) *
        (↑U⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
    have hA_eq : (2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ =
        F * Matrix.diagonal lam * F_inv := by
      calc (2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ
          = ((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ) * (F * F_inv) := by rw [hFF, Matrix.mul_one]
        _ = (((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ) * F) * F_inv := by rw [Matrix.mul_assoc]
        _ = F * Matrix.diagonal lam * F_inv := by rw [hAF]
    rw [hA_eq]
    change (-Complex.I * (t : ℂ)) • (F * Matrix.diagonal lam * F_inv) =
      F * Matrix.diagonal (fun r : Fin n => (-Complex.I * (t : ℂ)) * lam r) * F_inv
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    rfl
  rw [hconj, Matrix.exp_units_conj U, Matrix.exp_diagonal]
  change (F * Matrix.diagonal (NormedSpace.exp (fun r : Fin n => (-Complex.I * (t : ℂ)) * lam r)) *
      F_inv) j ⟨0, by omega⟩ = _
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, F, F_inv, Matrix.of_apply, mul_zero, pow_zero, inv_one, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hexp_r : NormedSpace.exp (fun r : Fin n => (-Complex.I * (t : ℂ)) * lam r) r =
      Complex.exp ((-Complex.I * (t : ℂ)) * lam r) := by
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [hexp_r]
  ring

/-! ### Section 2: Algebraicity and Irrationality of `cos(2π r / n)` -/

private lemma isIntegral_rat_root_of_unity {z : ℂ} {n : ℕ} (hn : 0 < n) (hzn : z ^ n = 1) :
    IsIntegral ℚ z := by
  refine ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', ?_⟩
  simp [hzn]

lemma isAlgebraic_cos_two_pi_mul {n : ℕ} (hn : 0 < n) (r : ℕ) :
    IsAlgebraic ℚ ((Real.cos (2 * Real.pi * (r : ℝ) / n) : ℝ) : ℂ) := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have h1 : IsIntegral ℚ (ζ ^ r) := isIntegral_rat_root_of_unity hn (by
    rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow])
  have h2 : IsIntegral ℚ ((ζ ^ r)⁻¹) := isIntegral_rat_root_of_unity hn (by
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow, inv_one])
  have hsum : IsIntegral ℚ (ζ ^ r + (ζ ^ r)⁻¹) := h1.add h2
  have hcos : ((Real.cos (2 * Real.pi * (r : ℝ) / n) : ℝ) : ℂ) =
      (algebraMap ℚ ℂ (2⁻¹ : ℚ)) * (ζ ^ r + (ζ ^ r)⁻¹) := by
    rw [exp_two_pi_mul_add_inv (n := n) r]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, map_inv₀, map_ofNat]
    ring
  rw [hcos]
  exact (isIntegral_algebraMap.mul hsum).isAlgebraic

lemma cos_two_pi_div_irrational {n : ℕ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) :
    ¬ ∃ q : ℚ, (q : ℝ) = Real.cos (2 * Real.pi / n) := by
  rintro ⟨q, hq⟩
  have hn_pos : 0 < n := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hz_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn_pos.ne', by simp [hprim.pow_eq_one]⟩
  have hzi_int : IsIntegral ℤ ζ⁻¹ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn_pos.ne', by
      simp [inv_pow, hprim.pow_eq_one]⟩
  have h2q_int_C : IsIntegral ℤ (((2 * q : ℚ) : ℂ)) := by
    have heq : (((2 * q : ℚ) : ℂ)) = ζ + ζ⁻¹ := by
      have h1 := exp_two_pi_mul_add_inv (n := n) 1
      dsimp only at h1
      simp only [pow_one, Nat.cast_one, mul_one] at h1
      rw [h1, ← hq]
      push_cast; ring
    rw [heq]
    exact hz_int.add hzi_int
  have h2q_int_Q : IsIntegral ℤ (2 * q : ℚ) := by
    rcases h2q_int_C with ⟨P, hPmon, hP0⟩
    refine ⟨P, hPmon, ?_⟩
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero]
    have heval : ((Polynomial.eval₂ (algebraMap ℤ ℚ) (2 * q) P : ℚ) : ℂ) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) ((2 * q : ℚ) : ℂ) P := by
      change (algebraMap ℚ ℂ) (Polynomial.eval₂ (algebraMap ℤ ℚ) (2 * q) P) = _
      rw [Polynomial.hom_eval₂]
      congr 1
    exact heval.trans hP0
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2q_int_Q
  have hk_real : (k : ℝ) = 2 * Real.cos (2 * Real.pi / n) := by
    have h1 : ((k : ℚ) : ℝ) = ((2 * q : ℚ) : ℝ) := congrArg Rat.cast hk
    rw [Rat.cast_intCast, Rat.cast_mul, Rat.cast_ofNat, hq] at h1
    exact h1
  have hpi := Real.pi_pos
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  by_cases h5 : n = 5
  · subst h5
    have hlt1 : Real.pi / 3 < 2 * Real.pi / (5 : ℕ) := by norm_num; linarith
    have hlt2 : 2 * Real.pi / (5 : ℕ) < Real.pi / 2 := by norm_num; linarith
    have hc1 : Real.cos (2 * Real.pi / (5 : ℕ)) < Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt1
    have hc2 : Real.cos (Real.pi / 2) < Real.cos (2 * Real.pi / (5 : ℕ)) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt2
    rw [Real.cos_pi_div_three] at hc1
    rw [Real.cos_pi_div_two] at hc2
    have h0 : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 : (k : ℝ) < 1 := by linarith
    have hk0 : (0 : ℤ) < k := by exact_mod_cast h0
    have hk1 : k < 1 := by exact_mod_cast h1
    omega
  · have hn7 : 7 ≤ n := by omega
    have hlt1 : (0 : ℝ) < 2 * Real.pi / n := by positivity
    have hlt2 : 2 * Real.pi / n < Real.pi / 3 := by
      rw [div_lt_div_iff₀ hn_real (by norm_num)]
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
      nlinarith
    have hc1 : Real.cos (2 * Real.pi / n) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ hlt1
    have hc2 : Real.cos (Real.pi / 3) < Real.cos (2 * Real.pi / n) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt2
    rw [Real.cos_zero] at hc1
    rw [Real.cos_pi_div_three] at hc2
    have h1 : (1 : ℝ) < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have hk1 : (1 : ℤ) < k := by exact_mod_cast h1
    have hk2 : k < 2 := by exact_mod_cast h2
    omega

/-! ### Section 3: Even Cycles (`n ≥ 6` even) -/

private lemma star_exp_neg_I_mul_real (x : ℝ) :
    star (Complex.exp ((-Complex.I * (x : ℂ)))) = Complex.exp ((Complex.I * (x : ℂ))) := by
  change (starRingEnd ℂ) (Complex.exp ((-Complex.I * (x : ℂ)))) = _
  rw [← Complex.exp_conj]
  simp [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]

private lemma star_exp_two_pi_pow {n : ℕ} (k : ℕ) :
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    star (ζ ^ k) = (ζ ^ k)⁻¹ := by
  intro ζ
  have h1 : ζ ^ k = Complex.exp ((2 * Real.pi * (k : ℝ) / n : ℝ) * Complex.I) := by
    simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [h1, ← Complex.exp_neg]
  change (starRingEnd ℂ) _ = _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1; ring

private lemma even_sum_sq_eq {n : ℕ} (hn5 : 5 ≤ n) (hneven : Even n) (t : ℝ)
    (hmix : ∀ j : Fin n,
      ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖ ^ 2 =
        (n : ℝ)) :
    ∀ j : Fin n,
      (∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))) ^ 2 =
        ((-1 : ℂ) ^ j.val) * (n : ℂ) := by
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  rcases hneven with ⟨m, hm⟩
  have hn2m : n = 2 * m := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζm : ζ ^ m = -1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I / n) = Real.pi * Complex.I := by
      have hn' : (n : ℂ) = 2 * (m : ℂ) := by exact_mod_cast hn2m
      have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hn']; field_simp [hm']
    rw [harg, Complex.exp_pi_mul_I]
  let u : Fin n → ℂ := fun r =>
    Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))
  let S : Fin n → ℂ := fun j => ∑ r : Fin n, ζ ^ (j.val * r.val) * u r
  intro j
  let mFin : Fin n := ⟨m, by omega⟩
  let σ : Fin n ≃ Fin n :=
    { toFun := fun r => -r + mFin
      invFun := fun r => -r + mFin
      left_inv := fun r => by
        calc -(-r + mFin) + mFin = r - mFin + mFin := by abel
          _ = r := sub_add_cancel r mFin
      right_inv := fun r => by
        calc -(-r + mFin) + mFin = r - mFin + mFin := by abel
          _ = r := sub_add_cancel r mFin }
  have hstar_S : star (S j) = ((-1 : ℂ) ^ j.val) * S j := by
    have hterm : ∀ r : Fin n,
        star (ζ ^ (j.val * r.val) * u r) = ((-1 : ℂ) ^ j.val) * (ζ ^ (j.val * (σ r).val) * u (σ r)) := by
      intro r
      have hσ_val : ((σ r).val + r.val) % n = m := by
        have hadd : σ r + r = mFin := by simp [σ]
        have h := congrArg Fin.val hadd
        simpa [Fin.val_add, mFin] using h
      have hζ_star : star (ζ ^ (j.val * r.val)) = ((-1 : ℂ) ^ j.val) * ζ ^ (j.val * (σ r).val) := by
        rw [star_exp_two_pi_pow]
        apply mul_right_cancel₀ (pow_ne_zero (j.val * r.val) hζ_ne)
        rw [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), mul_assoc, ← pow_add,
          show j.val * (σ r).val + j.val * r.val = ((σ r).val + r.val) * j.val by ring,
          pow_mul, ← pow_mod_eq_pow_of_pow_eq_one hζn ((σ r).val + r.val), hσ_val, hζm,
          ← mul_pow]
        norm_num
      have hu_star : star (u r) = u (σ r) := by
        have hcos_neg : Real.cos (2 * Real.pi * ((σ r).val : ℝ) / n) =
            -Real.cos (2 * Real.pi * (r.val : ℝ) / n) := by
          have hdiv : ((σ r).val + r.val : ℕ) = m + n * (((σ r).val + r.val) / n) := by
            have := Nat.div_add_mod ((σ r).val + r.val) n
            rw [hσ_val] at this; omega
          have hdivR : ((σ r).val : ℝ) + (r.val : ℝ) = (m : ℝ) + (n : ℝ) * ((((σ r).val + r.val) / n : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
          have harg : 2 * Real.pi * ((σ r).val : ℝ) / n =
              ((((σ r).val + r.val) / n : ℕ) : ℝ) * (2 * Real.pi) +
              (Real.pi - 2 * Real.pi * (r.val : ℝ) / n) := by
            have h1 : ((σ r).val : ℝ) = (m : ℝ) + (n : ℝ) * ((((σ r).val + r.val) / n : ℕ) : ℝ) - (r.val : ℝ) := by
              linarith
            rw [h1]; field_simp [hn']; rw [show (n : ℝ) = 2 * (m : ℝ) by exact_mod_cast hn2m]; ring
          rw [harg, add_comm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
        dsimp only [u]
        have h1 : (-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ) =
            -Complex.I * ((t * Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1, star_exp_neg_I_mul_real, hcos_neg]
        congr 1; push_cast; ring
      rw [star_mul', hζ_star, hu_star, mul_assoc]
    calc star (S j) = ∑ r : Fin n, star (ζ ^ (j.val * r.val) * u r) := by
            simp only [S, star_sum]
      _ = ∑ r : Fin n, ((-1 : ℂ) ^ j.val) * (ζ ^ (j.val * (σ r).val) * u (σ r)) :=
            Finset.sum_congr rfl fun r _ => hterm r
      _ = ((-1 : ℂ) ^ j.val) * ∑ r : Fin n, ζ ^ (j.val * (σ r).val) * u (σ r) := by
            rw [Finset.mul_sum]
      _ = ((-1 : ℂ) ^ j.val) * S j :=
            congrArg (((-1 : ℂ) ^ j.val) * ·) (Equiv.sum_comp σ (fun r => ζ ^ (j.val * r.val) * u r))
  have hnorm : S j * star (S j) = (n : ℂ) := by
    have h1 : S j * star (S j) = ((‖S j‖ ^ 2 : ℝ) : ℂ) := by
      change S j * (starRingEnd ℂ) (S j) = _
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]; exact_mod_cast hmix j
  have h2 : ((-1 : ℂ) ^ j.val) * S j ^ 2 = (n : ℂ) := by
    calc ((-1 : ℂ) ^ j.val) * S j ^ 2 = S j * (((-1 : ℂ) ^ j.val) * S j) := by ring
      _ = S j * star (S j) := by rw [← hstar_S]
      _ = (n : ℂ) := hnorm
  calc S j ^ 2 = ((-1 : ℂ) ^ j.val) * (((-1 : ℂ) ^ j.val) * S j ^ 2) := by
          rw [← mul_assoc, ← sq, ← pow_mul, mul_comm j.val 2, pow_mul]; norm_num
    _ = ((-1 : ℂ) ^ j.val) * (n : ℂ) := by rw [h2]

private lemma no_mixing_six (t : ℝ)
    (hS_sq : ∀ j : Fin 6,
      (∑ r : Fin 6, (Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / (6 : ℕ)) : ℂ))) ^ 2 =
        ((-1 : ℂ) ^ j.val) * ((6 : ℕ) : ℂ)) : False := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))
  have hprim : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  have hζn : ζ ^ 6 = 1 := hprim.pow_eq_one
  let u : Fin 6 → ℂ := fun r =>
    Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / (6 : ℕ)) : ℂ))
  let S : Fin 6 → ℂ := fun j => ∑ r : Fin 6, ζ ^ (j.val * r.val) * u r
  set c : ℝ := Real.cos (t / 2)
  have hcos_t : Real.cos t = 2 * c ^ 2 - 1 := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    exact h
  have hexp_add : ∀ x : ℝ, Complex.exp (-Complex.I * (x : ℂ)) + Complex.exp (Complex.I * (x : ℂ)) =
      ((2 * Real.cos x : ℝ) : ℂ) := fun x => by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have h1 : -Complex.I * (x : ℂ) = -(x : ℂ) * Complex.I := by ring
    have h2 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
    rw [h1, h2]; ring
  have hc0 : Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / (6 : ℕ)) = 1 := by simp
  have hc1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / (6 : ℕ)) = 1 / 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / (6 : ℕ) = Real.pi / 3 by norm_num; ring,
      Real.cos_pi_div_three]
  have hc2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / (6 : ℕ)) = -(1 / 2) := by
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / (6 : ℕ) = Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  have hc3 : Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / (6 : ℕ)) = -1 := by
    rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / (6 : ℕ) = Real.pi by norm_num; ring, Real.cos_pi]
  have hc4 : Real.cos (2 * Real.pi * ((4 : ℕ) : ℝ) / (6 : ℕ)) = -(1 / 2) := by
    rw [show 2 * Real.pi * ((4 : ℕ) : ℝ) / (6 : ℕ) = Real.pi / 3 + Real.pi by norm_num; ring,
      Real.cos_add_pi, Real.cos_pi_div_three]
  have hc5 : Real.cos (2 * Real.pi * ((5 : ℕ) : ℝ) / (6 : ℕ)) = 1 / 2 := by
    rw [show 2 * Real.pi * ((5 : ℕ) : ℝ) / (6 : ℕ) = 2 * Real.pi - Real.pi / 3 by norm_num; ring,
      Real.cos_two_pi_sub, Real.cos_pi_div_three]
  have hu0 : u 0 = Complex.exp (-Complex.I * (t : ℂ)) := by
    simp only [u, Fin.val_zero, hc0]; congr 1; push_cast; ring
  have hu1 : u 1 = Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [u, show (1 : Fin 6).val = 1 from rfl, hc1]; congr 1; push_cast; ring
  have hu2 : u 2 = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [u, show (2 : Fin 6).val = 2 from rfl, hc2]; congr 1; push_cast; ring
  have hu3 : u 3 = Complex.exp (Complex.I * (t : ℂ)) := by
    simp only [u, show (3 : Fin 6).val = 3 from rfl, hc3]; congr 1; push_cast; ring
  have hu4 : u 4 = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [u, show (4 : Fin 6).val = 4 from rfl, hc4]; congr 1; push_cast; ring
  have hu5 : u 5 = Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    simp only [u, show (5 : Fin 6).val = 5 from rfl, hc5]; congr 1; push_cast; ring
  have hS0_eq : S 0 = ((4 * c ^ 2 + 4 * c - 2 : ℝ) : ℂ) := by
    simp only [S, Fin.val_zero, zero_mul, pow_zero, one_mul, Fin.sum_univ_six, Fin.isValue]
    rw [hu0, hu1, hu2, hu3, hu4, hu5]
    have hreg : Complex.exp (-Complex.I * (t : ℂ)) + Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) + Complex.exp (Complex.I * (t : ℂ)) +
        Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) + Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * (t : ℂ)) + Complex.exp (Complex.I * (t : ℂ))) +
        2 * (Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) + Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) := by
      ring
    rw [hreg, hexp_add t, hexp_add (t / 2), hcos_t, show Real.cos (t / 2) = c from rfl]
    push_cast; ring
  have hS2_eq : S 2 = ((4 * c ^ 2 - 2 * c - 2 : ℝ) : ℂ) := by
    have hω3 : (ζ ^ 2) ^ 3 = 1 := by rw [← pow_mul]; exact hζn
    have hω_ne : ζ ^ 2 ≠ 1 := by
      intro h; have hd := hprim.dvd_of_pow_eq_one 2 h; omega
    have hω_sum : 1 + ζ ^ 2 + (ζ ^ 2) ^ 2 = 0 := by
      have hfac : (ζ ^ 2 - 1) * (1 + ζ ^ 2 + (ζ ^ 2) ^ 2) = (ζ ^ 2) ^ 3 - 1 := by ring
      rw [hω3, sub_self] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
    simp only [S, Fin.sum_univ_six, Fin.isValue, show (2 : Fin 6).val = 2 from rfl,
      show (0 : Fin 6).val = 0 from rfl, show (1 : Fin 6).val = 1 from rfl,
      show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
      show (5 : Fin 6).val = 5 from rfl]
    rw [hu0, hu1, hu2, hu3, hu4, hu5]
    have hp8 : ζ ^ 8 = ζ ^ 2 := by rw [show (8 : ℕ) = 6 + 2 by decide, pow_add, hζn, one_mul]
    have hp10 : ζ ^ 10 = ζ ^ 4 := by rw [show (10 : ℕ) = 6 + 4 by decide, pow_add, hζn, one_mul]
    have hp4 : ζ ^ 4 = (ζ ^ 2) ^ 2 := by ring
    have hsum2 : ζ ^ 2 + ζ ^ 4 = -1 := by rw [hp4]; linear_combination hω_sum
    simp only [mul_zero, pow_zero, one_mul, mul_one, show 2 * 2 = 4 by decide,
      show 2 * 3 = 6 by decide, show 2 * 4 = 8 by decide, show 2 * 5 = 10 by decide,
      hζn, hp8, hp10]
    have hreg : Complex.exp (-Complex.I * (t : ℂ)) +
        ζ ^ 2 * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) +
        ζ ^ 4 * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * (t : ℂ)) +
        ζ ^ 2 * Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) +
        ζ ^ 4 * Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) =
        (Complex.exp (-Complex.I * (t : ℂ)) + Complex.exp (Complex.I * (t : ℂ))) +
        (ζ ^ 2 + ζ ^ 4) * (Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) := by ring
    rw [hreg, hsum2, hexp_add t, hexp_add (t / 2), hcos_t, show Real.cos (t / 2) = c from rfl]
    push_cast; ring
  have h0sq : (4 * c ^ 2 + 4 * c - 2) ^ 2 = 6 := by
    have h := hS_sq 0
    change S 0 ^ 2 = _ at h
    rw [hS0_eq] at h
    simp only [Fin.val_zero, pow_zero, one_mul] at h
    exact_mod_cast h
  have h2sq : (4 * c ^ 2 - 2 * c - 2) ^ 2 = 6 := by
    have h := hS_sq 2
    change S 2 ^ 2 = _ at h
    rw [hS2_eq] at h
    simp only [show (2 : Fin 6).val = 2 from rfl, neg_one_sq, one_mul] at h
    exact_mod_cast h
  have hprod : (6 * c) * (8 * c ^ 2 + 2 * c - 4) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with hc0' | hquad
  · have : c = 0 := by linarith
    rw [this] at h0sq; norm_num at h0sq
  · have h3c : 4 * c ^ 2 + 4 * c - 2 = 3 * c := by linarith
    rw [h3c] at h0sq
    have hc2' : c ^ 2 = 2 / 3 := by linarith
    have hcval : c = -(2 / 3) := by linarith
    rw [hcval] at hc2'; norm_num at hc2'

lemma no_mixing_even {n : ℕ} (hn5 : 5 ≤ n) (hneven : Even n) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ j : Fin n,
      ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖ ^ 2 =
        (n : ℝ)) : False := by
  have hS_sq := even_sum_sq_eq hn5 hneven t hmix
  by_cases hn6 : n = 6
  · subst hn6; exact no_mixing_six t hS_sq
  · have hn_pos : 0 < n := by omega
    set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
    have hζn : ζ ^ n = 1 := hprim.pow_eq_one
    have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
    let u : Fin n → ℂ := fun r =>
      Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))
    let S : Fin n → ℂ := fun j => ∑ r : Fin n, ζ ^ (j.val * r.val) * u r
    have hS_int : ∀ j : Fin n, IsIntegral ℚ (S j) := fun j => by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (((-1 : ℚ) ^ j.val) * (n : ℚ)),
        Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
      exact sub_eq_zero.mpr (hS_sq j)
    have hu_inv : ∀ r : Fin n, u r = (n : ℂ)⁻¹ * ∑ j : Fin n, (ζ ^ (j.val * r.val))⁻¹ * S j := by
      intro r
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      have hswap : ∑ j : Fin n, (ζ ^ (j.val * r.val))⁻¹ * S j =
          ∑ k : Fin n, (∑ j : Fin n, ((ζ ^ r.val)⁻¹ * ζ ^ k.val) ^ j.val) * u k := by
        simp only [S, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r.val j.val, mul_comm k.val j.val]; ring
      rw [hswap, Finset.sum_eq_single r]
      · simp only [inv_mul_cancel₀ (pow_ne_zero _ hζ_ne), one_pow, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      · intro k _ hkr
        have hw1 : (ζ ^ r.val)⁻¹ * ζ ^ k.val ≠ 1 := by
          intro h
          have heq : ζ ^ k.val = ζ ^ r.val := by
            have := congrArg (ζ ^ r.val * ·) h
            simpa [mul_inv_cancel_left₀ (pow_ne_zero _ hζ_ne)] using this
          exact hkr (Fin.ext (hprim.injOn_pow
            (Finset.mem_coe.mpr (Finset.mem_range.mpr k.isLt))
            (Finset.mem_coe.mpr (Finset.mem_range.mpr r.isLt)) heq))
        have hwn : ((ζ ^ r.val)⁻¹ * ζ ^ k.val) ^ n = 1 := by
          rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm r.val n, mul_comm k.val n,
            pow_mul, pow_mul, hζn, one_pow, one_pow, inv_one, mul_one]
        rw [geom_sum_fin_eq_zero hwn hw1, zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hu_alg : ∀ r : Fin n, IsAlgebraic ℚ (u r) := fun r => by
      rw [hu_inv r]
      have hsum_int : IsIntegral ℚ (∑ j : Fin n, (ζ ^ (j.val * r.val))⁻¹ * S j) :=
        (integralClosure ℚ ℂ).sum_mem fun j _ => by
          have hz_int : IsIntegral ℚ ((ζ ^ (j.val * r.val))⁻¹) :=
            isIntegral_rat_root_of_unity hn_pos (by
              rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζn, one_pow, inv_one])
          exact hz_int.mul (hS_int j)
      have hinv_int : IsIntegral ℚ ((n : ℂ)⁻¹) := by
        have : (n : ℂ)⁻¹ = algebraMap ℚ ℂ ((n : ℚ)⁻¹) := by simp
        rw [this]; exact isIntegral_algebraMap
      exact (hinv_int.mul hsum_int).isAlgebraic
    have hli : ∀ q0 q1 : ℚ, (q0 : ℝ) * (1 : ℝ) + (q1 : ℝ) * Real.cos (2 * Real.pi / n) = 0 →
        q0 = 0 ∧ q1 = 0 := by
      intro q0 q1 hq
      by_cases hq1 : q1 = 0
      · subst hq1; simp at hq; exact ⟨by exact_mod_cast hq, rfl⟩
      · exfalso
        apply cos_two_pi_div_irrational hn5 hn6
        refine ⟨-q0 / q1, ?_⟩
        have hq1' : (q1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq1
        push_cast; field_simp [hq1']; linarith
    have halg0 : IsAlgebraic ℚ ((1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_one]; exact isIntegral_one.isAlgebraic
    have halg1 : IsAlgebraic ℚ ((Real.cos (2 * Real.pi / n) : ℝ) : ℂ) := by
      simpa using isAlgebraic_cos_two_pi_mul hn_pos 1
    have hw0 : IsAlgebraic ℚ (Complex.exp ((-Complex.I * (t : ℂ)) * ((1 : ℝ) : ℂ))) := by
      have h0 := hu_alg ⟨0, hn_pos⟩
      simpa [u] using h0
    have hw1 : IsAlgebraic ℚ (Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi / n) : ℂ))) := by
      have h1 := hu_alg ⟨1, by omega⟩
      simpa [u] using h1
    exact schanuel_not_both_alg ht.ne' hli halg0 halg1 hw0 hw1

/-! ### Section 4: Odd Cycles (`n ≥ 5` odd) -/

private lemma odd_autocorrelation_vanishing {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) {t : ℝ}
    (hmix : ∀ j : Fin n,
      ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖ ^ 2 =
        (n : ℝ)) :
    ∀ m : ZMod n, m ≠ 0 →
      ∑ s : ZMod n,
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * ((s + m).val : ℝ) / n) : ℂ)) *
          (Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (s.val : ℝ) / n) : ℂ)))⁻¹ = 0 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hζ_ne : ζ ≠ 0 := Complex.exp_ne_zero _
  let g : ZMod n → ℝ := fun r => Real.cos (2 * Real.pi * (r.val : ℝ) / n)
  let uZ : ZMod n → ℂ := fun r => Complex.exp ((-Complex.I * (t : ℂ)) * (g r : ℂ))
  intro m hm
  let eZ : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
  have heZ_val : ∀ k : Fin n, (eZ k).val = k.val := fun k => by
    cases n with
    | zero => omega
    | succ m => rfl
  have hS_norm : ∀ j : Fin n,
      (∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) *
        (∑ s : ZMod n, (ζ ^ (j.val * s.val))⁻¹ * (uZ s)⁻¹) = (n : ℂ) := by
    intro j
    have h1 : (∑ r : Fin n, ζ ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))) =
        ∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r := by
      rw [← Equiv.sum_comp eZ (fun r : ZMod n => ζ ^ (j.val * r.val) * uZ r)]
      refine Finset.sum_congr rfl fun k _ => by simp only [uZ, g, heZ_val k]
    have hstar : star (∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) =
        ∑ s : ZMod n, (ζ ^ (j.val * s.val))⁻¹ * (uZ s)⁻¹ := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [star_mul']
      congr 1
      · exact star_exp_two_pi_pow (j.val * s.val)
      · dsimp only [uZ]
        rw [← Complex.exp_neg]
        have h1' : (-Complex.I * (t : ℂ)) * (g s : ℂ) = -Complex.I * ((t * g s : ℝ) : ℂ) := by
          push_cast; ring
        rw [h1', star_exp_neg_I_mul_real]; congr 1; ring
    have h2 : ((‖∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r‖ ^ 2 : ℝ) : ℂ) = (n : ℂ) := by
      rw [← h1]; exact_mod_cast hmix j
    rw [← hstar]
    change (∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) *
      (starRingEnd ℂ) (∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h2]
  have hRHS : ∑ j : Fin n, (ζ ^ (j.val * m.val))⁻¹ * (n : ℂ) = 0 := by
    rw [← Finset.sum_mul]
    have hsum0 : ∑ j : Fin n, (ζ ^ (j.val * m.val))⁻¹ = 0 := by
      have hrew : ∑ j : Fin n, (ζ ^ (j.val * m.val))⁻¹ = ∑ j : Fin n, ((ζ ^ m.val)⁻¹) ^ j.val :=
        Finset.sum_congr rfl fun j _ => by rw [inv_pow, ← pow_mul, mul_comm]
      rw [hrew]
      refine geom_sum_fin_eq_zero ?_ ?_
      · rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζn, one_pow, inv_one]
      · intro h1
        have hzm : ζ ^ m.val = 1 := inv_eq_one.mp h1
        have hdvd : n ∣ m.val := hprim.dvd_of_pow_eq_one m.val hzm
        have hm0 : m.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd m.val_lt
        exact hm ((ZMod.val_eq_zero m).mp hm0)
    rw [hsum0, zero_mul]
  have hLHS : ∑ j : Fin n, (ζ ^ (j.val * m.val))⁻¹ *
        ((∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) *
          (∑ s : ZMod n, (ζ ^ (j.val * s.val))⁻¹ * (uZ s)⁻¹)) =
      (n : ℂ) * ∑ s : ZMod n, uZ (s + m) * (uZ s)⁻¹ := by
    have hexp1 : ∀ j : Fin n,
        (ζ ^ (j.val * m.val))⁻¹ *
          ((∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) *
            (∑ s : ZMod n, (ζ ^ (j.val * s.val))⁻¹ * (uZ s)⁻¹)) =
        ∑ s : ZMod n, ∑ r : ZMod n,
          (ζ ^ r.val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹) ^ j.val * (uZ r * (uZ s)⁻¹) := by
      intro j
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        mul_comm r.val j.val, mul_comm s.val j.val, mul_comm m.val j.val]
      ring
    have hζ_add : ∀ s : ZMod n, ζ ^ (s + m).val = ζ ^ s.val * ζ ^ m.val := fun s => by
      rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one hζn, pow_add]
    calc ∑ j : Fin n, (ζ ^ (j.val * m.val))⁻¹ *
            ((∑ r : ZMod n, ζ ^ (j.val * r.val) * uZ r) *
              (∑ s : ZMod n, (ζ ^ (j.val * s.val))⁻¹ * (uZ s)⁻¹))
        = ∑ j : Fin n, ∑ s : ZMod n, ∑ r : ZMod n,
            (ζ ^ r.val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹) ^ j.val * (uZ r * (uZ s)⁻¹) :=
              Finset.sum_congr rfl fun j _ => hexp1 j
      _ = ∑ s : ZMod n, ∑ r : ZMod n,
            (∑ j : Fin n, (ζ ^ r.val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹) ^ j.val) *
              (uZ r * (uZ s)⁻¹) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_mul]
      _ = ∑ s : ZMod n, (n : ℂ) * (uZ (s + m) * (uZ s)⁻¹) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_eq_single (s + m)]
            · have h1 : ζ ^ (s + m).val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹ = 1 := by
                rw [hζ_add s]
                have hs_ne : ζ ^ s.val ≠ 0 := pow_ne_zero _ hζ_ne
                have hm_ne : ζ ^ m.val ≠ 0 := pow_ne_zero _ hζ_ne
                field_simp [hs_ne, hm_ne]
              simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
            · intro r _ hr
              have hw1 : ζ ^ r.val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹ ≠ 1 := by
                intro h1
                have heq : ζ ^ r.val = ζ ^ (s + m).val := by
                  rw [hζ_add s]
                  have hs_ne : ζ ^ s.val ≠ 0 := pow_ne_zero _ hζ_ne
                  have hm_ne : ζ ^ m.val ≠ 0 := pow_ne_zero _ hζ_ne
                  have := congrArg (· * (ζ ^ s.val * ζ ^ m.val)) h1
                  field_simp [hs_ne, hm_ne] at this
                  simpa [mul_comm] using this
                have hv := hprim.injOn_pow
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr r.val_lt))
                  (Finset.mem_coe.mpr (Finset.mem_range.mpr (s + m).val_lt)) heq
                exact hr (ZMod.val_injective n hv)
              have hwn : (ζ ^ r.val * (ζ ^ s.val)⁻¹ * (ζ ^ m.val)⁻¹) ^ n = 1 := by
                rw [mul_pow, mul_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul,
                  mul_comm r.val n, mul_comm s.val n, mul_comm m.val n,
                  pow_mul, pow_mul, pow_mul, hζn, one_pow, one_pow, one_pow, inv_one,
                  mul_one, mul_one]
              rw [geom_sum_fin_eq_zero hwn hw1, zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
      _ = (n : ℂ) * ∑ s : ZMod n, uZ (s + m) * (uZ s)⁻¹ := by rw [Finset.mul_sum]
  have hzero : (n : ℂ) * ∑ s : ZMod n, uZ (s + m) * (uZ s)⁻¹ = 0 := by
    rw [← hLHS, ← hRHS]
    exact Finset.sum_congr rfl fun j _ => by rw [hS_norm j]
  exact (mul_eq_zero.mp hzero).resolve_left hn_ne

private lemma odd_cos_sum_zero {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) :
    ∑ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) = 0 := by
  have hn_pos : 0 < n := by omega
  set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hprim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
  have hζn : ζ ^ n = 1 := hprim.pow_eq_one
  have hC : ((2 * ∑ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
    have hrew : ∑ r : ZMod n, (2 : ℂ) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ) =
        (∑ r : ZMod n, ζ ^ r.val) + (∑ r : ZMod n, (ζ ^ r.val)⁻¹) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h := (exp_two_pi_mul_add_inv (n := n) r.val).symm
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h
    rw [hrew]
    have hζ1 : ζ ≠ 1 := fun h => by
      have hd := hprim.dvd_of_pow_eq_one 1 (by simpa using h)
      have := Nat.le_of_dvd (by decide) hd; omega
    have hζi1 : ζ⁻¹ ≠ 1 := fun h => hζ1 (inv_eq_one.mp h)
    let eZ : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
    have heZ_val : ∀ k : Fin n, (eZ k).val = k.val := fun k => by
      cases n with
      | zero => omega
      | succ m => rfl
    have s1 : ∑ r : ZMod n, ζ ^ r.val = 0 := by
      rw [← Equiv.sum_comp eZ (fun r : ZMod n => ζ ^ r.val)]
      have : ∑ k : Fin n, ζ ^ (eZ k).val = ∑ k : Fin n, ζ ^ k.val :=
        Finset.sum_congr rfl fun k _ => by rw [heZ_val]
      rw [this]; exact geom_sum_fin_eq_zero hζn hζ1
    have s2 : ∑ r : ZMod n, (ζ ^ r.val)⁻¹ = 0 := by
      rw [← Equiv.sum_comp eZ (fun r : ZMod n => (ζ ^ r.val)⁻¹)]
      have : ∑ k : Fin n, (ζ ^ (eZ k).val)⁻¹ = ∑ k : Fin n, (ζ⁻¹) ^ k.val :=
        Finset.sum_congr rfl fun k _ => by rw [heZ_val, inv_pow]
      rw [this]
      exact geom_sum_fin_eq_zero (by rw [inv_pow, hζn, inv_one]) hζi1
    rw [s1, s2, add_zero]
  have hR : 2 * ∑ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) = 0 := by exact_mod_cast hC
  linarith

private lemma odd_cos_distinct {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hnodd : Odd n)
    (r s : ZMod n) (h1 : r ≠ s) (h2 : r ≠ -s) :
    Real.cos (2 * Real.pi * (r.val : ℝ) / n) ≠ Real.cos (2 * Real.pi * (s.val : ℝ) / n) := by
  intro heq
  have hn_pos : 0 < n := by omega
  let rep : ZMod n → ℕ := fun x => min x.val (n - x.val)
  have hrep_le : ∀ x : ZMod n, 2 * rep x < n := fun x => by
    have := x.val_lt; rcases hnodd with ⟨k, rfl⟩; dsimp only [rep]; omega
  have hrep_cos : ∀ x : ZMod n,
      Real.cos (2 * Real.pi * (rep x : ℝ) / n) = Real.cos (2 * Real.pi * (x.val : ℝ) / n) := fun x => by
    dsimp only [rep]
    by_cases hx : x.val ≤ n - x.val
    · rw [min_eq_left hx]
    · rw [min_eq_right (le_of_not_ge hx), Nat.cast_sub x.val_lt.le]
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      rw [show 2 * Real.pi * ((n : ℝ) - x.val) / n = 2 * Real.pi - 2 * Real.pi * x.val / n by
        field_simp [hn'], Real.cos_two_pi_sub]
  rw [← hrep_cos r, ← hrep_cos s] at heq
  have hIcc : ∀ x : ZMod n, 2 * Real.pi * (rep x : ℝ) / n ∈ Set.Icc 0 Real.pi := fun x => by
    refine ⟨by positivity, ?_⟩
    have hle : (2 * rep x : ℝ) ≤ n := by exact_mod_cast (hrep_le x).le
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]; nlinarith [Real.pi_pos]
  have harg := Real.injOn_cos (hIcc r) (hIcc s) heq
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hre : (rep r : ℝ) = (rep s : ℝ) := by field_simp [hn'] at harg; exact harg
  have hreq : rep r = rep s := by exact_mod_cast hre
  dsimp only [rep] at hreq
  have hrlt := r.val_lt; have hslt := s.val_lt
  have hneg_val : ∀ x : ZMod n, x ≠ 0 → (-x).val = n - x.val := fun x hx => by
    rw [ZMod.neg_val]; simp only [hx, ↓reduceIte]
  by_cases hr : r.val ≤ n - r.val <;> by_cases hs : s.val ≤ n - s.val
  · rw [min_eq_left hr, min_eq_left hs] at hreq; exact h1 (ZMod.val_injective n hreq)
  · rw [min_eq_left hr, min_eq_right (by omega)] at hreq
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hs
    exact h2 (ZMod.val_injective n (by rw [hneg_val s hs0]; exact hreq))
  · rw [min_eq_right (by omega), min_eq_left hs] at hreq
    have hs0 : s ≠ 0 := fun h => by subst h; simp at hreq; omega
    exact h2 (ZMod.val_injective n (by rw [hneg_val s hs0]; omega))
  · rw [min_eq_right (by omega), min_eq_right (by omega)] at hreq
    exact h1 (ZMod.val_injective n (by omega))

private lemma rat_clear_den (D : ℕ) (r : ℚ) (hdvd : r.den ∣ D) :
    ((r.num * ((D / r.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * r := by
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  simp only [Int.cast_mul, Int.cast_natCast]
  have hmul : (((D / r.den : ℕ) : ℚ)) * (r.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum : (r.num : ℚ) = (r.den : ℚ) * r := by
    have h := Rat.num_div_den r
    field_simp [hden_ne] at h
    linarith
  calc (r.num : ℚ) * ((D / r.den : ℕ) : ℚ)
      = ((r.den : ℚ) * r) * ((D / r.den : ℕ) : ℚ) := by rw [hnum]
    _ = (((D / r.den : ℕ) : ℚ) * (r.den : ℚ)) * r := by ring
    _ = (D : ℚ) * r := by rw [hmul]

/-- Cosine symmetry `cos(2π (-r).val / n) = cos(2π r.val / n)` on `ZMod n`. -/
private lemma odd_cos_neg {n : ℕ} [NeZero n] (hn_pos : 0 < n) (r : ZMod n) :
    Real.cos (2 * Real.pi * ((-r).val : ℝ) / n) = Real.cos (2 * Real.pi * (r.val : ℝ) / n) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [ZMod.neg_val]; simp only [hr, ↓reduceIte]
    rw [Nat.cast_sub r.val_lt.le]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have harg : 2 * Real.pi * ((n : ℝ) - r.val) / n = 2 * Real.pi - 2 * Real.pi * r.val / n := by
      field_simp [hn']
    rw [harg, Real.cos_two_pi_sub]

/-- Every element of `span_ℚ {cos(2π r / n)}` is algebraic over `ℚ` as a complex number. -/
private lemma odd_cos_span_isAlgebraic {n : ℕ} [NeZero n] (hn_pos : 0 < n) {x : ℝ}
    (hx : x ∈ Submodule.span ℚ (Set.range fun r : ZMod n => Real.cos (2 * Real.pi * (r.val : ℝ) / n))) :
    IsAlgebraic ℚ (x : ℂ) := by
  suffices h : (x : ℂ) ∈ integralClosure ℚ ℂ from IsIntegral.isAlgebraic h
  refine Submodule.span_induction
    (s := Set.range fun r : ZMod n => Real.cos (2 * Real.pi * (r.val : ℝ) / n))
    (p := fun y _ => (y : ℂ) ∈ integralClosure ℚ ℂ) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨r, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (isAlgebraic_cos_two_pi_mul hn_pos r.val)
  · simp [(integralClosure ℚ ℂ).zero_mem]
  · intro y z _ _ hy hz
    rw [Complex.ofReal_add]
    exact (integralClosure ℚ ℂ).add_mem hy hz
  · intro a y _ hy
    rw [Rat.smul_def, Complex.ofReal_mul, Complex.ofReal_ratCast]
    exact (integralClosure ℚ ℂ).mul_mem ((integralClosure ℚ ℂ).algebraMap_mem a) hy

/-- Every non-zero real linear functional is non-constant on the cleared integer coordinate vectors. -/
private lemma odd_cos_lattice_span {n d : ℕ} [NeZero n] (hn5 : 5 ≤ n)
    (b : Module.Basis (Fin d) ℚ
      (Submodule.span ℚ (Set.range fun r : ZMod n => Real.cos (2 * Real.pi * (r.val : ℝ) / n))))
    (D : ℕ) (hD_ne : (D : ℝ) ≠ 0)
    (β : Fin d → ℝ) (c : ZMod n → Fin d → ℤ)
    (hβ_li : LinearIndependent ℚ β)
    (hg_eq : ∀ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) = ∑ a : Fin d, (c r a : ℝ) * β a)
    (hc_eq : ∀ r : ZMod n, ∀ a : Fin d,
      ((c r a : ℤ) : ℚ) = (D : ℚ) *
        b.repr ⟨Real.cos (2 * Real.pi * (r.val : ℝ) / n), Submodule.subset_span ⟨r, rfl⟩⟩ a) :
    ∀ L : Fin d → ℝ, L ≠ 0 →
      ∃ r s : ZMod n, (∑ a, L a * (c r a : ℝ)) ≠ (∑ a, L a * (c s a : ℝ)) := by
  have hn_pos : 0 < n := by omega
  let g : ZMod n → ℝ := fun r => Real.cos (2 * Real.pi * (r.val : ℝ) / n)
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range g)
  intro L hL
  by_contra hconst
  push Not at hconst
  let K : ℝ := ∑ a : Fin d, L a * (c 0 a : ℝ)
  have hK_all : ∀ r : ZMod n, ∑ a : Fin d, L a * (c r a : ℝ) = K := fun r => hconst r 0
  have hsum_c : ∀ a : Fin d, ∑ r : ZMod n, (c r a : ℝ) = 0 := by
    have hlin : ∑ a : Fin d, (∑ r : ZMod n, (c r a : ℚ)) • β a = 0 := by
      have h1 : ∑ a : Fin d, (∑ r : ZMod n, (c r a : ℚ)) • β a =
          ∑ r : ZMod n, ∑ a : Fin d, (c r a : ℝ) * β a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Rat.smul_def, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Rat.cast_intCast]
      rw [h1]
      have h2 : ∑ r : ZMod n, ∑ a : Fin d, (c r a : ℝ) * β a = ∑ r : ZMod n, g r :=
        Finset.sum_congr rfl fun r _ => (hg_eq r).symm
      rw [h2]
      exact odd_cos_sum_zero hn5
    have h0 := Fintype.linearIndependent_iff.mp hβ_li _ hlin
    intro a
    have ha := congrArg (Rat.cast (K := ℝ)) (h0 a)
    simp only [Rat.cast_sum, Rat.cast_intCast, Rat.cast_zero] at ha
    exact ha
  have hK0 : K = 0 := by
    have hsumK : ∑ r : ZMod n, ∑ a : Fin d, L a * (c r a : ℝ) = (n : ℝ) * K := by
      simp only [hK_all, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [Finset.sum_comm] at hsumK
    have hzero : ∑ a : Fin d, ∑ r : ZMod n, L a * (c r a : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hsum_c a, mul_zero]
    rw [hzero] at hsumK
    exact (mul_eq_zero.mp hsumK.symm).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
  have hq_zero : ∀ r : ZMod n,
      ∑ a : Fin d, L a * ((b.repr ⟨g r, Submodule.subset_span ⟨r, rfl⟩⟩ a : ℚ) : ℝ) = 0 := by
    intro r
    have hr : ∑ a : Fin d, L a * (c r a : ℝ) = 0 := (hK_all r).trans hK0
    have hmul : (D : ℝ) *
        ∑ a : Fin d, L a * ((b.repr ⟨g r, Submodule.subset_span ⟨r, rfl⟩⟩ a : ℚ) : ℝ) = 0 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun a _ => ?_).trans hr
      have hcR : (c r a : ℝ) =
          (D : ℝ) * ((b.repr ⟨g r, Submodule.subset_span ⟨r, rfl⟩⟩ a : ℚ) : ℝ) := by
        have h := congrArg (Rat.cast (K := ℝ)) (hc_eq r a)
        simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
        exact h
      rw [hcR]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hD_ne
  let φ : V →ₗ[ℚ] ℝ := b.constr ℚ L
  have hφ_eval : ∀ v : V, φ v = ∑ a : Fin d, L a * ((b.repr v a : ℚ) : ℝ) := fun v => by
    rw [Module.Basis.constr_apply_fintype]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Module.Basis.equivFun_apply, Rat.smul_def, mul_comm]
  have hallV : ∀ v : ℝ, (hv : v ∈ V) → φ ⟨v, hv⟩ = 0 := by
    intro v hv
    refine Submodule.span_induction (s := Set.range g) (p := fun y hy => φ ⟨y, hy⟩ = 0)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, rfl⟩
      rw [hφ_eval]; exact hq_zero r
    · exact map_zero φ
    · intro x y hx hy ihx ihy
      have hadd : (⟨x + y, V.add_mem hx hy⟩ : V) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hadd, map_add, ihx, ihy, add_zero]
    · intro s x hx ihx
      have hsm : (⟨s • x, V.smul_mem s hx⟩ : V) = s • ⟨x, hx⟩ := rfl
      rw [hsm, map_smul, ihx, smul_zero]
  apply hL
  ext a0
  have hba := hallV (b a0 : ℝ) (b a0).2
  have hself : φ (b a0) = L a0 := Module.Basis.constr_basis b ℚ L a0
  exact hself.symm.trans hba

private lemma exists_common_den {α β : Type*} [Fintype α] [Fintype β] (q : α → β → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ r a, (q r a).den ∣ D :=
  ⟨∏ p : α × β, (q p.1 p.2).den,
    Finset.prod_pos fun p _ => (q p.1 p.2).pos,
    fun r a => Finset.dvd_prod_of_mem (fun p : α × β => (q p.1 p.2).den) (Finset.mem_univ (r, a))⟩

private lemma scale_submod_basis_li {d : ℕ} {V : Submodule ℚ ℝ}
    (b : Module.Basis (Fin d) ℚ V) {D : ℝ} (hD_ne : D ≠ 0) :
    LinearIndependent ℚ (fun a : Fin d => (b a : ℝ) / D) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf
  have hf' : ∑ a : Fin d, f a • b a = 0 := by
    apply Subtype.ext
    have hcoe : ((∑ a : Fin d, f a • b a : V) : ℝ) = ∑ a : Fin d, (f a : ℝ) * (b a : ℝ) := by
      change V.subtype (∑ a : Fin d, f a • b a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Submodule.coe_subtype, Rat.smul_def]
    rw [hcoe, ZeroMemClass.coe_zero]
    have hmul : (∑ a : Fin d, (f a : ℝ) * (b a : ℝ)) / D = 0 := by
      rw [Finset.sum_div]
      refine (Finset.sum_congr rfl fun a _ => ?_).trans hf
      simp only [Rat.smul_def]; ring
    exact (div_eq_zero_iff.mp hmul).resolve_right hD_ne
  exact Fintype.linearIndependent_iff.mp b.linearIndependent f hf'

private lemma div_nat_isAlgebraic {x : ℝ} (hx : IsAlgebraic ℚ (x : ℂ)) (D : ℕ) :
    IsAlgebraic ℚ (((x / (D : ℝ) : ℝ) : ℂ)) := by
  have h1 : (x : ℂ) ∈ integralClosure ℚ ℂ := isAlgebraic_iff_isIntegral.mp hx
  have h2 : ((D : ℂ)⁻¹) ∈ integralClosure ℚ ℂ := by
    have : (D : ℂ)⁻¹ = algebraMap ℚ ℂ ((D : ℚ)⁻¹) := by simp
    rw [this]; exact (integralClosure ℚ ℂ).algebraMap_mem _
  have h3 : ((x / (D : ℝ) : ℝ) : ℂ) = (D : ℂ)⁻¹ * (x : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
  rw [h3]
  exact IsIntegral.isAlgebraic ((integralClosure ℚ ℂ).mul_mem h2 h1)

/-- Given a finite `ℚ`-basis `b` of `V = span_ℚ {cos(2π r/n)}`, clear denominators to build
the integer coordinate vectors `c : ZMod n → Fin d → ℤ` and scaled basis `β : Fin d → ℝ`. -/
private lemma odd_cos_lattice_of_basis {n d : ℕ} [NeZero n] (hn5 : 5 ≤ n)
    (b : Module.Basis (Fin d) ℚ
      (Submodule.span ℚ (Set.range fun r : ZMod n => Real.cos (2 * Real.pi * (r.val : ℝ) / n)))) :
    ∃ (β : Fin d → ℝ) (c : ZMod n → Fin d → ℤ),
      LinearIndependent ℚ β ∧
      (∀ a : Fin d, IsAlgebraic ℚ (β a : ℂ)) ∧
      (∀ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) = ∑ a : Fin d, (c r a : ℝ) * β a) ∧
      (∀ r : ZMod n, c (-r) = c r) ∧
      (∀ L : Fin d → ℝ, L ≠ 0 →
        ∃ r s : ZMod n, (∑ a, L a * (c r a : ℝ)) ≠ (∑ a, L a * (c s a : ℝ))) := by
  have hn_pos : 0 < n := by omega
  let g : ZMod n → ℝ := fun r => Real.cos (2 * Real.pi * (r.val : ℝ) / n)
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range g)
  have hgV : ∀ r : ZMod n, g r ∈ V := fun r => Submodule.subset_span ⟨r, rfl⟩
  let q : ZMod n → Fin d → ℚ := fun r a => b.repr ⟨g r, hgV r⟩ a
  obtain ⟨D, hD_pos, hD_dvd⟩ := exists_common_den q
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let c : ZMod n → Fin d → ℤ := fun r a => (q r a).num * ((D / (q r a).den : ℕ) : ℤ)
  let β : Fin d → ℝ := fun a => (b a : ℝ) / (D : ℝ)
  have hc_eq : ∀ r : ZMod n, ∀ a : Fin d, ((c r a : ℤ) : ℚ) = (D : ℚ) * q r a := fun r a =>
    rat_clear_den D (q r a) (hD_dvd r a)
  have hmul_div : ∀ x y : ℝ, x * y = ((D : ℝ) * x) * (y / (D : ℝ)) := fun x y => by
    field_simp [hD_ne]
  have hg_eq : ∀ r : ZMod n, g r = ∑ a : Fin d, (c r a : ℝ) * β a := by
    intro r
    have h1 : ∑ a : Fin d, V.subtype ((b.repr ⟨g r, hgV r⟩) a • b a) = g r := by
      have h0 := congrArg V.subtype (b.sum_repr ⟨g r, hgV r⟩)
      rw [map_sum] at h0
      exact h0
    rw [← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, Submodule.coe_subtype, Rat.smul_def]
    have hcR : (c r a : ℝ) = (D : ℝ) * (q r a : ℝ) := by
      have h := congrArg (Rat.cast (K := ℝ)) (hc_eq r a)
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
      exact h
    rw [hcR]
    exact hmul_div (q r a : ℝ) (b a : ℝ)
  have hβ_li : LinearIndependent ℚ β := scale_submod_basis_li b hD_ne
  have hβ_alg : ∀ a : Fin d, IsAlgebraic ℚ (β a : ℂ) := fun a =>
    div_nat_isAlgebraic (odd_cos_span_isAlgebraic hn_pos (b a).2) D
  have hc_sym : ∀ r : ZMod n, c (-r) = c r := fun r => by
    ext a
    have hq_eq : q (-r) a = q r a :=
      congrArg (fun v : V => b.repr v a) (Subtype.ext (odd_cos_neg hn_pos r))
    simp only [c, hq_eq]
  exact ⟨β, c, hβ_li, hβ_alg, hg_eq, hc_sym,
    odd_cos_lattice_span hn5 b D hD_ne β c hβ_li hg_eq hc_eq⟩

/-- Build the integer lattice basis for `{cos(2π r / n) : r ∈ ZMod n}` (`n ≥ 5` odd). -/
private lemma odd_cos_integer_lattice {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hnodd : Odd n) :
    ∃ (d : ℕ) (β : Fin d → ℝ) (c : ZMod n → Fin d → ℤ),
      2 ≤ d ∧
      LinearIndependent ℚ β ∧
      (∀ a : Fin d, IsAlgebraic ℚ (β a : ℂ)) ∧
      (∀ r : ZMod n, Real.cos (2 * Real.pi * (r.val : ℝ) / n) = ∑ a : Fin d, (c r a : ℝ) * β a) ∧
      (∀ r : ZMod n, c (-r) = c r) ∧
      (∀ L : Fin d → ℝ, L ≠ 0 →
        ∃ r s : ZMod n, (∑ a, L a * (c r a : ℝ)) ≠ (∑ a, L a * (c s a : ℝ))) := by
  classical
  let g : ZMod n → ℝ := fun r => Real.cos (2 * Real.pi * (r.val : ℝ) / n)
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range g)
  have hfinV : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range g)
  have hgV : ∀ r : ZMod n, g r ∈ V := fun r => Submodule.subset_span ⟨r, rfl⟩
  have hd2 : 2 ≤ Module.finrank ℚ V := by
    have hne6 : n ≠ 6 := by rcases hnodd with ⟨k, rfl⟩; omega
    let v2 : Fin 2 → V := ![⟨g 0, hgV 0⟩, ⟨g 1, hgV 1⟩]
    have hv2_li : LinearIndependent ℚ v2 := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hreal : (f 0 : ℝ) * g 0 + (f 1 : ℝ) * g 1 = 0 := by
        have h := congrArg Subtype.val hf
        simp only [Fin.sum_univ_two, v2, Matrix.cons_val_zero, Matrix.cons_val_one,
          Submodule.coe_add, SetLike.val_smul, Rat.smul_def, ZeroMemClass.coe_zero] at h
        exact h
      have hg0 : g 0 = 1 := by simp [g]
      have hg1 : g 1 = Real.cos (2 * Real.pi / n) := by
        simp only [g, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.cast_one, mul_one]
      rw [hg0, hg1, mul_one] at hreal
      have hf1 : f 1 = 0 := by
        by_contra h1
        apply cos_two_pi_div_irrational hn5 hne6
        refine ⟨-f 0 / f 1, ?_⟩
        have h1' : (f 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
        push_cast; field_simp [h1']; linarith
      have hf0 : f 0 = 0 := by
        rw [hf1, Rat.cast_zero, zero_mul, add_zero] at hreal
        exact_mod_cast hreal
      intro i; fin_cases i <;> assumption
    simpa using hv2_li.fintype_card_le_finrank
  obtain ⟨β, c, h1, h2, h3, h4, h5⟩ := odd_cos_lattice_of_basis hn5 (Module.finBasis ℚ V)
  exact ⟨Module.finrank ℚ V, β, c, hd2, h1, h2, h3, h4, h5⟩

lemma no_mixing_odd {n : ℕ} [NeZero n] (hn5 : 5 ≤ n) (hnodd : Odd n) {t : ℝ} (ht : 0 < t)
    (hmix : ∀ j : Fin n,
      ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖ ^ 2 =
        (n : ℝ)) : False := by
  classical
  let g : ZMod n → ℝ := fun r => Real.cos (2 * Real.pi * (r.val : ℝ) / n)
  let uZ : ZMod n → ℂ := fun r => Complex.exp ((-Complex.I * (t : ℂ)) * (g r : ℂ))
  have hauto : ∀ m : ZMod n, m ≠ 0 → ∑ s : ZMod n, uZ (s + m) * (uZ s)⁻¹ = 0 :=
    odd_autocorrelation_vanishing hn5 hmix
  obtain ⟨d, β, c, hd2, hβ_li, hβ_alg, hg_eq, hc_sym, hc_span⟩ :=
    odd_cos_integer_lattice hn5 hnodd
  have hc_distinct : ∀ r s : ZMod n, r ≠ s → r ≠ -s → c r ≠ c s := fun r s h1 h2 hce =>
    odd_cos_distinct hn5 hnodd r s h1 h2 (by rw [hg_eq r, hg_eq s, hce])
  have hc_no_par : ∀ a b x y : ZMod n, a ≠ b → a ≠ -b → x ≠ y → x ≠ -y →
      (∃ s : ℝ, s ≠ 0 ∧ (fun i => (c a i - c b i : ℝ)) = s • (fun i => (c x i - c y i : ℝ))) →
      ((a = x ∨ a = -x) ∧ (b = y ∨ b = -y)) ∨ ((a = y ∨ a = -y) ∧ (b = x ∨ b = -x)) := by
    rintro a b x y hab1 hab2 hxy1 hxy2 ⟨s, hs_ne, hpar⟩
    have hcxy : c x ≠ c y := hc_distinct x y hxy1 hxy2
    have hex_i : ∃ i : Fin d, c x i ≠ c y i := by
      by_contra hall; push Not at hall; exact hcxy (funext hall)
    obtain ⟨i0, hi0⟩ := hex_i
    let q0 : ℚ := ((c a i0 - c b i0 : ℤ) : ℚ) / ((c x i0 - c y i0 : ℤ) : ℚ)
    have hs_eq : s = (q0 : ℝ) := by
      have hi := congrFun hpar i0
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      have hden : (c x i0 : ℝ) - (c y i0 : ℝ) ≠ 0 := by
        intro h0; apply hi0; exact_mod_cast sub_eq_zero.mp h0
      dsimp only [q0]
      push_cast
      field_simp [hden]
      linarith
    have hq0_ne : q0 ≠ 0 := fun h => hs_ne (by rw [hs_eq, h, Rat.cast_zero])
    have hcos_rel : 2 * Real.cos (2 * Real.pi * (a.val : ℝ) / n) -
        2 * Real.cos (2 * Real.pi * (b.val : ℝ) / n) =
        (q0 : ℝ) * (2 * Real.cos (2 * Real.pi * (x.val : ℝ) / n) -
          2 * Real.cos (2 * Real.pi * (y.val : ℝ) / n)) := by
      rw [hg_eq a, hg_eq b, hg_eq x, hg_eq y, ← hs_eq]
      have hdiff1 : 2 * ∑ i : Fin d, (c a i : ℝ) * β i - 2 * ∑ i : Fin d, (c b i : ℝ) * β i =
          ∑ i : Fin d, 2 * ((c a i : ℝ) - (c b i : ℝ)) * β i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hdiff2 : s * (2 * ∑ i : Fin d, (c x i : ℝ) * β i - 2 * ∑ i : Fin d, (c y i : ℝ) * β i) =
          ∑ i : Fin d, 2 * (s * ((c x i : ℝ) - (c y i : ℝ))) * β i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdiff1, hdiff2]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := congrFun hpar i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [hi]
    exact no_parallel_chords_odd (by omega) hnodd a b x y hab1 hab2 hxy1 hxy2 hq0_ne hcos_rel
  let w : Fin d → ℂ := fun a => Complex.exp ((-Complex.I * (t : ℂ)) * (β a : ℂ))
  have hw_ne : ∀ a : Fin d, w a ≠ 0 := fun a => Complex.exp_ne_zero _
  have huZ_eq : ∀ r : ZMod n, uZ r = ∏ a : Fin d, w a ^ c r a := by
    intro r
    dsimp only [uZ, g, w]
    rw [hg_eq r, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Complex.exp_int_mul]
    congr 1; push_cast; ring
  let M : ZMod n → Fin d → ℕ := fun _ a => 2 * (Finset.univ.sup fun r : ZMod n => (c r a).natAbs)
  have hM : ∀ m : ZMod n, m ≠ 0 → ∀ r : ZMod n, ∀ a : Fin d,
      0 ≤ c (r + m) a - c r a + (M m a : ℤ) := by
    intro m _ r a
    have h1 : (c (r + m) a).natAbs ≤ Finset.univ.sup fun s : ZMod n => (c s a).natAbs :=
      Finset.le_sup (f := fun s : ZMod n => (c s a).natAbs) (Finset.mem_univ (r + m))
    have h2 : (c r a).natAbs ≤ Finset.univ.sup fun s : ZMod n => (c s a).natAbs :=
      Finset.le_sup (f := fun s : ZMod n => (c s a).natAbs) (Finset.mem_univ r)
    have h1' : -((c (r + m) a).natAbs : ℤ) ≤ c (r + m) a := by
      have h := Int.le_natAbs (a := -c (r + m) a); rw [Int.natAbs_neg] at h; omega
    have h2' : c r a ≤ ((c r a).natAbs : ℤ) := Int.le_natAbs
    dsimp only [M]; push_cast; omega
  have haeval : ∀ m : ZMod n, m ≠ 0 →
      MvPolynomial.aeval w (clearedAutoPoly c m (M m)) = 0 := by
    intro m hm
    have hprod_eq : MvPolynomial.aeval w (clearedAutoPoly c m (M m)) =
        (∏ a : Fin d, w a ^ M m a) * ∑ r : ZMod n, uZ (r + m) * (uZ r)⁻¹ := by
      simp only [clearedAutoPoly, map_sum, MvPolynomial.aeval_monomial, map_one, one_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [huZ_eq (r + m), huZ_eq r, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      have hfin : (Finsupp.prod (Finsupp.equivFunOnFinite.symm fun a =>
          (c (r + m) a - c r a + (M m a : ℤ)).toNat) fun a k => w a ^ k) =
          ∏ a : Fin d, w a ^ (c (r + m) a - c r a + (M m a : ℤ)).toNat := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        rfl
      rw [hfin]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hnn := hM m hm r a
      have hcast : (((c (r + m) a - c r a + (M m a : ℤ)).toNat : ℕ) : ℤ) =
          c (r + m) a - c r a + (M m a : ℤ) := Int.toNat_of_nonneg hnn
      rw [← zpow_natCast (w a), hcast, zpow_add₀ (hw_ne a), zpow_sub₀ (hw_ne a),
        zpow_natCast, div_eq_mul_inv]
      ring
    rw [hprod_eq, hauto m hm, mul_zero]
  have htrdeg := schanuel_trdeg_ge_sub_one ht.ne' β hβ_li hβ_alg
  have h1_ne : (1 : ZMod n) ≠ 0 := by
    intro h
    have hv := ZMod.val_one_eq_one_mod n
    rw [h, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  obtain ⟨Q, hQ2, hQdvd⟩ := exists_irred_nonmonomial_dvd_all hd2 w hw_ne htrdeg
    (clearedAutoPoly c 1 (M 1)) (clearedAutoPoly_ne_zero _ _ _) (haeval 1 h1_ne)
    (fun m : {m : ZMod n // m ≠ 0} => clearedAutoPoly c m.1 (M m.1))
    (fun m => haeval m.1 m.2)
  exact newton_obstruction_odd hn5 hnodd c hc_sym hc_span hc_distinct hc_no_par M hM Q hQ2
    (fun m hm => hQdvd ⟨m, hm⟩)

end CycleNoMixing

theorem Conjectures.ArxivProblems.CycleNoMixing : (by
  classical
  exact
    ∀ n : ℕ, ∀ h : 5 ≤ n, ¬ ∃ t : ℝ, 0 < t ∧ ∀ j : Fin n, (n : ℝ) * ‖(NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((2 : ℂ)⁻¹ • (SimpleGraph.cycleGraph n).adjMatrix ℂ))) j ⟨0, by omega⟩‖^2 = 1) := by
  intro n hn5 ⟨t, ht, hmix⟩
  have hn_pos : 0 < n := by omega
  have hmix_sum : ∀ j : Fin n,
      ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
        Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖ ^ 2 =
        (n : ℝ) := by
    intro j
    have hj := hmix j
    rw [CycleNoMixing.cycle_dft_entry hn5 t j, norm_mul, norm_inv, Complex.norm_natCast] at hj
    set X := ‖∑ r : Fin n, (Complex.exp (2 * Real.pi * Complex.I / n)) ^ (j.val * r.val) *
      Complex.exp ((-Complex.I * (t : ℂ)) * (Real.cos (2 * Real.pi * (r.val : ℝ) / n) : ℂ))‖
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [mul_pow, inv_pow] at hj
    field_simp [hnR] at hj
    linarith
  rcases Nat.even_or_odd n with hev | hodd
  · exact CycleNoMixing.no_mixing_even hn5 hev ht hmix_sum
  · have : NeZero n := ⟨hn_pos.ne'⟩
    exact CycleNoMixing.no_mixing_odd hn5 hodd ht hmix_sum
