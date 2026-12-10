import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Remainder

/-!
# The remainder R(s), part 2: one block of moduli (bilinear_norms.md, proof of C.1, display (*))

For a finite set `J` of indices `c` (modulus `c + 1`) with `u <= c + 1 <= C`, and a line
`Re v = alpha` in (-1, 0), the Mellin representation (K3) of `Dker` separates `m`, `n`, `c`:
(mn)^(s-1/2) c^(-2s) (mn/c^2)^(-v) = m^(s-1/2-v) n^(s-1/2-v) c^(2v-2s); for each `tau` the
complex-weighted Kloosterman large sieve is applied with weights `c^(2v-2s)` (norm at most
`u^(-1-2E)`, `E = Re s - 1/2 - alpha`) and twisted coefficients of l2 norm at most `M^E ||a||`.
-/

namespace DISoft.SR

open MeasureTheory Complex

/-- The c-th term of `Rem` after moving the finite (m, n)-sums inside. -/
noncomputable def Fc (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) (c : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
    remTerm m n s c

theorem summable_Fc (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (Fc M N a b s) := by
  unfold Fc
  exact summable_sum (fun m _ => summable_sum (fun n _ => (summable_remTerm m n hs).mul_left _))

theorem Rem_eq_tsum (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1 / 2 < s.re) :
    Rem M N a b s = ∑' c : ℕ, Fc M N a b s c := by
  rw [Rem_eq]
  unfold Fc
  rw [Summable.tsum_finsetSum (fun m _ => summable_sum (fun n _ =>
    (summable_remTerm m n hs).mul_left _))]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Summable.tsum_finsetSum (fun n _ => (summable_remTerm m n hs).mul_left _)]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [tsum_mul_left]

/-! ## Complex powers with positive real base -/

theorem ncpow_eq_exp (k : ℕ) (hk : 1 ≤ k) (w : ℂ) :
    ((k : ℕ) : ℂ) ^ w = Complex.exp ((Real.log k : ℂ) * w) := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← ofReal_natCast, cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ← ofReal_log h.le]

theorem rcpow_eq_exp (x : ℝ) (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w = Complex.exp ((Real.log x : ℂ) * w) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← ofReal_log hx.le]

/-- The separation identity (mn)^(s-1/2) d^(-2s) (mn/d^2)^(-v) = m^(s-1/2-v) n^(s-1/2-v) d^(2v-2s). -/
theorem cpow_separate (m n d : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : 1 ≤ d) (s v : ℂ) :
    ((m * n : ℕ) : ℂ) ^ (s - 1/2) * ((d : ℕ) : ℂ) ^ (-2 * s) *
        ((((m * n : ℕ) : ℝ) / ((d : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-v) =
      ((m : ℕ) : ℂ) ^ (s - 1/2 - v) * ((n : ℕ) : ℂ) ^ (s - 1/2 - v) *
        ((d : ℕ) : ℂ) ^ (2 * v - 2 * s) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hξ : (0 : ℝ) < ((m * n : ℕ) : ℝ) / ((d : ℕ) : ℝ) ^ 2 := by positivity
  rw [ncpow_eq_exp (m * n) hmn, ncpow_eq_exp d hd, rcpow_eq_exp _ hξ, ncpow_eq_exp m hm,
    ncpow_eq_exp n hn, ncpow_eq_exp d hd, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : Real.log (((m * n : ℕ) : ℝ) / ((d : ℕ) : ℝ) ^ 2) =
      Real.log m + Real.log n - 2 * Real.log d := by
    rw [Real.log_div (by positivity) (by positivity), Nat.cast_mul,
      Real.log_mul hm'.ne' hn'.ne', Real.log_pow]
    push_cast
    ring
  have h2 : Real.log ((m * n : ℕ) : ℝ) = Real.log m + Real.log n := by
    rw [Nat.cast_mul, Real.log_mul hm'.ne' hn'.ne']
  rw [h1, h2]
  push_cast
  ring

/-! ## Twisted coefficients -/

theorem l2n_mul_le (a f : ℕ → ℂ) (M : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ m ∈ Finset.Icc 1 M, ‖f m‖ ≤ B) :
    l2n M (fun m => a m * f m) ≤ B * l2n M a := by
  unfold l2n
  have e : B * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) =
      Real.sqrt (B ^ 2 * ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  rw [e]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun m hm => ?_)
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h m hm) 2) (sq_nonneg _)

theorem norm_twist_le (M : ℕ) (s v : ℂ) {E : ℝ} (hE : (s - 1/2 - v).re = E) (hE0 : 0 ≤ E) :
    ∀ m ∈ Finset.Icc 1 M, ‖((m : ℕ) : ℂ) ^ (s - 1/2 - v)‖ ≤ (M : ℝ) ^ E := by
  intro m hm
  rw [Finset.mem_Icc] at hm
  rw [norm_natCast_cpow_of_pos (by omega), hE]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hm.2) hE0

/-! ## The integrand of one block -/

/-- The integrand attached to (m, n, c) on the line Re v = alpha. -/
noncomputable def hterm (s : ℂ) (α : ℝ) (a b : ℕ → ℂ) (m n c : ℕ) (τ : ℝ) : ℂ :=
  (a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) *
    (DISoft.Ktilde s ((α : ℂ) + τ * Complex.I) *
      ((((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((α : ℂ) + τ * Complex.I)))

theorem integrable_hterm {s : ℂ} (hs : 1 / 2 < s.re) {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (a b : ℕ → ℂ) (m n c : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Integrable (hterm s α a b m n c) := by
  have hξ : (0 : ℝ) < ((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
    positivity
  have hcont : Continuous (fun τ : ℝ =>
      ((((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-((α : ℂ) + τ * Complex.I))) := by
    refine Continuous.const_cpow ?_ (Or.inl (by exact_mod_cast hξ.ne'))
    fun_prop
  have hb : ∀ τ : ℝ, ‖((((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^
      (-((α : ℂ) + τ * Complex.I))‖ ≤ (((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2) ^ (-α) := by
    intro τ
    rw [norm_cpow_eq_rpow_re_of_pos hξ]
    simp
  have hI := (DISoft.integrable_Ktilde s hs hα1 hα0).mul_bdd hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hb)
  exact hI.const_mul _

theorem term_eq_integral (hK3 : DISoft.KernelMellinK3Statement) {s : ℂ} (hs : 1 / 2 < s.re)
    {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (a b : ℕ → ℂ) (m n c : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * remTerm m n s c =
      (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, hterm s α a b m n c τ := by
  have hξ : (0 : ℝ) < ((m * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ) ^ 2 := by
    have : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
    positivity
  unfold remTerm Dker hterm
  rw [hK3 s hs α hα1 hα0 _ hξ, integral_const_mul]
  ring

theorem hterm_eq {s : ℂ} (α : ℝ) (a b : ℕ → ℂ) (m n c : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (τ : ℝ) :
    hterm s α a b m n c τ =
      DISoft.Ktilde s ((α : ℂ) + τ * Complex.I) *
        (((c + 1 : ℕ) : ℂ) ^ (2 * ((α : ℂ) + τ * Complex.I) - 2 * s) *
          ((a m * ((m : ℕ) : ℂ) ^ (s - 1/2 - ((α : ℂ) + τ * Complex.I))) *
            (b n * ((n : ℕ) : ℂ) ^ (s - 1/2 - ((α : ℂ) + τ * Complex.I))) *
            DISoft.klS m n (c + 1))) := by
  have hid := cpow_separate m n (c + 1) hm hn (Nat.succ_pos c) s ((α : ℂ) + τ * Complex.I)
  rw [← klT_eq_klS]
  unfold hterm
  linear_combination (a m * b n * klT m n (c + 1) *
    DISoft.Ktilde s ((α : ℂ) + τ * Complex.I)) * hid

/-- Reindexing a sum over indices `c` (moduli `c + 1`) as a sum over moduli in `Icc 1 C`. -/
theorem sum_reindex (J : Finset ℕ) (C : ℕ) (hJ : ∀ c ∈ J, c + 1 ≤ C) (f : ℕ → ℂ) :
    ∑ d ∈ Finset.Icc 1 C, (if d ∈ J.image (fun c => c + 1) then f d else 0) =
      ∑ c ∈ J, f (c + 1) := by
  rw [Finset.sum_ite_mem]
  have hsub : J.image (fun c => c + 1) ⊆ Finset.Icc 1 C := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨c, hc, rfl⟩ := hd
    rw [Finset.mem_Icc]
    exact ⟨by omega, hJ c hc⟩
  rw [Finset.inter_eq_right.mpr hsub, Finset.sum_image]
  intro x _ y _ h
  simpa using h

/-! ## The block bound -/

theorem block_bound (hLS : DISoft.LargeSieveStmt) (hK3 : DISoft.KernelMellinK3Statement)
    {s : ℂ} (hs : 1 / 2 < s.re) {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) {E : ℝ}
    (hE : s.re - 1/2 - α = E) (hE0 : 0 ≤ E) {L : ℝ}
    (hL : ∫ τ : ℝ, ‖DISoft.Ktilde s ((α : ℂ) + τ * Complex.I)‖ ≤ L)
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (a b : ℕ → ℂ) (J : Finset ℕ) {u : ℝ} (hu : 1 ≤ u)
    {C : ℕ} (hJ : ∀ c ∈ J, u ≤ ((c + 1 : ℕ) : ℝ) ∧ c + 1 ≤ C) :
    ‖∑ c ∈ J, Fc M N a b s c‖ ≤
      1 / (2 * Real.pi) * L * (u ^ (-1 - 2 * E) * Real.sqrt ((C : ℝ) ^ 2 + M) *
        Real.sqrt ((C : ℝ) ^ 2 + N) * ((M : ℝ) ^ E * l2n M a) * ((N : ℝ) ^ E * l2n N b)) := by
  have hInt := DISoft.integrable_Ktilde s hs hα1 hα0
  set B : ℝ := u ^ (-1 - 2 * E) * Real.sqrt ((C : ℝ) ^ 2 + M) *
    Real.sqrt ((C : ℝ) ^ 2 + N) * ((M : ℝ) ^ E * l2n M a) * ((N : ℝ) ^ E * l2n N b) with hB
  have hl2a : 0 ≤ l2n M a := Real.sqrt_nonneg _
  have hl2b : 0 ≤ l2n N b := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := by positivity
  -- step A and B: the block as one integral
  have hA : ∑ c ∈ J, Fc M N a b s c = (1 / (2 * Real.pi) : ℂ) *
      ∫ τ : ℝ, ∑ c ∈ J, ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, hterm s α a b m n c τ := by
    have hI : ∀ c ∈ J, Integrable (fun τ : ℝ => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        hterm s α a b m n c τ) := by
      intro c _
      refine integrable_finsetSum _ (fun m hm => integrable_finsetSum _ (fun n hn => ?_))
      rw [Finset.mem_Icc] at hm hn
      exact integrable_hterm hs hα1 hα0 a b m n c hm.1 hn.1
    rw [integral_finsetSum _ hI, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    unfold Fc
    rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (fun n hn => by
      rw [Finset.mem_Icc] at hm hn
      exact integrable_hterm hs hα1 hα0 a b m n c hm.1 hn.1)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [integral_finsetSum _ (fun n hn => by
      rw [Finset.mem_Icc] at hm hn
      exact integrable_hterm hs hα1 hα0 a b m n c hm.1 hn.1), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [Finset.mem_Icc] at hm hn
    exact term_eq_integral hK3 hs hα1 hα0 a b m n c hm.1 hn.1
  -- step D: pointwise bound
  have hpt : ∀ τ : ℝ, ‖∑ c ∈ J, ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      hterm s α a b m n c τ‖ ≤ ‖DISoft.Ktilde s ((α : ℂ) + τ * Complex.I)‖ * B := by
    intro τ
    set v : ℂ := (α : ℂ) + τ * Complex.I with hv
    set x : ℕ → ℂ := fun m => a m * ((m : ℕ) : ℂ) ^ (s - 1/2 - v) with hx
    set y : ℕ → ℂ := fun n => b n * ((n : ℕ) : ℂ) ^ (s - 1/2 - v) with hy
    set w : ℕ → ℂ := fun d => if d ∈ J.image (fun c => c + 1) then
      ((d : ℕ) : ℂ) ^ (2 * v - 2 * s) else 0 with hw
    have hre : (s - 1/2 - v).re = E := by
      rw [← hE, hv]
      simp
    have heq : ∑ c ∈ J, ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, hterm s α a b m n c τ =
        DISoft.Ktilde s v * ∑ d ∈ Finset.Icc 1 C, w d * ∑ m ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.Icc 1 N, x m * y n * DISoft.klS m n d := by
      have h1 : ∑ d ∈ Finset.Icc 1 C, w d * ∑ m ∈ Finset.Icc 1 M,
          ∑ n ∈ Finset.Icc 1 N, x m * y n * DISoft.klS m n d =
          ∑ c ∈ J, ((c + 1 : ℕ) : ℂ) ^ (2 * v - 2 * s) * ∑ m ∈ Finset.Icc 1 M,
            ∑ n ∈ Finset.Icc 1 N, x m * y n * DISoft.klS m n (c + 1) := by
        refine Eq.trans ?_ (sum_reindex J C (fun c hc => (hJ c hc).2) (fun d =>
          ((d : ℕ) : ℂ) ^ (2 * v - 2 * s) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
            x m * y n * DISoft.klS m n d))
        refine Finset.sum_congr rfl (fun d _ => ?_)
        simp only [hw]
        split_ifs <;> simp
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_Icc] at hm hn
      rw [hterm_eq α a b m n c hm.1 hn.1 τ]
    have hwb : ∀ d ∈ Finset.Icc 1 C, ‖w d‖ ≤ u ^ (-1 - 2 * E) := by
      intro d _
      simp only [hw]
      split_ifs with h
      · rw [Finset.mem_image] at h
        obtain ⟨c, hc, rfl⟩ := h
        rw [norm_natCast_cpow_of_pos (Nat.succ_pos c)]
        have hre2 : (2 * v - 2 * s).re = -1 - 2 * E := by
          rw [← hE, hv]
          simp
          ring
        rw [hre2]
        exact Real.rpow_le_rpow_of_nonpos (by linarith) (hJ c hc).1 (by linarith)
      · simpa using Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ u) _
    have hLSb := DISoft.kl_weighted_complex hLS x y M N C hM hN w (u ^ (-1 - 2 * E))
      (Real.rpow_nonneg (by linarith) _) hwb
    have hxa : l2n M x ≤ (M : ℝ) ^ E * l2n M a :=
      l2n_mul_le a _ M (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_twist_le M s v hre hE0)
    have hyb : l2n N y ≤ (N : ℝ) ^ E * l2n N b :=
      l2n_mul_le b _ N (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_twist_le N s v hre hE0)
    rw [heq, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine hLSb.trans ?_
    rw [hB]
    have hW0 : 0 ≤ u ^ (-1 - 2 * E) := Real.rpow_nonneg (by linarith) _
    have hx0 : 0 ≤ l2n M x := Real.sqrt_nonneg _
    have hy0 : 0 ≤ l2n N y := Real.sqrt_nonneg _
    have hs1 : 0 ≤ Real.sqrt ((C : ℝ) ^ 2 + M) := Real.sqrt_nonneg _
    have hs2 : 0 ≤ Real.sqrt ((C : ℝ) ^ 2 + N) := Real.sqrt_nonneg _
    have e1 : Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖x m‖ ^ 2) = l2n M x := rfl
    have e2 : Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖y n‖ ^ 2) = l2n N y := rfl
    rw [e1, e2]
    gcongr
  rw [hA, norm_mul]
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_two, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hc]
  have hint := norm_integral_le_of_norm_le (hInt.norm.mul_const B)
    (Filter.Eventually.of_forall hpt)
  rw [integral_mul_const] at hint
  have hpi : 0 ≤ 1 / (2 * Real.pi) := by positivity
  calc 1 / (2 * Real.pi) * ‖∫ τ : ℝ, ∑ c ∈ J, ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        hterm s α a b m n c τ‖
      ≤ 1 / (2 * Real.pi) * ((∫ τ : ℝ, ‖DISoft.Ktilde s ((α : ℂ) + τ * Complex.I)‖) * B) :=
        mul_le_mul_of_nonneg_left hint hpi
    _ ≤ 1 / (2 * Real.pi) * (L * B) := by gcongr
    _ = 1 / (2 * Real.pi) * L * B := by ring

end DISoft.SR
