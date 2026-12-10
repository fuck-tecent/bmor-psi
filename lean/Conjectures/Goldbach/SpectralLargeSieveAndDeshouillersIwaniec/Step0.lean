import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.MellinStep0
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KloostermanSum

/-!
# Step 0 of the soft route (assembly 1.1-1.2, lemmas L0.1-L0.3)

(a) The truncation of the c-sum at `Cmax` in `Kfull` is harmless: the summand vanishes for
    c > 8 pi sqrt(MN)/X, so `Kfull` equals the full series over c >= 1 (and any longer finite sum).
(b) Mellin inversion in c on the line Re w = sigma > 1 (the consumer uses sigma = 3/2):
    `Kfull = (1/(2 pi)) * int Phi(w) (4 pi/X)^w Fser((1+w)/2) dt`, w = sigma + i t,
    with `Fser s = sum_{m,n} a_m b_n (mn)^(s-1/2) Zkl m n s`, `Zkl m n s = sum_c S(m,n;c) c^(-2s)`.
-/

namespace DISoft.SR

open MeasureTheory Complex

/-! ## Kloosterman bookkeeping -/

theorem klT_eq_kl (m n c : ℕ) : klT m n c = DISoft.kl m n c := rfl

theorem norm_klT_le (m n c : ℕ) : ‖klT m n c‖ ≤ c := DISoft.norm_kl_le m n c

theorem klT_symm (m n c : ℕ) : klT m n c = klT n m c := DISoft.kl_comm m n c

/-! ## The Dirichlet series -/

/-- Z(m,n;s) = sum_{c >= 1} S(m,n;c) c^(-2s). -/
noncomputable def Zkl (m n : ℕ) (s : ℂ) : ℂ :=
  ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)

/-- F(s) = sum_{m <= M, n <= N} a_m b_n (mn)^(s-1/2) Z(m,n;s). -/
noncomputable def Fser (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * Zkl m n s

/-- The (c+1)-th term of `Fser`. -/
noncomputable def Fterm (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) (c : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
    a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * (klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s))

theorem summable_shift_rpow {p : ℝ} (hp : p < -1) :
    Summable (fun c : ℕ => ((c + 1 : ℕ) : ℝ) ^ p) :=
  (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ p) 1).mpr (Real.summable_nat_rpow.mpr hp)

theorem norm_klT_cpow_le (m n c : ℕ) (s : ℂ) :
    ‖klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)‖ ≤ ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) := by
  have hc : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos c)]
  have hre : (-2 * s).re = -2 * s.re := by simp
  rw [hre, show (1 - 2 * s.re) = 1 + (-2 * s.re) by ring, Real.rpow_add hc, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right (norm_klT_le m n (c + 1)) (Real.rpow_nonneg hc.le _)

theorem summable_Zkl (m n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ => klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s)) :=
  Summable.of_norm_bounded (summable_shift_rpow (by linarith)) (fun c => norm_klT_cpow_le m n c s)

theorem norm_Fterm_le (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) (c : ℕ) :
    ‖Fterm M N a b s c‖ ≤ (∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      ‖a m‖ * ‖b n‖ * ((m * n : ℕ) : ℝ) ^ (s.re - 1/2)) * ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * s.re) := by
  unfold Fterm
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  simp only [Finset.mem_Icc] at hm hn
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  rw [norm_mul, norm_mul, norm_mul, norm_natCast_cpow_of_pos hmn]
  have hre : (s - 1/2).re = s.re - 1/2 := by simp
  rw [hre]
  have h2 : 0 ≤ ‖a m‖ * ‖b n‖ * ((m * n : ℕ) : ℝ) ^ (s.re - 1/2) := by positivity
  exact mul_le_mul_of_nonneg_left (norm_klT_cpow_le m n c s) h2

theorem summable_Fterm (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun c : ℕ => Fterm M N a b s c) :=
  Summable.of_norm_bounded ((summable_shift_rpow (by linarith)).mul_left _)
    (fun c => norm_Fterm_le M N a b s c)

theorem Fser_eq_tsum (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Fser M N a b s = ∑' c : ℕ, Fterm M N a b s c := by
  unfold Fser Fterm Zkl
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [tsum_mul_left]
    · intro n _
      exact (summable_Zkl m n hs).mul_left _
  · intro m _
    exact summable_sum (fun n _ => (summable_Zkl m n hs).mul_left _)

/-! ## (a) The truncation at Cmax -/

/-- The truncation point of the target. -/
noncomputable def Cmax (X : ℝ) (M N : ℕ) : ℕ :=
  Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) + 1

/-- The c-th summand of `Kfull`. -/
noncomputable def Kterm (_X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ) (c : ℕ) : ℂ :=
  ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
    a m * b n * klT m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)

theorem Kfull_eq_sum_Kterm (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ) :
    Kfull X φ M N a b = ∑ c ∈ Finset.Icc 1 (Cmax X M N), Kterm X φ M N a b c := rfl

theorem Kterm_eq_zero {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (hX : 0 < X)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) {c : ℕ}
    (hc : 8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X < c) : Kterm X φ M N a b c = 0 := by
  unfold Kterm
  have hc0 : (0 : ℝ) < c := lt_of_le_of_lt (by positivity) hc
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_)
  have hφ : φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) = 0 := by
    by_contra h
    have h1 := (hsupp (Function.mem_support.mpr h)).1
    simp only [Finset.mem_Icc] at hm hn
    have hle : Real.sqrt ((m * n : ℕ) : ℝ) ≤ Real.sqrt ((M * N : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul hm.2 hn.2)
    rw [div_lt_iff₀ hX] at hc
    rw [le_div_iff₀ hc0] at h1
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hle Real.pi_pos.le]
  rw [hφ]
  simp

theorem Kterm_succ_eq_zero {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (hX : 0 < X)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) {c : ℕ} (hc : Cmax X M N ≤ c) :
    Kterm X φ M N a b (c + 1) = 0 := by
  apply Kterm_eq_zero a b hX hsupp
  have h1 := Nat.le_ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X)
  have h2 : ((Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by
    unfold Cmax at hc
    exact_mod_cast hc
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- The c-sum in the target can be extended to all c >= 1. -/
theorem Kfull_eq_tsum {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (hX : 0 < X)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) :
    Kfull X φ M N a b = ∑' c : ℕ, Kterm X φ M N a b (c + 1) := by
  rw [tsum_eq_sum (s := Finset.range (Cmax X M N)) (fun c hc =>
    Kterm_succ_eq_zero a b hX hsupp (by simpa using hc))]
  rw [Kfull_eq_sum_Kterm, Finset.range_eq_Ico, Finset.sum_Ico_add', zero_add,
    Finset.Ico_add_one_right_eq_Icc]

/-- The c-sum in the target can be extended to any longer finite range. -/
theorem Kfull_eq_sum_Icc {X : ℝ} {φ : ℝ → ℝ} {M N : ℕ} (a b : ℕ → ℂ) (hX : 0 < X)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X)) {C : ℕ} (hC : Cmax X M N ≤ C) :
    Kfull X φ M N a b = ∑ c ∈ Finset.Icc 1 C, Kterm X φ M N a b c := by
  rw [Kfull_eq_sum_Kterm]
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hC) (fun c hc hc' => ?_)
  simp only [Finset.mem_Icc, not_and, not_le] at hc hc'
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  exact Kterm_succ_eq_zero a b hX hsupp (by have := hc' hc.1; omega)

/-! ## (b) Mellin inversion in c -/

section Mellin

variable {X : ℝ} {φ : ℝ → ℝ}

theorem integrable_Phi_line (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) (σ : ℝ) :
    Integrable (fun t : ℝ => Phi X φ ((σ : ℂ) + t * Complex.I)) := by
  obtain ⟨C, hC⟩ := DISoft.Phi_decay |σ|
  have hC0 : 0 ≤ C := by
    have h := le_trans (norm_nonneg _) (hC X φ hX hφ hsupp hder 0 (by simp))
    simpa using h
  have hcont : Continuous (fun t : ℝ => Phi X φ ((σ : ℂ) + t * Complex.I)) :=
    (DISoft.Phi_differentiable X φ hX hφ hsupp).continuous.comp (by fun_prop)
  have hint : Integrable (fun t : ℝ => C * (1 + ‖t‖) ^ (-(4:ℝ))) :=
    (integrable_one_add_norm (by norm_num)).const_mul C
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
  have hb := hC X φ hX hφ hsupp hder ((σ : ℂ) + t * Complex.I) (by simp)
  have him : ((σ : ℂ) + t * Complex.I).im = t := by simp
  have hyw : ‖t‖ ≤ ‖(σ : ℂ) + t * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + t * Complex.I)
    rw [him] at this
    rwa [Real.norm_eq_abs]
  refine le_trans hb ?_
  rw [Real.rpow_neg (by positivity), show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hC0 (by positivity)
    (pow_le_pow_left₀ (by positivity) (by linarith) 4)

theorem integrable_Phi_mul (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) (σ : ℝ)
    (h : ℝ → ℂ) (hh : AEStronglyMeasurable h volume) (K : ℝ) (hK : ∀ t, ‖h t‖ ≤ K) :
    Integrable (fun t : ℝ => Phi X φ ((σ : ℂ) + t * Complex.I) * h t) :=
  (integrable_Phi_line hX hφ hsupp hder σ).mul_bdd hh (Filter.Eventually.of_forall hK)

theorem sqrt_natCast_cpow (k : ℕ) (hk : 0 < k) (w : ℂ) :
    ((Real.sqrt (k : ℝ) : ℝ) : ℂ) ^ w = ((k : ℕ) : ℂ) ^ (w / 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk'
  rw [cpow_def_of_ne_zero (by exact_mod_cast hs.ne'), cpow_def_of_ne_zero (by exact_mod_cast hk.ne')]
  rw [← ofReal_log hs.le, Real.log_sqrt hk'.le, ← Complex.ofReal_natCast k, ← ofReal_log hk'.le]
  congr 1
  push_cast
  ring

theorem cpow_split (hX : 0 < X) {m n : ℕ} (hmn : 0 < m * n) (c : ℕ) (w : ℂ) :
    ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ w * ((c + 1 : ℕ) : ℂ) ^ (-w) *
        ((1 : ℂ) / ((c + 1 : ℕ) : ℂ)) =
      ((4 * Real.pi / X : ℝ) : ℂ) ^ w *
        (((m * n : ℕ) : ℂ) ^ ((1 + w) / 2 - 1/2) * ((c + 1 : ℕ) : ℂ) ^ (-2 * ((1 + w) / 2))) := by
  have h1 : 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X =
      4 * Real.pi / X * Real.sqrt ((m * n : ℕ) : ℝ) := by ring
  have hA : 0 ≤ 4 * Real.pi / X := by positivity
  rw [h1, ofReal_mul, mul_cpow_ofReal_nonneg hA (Real.sqrt_nonneg _), sqrt_natCast_cpow (m * n) hmn w]
  have hc : ((c + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
  have he : -2 * ((1 + w) / 2) = -w + (-1) := by ring
  have he2 : (1 + w) / 2 - 1/2 = w / 2 := by ring
  rw [he, he2, cpow_add _ _ hc, cpow_neg_one]
  ring

/-- The integrand of the Mellin inversion of the (m,n,c+1)-term. -/
noncomputable def Jmn (X : ℝ) (φ : ℝ → ℝ) (σ : ℝ) (m n c : ℕ) (t : ℝ) : ℂ :=
  Phi X φ ((σ : ℂ) + t * Complex.I) *
    ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I) *
    ((c + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))

theorem integrable_Jmn (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) (σ : ℝ)
    {m n : ℕ} (hmn : 0 < m * n) (c : ℕ) : Integrable (Jmn X φ σ m n c) := by
  have hB : 0 < 4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X := by
    have : 0 < Real.sqrt ((m * n : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hmn)
    positivity
  refine (integrable_Phi_mul hX hφ hsupp hder σ
    (fun t : ℝ => ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I)
      * ((c + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + t * Complex.I))) (by fun_prop)
    ((4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / X) ^ σ * ((c + 1 : ℕ) : ℝ) ^ (-σ))
    (fun t => ?_)).congr (Filter.Eventually.of_forall fun t => ?_)
  · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hB, norm_natCast_cpow_of_pos (Nat.succ_pos c)]
    have e1 : ((σ : ℂ) + t * Complex.I).re = σ := by simp
    have e2 : (-((σ : ℂ) + t * Complex.I)).re = -σ := by simp
    rw [e1, e2]
  · simp only [Jmn]
    ring

/-- The integrand of the c-th term after the Mellin inversion. -/
noncomputable def Gterm (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ) (σ : ℝ) (c : ℕ) (t : ℝ) : ℂ :=
  Phi X φ ((σ : ℂ) + t * Complex.I) *
    (((4 * Real.pi / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I) *
      Fterm M N a b ((1 + ((σ : ℂ) + t * Complex.I)) / 2) c)

theorem Gterm_eq_sum (hX : 0 < X) (M N : ℕ) (a b : ℕ → ℂ) (σ : ℝ) (c : ℕ) (t : ℝ) :
    Gterm X φ M N a b σ c t = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      (a m * b n * klT m n (c + 1) * ((1 : ℂ) / ((c + 1 : ℕ) : ℂ))) * Jmn X φ σ m n c t := by
  unfold Gterm Fterm
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hm hn
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have key := cpow_split hX hmn c ((σ : ℂ) + t * Complex.I)
  unfold Jmn
  linear_combination (-(Phi X φ ((σ : ℂ) + t * Complex.I) * a m * b n * klT m n (c + 1))) * key

theorem integrable_Gterm (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (M N : ℕ) (a b : ℕ → ℂ) (σ : ℝ) (c : ℕ) : Integrable (Gterm X φ M N a b σ c) := by
  have h : Gterm X φ M N a b σ c = fun t => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      (a m * b n * klT m n (c + 1) * ((1 : ℂ) / ((c + 1 : ℕ) : ℂ))) * Jmn X φ σ m n c t :=
    funext (Gterm_eq_sum hX M N a b σ c)
  rw [h]
  refine integrable_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => ?_
  simp only [Finset.mem_Icc] at hm hn
  exact (integrable_Jmn hX hφ hsupp hder σ (Nat.mul_pos (by omega) (by omega)) c).const_mul _

theorem Kterm_eq_integral (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (M N : ℕ) (a b : ℕ → ℂ) (σ : ℝ) (c : ℕ) :
    Kterm X φ M N a b (c + 1) = (1 / (2 * Real.pi)) * ∫ t : ℝ, Gterm X φ M N a b σ c t := by
  have h : (fun t => Gterm X φ M N a b σ c t) = fun t => ∑ m ∈ Finset.Icc 1 M,
      ∑ n ∈ Finset.Icc 1 N,
      (a m * b n * klT m n (c + 1) * ((1 : ℂ) / ((c + 1 : ℕ) : ℂ))) * Jmn X φ σ m n c t :=
    funext (Gterm_eq_sum hX M N a b σ c)
  have hJ : ∀ m ∈ Finset.Icc 1 M, ∀ n ∈ Finset.Icc 1 N, Integrable (Jmn X φ σ m n c) := by
    intro m hm n hn
    simp only [Finset.mem_Icc] at hm hn
    exact integrable_Jmn hX hφ hsupp hder σ (Nat.mul_pos (by omega) (by omega)) c
  rw [h, MeasureTheory.integral_finsetSum _ (fun m hm => integrable_finsetSum _
    (fun n hn => (hJ m hm n hn).const_mul _))]
  rw [Finset.sum_congr rfl (fun m hm => MeasureTheory.integral_finsetSum _
    (fun n hn => (hJ m hm n hn).const_mul _))]
  simp only [integral_const_mul]
  unfold Kterm
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Finset.mem_Icc] at hm hn
  rw [DISoft.Phi_inversion_kloosterman X φ hX hφ hsupp hder σ m n (c + 1) hm.1 hn.1 (by omega)]
  unfold Jmn
  ring

theorem norm_Gterm_le (hX : 0 < X) (M N : ℕ) (a b : ℕ → ℂ) (σ : ℝ) (c : ℕ) (t : ℝ) :
    ‖Gterm X φ M N a b σ c t‖ ≤ ‖Phi X φ ((σ : ℂ) + t * Complex.I)‖ *
      ((4 * Real.pi / X) ^ σ * ((∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖b n‖ * ((m * n : ℕ) : ℝ) ^ ((1 + σ) / 2 - 1/2)) *
        ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * ((1 + σ) / 2)))) := by
  have hA : 0 < 4 * Real.pi / X := by positivity
  unfold Gterm
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hA]
  have e1 : ((σ : ℂ) + t * Complex.I).re = σ := by simp
  have e2 : ((1 + ((σ : ℂ) + t * Complex.I)) / 2).re = (1 + σ) / 2 := by simp
  rw [e1]
  have hF := norm_Fterm_le M N a b ((1 + ((σ : ℂ) + t * Complex.I)) / 2) c
  rw [e2] at hF
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (by positivity)) (norm_nonneg _)

theorem summable_integral_norm_Gterm (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    (M N : ℕ) (a b : ℕ → ℂ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun c : ℕ => ∫ t : ℝ, ‖Gterm X φ M N a b σ c t‖) := by
  set D : ℝ := ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖b n‖ * ((m * n : ℕ) : ℝ) ^ ((1 + σ) / 2 - 1/2) with hD
  set P : ℝ := ∫ t : ℝ, ‖Phi X φ ((σ : ℂ) + t * Complex.I)‖ with hP
  have hsum : Summable (fun c : ℕ =>
      P * ((4 * Real.pi / X) ^ σ * (D * ((c + 1 : ℕ) : ℝ) ^ (1 - 2 * ((1 + σ) / 2))))) :=
    (((summable_shift_rpow (by linarith)).mul_left D).mul_left _).mul_left P
  refine Summable.of_nonneg_of_le (fun c => integral_nonneg fun t => norm_nonneg _) (fun c => ?_) hsum
  have hPhi := (integrable_Phi_line hX hφ hsupp hder σ).norm
  rw [hP, ← integral_mul_const]
  refine integral_mono (integrable_Gterm hX hφ hsupp hder M N a b σ c).norm
    (hPhi.mul_const _) (fun t => ?_)
  exact norm_Gterm_le hX M N a b σ c t

/-- (1.2): Step 0 on the line Re w = sigma > 1, w = sigma + i t, s = (1 + w)/2. -/
theorem Kfull_eq_integral (a b : ℕ → ℂ) {M N : ℕ} (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ)))
    {σ : ℝ} (hσ : 1 < σ) :
    Kfull X φ M N a b = (1 / (2 * Real.pi)) * ∫ t : ℝ,
      Phi X φ ((σ : ℂ) + t * Complex.I) * ((4 * Real.pi / X : ℝ) : ℂ) ^ ((σ : ℂ) + t * Complex.I)
        * Fser M N a b ((1 + ((σ : ℂ) + t * Complex.I)) / 2) := by
  rw [Kfull_eq_tsum a b hX hsupp]
  simp_rw [Kterm_eq_integral hX hφ hsupp hder M N a b σ]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
    (integrable_Gterm hX hφ hsupp hder M N a b σ) (summable_integral_norm_Gterm hX hφ hsupp hder M N a b hσ)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hs : 1 < ((1 + ((σ : ℂ) + t * Complex.I)) / 2).re := by
    have : ((1 + ((σ : ℂ) + t * Complex.I)) / 2).re = (1 + σ) / 2 := by simp
    rw [this]; linarith
  simp only [Gterm]
  rw [tsum_mul_left, tsum_mul_left, ← Fser_eq_tsum M N a b hs, mul_assoc]

/-- The instance used by the consumer: the contour starts at Re w = 3/2 (referee 2, issue 5). -/
theorem Kfull_eq_integral_three_halves (a b : ℕ → ℂ) {M N : ℕ} (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) :
    Kfull X φ M N a b = (1 / (2 * Real.pi)) * ∫ t : ℝ,
      Phi X φ (((3 / 2 : ℝ) : ℂ) + t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + t * Complex.I)
        * Fser M N a b ((1 + (((3 / 2 : ℝ) : ℂ) + t * Complex.I)) / 2) :=
  Kfull_eq_integral a b hX hφ hsupp hder (by norm_num)

end Mellin

end DISoft.SR
