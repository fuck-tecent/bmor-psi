import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedFourierFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedDyadicFI

/-!
# Smoothed Fourier-Reciprocity Bound on Dyadic Moduli

Bounds the single-`b'` 3-fold box-smoothed congruence error and sums it over
`b' ∈ [1, B']` (`b' ≡ p_b (mod 2)`) and `(d, ν) ∈ S.sigma roots` (`D₁ < d ≤ 2 D₁`)
using:
- Exact finite Fourier expansion `sum_boxWeight3_cong_eq_fourier`,
- Dirichlet kernel decay `(1 / (2 L + 1)) * ‖dirichletKernel L (-h / (2 d))‖ ≤ d / (L * h')`
  for `h' = min(h, 2 d - h)`, controlling the Fourier tail `h' > H`,
- Gaussian reciprocity phase splitting `eExp (- h * C * b^2 * ν / (2 d)) =
  eExp (- h * C * b^2 * u / (2 * v * d)) * eExp (- h * C * b^2 * t / (2 * v))`,
- Discrete Abel summation `norm_sum_Icc_mul_le_abel` + Lipschitz bound `norm_eExp_sub_le`
  + Farey Large Sieve `sum_reciprocity_exp_le` on the short Fourier modes `1 ≤ h' ≤ H`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Single-`b'` Unsmoothing and Fourier Decomposition -/

/-- Normalized 3-fold Dirichlet kernel weight `(dirichletKernel L (-h / M) / (2 L + 1))^3`. -/
noncomputable def smoothFourierCoeff (L M h : ℕ) : ℂ :=
  (dirichletKernel L (-((h : ℝ) / (M : ℝ))) / ((2 * L + 1 : ℕ) : ℂ)) ^ 3

lemma norm_smoothFourierCoeff_le_one (L M h : ℕ) :
    ‖smoothFourierCoeff L M h‖ ≤ 1 := by
  unfold smoothFourierCoeff
  rw [norm_pow, norm_div, Complex.norm_natCast]
  have hden : (0 : ℝ) < ((2 * L + 1 : ℕ) : ℝ) := by positivity
  have h1 : ‖dirichletKernel L (-((h : ℝ) / (M : ℝ)))‖ / ((2 * L + 1 : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hden).mpr (norm_dirichletKernel_le L _)
  calc (‖dirichletKernel L (-((h : ℝ) / (M : ℝ)))‖ / ((2 * L + 1 : ℕ) : ℝ)) ^ 3
      ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    _ = 1 := one_pow 3

/-- Distance to nearest integer of `-h / M` for `1 ≤ h ≤ M - 1`:
`distInt (-(h / M)) = min h (M - h) / M`. -/
lemma distInt_neg_div_ge {M h : ℕ} (hM : 2 ≤ M) (hh1 : 1 ≤ h) (hh2 : h ≤ M - 1) :
    ((min h (M - h) : ℕ) : ℝ) / (M : ℝ) ≤ distInt (-((h : ℝ) / (M : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold distInt
  set k : ℤ := round (-((h : ℝ) / (M : ℝ)))
  have hmul : |-((h : ℝ) / (M : ℝ)) - (k : ℝ)| * (M : ℝ) = |-(h : ℝ) - (k : ℝ) * (M : ℝ)| := by
    have h1 : |-((h : ℝ) / (M : ℝ)) - (k : ℝ)| * (M : ℝ) =
        |(-((h : ℝ) / (M : ℝ)) - (k : ℝ)) * (M : ℝ)| := by
      rw [abs_mul, abs_of_pos hM_pos]
    rw [h1]
    congr 1; field_simp [hM_pos.ne']
  rw [div_le_iff₀ hM_pos, hmul]
  have hcast : |-(h : ℝ) - (k : ℝ) * (M : ℝ)| = ((|-(h : ℤ) - k * (M : ℤ)| : ℤ) : ℝ) := by
    have h1 : -(h : ℝ) - (k : ℝ) * (M : ℝ) = ((-(h : ℤ) - k * (M : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [h1, ← Int.cast_abs]
  rw [hcast]
  have hint_ge : ((min h (M - h) : ℕ) : ℤ) ≤ |-(h : ℤ) - k * (M : ℤ)| := by
    have hmin1 : ((min h (M - h) : ℕ) : ℤ) ≤ (h : ℤ) := by omega
    have hmin2 : ((min h (M - h) : ℕ) : ℤ) ≤ (M : ℤ) - (h : ℤ) := by omega
    by_cases hk0 : k = 0
    · rw [hk0]; simp
    · by_cases hk_neg1 : k = -1
      · rw [hk_neg1]
        have : -(h : ℤ) - (-1) * (M : ℤ) = (M : ℤ) - (h : ℤ) := by ring
        rw [this, abs_of_nonneg (by omega)]; exact hmin2
      · by_cases hk_pos : 1 ≤ k
        · have hkM : (M : ℤ) ≤ k * (M : ℤ) := le_mul_of_one_le_left (by omega) hk_pos
          have : |-(h : ℤ) - k * (M : ℤ)| = (h : ℤ) + k * (M : ℤ) := by
            rw [show -(h : ℤ) - k * (M : ℤ) = -((h : ℤ) + k * (M : ℤ)) by ring,
              abs_neg, abs_of_nonneg (by omega)]
          rw [this]; omega
        · have hk_le : 2 ≤ -k := by omega
          have hkM : 2 * (M : ℤ) ≤ -k * (M : ℤ) :=
            mul_le_mul_of_nonneg_right hk_le (by omega)
          have : |-(h : ℤ) - k * (M : ℤ)| = -k * (M : ℤ) - (h : ℤ) := by
            rw [show -(h : ℤ) - k * (M : ℤ) = -k * (M : ℤ) - (h : ℤ) by ring,
              abs_of_nonneg (by omega)]
          rw [this]; omega
  exact_mod_cast hint_ge

/-- Decay bound on `smoothFourierCoeff L M h` for `1 ≤ h ≤ M - 1` and `1 ≤ L`:
`‖smoothFourierCoeff L M h‖ ≤ (M / (4 * L * min h (M - h)))^3`. -/
lemma norm_smoothFourierCoeff_le_decay {L M h : ℕ} (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hh1 : 1 ≤ h) (hh2 : h ≤ M - 1) :
    ‖smoothFourierCoeff L M h‖ ≤
      ((M : ℝ) / (4 * (L : ℝ) * ((min h (M - h) : ℕ) : ℝ))) ^ 3 := by
  have hmin_pos : 1 ≤ min h (M - h) := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdist_ge := distInt_neg_div_ge hM hh1 hh2
  have hdist_pos : 0 < distInt (-((h : ℝ) / (M : ℝ))) :=
    lt_of_lt_of_le (by positivity) hdist_ge
  have hdk := norm_dirichletKernel_le_inv_dist L hdist_pos
  unfold smoothFourierCoeff
  rw [norm_pow, norm_div, Complex.norm_natCast]
  have h1 : ‖dirichletKernel L (-((h : ℝ) / (M : ℝ)))‖ / ((2 * L + 1 : ℕ) : ℝ) ≤
      (M : ℝ) / (4 * (L : ℝ) * ((min h (M - h) : ℕ) : ℝ)) := by
    have h2L : 2 * (L : ℝ) ≤ ((2 * L + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdk2 : ‖dirichletKernel L (-((h : ℝ) / (M : ℝ)))‖ ≤
        (M : ℝ) / (2 * ((min h (M - h) : ℕ) : ℝ)) := by
      have hinv : 1 / (2 * distInt (-((h : ℝ) / (M : ℝ)))) ≤
          1 / (2 * (((min h (M - h) : ℕ) : ℝ) / (M : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have hrew : 1 / (2 * (((min h (M - h) : ℕ) : ℝ) / (M : ℝ))) =
          (M : ℝ) / (2 * ((min h (M - h) : ℕ) : ℝ)) := by field_simp [hM_pos.ne']
      linarith
    calc ‖dirichletKernel L (-((h : ℝ) / (M : ℝ)))‖ / ((2 * L + 1 : ℕ) : ℝ)
        ≤ ((M : ℝ) / (2 * ((min h (M - h) : ℕ) : ℝ))) / (2 * (L : ℝ)) := by
            exact div_le_div₀ (by positivity) hdk2 (by positivity) h2L
      _ = (M : ℝ) / (4 * (L : ℝ) * ((min h (M - h) : ℕ) : ℝ)) := by ring
  exact pow_le_pow_left₀ (by positivity) h1 3

/-- Unsmoothing inequality for a single residue class `r (mod M)` in `[1, A]` via `boxWeight3`:
`|(card {a ∈ [1, A] : M ∣ a - r}) - A / M| ≤
  6 * L / M + 1 +
  (1 / M) * ∑_{h=1}^{M-1} (A + 6 * L + 1) * ‖smoothFourierCoeff L M h‖` -- Wait!
We MUST keep `eExp (- h * r / M)` INSIDE the `b'` sum BEFORE taking norms, so we need
an upper and lower bound on the SUM over `b'` of `card {a ∈ [1, A(b')] : M ∣ a - r(b')}`! -/
lemma card_Icc_cong_sandwich {M : ℕ} (hM : 1 ≤ M) {A : ℕ} (hA : 1 ≤ A) (L : ℕ) (r : ℤ) :
    -- Upper bound: card ≤ (A + 6*L) / M + Re(Fourier_hi(r))
    ((((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) ≤
      (((A : ℝ) + 6 * (L : ℝ)) / (M : ℝ)) +
      ((1 / (M : ℂ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc (1 - 3 * (L : ℤ)) ((A : ℤ) + 3 * (L : ℤ)),
          eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
        smoothFourierCoeff L M h *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ)))).re) ∧
    -- Lower bound (when 6 * L < A): ((A - 6*L) / M) + Re(Fourier_lo(r)) ≤ card
    (6 * L < A →
      (((A : ℝ) - 6 * (L : ℝ)) / (M : ℝ)) +
      ((1 / (M : ℂ)) * ∑ h ∈ Finset.Icc 1 (M - 1),
        (∑ k ∈ Finset.Icc (1 + 3 * (L : ℤ)) ((A : ℤ) - 3 * (L : ℤ)),
          eExp (((h : ℝ) * (k : ℝ)) / (M : ℝ))) *
        smoothFourierCoeff L M h *
        eExp (-(((h : ℝ) * (r : ℝ)) / (M : ℝ)))).re ≤
      (((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  constructor
  · -- Upper bound via boxWeight3 (1 - 3L) (A + 3L) L
    set A_hi : ℤ := 1 - 3 * (L : ℤ)
    set B_hi : ℤ := (A : ℤ) + 3 * (L : ℤ)
    have hAB_hi : A_hi ≤ B_hi := by omega
    set I_out := Finset.Icc (A_hi - 3 * (L : ℤ)) (B_hi + 3 * (L : ℤ))
    have hle_sum : (((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) ≤
        ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)), boxWeight3 A_hi B_hi L a := by
      have hcard_eq : (((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) =
          ∑ _a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)), (1 : ℝ) := by simp
      rw [hcard_eq]
      have hsub : (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)) ⊆
          I_out.filter (fun a => (M : ℤ) ∣ (a - r)) := by
        intro a ha
        simp only [I_out, A_hi, B_hi, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
        exact ⟨⟨by omega, by omega⟩, ha.2⟩
      calc ∑ _a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)), (1 : ℝ)
          ≤ ∑ a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)),
              boxWeight3 A_hi B_hi L a := by
              apply Finset.sum_le_sum; intro a ha
              simp only [Finset.mem_filter, Finset.mem_Icc] at ha
              exact ind_Icc_le_boxWeight3 A L a ha.1.1 ha.1.2
        _ ≤ ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)), boxWeight3 A_hi B_hi L a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => boxWeight3_nonneg _ _ _ a)
    have hfour := congrArg Complex.re (sum_boxWeight3_cong_eq_fourier hM A_hi B_hi hAB_hi L r)
    rw [Complex.ofReal_re, Complex.add_re] at hfour
    have hmain_re : (((B_hi - A_hi + 1 : ℤ) : ℂ) / (M : ℂ)).re =
        ((A : ℝ) + 6 * (L : ℝ)) / (M : ℝ) := by
      have hz : B_hi - A_hi + 1 = (A : ℤ) + 6 * (L : ℤ) := by dsimp only [A_hi, B_hi]; ring
      rw [hz]
      have hc : (((A : ℤ) + 6 * (L : ℤ) : ℤ) : ℂ) / (M : ℂ) =
          ((((A : ℝ) + 6 * (L : ℝ)) / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hmain_re] at hfour
    unfold smoothFourierCoeff
    linarith
  · -- Lower bound via boxWeight3 (1 + 3L) (A - 3L) L when 6 * L < A
    intro hLA
    set A_lo : ℤ := 1 + 3 * (L : ℤ)
    set B_lo : ℤ := (A : ℤ) - 3 * (L : ℤ)
    have hAB_lo : A_lo ≤ B_lo := by omega
    set I_out := Finset.Icc (A_lo - 3 * (L : ℤ)) (B_lo + 3 * (L : ℤ))
    have hge_sum : ∑ a ∈ I_out.filter (fun a => (M : ℤ) ∣ (a - r)), boxWeight3 A_lo B_lo L a ≤
        (((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) := by
      have hsub_eq : I_out = Finset.Icc (1 : ℤ) (A : ℤ) := by
        dsimp only [I_out, A_lo, B_lo]
        congr 1 <;> ring
      rw [hsub_eq]
      calc ∑ a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)),
              boxWeight3 A_lo B_lo L a
          ≤ ∑ a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)),
              (if 1 ≤ a ∧ a ≤ (A : ℤ) then (1 : ℝ) else 0) :=
              Finset.sum_le_sum (fun a _ => boxWeight3_le_ind_Icc A L a)
        _ = ∑ _a ∈ (Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r)), (1 : ℝ) := by
              apply Finset.sum_congr rfl; intro a ha
              simp only [Finset.mem_filter, Finset.mem_Icc] at ha
              simp [ha.1.1, ha.1.2]
        _ = (((Finset.Icc (1 : ℤ) (A : ℤ)).filter (fun a => (M : ℤ) ∣ (a - r))).card : ℝ) := by simp
    have hfour := congrArg Complex.re (sum_boxWeight3_cong_eq_fourier hM A_lo B_lo hAB_lo L r)
    rw [Complex.ofReal_re, Complex.add_re] at hfour
    have hmain_re : (((B_lo - A_lo + 1 : ℤ) : ℂ) / (M : ℂ)).re =
        ((A : ℝ) - 6 * (L : ℝ)) / (M : ℝ) := by
      have hz : B_lo - A_lo + 1 = (A : ℤ) - 6 * (L : ℤ) := by dsimp only [A_lo, B_lo]; ring
      rw [hz]
      have hc : (((A : ℤ) - 6 * (L : ℤ) : ℤ) : ℂ) / (M : ℂ) =
          ((((A : ℝ) - 6 * (L : ℝ)) / (M : ℝ) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hmain_re] at hfour
    unfold smoothFourierCoeff
    linarith

/-! ### Section 2: Phase Factorization and Abel-Summed Inner `b'` Sum -/

/-- Exact factorization of `eExp (- h * congResidue (1 - p_b) (k * b^2) d ν / (2 d))`:
when `b % 2 = p_b % 2`, `k` is odd, `d ≥ 3` is odd, `ν ∈ roots d`, and `(u, v, t) = recipTriple d ν`,
`eExp (- h * congResidue (1 - p_b) (k * b^2) d ν / (2 d))` factors into:
1. a pure `(h, d, ν, p_b)` parity sign `(-1)^(...)` of norm `1`,
2. a smooth slow-varying factor `f_{h, d, ν}(b) = eExp (- h * k * b^2 * u / (2 * v * d))`
   (which also absorbs the `k`-summed `a`-interval exponential sum `K_h(b)`!),
3. the pure Farey oscillatory factor `g_{h, d, ν}(b) = eExp (- h * k * b^2 * t / (2 * v))`. -/
lemma eExp_congResidue_factor {d ν k b h p_b : ℕ} (hd : 3 ≤ d) (hodd_d : Odd d)
    (hodd_k : Odd k) (hν : ν ∈ roots d) (hb_par : b % 2 = p_b % 2) :
    let u := (recipTriple d ν).1
    let v := (recipTriple d ν).2.1
    let t := (recipTriple d ν).2.2
    let δ_par : ℤ := if (p_b * ν) % 2 = (1 - p_b % 2) % 2 then 0 else 1
    eExp (-(((h : ℝ) * (congResidue (1 - p_b % 2) (k * b ^ 2) d ν : ℝ)) / ((2 * d : ℕ) : ℝ))) =
      eExp (-(((h : ℝ) * (δ_par : ℝ)) / 2)) *
      eExp (-(((h : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (d : ℝ)))) *
      eExp (-((((h * k) * b ^ 2 : ℕ) : ℝ) * ((t : ℝ) / (2 * (v : ℝ))))) := by
  intro u v t δ_par
  have hspec := recipTriple_spec hd hodd_d hν
  rcases hspec with ⟨_, hv_pos, _, hlin, _, _⟩
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have hv_ne : (v : ℝ) ≠ 0 := by positivity
  have hpar_eq : ((k * b ^ 2 * ν) % 2 = (1 - p_b % 2) % 2) ↔
      ((p_b * ν) % 2 = (1 - p_b % 2) % 2) := by
    rcases hodd_k with ⟨mk, hmk⟩
    have h1 : (k * b ^ 2 * ν) % 2 = (p_b * ν) % 2 := by
      have hkb : (k * b ^ 2) % 2 = p_b % 2 := by
        rw [Nat.mul_mod, hmk]
        have : (2 * mk + 1) % 2 = 1 := by omega
        rw [this, one_mul, Nat.mod_mod, Nat.pow_mod, hb_par]
        have hmod2 : p_b % 2 = 0 ∨ p_b % 2 = 1 := Nat.mod_two_eq_zero_or_one p_b
        rcases hmod2 with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [Nat.mul_mod, hkb, ← Nat.mul_mod]
    rw [h1]
  have hcong_eq : (congResidue (1 - p_b % 2) (k * b ^ 2) d ν : ℝ) =
      ((k * b ^ 2 : ℕ) : ℝ) * (ν : ℝ) + (δ_par : ℝ) * (d : ℝ) := by
    unfold congResidue
    dsimp only [δ_par]
    by_cases hp : (p_b * ν) % 2 = (1 - p_b % 2) % 2
    · have hp' : (k * b ^ 2 * ν) % 2 = (1 - p_b % 2) % 2 := hpar_eq.mpr hp
      simp only [hp, hp', ↓reduceIte]; push_cast; ring
    · have hp' : ¬ ((k * b ^ 2 * ν) % 2 = (1 - p_b % 2) % 2) := fun h => hp (hpar_eq.mp h)
      simp only [hp, hp', ↓reduceIte]; push_cast; ring
  have hnu_eq : ((ν : ℝ) / (2 * (d : ℝ))) =
      (u : ℝ) / (2 * (v : ℝ) * (d : ℝ)) + (t : ℝ) / (2 * (v : ℝ)) := by
    have hlinR : (v : ℝ) * (ν : ℝ) = (u : ℝ) + (t : ℝ) * (d : ℝ) := by exact_mod_cast hlin
    field_simp [hd_ne, hv_ne]
    linarith
  rw [hcong_eq, ← eExp_add, ← eExp_add]
  congr 1
  have h2d : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  rw [h2d]
  have hsplit : -(((h : ℝ) * (((k * b ^ 2 : ℕ) : ℝ) * (ν : ℝ) + (δ_par : ℝ) * (d : ℝ))) / (2 * (d : ℝ))) =
      -(((h : ℝ) * (δ_par : ℝ)) / 2) -
      (h : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * ((ν : ℝ) / (2 * (d : ℝ))) := by
    field_simp [hd_ne]; ring
  rw [hsplit, hnu_eq]
  push_cast; ring

lemma eExp_symm_mode {M h : ℕ} (hh : h ≤ M) (r : ℤ) :
    eExp (-(((M - h : ℕ) : ℝ) * (r : ℝ) / (M : ℝ))) =
      eExp (((h : ℝ) * (r : ℝ)) / (M : ℝ)) := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  have hsub : ((M - h : ℕ) : ℝ) = (M : ℝ) - (h : ℝ) := Nat.cast_sub hh
  rw [hsub]
  have hsplit : -(((M : ℝ) - (h : ℝ)) * (r : ℝ) / (M : ℝ)) =
      ((h : ℝ) * (r : ℝ)) / (M : ℝ) + ((-r : ℤ) : ℝ) := by
    push_cast; field_simp [hM_ne]; ring
  rw [hsplit, eExp_add, eExp_int, mul_one]

/-- Conjugation symmetry of `eExp`: `eExp (-θ) = starRingEnd ℂ (eExp θ)`. -/
lemma eExp_neg_eq_conj (θ : ℝ) :
    eExp (-θ) = starRingEnd ℂ (eExp θ) := by
  rw [← eExp_neg]

/-- Signed phase factorization for any sign `sgn ∈ {-1, 1}` and small frequency `1 ≤ h' ≤ H`:
for `b % 2 = p_b % 2`, `k` odd, `d ≥ 3` odd, `ν ∈ roots d`, and `(u, v, t) = recipTriple d ν`,
`eExp (sgn * (h' * congResidue (1 - p_b % 2) (k * b^2) d ν) / (2 d))` equals
`eExp (sgn * (h' * δ_par / 2)) *
 eExp (sgn * (h' * (k * b^2) * u / (2 * v * d))) *
 (if sgn = -1 then g else starRingEnd ℂ g)`
where `g = eExp (- ((h' * k) * b^2) * (t / (2 v)))`! -/
lemma eExp_congResidue_signed_factor {d ν k b h' p_b : ℕ} (hd : 3 ≤ d) (hodd_d : Odd d)
    (hodd_k : Odd k) (hν : ν ∈ roots d) (hb_par : b % 2 = p_b % 2) :
    let u := (recipTriple d ν).1
    let v := (recipTriple d ν).2.1
    let t := (recipTriple d ν).2.2
    let δ_par : ℤ := if (p_b * ν) % 2 = (1 - p_b % 2) % 2 then 0 else 1
    eExp ((((h' : ℝ) * (congResidue (1 - p_b % 2) (k * b ^ 2) d ν : ℝ)) / ((2 * d : ℕ) : ℝ))) =
      starRingEnd ℂ (eExp (-(((h' : ℝ) * (δ_par : ℝ)) / 2))) *
      starRingEnd ℂ (eExp (-(((h' : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (d : ℝ))))) *
      starRingEnd ℂ (eExp (-((((h' * k) * b ^ 2 : ℕ) : ℝ) * ((t : ℝ) / (2 * (v : ℝ)))))) := by
  intro u v t δ_par
  have hneg := eExp_congResidue_factor (k := k) (b := b) (h := h') (p_b := p_b)
    hd hodd_d hodd_k hν hb_par
  dsimp only at hneg
  have hconj := congrArg (starRingEnd ℂ) hneg
  rw [← eExp_neg, neg_neg, map_mul, map_mul] at hconj
  exact hconj

/-- Bound on `‖∑_{m ∈ Icc A B₂} eExp θ(m) - ∑_{m ∈ Icc A B₁} eExp θ(m)‖` for `B₂ ≤ B₁`:
since each `‖eExp θ(m)‖ = 1`, removing `(B₂, B₁]` changes the sum by at most `(B₁ - B₂ : ℝ)`. -/
lemma norm_sum_Icc_eExp_diff_le {A B₁ B₂ : ℤ} (hB : B₂ ≤ B₁) (φ : ℤ → ℝ) :
    ‖(∑ m ∈ Finset.Icc A B₂, eExp (φ m)) - (∑ m ∈ Finset.Icc A B₁, eExp (φ m))‖ ≤
      ((B₁ - B₂ : ℤ) : ℝ) := by
  by_cases hA1 : B₁ < A
  · have he1 : Finset.Icc A B₁ = ∅ := Finset.Icc_eq_empty (by omega)
    have he2 : Finset.Icc A B₂ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [he1, he2, sub_self, norm_zero]
    have : (0 : ℤ) ≤ B₁ - B₂ := by omega
    exact_mod_cast this
  push Not at hA1
  -- Split Icc A B₁ into Icc A B₂ ∪ Icc (max A (B₂ + 1)) B₁
  set C : ℤ := max A (B₂ + 1)
  have hdisj : Disjoint (Finset.Icc A B₂) (Finset.Icc C B₁) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [C, Finset.mem_Icc] at hm1 hm2
    omega
  have hunion : Finset.Icc A B₁ = Finset.Icc A B₂ ∪ Finset.Icc C B₁ := by
    ext m; simp only [C, Finset.mem_union, Finset.mem_Icc]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hsub : (∑ m ∈ Finset.Icc A B₂, eExp (φ m)) -
      ((∑ m ∈ Finset.Icc A B₂, eExp (φ m)) + ∑ m ∈ Finset.Icc C B₁, eExp (φ m)) =
      -(∑ m ∈ Finset.Icc C B₁, eExp (φ m)) := by ring
  rw [hsub, norm_neg]
  calc ‖∑ m ∈ Finset.Icc C B₁, eExp (φ m)‖
      ≤ ∑ m ∈ Finset.Icc C B₁, ‖eExp (φ m)‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc C B₁, (1 : ℝ) := by
          apply Finset.sum_congr rfl; intro m _; exact eExp_norm _
    _ = ((Finset.Icc C B₁).card : ℝ) := by simp
    _ ≤ ((B₁ - B₂ : ℤ) : ℝ) := by
          rw [Int.card_Icc]
          have hle : (B₁ + 1 - C).toNat ≤ (B₁ - B₂).toNat := by
            have : B₂ + 1 ≤ C := le_max_right A (B₂ + 1)
            omega
          have hcast : (((B₁ - B₂).toNat : ℕ) : ℤ) = B₁ - B₂ := Int.toNat_of_nonneg (by omega)
          have hnat : (((B₁ + 1 - C).toNat : ℕ) : ℝ) ≤ (((B₁ - B₂).toNat : ℕ) : ℝ) := by
            exact_mod_cast hle
          have h2 : (((B₁ - B₂).toNat : ℕ) : ℝ) = ((B₁ - B₂ : ℤ) : ℝ) := by exact_mod_cast hcast
          linarith

/-- Core Abel-summed Large Sieve bound on a single short frequency `1 ≤ h' ≤ H`:
Let `S` be a set of odd moduli in `(D₁, 2 D₁]` (`4 ≤ D₁`), `k ≥ 1` odd, `B_cut ≥ 1`, `p_b ∈ {0, 1}`,
and let `A_0 : ℤ` and `B_seq : ℕ → ℤ` be a nonincreasing upper endpoint sequence on `[1, B_cut]`
satisfying `A_0 ≤ B_seq b` and `B_seq b - A_0 + 1 ≤ Y_max` for all `b ∈ [1, B_cut]`.
Then for `h ∈ {h', 2 d - h'}` (parameterized uniformly by `sgn_conj : Bool`, where `false` is
mode `h'` and `true` is mode `2 d - h'`):
`∑_{p ∈ S.sigma roots} ‖∑_{b ∈ Icc 1 B_cut, b % 2 = p_b % 2}
    (∑_{m ∈ Icc A_0 (B_seq b)} eExp ((if sgn_conj then 2*p.1 - h' else h') * m / (2*p.1))) *
    eExp (- (if sgn_conj then 2*p.1 - h' else h') * congResidue (1 - p_b % 2) (k * b^2) p.1 p.2 / (2*p.1))‖`
is bounded by
`(2 * Y_max + 20 * π * ((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) *
  (Real.sqrt ((S.sigma roots).card : ℝ) *
    Real.sqrt (4 * (4 * (((h' * k) * B_cut ^ 2 : ℕ) : ℝ) +
      4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)))`. -/
theorem sum_reciprocity_fourier_mode_le {D₁ : ℕ} (hD₁ : 4 ≤ D₁) {S : Finset ℕ}
    (hS : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d)
    {k h' : ℕ} (hk_pos : 1 ≤ k) (hk_odd : Odd k) (hh'_pos : 1 ≤ h')
    (hh'_le : h' ≤ D₁) (B_cut p_b : ℕ) (hB : 1 ≤ B_cut)
    (A_0 : ℤ) (B_seq : ℕ → ℤ) (Y_max : ℝ) (hY_nn : 0 ≤ Y_max)
    (hmono : ∀ b ∈ Finset.Icc 1 (B_cut - 1), B_seq (b + 1) ≤ B_seq b)
    (hlen : ∀ b ∈ Finset.Icc 1 B_cut, B_seq b - A_0 + 1 ≤ Y_max ∧ A_0 - 1 ≤ B_seq b)
    (sgn_conj : Bool) :
    (∑ p ∈ S.sigma (fun d => roots d),
      ‖∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b => b % 2 = p_b % 2),
        (∑ m ∈ Finset.Icc A_0 (B_seq b),
          eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
        eExp (-((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) *
          (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2 : ℝ)) / ((2 * p.1 : ℕ) : ℝ)))‖) ≤
      (2 * Y_max + 12 * Real.pi * (((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
        (Real.sqrt ((S.sigma (fun d => roots d)).card : ℝ) *
          Real.sqrt (4 * (4 * (((h' * k) * B_cut ^ 2 : ℕ) : ℝ) +
            4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) := by
  set P := S.sigma (fun d => roots d)
  set LS_bound : ℝ :=
    Real.sqrt (P.card : ℝ) *
      Real.sqrt (4 * (4 * (((h' * k) * B_cut ^ 2 : ℕ) : ℝ) +
        4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))
  have hLS_nn : 0 ≤ LS_bound := by positivity
  -- Define the pure Farey oscillatory term g_p(b) (or its conjugate) restricted to b % 2 = p_b % 2
  let g_osc (p : Σ _ : ℕ, ℕ) (b : ℕ) : ℂ :=
    if b % 2 = p_b % 2 then
      if sgn_conj then
        starRingEnd ℂ (eExp (-((((h' * k) * b ^ 2 : ℕ) : ℝ) *
          (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ))))))
      else
        eExp (-((((h' * k) * b ^ 2 : ℕ) : ℝ) *
          (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))
    else 0
  -- Note that for every B' ≤ B_cut, ∑_{p ∈ P} ‖∑_{b=1}^{B'} g_osc p b‖ ≤ LS_bound!
  have hLS_step : ∀ B' : ℕ, B' ≤ B_cut →
      (∑ p ∈ P, ‖∑ b ∈ Finset.Icc 1 B', g_osc p b‖) ≤ LS_bound := by
    intro B' hB'
    have hnorm_eq : ∀ p ∈ P,
        ‖∑ b ∈ Finset.Icc 1 B', g_osc p b‖ =
          ‖∑ b ∈ (Finset.Icc 1 B').filter (fun b => b % 2 = p_b % 2),
            eExp (-((((h' * k) * b ^ 2 : ℕ) : ℝ) *
              (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))‖ := by
      intro p _
      rw [Finset.sum_filter]
      by_cases hs : sgn_conj = true
      · have hconj : (∑ b ∈ Finset.Icc 1 B', g_osc p b) =
            starRingEnd ℂ (∑ b ∈ Finset.Icc 1 B',
              if b % 2 = p_b % 2 then
                eExp (-((((h' * k) * b ^ 2 : ℕ) : ℝ) *
                  (((recipTriple p.1 p.2).2.2 : ℝ) / (2 * ((recipTriple p.1 p.2).2.1 : ℝ)))))
              else 0) := by
          rw [map_sum]
          apply Finset.sum_congr rfl; intro b _
          dsimp only [g_osc]; simp only [hs, ↓reduceIte]
          split_ifs <;> simp
        rw [hconj, Complex.norm_conj]
      · have hsf : sgn_conj = false := Bool.eq_false_iff.mpr hs
        apply congrArg norm
        apply Finset.sum_congr rfl; intro b _
        dsimp only [g_osc]; rw [hsf]; simp
    rw [Finset.sum_congr rfl hnorm_eq]
    have hstep := sum_reciprocity_exp_le hD₁ hS (C := h' * k) (Nat.mul_pos hh'_pos hk_pos) B' p_b
    refine le_trans hstep ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    have hB'R : (B' : ℝ) ≤ (B_cut : ℝ) := by exact_mod_cast hB'
    have hsqR : (((h' * k) * B' ^ 2 : ℕ) : ℝ) ≤ (((h' * k) * B_cut ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left (h' * k) (Nat.pow_le_pow_left hB' 2)
    have hpos1 : (0 : ℝ) ≤ 4 * (4 * (((h' * k) * B' ^ 2 : ℕ) : ℝ) +
        4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) := by positivity
    nlinarith
  -- Define the smooth weight F_p(b) for every b ∈ [1, B_cut] (independent of parity of b!)
  let K_sum (p : Σ _ : ℕ, ℕ) (b : ℕ) : ℂ :=
    ∑ m ∈ Finset.Icc A_0 (B_seq b),
      eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))
  let phase_u (p : Σ _ : ℕ, ℕ) (b : ℕ) : ℂ :=
    let u := (recipTriple p.1 p.2).1
    let v := (recipTriple p.1 p.2).2.1
    if sgn_conj then
      starRingEnd ℂ (eExp (-(((h' : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ)))))
    else
      eExp (-(((h' : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ))))
  let F_smooth (p : Σ _ : ℕ, ℕ) (b : ℕ) : ℂ := K_sum p b * phase_u p b
  -- Step 1: Show that for every p ∈ P, the target inner sum has the same norm as ∑_{b=1}^{B_cut} F_smooth p b * g_osc p b
  have hinner_eq : ∀ p ∈ P,
      ‖∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b => b % 2 = p_b % 2),
        (∑ m ∈ Finset.Icc A_0 (B_seq b),
          eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
        eExp (-((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) *
          (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2 : ℝ)) / ((2 * p.1 : ℕ) : ℝ)))‖ =
      ‖∑ b ∈ Finset.Icc 1 B_cut, F_smooth p b * g_osc p b‖ := by
    intro p hp
    simp only [P, Finset.mem_sigma] at hp
    have hd3 : 3 ≤ p.1 := by have := (hS p.1 hp.1).1; omega
    have hodd_d : Odd p.1 := (hS p.1 hp.1).2.2
    set δ_par : ℤ := if (p_b * p.2) % 2 = (1 - p_b % 2) % 2 then 0 else 1
    set c_par : ℂ := if sgn_conj then
        starRingEnd ℂ (eExp (-(((h' : ℝ) * (δ_par : ℝ)) / 2)))
      else
        eExp (-(((h' : ℝ) * (δ_par : ℝ)) / 2))
    have hc_norm : ‖c_par‖ = 1 := by
      dsimp only [c_par]; split_ifs
      · rw [Complex.norm_conj, eExp_norm]
      · exact eExp_norm _
    have hrew : (∑ b ∈ (Finset.Icc 1 B_cut).filter (fun b => b % 2 = p_b % 2),
        (∑ m ∈ Finset.Icc A_0 (B_seq b),
          eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))) *
        eExp (-((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) *
          (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2 : ℝ)) / ((2 * p.1 : ℕ) : ℝ)))) =
        c_par * ∑ b ∈ Finset.Icc 1 B_cut, F_smooth p b * g_osc p b := by
      rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      by_cases hb_par : b % 2 = p_b % 2
      · cases sgn_conj
        · simp only [hb_par, ↓reduceIte, Bool.false_eq_true]
          have hfac := eExp_congResidue_factor (d := p.1) (ν := p.2) (k := k) (b := b)
            (h := h') (p_b := p_b) hd3 hodd_d hk_odd hp.2 hb_par
          dsimp only at hfac
          rw [hfac]
          dsimp only [c_par, F_smooth, K_sum, phase_u, g_osc]
          simp only [hb_par, ↓reduceIte, Bool.false_eq_true]
          ring
        · simp only [hb_par, ↓reduceIte]
          have hhh : h' ≤ 2 * p.1 := by have := (hS p.1 hp.1).1; omega
          have hsym := eExp_symm_mode (M := 2 * p.1) (h := h') hhh
            (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2)
          have hneg_eq : -((((2 * p.1 - h' : ℕ) : ℝ) *
              (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2 : ℝ)) / ((2 * p.1 : ℕ) : ℝ)) =
              -(((2 * p.1 - h' : ℕ) : ℝ) *
              (congResidue (1 - p_b % 2) (k * b ^ 2) p.1 p.2 : ℝ) / ((2 * p.1 : ℕ) : ℝ)) := by ring
          rw [hneg_eq, hsym]
          have hfac := eExp_congResidue_signed_factor (d := p.1) (ν := p.2) (k := k) (b := b)
            (h' := h') (p_b := p_b) hd3 hodd_d hk_odd hp.2 hb_par
          dsimp only at hfac
          rw [hfac]
          dsimp only [c_par, F_smooth, K_sum, phase_u, g_osc]
          simp only [hb_par, ↓reduceIte]
          ring
      · dsimp only [g_osc]; simp [hb_par]
    rw [hrew, norm_mul, hc_norm, one_mul]
  rw [Finset.sum_congr rfl hinner_eq]
  -- Step 2: Apply discrete Abel summation `norm_sum_Icc_mul_le_abel` to each p ∈ P
  have hK_le : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B_cut, ‖K_sum p b‖ ≤ Y_max := by
    intro p _ b hb
    dsimp only [K_sum]
    calc ‖∑ m ∈ Finset.Icc A_0 (B_seq b),
            eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))‖
        ≤ ∑ m ∈ Finset.Icc A_0 (B_seq b),
            ‖eExp ((((if sgn_conj then 2 * p.1 - h' else h' : ℕ) : ℝ) * (m : ℝ)) / ((2 * p.1 : ℕ) : ℝ))‖ :=
            norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc A_0 (B_seq b), (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro _ _; exact eExp_norm _
      _ = ((Finset.Icc A_0 (B_seq b)).card : ℝ) := by simp
      _ ≤ Y_max := by
            rw [Int.card_Icc]
            have h1 := (hlen b hb).1
            have h2 := (hlen b hb).2
            have hz_nn : (0 : ℤ) ≤ B_seq b + 1 - A_0 := by omega
            have hz : ((B_seq b + 1 - A_0).toNat : ℤ) = B_seq b - A_0 + 1 := by
              rw [Int.toNat_of_nonneg hz_nn]; ring
            have hcast : (((B_seq b + 1 - A_0).toNat : ℕ) : ℝ) = (B_seq b : ℝ) - (A_0 : ℝ) + 1 := by
              have hc1 : (((B_seq b + 1 - A_0).toNat : ℕ) : ℝ) = ((B_seq b - A_0 + 1 : ℤ) : ℝ) := by
                exact_mod_cast hz
              rw [hc1]; push_cast; ring
            rw [hcast]; exact h1
  have hphase_norm : ∀ p : Σ _ : ℕ, ℕ, ∀ b : ℕ, ‖phase_u p b‖ = 1 := by
    intro p b; dsimp only [phase_u]; split_ifs
    · rw [Complex.norm_conj, eExp_norm]
    · exact eExp_norm _
  have hF_le : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 B_cut, ‖F_smooth p b‖ ≤ Y_max := by
    intro p hp b hb
    dsimp only [F_smooth]
    rw [norm_mul, hphase_norm, mul_one]
    exact hK_le p hp b hb
  -- Bound ‖F_smooth p (b + 1) - F_smooth p b‖ uniformly in p ∈ P!
  have hF_diff : ∀ p ∈ P, ∀ b ∈ Finset.Icc 1 (B_cut - 1),
      ‖F_smooth p (b + 1) - F_smooth p b‖ ≤
        ((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
        (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max := by
    intro p hp b hb
    have hb_in : b ∈ Finset.Icc 1 B_cut := by
      simp only [Finset.mem_Icc] at hb ⊢; omega
    have hb1_in : b + 1 ∈ Finset.Icc 1 B_cut := by
      simp only [Finset.mem_Icc] at hb ⊢; omega
    -- F(b+1) - F(b) = (K(b+1) - K(b)) * phase_u(b+1) + K(b) * (phase_u(b+1) - phase_u(b))
    have hsplit : F_smooth p (b + 1) - F_smooth p b =
        (K_sum p (b + 1) - K_sum p b) * phase_u p (b + 1) +
        K_sum p b * (phase_u p (b + 1) - phase_u p b) := by
      dsimp only [F_smooth]; ring
    rw [hsplit]
    calc ‖(K_sum p (b + 1) - K_sum p b) * phase_u p (b + 1) +
            K_sum p b * (phase_u p (b + 1) - phase_u p b)‖
        ≤ ‖(K_sum p (b + 1) - K_sum p b) * phase_u p (b + 1)‖ +
          ‖K_sum p b * (phase_u p (b + 1) - phase_u p b)‖ := norm_add_le _ _
      _ = ‖K_sum p (b + 1) - K_sum p b‖ + ‖K_sum p b‖ * ‖phase_u p (b + 1) - phase_u p b‖ := by
          rw [norm_mul, hphase_norm, mul_one, norm_mul]
      _ ≤ ((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
          Y_max * (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) := by
          apply add_le_add
          · exact norm_sum_Icc_eExp_diff_le (hmono b hb) _
          · apply mul_le_mul (hK_le p hp b hb_in) _ (norm_nonneg _) hY_nn
            simp only [P, Finset.mem_sigma] at hp
            have hd3 : 3 ≤ p.1 := by have := (hS p.1 hp.1).1; omega
            have hspec := recipTriple_spec hd3 (hS p.1 hp.1).2.2 hp.2
            let u := (recipTriple p.1 p.2).1
            let v := (recipTriple p.1 p.2).2.1
            have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hspec.2.1
            have hu_le_v : |(u : ℝ)| ≤ (v : ℝ) := by exact_mod_cast hspec.2.2.1
            have hd_gt : (D₁ : ℝ) ≤ (p.1 : ℝ) := by
              have := (hS p.1 hp.1).1; exact_mod_cast (by omega : D₁ ≤ p.1)
            have hd_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
            have hnorm_phase : ‖phase_u p (b + 1) - phase_u p b‖ =
                ‖eExp (-(((h' : ℝ) * ((k * (b + 1) ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ)))) -
                  eExp (-(((h' : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ))))‖ := by
              by_cases hs : sgn_conj = true
              · dsimp only [phase_u, u, v]
                rw [hs]; simp only [↓reduceIte, ← map_sub, Complex.norm_conj]
              · have hsf : sgn_conj = false := Bool.eq_false_iff.mpr hs
                dsimp only [phase_u, u, v]
                rw [hsf]; simp
            rw [hnorm_phase]
            refine le_trans (norm_eExp_sub_le _ _) ?_
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hdiff_arg : -(((h' : ℝ) * ((k * (b + 1) ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ))) -
                (-(((h' : ℝ) * ((k * b ^ 2 : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ)))) =
                -((((h' * k * (2 * b + 1) : ℕ) : ℝ) * (u : ℝ)) / (2 * (v : ℝ) * (p.1 : ℝ))) := by
              push_cast; ring
            rw [hdiff_arg, abs_neg, abs_div, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity : (0 : ℝ) < 2 * (v : ℝ) * (p.1 : ℝ))]
            have huv : |(u : ℝ)| / (2 * (v : ℝ) * (p.1 : ℝ)) ≤ 1 / (2 * (D₁ : ℝ)) := by
              have h1 : |(u : ℝ)| * (2 * (D₁ : ℝ)) ≤ 2 * (v : ℝ) * (p.1 : ℝ) := by
                have : |(u : ℝ)| * (D₁ : ℝ) ≤ (v : ℝ) * (p.1 : ℝ) :=
                  mul_le_mul hu_le_v hd_gt (le_of_lt hd_pos) (le_of_lt hv_pos)
                linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
            calc ((h' * k * (2 * b + 1) : ℕ) : ℝ) * |(u : ℝ)| / (2 * (v : ℝ) * (p.1 : ℝ))
                = ((h' * k * (2 * b + 1) : ℕ) : ℝ) * (|(u : ℝ)| / (2 * (v : ℝ) * (p.1 : ℝ))) := by ring
              _ ≤ ((h' * k * (2 * b + 1) : ℕ) : ℝ) * (1 / (2 * (D₁ : ℝ))) :=
                  mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg _)
              _ = ((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)) := by ring
      _ = ((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
          (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max := by ring
  -- Step 3: Sum Abel bound over p ∈ P, interchange ∑_{p ∈ P} and ∑_{b=1}^{B_cut - 1}, and telescope!
  calc ∑ p ∈ P, ‖∑ b ∈ Finset.Icc 1 B_cut, F_smooth p b * g_osc p b‖
      ≤ ∑ p ∈ P, (‖F_smooth p B_cut‖ * ‖∑ m ∈ Finset.Icc 1 B_cut, g_osc p m‖ +
          ∑ b ∈ Finset.Icc 1 (B_cut - 1),
            ‖F_smooth p (b + 1) - F_smooth p b‖ * ‖∑ m ∈ Finset.Icc 1 b, g_osc p m‖) := by
          apply Finset.sum_le_sum; intro p _
          have hab := norm_sum_Icc_mul_le_abel B_cut (F_smooth p) (g_osc p)
          simpa [hB] using hab
    _ ≤ ∑ p ∈ P, (Y_max * ‖∑ m ∈ Finset.Icc 1 B_cut, g_osc p m‖ +
          ∑ b ∈ Finset.Icc 1 (B_cut - 1),
            (((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
              (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max) *
            ‖∑ m ∈ Finset.Icc 1 b, g_osc p m‖) := by
          apply Finset.sum_le_sum; intro p hp
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (hF_le p hp B_cut (Finset.mem_Icc.mpr ⟨hB, le_rfl⟩))
              (norm_nonneg _)
          · apply Finset.sum_le_sum; intro b hb
            exact mul_le_mul_of_nonneg_right (hF_diff p hp b hb) (norm_nonneg _)
    _ = Y_max * (∑ p ∈ P, ‖∑ m ∈ Finset.Icc 1 B_cut, g_osc p m‖) +
        ∑ b ∈ Finset.Icc 1 (B_cut - 1),
          (((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
            (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max) *
          (∑ p ∈ P, ‖∑ m ∈ Finset.Icc 1 b, g_osc p m‖) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl; intro b _
          rw [← Finset.mul_sum]
    _ ≤ Y_max * LS_bound +
        (∑ b ∈ Finset.Icc 1 (B_cut - 1),
          (((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
            (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max)) *
        LS_bound := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left (hLS_step B_cut le_rfl) hY_nn
          · rw [Finset.sum_mul]
            apply Finset.sum_le_sum; intro b hb
            simp only [Finset.mem_Icc] at hb
            have hcoef_nn : 0 ≤ ((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
                (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max := by
              have h1 : (0 : ℝ) ≤ ((B_seq b - B_seq (b + 1) : ℤ) : ℝ) := by
                have := hmono b (Finset.mem_Icc.mpr hb)
                exact_mod_cast (by omega : (0 : ℤ) ≤ B_seq b - B_seq (b + 1))
              have h2 : 0 ≤ (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max := by
                positivity
              linarith
            exact mul_le_mul_of_nonneg_left (hLS_step b (by omega)) hcoef_nn
    _ ≤ (2 * Y_max + 12 * Real.pi * (((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) * LS_bound := by
          have hcoef_sum : (∑ b ∈ Finset.Icc 1 (B_cut - 1),
              (((B_seq b - B_seq (b + 1) : ℤ) : ℝ) +
                (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max)) ≤
              Y_max + 12 * Real.pi * (((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) := by
            rw [Finset.sum_add_distrib]
            apply add_le_add
            · -- Telescoping sum of B_seq b - B_seq (b + 1) ≤ B_seq 1 - B_seq B_cut ≤ B_seq 1 - (A_0 - 1) ≤ Y_max
              have htele : ∀ m : ℕ,
                  (∑ b ∈ Finset.Icc 1 m, ((B_seq b - B_seq (b + 1) : ℤ) : ℝ)) =
                    if 1 ≤ m then ((B_seq 1 - B_seq (m + 1) : ℤ) : ℝ) else 0 := by
                intro m
                induction m with
                | zero => simp
                | succ n ih =>
                  have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
                    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  rw [hsp, Finset.sum_insert (by simp), ih]
                  by_cases hn : 1 ≤ n
                  · simp only [hn, Nat.le_add_left 1 n, ↓reduceIte]; push_cast; ring
                  · have hn0 : n = 0 := by omega
                    subst hn0; simp
              rw [htele (B_cut - 1)]
              split_ifs with hm
              · have hsub1 : B_cut - 1 + 1 = B_cut := by omega
                rw [hsub1]
                have h1 := (hlen 1 (Finset.mem_Icc.mpr ⟨le_rfl, hB⟩)).1
                have h2 := (hlen B_cut (Finset.mem_Icc.mpr ⟨hB, le_rfl⟩)).2
                have hzR : ((B_seq 1 - B_seq B_cut : ℤ) : ℝ) ≤ ((B_seq 1 - A_0 + 1 : ℤ) : ℝ) := by
                  exact_mod_cast (by omega : B_seq 1 - B_seq B_cut ≤ B_seq 1 - A_0 + 1)
                have hcast_rhs : ((B_seq 1 - A_0 + 1 : ℤ) : ℝ) = (B_seq 1 : ℝ) - (A_0 : ℝ) + 1 := by
                  push_cast; ring
                linarith
              · exact hY_nn
            · -- Sum of 2 * π * (h' * k * (2*b + 1) / (2 * D₁)) * Y_max over b ≤ B_cut - 1
              calc ∑ b ∈ Finset.Icc 1 (B_cut - 1),
                      (2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)))) * Y_max
                  ≤ ∑ _b ∈ Finset.Icc 1 (B_cut - 1),
                      (3 * Real.pi * (((h' * k * B_cut : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) := by
                      apply Finset.sum_le_sum; intro b hb
                      simp only [Finset.mem_Icc] at hb
                      have h2b : ((h' * k * (2 * b + 1) : ℕ) : ℝ) ≤ 3 * ((h' * k * B_cut : ℕ) : ℝ) := by
                        have hnat : h' * k * (2 * b + 1) ≤ h' * k * (3 * B_cut) :=
                          Nat.mul_le_mul_left (h' * k) (by omega)
                        have hrew_nat : h' * k * (3 * B_cut) = 3 * (h' * k * B_cut) := by ring
                        rw [hrew_nat] at hnat
                        exact_mod_cast hnat
                      have hD_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
                      have hdiv : ((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ)) ≤
                          (3 * ((h' * k * B_cut : ℕ) : ℝ)) / (2 * (D₁ : ℝ)) :=
                        div_le_div_of_nonneg_right h2b (by positivity)
                      have hmul1 : 2 * Real.pi * (((h' * k * (2 * b + 1) : ℕ) : ℝ) / (2 * (D₁ : ℝ))) * Y_max ≤
                          2 * Real.pi * ((3 * ((h' * k * B_cut : ℕ) : ℝ)) / (2 * (D₁ : ℝ))) * Y_max := by
                        have hpi : 0 ≤ 2 * Real.pi := by positivity
                        have h1 := mul_le_mul_of_nonneg_left hdiv hpi
                        exact mul_le_mul_of_nonneg_right h1 hY_nn
                      have hrew : 2 * Real.pi * ((3 * ((h' * k * B_cut : ℕ) : ℝ)) / (2 * (D₁ : ℝ))) * Y_max =
                          3 * Real.pi * (((h' * k * B_cut : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) := by
                        field_simp [hD_pos.ne']
                      linarith
                _ = ((Finset.Icc 1 (B_cut - 1)).card : ℝ) *
                      (3 * Real.pi * (((h' * k * B_cut : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (B_cut : ℝ) * (3 * Real.pi * (((h' * k * B_cut : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) := by
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      have hcard : (Finset.Icc 1 (B_cut - 1)).card ≤ B_cut := by
                        rw [Nat.card_Icc]; omega
                      exact_mod_cast hcard
                _ ≤ 12 * Real.pi * (((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) := by
                      have hD_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
                      have hcast : (B_cut : ℝ) * ((h' * k * B_cut : ℕ) : ℝ) =
                          ((h' * k * B_cut ^ 2 : ℕ) : ℝ) := by push_cast; ring
                      have heq : (B_cut : ℝ) * (3 * Real.pi * (((h' * k * B_cut : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) =
                          3 * Real.pi * (((B_cut : ℝ) * ((h' * k * B_cut : ℕ) : ℝ)) * Y_max / (D₁ : ℝ)) := by ring
                      rw [heq, hcast]
                      have hnn : 0 ≤ Real.pi * (((h' * k * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) := by positivity
                      linarith
          nlinarith

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4