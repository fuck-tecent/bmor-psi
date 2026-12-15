import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseKcOmegaVeryShortAsymptotic2

namespace SphMS
/-!
# GRH Short-Interval Minor-Arc L² Bound

Uses `SingleN2sSelberg.selberg_primitive_mean_square`, `discrete_gallagher`, `dirichlet_approx`,
and a dyadic tent partition of unity `tent M n` (`M_r = 2^r M₀`) to prove the short-interval
minor-arc L² bound for the tent-weighted von Mangoldt exponential sum `S_total`:

- `ramanujan_coprime_eq_moebius`: `∑_{r < q, Coprime r q} ee (a * r / q) = μ(q)`.
- `dirichlet_char_expansion_ee`: character expansion of `ee (a * n / q)` + Parseval `∑_χ ‖τ_a χ‖^2 = φ(q)^2`.
- `selberg_tent_mean_square`: L² bound on `∫_{-1/(2L)}^{1/(2L)} ‖T_{χ, tent}(M, η)‖^2 dη` for ANY
  (possibly imprimitive) `χ (mod q)` with `q ≤ 2 * M`, `1 ≤ L ≤ M / 50`.
- `minor_arc_short_interval_L2`: for `M₀` with `q ≤ 2 * M₀` (i.e. `Q_max ≤ 2 * M₀`),
  `∫_{m_0 ∩ [θ - δ, θ + δ]} ‖S_total β‖^2 dβ ≤ C * (R+1)^2 * (X (log log X)^2 / Q₀^2 + X / Q₁ + Q₁^3 X L^2 / H)`.
- `major_arc_error_short_interval_L2`: same L² bound for the major-arc error `E_P(β)` on `M₀`.
-/

namespace KcOmegaVeryShortAsymptotic.MinorArcs

open Finset Real Complex MeasureTheory Set
open KcOmegaVeryShortAsymptotic.Basic KcOmegaVeryShortAsymptotic.ShortParseval
open scoped BigOperators Classical

noncomputable section

/-! ### Dyadic tent partition of unity -/

/-- Dyadic tent weight supported on `(M, 4 * M)` with peak `1` at `2 * M`. -/
def tent (M n : ℕ) : ℝ :=
  if n ≤ M ∨ 4 * M ≤ n then 0
  else if n ≤ 2 * M then ((n : ℝ) - (M : ℝ)) / (M : ℝ)
  else ((4 * M : ℝ) - (n : ℝ)) / (2 * (M : ℝ))

lemma tent_nonneg (M n : ℕ) : 0 ≤ tent M n := by
  unfold tent
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1
    have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hn : (M : ℝ) ≤ n := by exact_mod_cast h1.1.le
    exact div_nonneg (by linarith) hM.le
  · push Not at h1
    have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hn : (n : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast h1.2.le
    exact div_nonneg (by linarith) (by linarith)

lemma tent_le_one (M n : ℕ) : tent M n ≤ 1 := by
  unfold tent
  split_ifs with h1 h2
  · norm_num
  · push Not at h1
    have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hn : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
    rw [div_le_one hM]; linarith
  · push Not at h1 h2
    have hM : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hn : 2 * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2.le
    rw [div_le_one (by linarith)]; linarith

lemma tent_eq_zero_of_le (M n : ℕ) (h : n ≤ M) : tent M n = 0 := by
  unfold tent; rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inl h)).elim]

lemma tent_eq_zero_of_ge (M n : ℕ) (h : 4 * M ≤ n) : tent M n = 0 := by
  unfold tent; rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inr h)).elim]

lemma tent_lipschitz {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    |tent M (n + 1) - tent M n| ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  unfold tent
  by_cases h1 : n + 1 ≤ M
  · rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inl h1)).elim,
        ite_eq_left_iff.mpr fun hc => (hc (Or.inl (by omega))).elim, sub_self, abs_zero]
    positivity
  · by_cases h2 : n ≤ M
    · have hn : n = M := by omega
      rw [hn]
      rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inl le_rfl)).elim,
          ite_eq_right_iff.mpr fun h => by omega,
          ite_eq_left_iff.mpr fun hc => (hc (by omega)).elim, sub_zero]
      push_cast
      have hcalc : ((M : ℝ) + 1 - (M : ℝ)) / (M : ℝ) = 1 / (M : ℝ) := by ring
      rw [hcalc, abs_of_pos (by positivity)]
    · by_cases h3 : n + 1 ≤ 2 * M
      · rw [ite_eq_right_iff.mpr fun h => by omega,
            ite_eq_left_iff.mpr fun hc => (hc h3).elim,
            ite_eq_right_iff.mpr fun h => by omega,
            ite_eq_left_iff.mpr fun hc => (hc (by omega)).elim]
        push_cast
        have hcalc : ((n : ℝ) + 1 - (M : ℝ)) / (M : ℝ) - ((n : ℝ) - (M : ℝ)) / (M : ℝ) = 1 / (M : ℝ) := by
          field_simp; ring
        rw [hcalc, abs_of_pos (by positivity)]
      · by_cases h4 : n ≤ 2 * M
        · have hn : n = 2 * M := by omega
          rw [hn]
          rw [ite_eq_right_iff.mpr fun h => by omega,
              ite_eq_right_iff.mpr fun h => by omega,
              ite_eq_right_iff.mpr fun h => by omega,
              ite_eq_left_iff.mpr fun hc => (hc le_rfl).elim]
          push_cast
          have hcalc : (4 * (M : ℝ) - (2 * (M : ℝ) + 1)) / (2 * (M : ℝ)) -
              (2 * (M : ℝ) - (M : ℝ)) / (M : ℝ) = -(1 / (2 * (M : ℝ))) := by
            field_simp; ring
          rw [hcalc, abs_neg, abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le hMpos (by linarith)
        · by_cases h5 : n + 1 < 4 * M
          · rw [ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega,
                ite_eq_right_iff.mpr fun h => by omega, ite_eq_right_iff.mpr fun h => by omega]
            push_cast
            have hcalc : (4 * (M : ℝ) - ((n : ℝ) + 1)) / (2 * (M : ℝ)) -
                (4 * (M : ℝ) - (n : ℝ)) / (2 * (M : ℝ)) = -(1 / (2 * (M : ℝ))) := by
              field_simp; ring
            rw [hcalc, abs_neg, abs_of_pos (by positivity)]
            exact one_div_le_one_div_of_le hMpos (by linarith)
          · by_cases h6 : n < 4 * M
            · rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inr (by omega))).elim,
                  ite_eq_right_iff.mpr fun h => by omega,
                  ite_eq_right_iff.mpr fun h => by omega, zero_sub, abs_neg]
              have h4M : (n : ℝ) = 4 * (M : ℝ) - 1 := by
                have : n + 1 = 4 * M := by omega
                have hR : (n : ℝ) + 1 = 4 * (M : ℝ) := by exact_mod_cast this
                linarith
              rw [h4M]
              have hcalc : (4 * (M : ℝ) - (4 * (M : ℝ) - 1)) / (2 * (M : ℝ)) = 1 / (2 * (M : ℝ)) := by ring
              rw [hcalc, abs_of_pos (by positivity)]
              exact one_div_le_one_div_of_le hMpos (by linarith)
            · rw [ite_eq_left_iff.mpr fun hc => (hc (Or.inr (by omega))).elim,
                  ite_eq_left_iff.mpr fun hc => (hc (Or.inr (by omega))).elim, sub_self, abs_zero]
              positivity

/-- Total dyadic partition weight `Φ(M₀, R, n) = ∑_{r = 0}^R tent (2^r * M₀) n`. -/
def phiTotal (M₀ R n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (R + 1), tent (2 ^ r * M₀) n

lemma phiTotal_nonneg (M₀ R n : ℕ) : 0 ≤ phiTotal M₀ R n :=
  Finset.sum_nonneg fun _r _ => tent_nonneg _ n

lemma phiTotal_eq_one {M₀ R n : ℕ} (hM₀ : 1 ≤ M₀)
    (hlo : 2 * M₀ ≤ n) (hhi : n ≤ 2 ^ (R + 1) * M₀) :
    phiTotal M₀ R n = 1 := by
  by_cases htop : n = 2 ^ (R + 1) * M₀
  · subst htop
    unfold phiTotal
    rw [Finset.sum_eq_single R]
    · unfold tent
      have h1 : ¬ (2 ^ (R + 1) * M₀ ≤ 2 ^ R * M₀ ∨ 4 * (2 ^ R * M₀) ≤ 2 ^ (R + 1) * M₀) := by
        have hpos : 0 < 2 ^ R * M₀ := Nat.mul_pos (pow_pos (by norm_num) R) (by omega)
        have h2 : 2 ^ (R + 1) * M₀ = 2 * (2 ^ R * M₀) := by rw [pow_succ]; ring
        omega
      have h2 : 2 ^ (R + 1) * M₀ ≤ 2 * (2 ^ R * M₀) := by rw [pow_succ]; ring_nf; exact le_rfl
      rw [ite_eq_right_iff.mpr fun h => (h1 h).elim, ite_eq_left_iff.mpr fun hc => (hc h2).elim]
      have hM : (0 : ℝ) < ((2 ^ R * M₀ : ℕ) : ℝ) := by positivity
      push_cast; rw [pow_succ]; field_simp; ring
    · intro r hr hne
      rw [Finset.mem_range] at hr
      have hr_lt : r < R := by omega
      apply tent_eq_zero_of_ge
      have hpow : 2 ^ (r + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : 4 * (2 ^ r * M₀) = 2 * (2 ^ (r + 1) * M₀) := by rw [pow_succ]; ring
      have h2 : 2 ^ (R + 1) * M₀ = 2 * (2 ^ R * M₀) := by rw [pow_succ]; ring
      rw [h1, h2]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M₀ hpow)
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self R))).elim
  · -- Find unique r < R with 2^(r+1) * M₀ ≤ n < 2^(r+2) * M₀
    have hlt_top : n < 2 ^ (R + 1) * M₀ := lt_of_le_of_ne hhi htop
    have hq_ge2 : 2 ≤ n / M₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    let r : ℕ := Nat.log 2 (n / M₀) - 1
    have hlog_ge1 : 1 ≤ Nat.log 2 (n / M₀) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hr1 : r + 1 = Nat.log 2 (n / M₀) := by omega
    have hlo_r : 2 ^ (r + 1) * M₀ ≤ n := by
      rw [hr1]
      have h1 : 2 ^ Nat.log 2 (n / M₀) ≤ n / M₀ := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ Nat.log 2 (n / M₀) * M₀ ≤ (n / M₀) * M₀ := Nat.mul_le_mul_right M₀ h1
        _ ≤ n := Nat.div_mul_le_self n M₀
    have hhi_r : n < 2 ^ (r + 2) * M₀ := by
      have h1 : n / M₀ < 2 ^ (Nat.log 2 (n / M₀) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / M₀)
      have h2 : Nat.log 2 (n / M₀) + 1 = r + 2 := by omega
      rw [h2] at h1
      have h3 : n < (n / M₀ + 1) * M₀ := by
        have := Nat.div_add_mod n M₀; have := Nat.mod_lt n (by omega : 0 < M₀); nlinarith
      calc n < (n / M₀ + 1) * M₀ := h3
        _ ≤ 2 ^ (r + 2) * M₀ := Nat.mul_le_mul_right M₀ (by omega)
    have hr_lt_R : r < R := by
      by_contra hge; push Not at hge
      have hpow : 2 ^ (R + 1) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (R + 1) * M₀ ≤ n := le_trans (Nat.mul_le_mul_right M₀ hpow) hlo_r
      omega
    -- Only terms s = r and s = r + 1 are nonzero, and they sum to 1!
    unfold phiTotal
    have hpair : ∑ s ∈ Finset.range (R + 1), tent (2 ^ s * M₀) n =
        tent (2 ^ r * M₀) n + tent (2 ^ (r + 1) * M₀) n := by
      have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range (R + 1) := by
        intro s hs; rw [Finset.mem_insert, Finset.mem_singleton] at hs
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by omega)]
      · intro s hs hnot
        rw [Finset.mem_insert, Finset.mem_singleton] at hnot
        push Not at hnot
        by_cases hslt : s < r
        · apply tent_eq_zero_of_ge
          have hpow : 2 ^ (s + 2) ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : 4 * (2 ^ s * M₀) = 2 ^ (s + 2) * M₀ := by rw [pow_succ, pow_succ]; ring
          rw [h4]; exact le_trans (Nat.mul_le_mul_right M₀ hpow) hlo_r
        · apply tent_eq_zero_of_le
          have hsgt : r + 2 ≤ s := by omega
          have hpow : 2 ^ (r + 2) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hsgt
          exact le_trans hhi_r.le (Nat.mul_le_mul_right M₀ hpow)
    rw [hpair]
    have hMpos : (0 : ℝ) < ((2 ^ (r + 1) * M₀ : ℕ) : ℝ) := by positivity
    by_cases heq : n = 2 ^ (r + 1) * M₀
    · rw [heq, tent_eq_zero_of_le _ _ le_rfl, add_zero]
      unfold tent
      have h1 : ¬ (2 ^ (r + 1) * M₀ ≤ 2 ^ r * M₀ ∨ 4 * (2 ^ r * M₀) ≤ 2 ^ (r + 1) * M₀) := by
        have hpos : 0 < 2 ^ r * M₀ := Nat.mul_pos (pow_pos (by norm_num) r) (by omega)
        have h2 : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by rw [pow_succ]; ring
        omega
      have h2 : 2 ^ (r + 1) * M₀ ≤ 2 * (2 ^ r * M₀) := by rw [pow_succ]; ring_nf; exact le_rfl
      rw [ite_eq_right_iff.mpr fun h => (h1 h).elim, ite_eq_left_iff.mpr fun hc => (hc h2).elim]
      push_cast; rw [pow_succ]; field_simp; ring
    · have hgt : 2 ^ (r + 1) * M₀ < n := lt_of_le_of_ne hlo_r (Ne.symm heq)
      have h1 : tent (2 ^ r * M₀) n = ((2 ^ (r + 2) * M₀ : ℕ) - (n : ℝ)) / ((2 ^ (r + 1) * M₀ : ℕ) : ℝ) := by
        unfold tent
        have ha : ¬ (n ≤ 2 ^ r * M₀ ∨ 4 * (2 ^ r * M₀) ≤ n) := by
          have hpos : 0 < 2 ^ r * M₀ := Nat.mul_pos (pow_pos (by norm_num) r) (by omega)
          have h4 : 4 * (2 ^ r * M₀) = 2 ^ (r + 2) * M₀ := by rw [pow_succ, pow_succ]; ring
          have h2 : 2 ^ (r + 1) * M₀ = 2 * (2 ^ r * M₀) := by rw [pow_succ]; ring
          omega
        have hb : ¬ (n ≤ 2 * (2 ^ r * M₀)) := by
          have : 2 * (2 ^ r * M₀) = 2 ^ (r + 1) * M₀ := by rw [pow_succ]; ring
          omega
        rw [ite_eq_right_iff.mpr fun h => (ha h).elim, ite_eq_right_iff.mpr fun h => (hb h).elim]
        push_cast; rw [pow_succ, pow_succ]; ring
      have h2 : tent (2 ^ (r + 1) * M₀) n = ((n : ℝ) - ((2 ^ (r + 1) * M₀ : ℕ) : ℝ)) / ((2 ^ (r + 1) * M₀ : ℕ) : ℝ) := by
        unfold tent
        have ha : ¬ (n ≤ 2 ^ (r + 1) * M₀ ∨ 4 * (2 ^ (r + 1) * M₀) ≤ n) := by
          have h2 : 2 ^ (r + 2) * M₀ = 2 * (2 ^ (r + 1) * M₀) := by rw [pow_succ]; ring
          omega
        have hb : n ≤ 2 * (2 ^ (r + 1) * M₀) := by
          have : 2 * (2 ^ (r + 1) * M₀) = 2 ^ (r + 2) * M₀ := by rw [pow_succ]; ring
          omega
        rw [ite_eq_right_iff.mpr fun h => (ha h).elim, ite_eq_left_iff.mpr fun hc => (hc hb).elim]
      rw [h1, h2, ← add_div]
      have hnum : ((2 ^ (r + 2) * M₀ : ℕ) : ℝ) - (n : ℝ) + ((n : ℝ) - ((2 ^ (r + 1) * M₀ : ℕ) : ℝ)) =
          ((2 ^ (r + 1) * M₀ : ℕ) : ℝ) := by
        push_cast; rw [pow_succ]; ring
      rw [hnum, div_self hMpos.ne']

lemma phiTotal_le_one {M₀ R n : ℕ} (hM₀ : 1 ≤ M₀) : phiTotal M₀ R n ≤ 1 := by
  by_cases h1 : n ≤ M₀
  · unfold phiTotal
    have h0 : ∀ r ∈ Finset.range (R + 1), tent (2 ^ r * M₀) n = 0 := fun r _ =>
      tent_eq_zero_of_le _ _ (le_trans h1 (Nat.le_mul_of_pos_left M₀ (pow_pos (by norm_num) r)))
    rw [Finset.sum_eq_zero h0]; norm_num
  · by_cases h2 : n < 2 * M₀
    · unfold phiTotal
      rw [Finset.sum_eq_single 0]
      · exact tent_le_one _ _
      · intro r _ hr0
        apply tent_eq_zero_of_le
        have : 2 * M₀ ≤ 2 ^ r * M₀ := Nat.mul_le_mul_right M₀ (by
          have : 1 ≤ r := by omega
          simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) this)
        omega
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ R))).elim
    · by_cases h3 : n ≤ 2 ^ (R + 1) * M₀
      · exact (phiTotal_eq_one hM₀ (by omega) h3).le
      · unfold phiTotal
        rw [Finset.sum_eq_single R]
        · exact tent_le_one _ _
        · intro r hr hne
          rw [Finset.mem_range] at hr
          apply tent_eq_zero_of_ge
          have hpow : 2 ^ (r + 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h4 : 4 * (2 ^ r * M₀) = 2 * (2 ^ (r + 1) * M₀) := by rw [pow_succ]; ring
          have hR : 2 ^ (R + 1) * M₀ = 2 * (2 ^ R * M₀) := by rw [pow_succ]; ring
          have : 4 * (2 ^ r * M₀) ≤ 2 ^ (R + 1) * M₀ := by
            rw [h4, hR]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right M₀ hpow)
          omega
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self R))).elim

lemma phiTotal_eq_zero_of_le {M₀ R n : ℕ} (h : n ≤ M₀) : phiTotal M₀ R n = 0 := by
  unfold phiTotal
  refine Finset.sum_eq_zero fun r _ => tent_eq_zero_of_le _ _ ?_
  exact le_trans h (Nat.le_mul_of_pos_left M₀ (pow_pos (by norm_num) r))

/-! ### Exponential sums and narrow major/minor arcs -/

/-- Tent-weighted von Mangoldt exponential sum on `(M, 4 * M)`. -/
def S_tent (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (4 * M), ((tent M n * ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (θ * (n : ℝ))

/-- Tent-weighted smooth exponential sum on `(M, 4 * M)`. -/
def V_tent (M : ℕ) (η : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ))

/-- Total tent-weighted von Mangoldt sum over `r ∈ range (R + 1)`. -/
def S_total (M₀ R : ℕ) (θ : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (R + 1), S_tent (2 ^ r * M₀) θ

/-- Total tent-weighted smooth sum over `r ∈ range (R + 1)`. -/
def V_total (M₀ R : ℕ) (η : ℝ) : ℂ :=
  ∑ r ∈ Finset.range (R + 1), V_tent (2 ^ r * M₀) η

lemma continuous_S_tent (M : ℕ) : Continuous (S_tent M) := by
  unfold S_tent
  refine continuous_sum_helper _ _ fun n _ => ?_
  have hc : Continuous (fun θ : ℝ => ee (θ * (n : ℝ))) := by
    simpa [mul_comm] using continuous_ee_mul (n : ℝ)
  exact hc.const_mul _

lemma periodic_S_tent (M : ℕ) : Function.Periodic (S_tent M) 1 := by
  intro θ
  unfold S_tent
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  rw [show (θ + 1) * (n : ℝ) = θ * (n : ℝ) + ((n : ℤ) : ℝ) by push_cast; ring, ee_add_int]

lemma continuous_S_total (M₀ R : ℕ) : Continuous (S_total M₀ R) :=
  continuous_sum_helper _ _ fun r _ => continuous_S_tent _

lemma periodic_S_total (M₀ R : ℕ) : Function.Periodic (S_total M₀ R) 1 := by
  intro θ; unfold S_total
  exact Finset.sum_congr rfl fun r _ => periodic_S_tent _ θ

/-- Narrow 1-periodic major arcs `M₀(X, Q₀, Q₁)`. -/
def majorArcs (X : ℕ) (Q₀ Q₁ : ℝ) : Set ℝ :=
  {β : ℝ | ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ Nat.Coprime a.natAbs q ∧
    |β - (a : ℝ) / (q : ℝ)| ≤ Q₁ / (X : ℝ)}

/-- Minor arcs `m₀(X, Q₀, Q₁) = (M₀(X, Q₀, Q₁))ᶜ`. -/
def minorArcs (X : ℕ) (Q₀ Q₁ : ℝ) : Set ℝ :=
  (majorArcs X Q₀ Q₁)ᶜ

lemma measurableSet_majorArcs (X : ℕ) (Q₀ Q₁ : ℝ) : MeasurableSet (majorArcs X Q₀ Q₁) := by
  have heq : majorArcs X Q₀ Q₁ =
      ⋃ q : ℕ, ⋃ a : ℤ, if 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ Nat.Coprime a.natAbs q then
        Set.Icc ((a : ℝ) / (q : ℝ) - Q₁ / (X : ℝ)) ((a : ℝ) / (q : ℝ) + Q₁ / (X : ℝ))
      else ∅ := by
    ext β
    simp only [majorArcs, Set.mem_setOf_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨q, a, h1, h2, h3, h4⟩
      refine ⟨q, a, ?_⟩
      rw [if_pos ⟨h1, h2, h3⟩, Set.mem_Icc]
      rw [abs_le] at h4; constructor <;> linarith
    · rintro ⟨q, a, hmem⟩
      by_cases hcond : 1 ≤ q ∧ (q : ℝ) ≤ Q₀ ∧ Nat.Coprime a.natAbs q
      · rw [if_pos hcond, Set.mem_Icc] at hmem
        exact ⟨q, a, hcond.1, hcond.2.1, hcond.2.2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [if_neg hcond] at hmem; exact hmem.elim
  rw [heq]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  split_ifs
  · exact measurableSet_Icc
  · exact MeasurableSet.empty

lemma measurableSet_minorArcs (X : ℕ) (Q₀ Q₁ : ℝ) : MeasurableSet (minorArcs X Q₀ Q₁) :=
  (measurableSet_majorArcs X Q₀ Q₁).compl

lemma majorArcs_periodic (X : ℕ) (Q₀ Q₁ : ℝ) (β : ℝ) :
    β ∈ majorArcs X Q₀ Q₁ ↔ β + 1 ∈ majorArcs X Q₀ Q₁ := by
  have hcop_shift : ∀ (q : ℕ) (hq1 : 1 ≤ q) (a : ℤ) (k : ℤ),
      Nat.Coprime a.natAbs q → Nat.Coprime (a + k * (q : ℤ)).natAbs q := by
    intro q hq1 a k hcop
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    have hge2 : 2 ≤ Nat.gcd (a + k * (q : ℤ)).natAbs q := by
      have hpos : 0 < Nat.gcd (a + k * (q : ℤ)).natAbs q :=
        Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (a + k * (q : ℤ)).natAbs q ≠ 1)
    have hp1 : p ∣ (a + k * (q : ℤ)).natAbs := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ q := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hp1Z : (p : ℤ) ∣ a + k * (q : ℤ) := Int.natCast_dvd.mpr hp1
    have hp2Z : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr hp2
    have hpaZ : (p : ℤ) ∣ a := by
      have hsub := dvd_sub hp1Z (dvd_mul_of_dvd_right hp2Z k)
      simpa using hsub
    have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp hpaZ
    have hpgcd : p ∣ Nat.gcd a.natAbs q := Nat.dvd_gcd hpa hp2
    rw [hcop.gcd_eq_one] at hpgcd
    exact hp.not_dvd_one hpgcd
  constructor
  · rintro ⟨q, a, hq1, hqQ, hcop, habs⟩
    refine ⟨q, a + (q : ℤ), hq1, hqQ, ?_, ?_⟩
    · simpa using hcop_shift q hq1 a 1 hcop
    · have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hrew : β + 1 - ((a + (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = β - (a : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hqR]; ring
      rwa [hrew]
  · rintro ⟨q, a, hq1, hqQ, hcop, habs⟩
    refine ⟨q, a - (q : ℤ), hq1, hqQ, ?_, ?_⟩
    · simpa [sub_eq_add_neg] using hcop_shift q hq1 a (-1) hcop
    · have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
      have hrew : β - ((a - (q : ℤ) : ℤ) : ℝ) / (q : ℝ) = β + 1 - (a : ℝ) / (q : ℝ) := by
        push_cast; field_simp [hqR]; ring
      rwa [hrew]

lemma minorArcs_periodic (X : ℕ) (Q₀ Q₁ : ℝ) (β : ℝ) :
    β ∈ minorArcs X Q₀ Q₁ ↔ β + 1 ∈ minorArcs X Q₀ Q₁ := by
  unfold minorArcs
  simp only [Set.mem_compl_iff]
  exact not_congr (majorArcs_periodic X Q₀ Q₁ β)

/-- Bound `‖V_tent M η‖ ≤ 1 / |η|` for `0 < |η| ≤ 1/2` by summation by parts. -/
lemma norm_V_tent_le {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 < |η|) (hη1 : |η| ≤ 1 / 2) :
    ‖V_tent M η‖ ≤ 1 / |η| := by
  unfold V_tent
  -- Partial sums P(k) = ∑_{n ∈ Ioc 0 k} ee (η * n)
  let P : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc 0 k, ee (η * (n : ℝ))
  have hP0 : P 0 = 0 := by simp [P]
  have hPstep : ∀ n : ℕ, 1 ≤ n → ee (η * (n : ℝ)) = P n - P (n - 1) := by
    intro n hn
    dsimp [P]
    have hIcc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Ioc, not_and, not_le]; omega)]; ring
  have hsum_parts : ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) =
      ∑ k ∈ Finset.Icc 1 (4 * M - 1), ((tent M k - tent M (k + 1) : ℝ) : ℂ) * P k := by
    have h1 : ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * ee (η * (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 (4 * M), ((tent M n : ℂ) * P n - (tent M n : ℂ) * P (n - 1)) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hPstep n (Finset.mem_Icc.mp hn).1]; ring
    rw [h1, Finset.sum_sub_distrib]
    have hlast : (tent M (4 * M) : ℂ) * P (4 * M) = 0 := by
      rw [tent_eq_zero_of_ge M (4 * M) le_rfl]; simp
    have hS1 : ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * P n =
        ∑ k ∈ Finset.Icc 1 (4 * M - 1), (tent M k : ℂ) * P k := by
      have hI : Finset.Icc 1 (4 * M) = insert (4 * M) (Finset.Icc 1 (4 * M - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp; omega), hlast, zero_add]
    have hS2 : ∑ n ∈ Finset.Icc 1 (4 * M), (tent M n : ℂ) * P (n - 1) =
        ∑ k ∈ Finset.Icc 1 (4 * M - 1), (tent M (k + 1) : ℂ) * P k := by
      have hI : Finset.Icc 1 (4 * M) = insert 1 (Finset.Icc 2 (4 * M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), show 1 - 1 = 0 by rfl, hP0, mul_zero, zero_add]
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
      · intro n₁ h₁ n₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
      · intro k hk; rw [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; rw [Finset.mem_Icc] at hn; simp only [Nat.sub_add_cancel (show 1 ≤ n by omega)]
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  rw [hsum_parts]
  have hPbd : ∀ k : ℕ, ‖P k‖ ≤ 1 / (2 * |η|) := fun k => norm_sum_Ioc_ee_le 0 k hη0 hη1
  -- Total variation of tent M on Icc 1 (4*M - 1) is ≤ 2
  have hTV : ∑ k ∈ Finset.Icc 1 (4 * M - 1), |tent M k - tent M (k + 1)| ≤ 2 := by
    -- Split at k < 2*M (tent increasing) and k ≥ 2*M (tent decreasing)
    have hsplit : Finset.Icc 1 (4 * M - 1) = Finset.Icc 1 (2 * M - 1) ∪ Finset.Icc (2 * M) (4 * M - 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (2 * M - 1)) (Finset.Icc (2 * M) (4 * M - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hinc : ∀ k ∈ Finset.Icc 1 (2 * M - 1), |tent M k - tent M (k + 1)| = tent M (k + 1) - tent M k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hle : tent M k ≤ tent M (k + 1) := by
        by_cases hkm : k < M
        · rw [tent_eq_zero_of_le M k hkm.le]; exact tent_nonneg M (k + 1)
        · by_cases hkeq : k = M
          · rw [tent_eq_zero_of_le M k hkeq.le]; exact tent_nonneg M (k + 1)
          · unfold tent
            rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
            have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
            apply div_le_div_of_nonneg_right _ hMpos.le
            push_cast; linarith
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hdec : ∀ k ∈ Finset.Icc (2 * M) (4 * M - 1), |tent M k - tent M (k + 1)| = tent M k - tent M (k + 1) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hge : tent M (k + 1) ≤ tent M k := by
        by_cases hk4 : k + 1 = 4 * M
        · rw [tent_eq_zero_of_ge M (k + 1) hk4.ge]; exact tent_nonneg M k
        · unfold tent
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          split_ifs with hk2
          · have hkeq : k = 2 * M := by omega
            subst hkeq
            have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
            have hval : ((2 * M : ℕ) - (M : ℝ)) / (M : ℝ) = 1 := by push_cast; field_simp; ring
            rw [hval, div_le_one (by linarith)]; push_cast; linarith
          · have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
            apply div_le_div_of_nonneg_right _ (by linarith)
            push_cast; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    rw [Finset.sum_congr rfl hinc, Finset.sum_congr rfl hdec]
    have htele_inc : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Finset.Icc a b, (tent M (k + 1) - tent M k) =
        tent M (b + 1) - tent M a := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hI : Finset.Icc a (j + 1) = insert (j + 1) (Finset.Icc a j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]; ring
    have htele_dec : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Finset.Icc a b, (tent M k - tent M (k + 1)) =
        tent M a - tent M (b + 1) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        have hI : Finset.Icc a (j + 1) = insert (j + 1) (Finset.Icc a j) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]; ring
    rw [htele_inc 1 (2 * M - 1) (by omega), htele_dec (2 * M) (4 * M - 1) (by omega)]
    have hsub1 : 2 * M - 1 + 1 = 2 * M := by omega
    have hsub2 : 4 * M - 1 + 1 = 4 * M := by omega
    rw [hsub1, hsub2, tent_eq_zero_of_ge M (4 * M) le_rfl]
    linarith [tent_le_one M (2 * M), tent_nonneg M 1]
  calc ‖∑ k ∈ Finset.Icc 1 (4 * M - 1), ((tent M k - tent M (k + 1) : ℝ) : ℂ) * P k‖
      ≤ ∑ k ∈ Finset.Icc 1 (4 * M - 1), ‖((tent M k - tent M (k + 1) : ℝ) : ℂ) * P k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (4 * M - 1), |tent M k - tent M (k + 1)| * (1 / (2 * |η|)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hPbd k) (abs_nonneg _)
    _ = (∑ k ∈ Finset.Icc 1 (4 * M - 1), |tent M k - tent M (k + 1)|) * (1 / (2 * |η|)) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * (1 / (2 * |η|)) := mul_le_mul_of_nonneg_right hTV (by positivity)
    _ = 1 / |η| := by ring

/-! ### Ramanujan sum & Dirichlet character expansion -/

/-- Ramanujan sum at coprime frequency equals Möbius:
`∑_{r < q, Coprime r q} ee (a * r / q) = μ(q)`. -/
lemma ramanujan_coprime_eq_moebius {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Nat.Coprime a.natAbs q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  let R : ℕ → ℂ := fun d => ∑ r ∈ (Finset.range d).filter (fun r => Nat.Coprime r d),
    ee ((a : ℝ) * (r : ℝ) / (d : ℝ))
  -- For every d ∣ q, ∑_{e ∣ d} R e = ∑_{r < d} ee (a * r / d) = if d = 1 then 1 else 0
  have hsum_div : ∀ d : ℕ, d ∣ q → ∑ e ∈ d.divisors, R e = if d = 1 then (1 : ℂ) else 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hcop_d : Nat.Coprime a.natAbs d := hcop.coprime_dvd_right hd
    -- Partition range d by gcd r d = d / e
    have hpart : ∑ r ∈ Finset.range d, ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) = ∑ e ∈ d.divisors, R e := by
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := Finset.range d) (t := d.divisors)
        (g := fun r => d / Nat.gcd r d)
        (fun r _ => Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r d), hd_pos.ne'⟩)
        (fun r => ee ((a : ℝ) * (r : ℝ) / (d : ℝ)))).symm
      rw [hfib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hed : e ∣ d := (Nat.mem_divisors.mp he).1
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd_pos
      let g := d / e
      have hge : g * e = d := Nat.div_mul_cancel hed
      have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd hd_pos hed) he_pos
      dsimp [R]
      refine Finset.sum_bij (fun r _ => r / g) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        have hgcd : Nat.gcd r d = g := by
          have h1 : d / Nat.gcd r d = e := hr.2
          have h2 : Nat.gcd r d ∣ d := Nat.gcd_dvd_right r d
          have h3 : (d / Nat.gcd r d) * Nat.gcd r d = d := Nat.div_mul_cancel h2
          rw [h1] at h3
          exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
        have hgr : g ∣ r := hgcd ▸ Nat.gcd_dvd_left r d
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨(Nat.div_lt_iff_lt_mul hg_pos).mpr (by linarith [hr.1]), ?_⟩
        have hrg : (r / g) * g = r := Nat.div_mul_cancel hgr
        have hcop_e : Nat.Coprime (r / g) e := by
          have := Nat.coprime_div_gcd_div_gcd (m := r) (n := d) (by rw [hgcd]; exact hg_pos)
          rw [hgcd] at this
          have hde : d / g = e := by rw [← hge, Nat.mul_div_cancel_left e hg_pos]
          rwa [hde] at this
        exact hcop_e
      · intro r₁ h₁ r₂ h₂ hdiv
        rw [Finset.mem_filter] at h₁ h₂
        have hgcd1 : Nat.gcd r₁ d = g := by
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_right r₁ d)
          rw [h₁.2] at h3; exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
        have hgcd2 : Nat.gcd r₂ d = g := by
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_right r₂ d)
          rw [h₂.2] at h3; exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
        have h1 : (r₁ / g) * g = r₁ := Nat.div_mul_cancel (hgcd1 ▸ Nat.gcd_dvd_left r₁ d)
        have h2 : (r₂ / g) * g = r₂ := Nat.div_mul_cancel (hgcd2 ▸ Nat.gcd_dvd_left r₂ d)
        rw [← h1, ← h2, hdiv]
      · intro u hu
        rw [Finset.mem_filter, Finset.mem_range] at hu
        refine ⟨u * g, ?_, Nat.mul_div_cancel u hg_pos⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith [hu.1], ?_⟩
        have hgcd : Nat.gcd (u * g) d = g := by
          rw [← hge, mul_comm g e, Nat.gcd_mul_right, hu.2.gcd_eq_one, one_mul]
        rw [hgcd, ← hge, Nat.mul_div_cancel_left e hg_pos]
      · intro r hr
        rw [Finset.mem_filter] at hr
        have hgcd : Nat.gcd r d = g := by
          have h3 := Nat.div_mul_cancel (Nat.gcd_dvd_right r d)
          rw [hr.2] at h3; exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
        have hr_eq : (r / g) * g = r := Nat.div_mul_cancel (hgcd ▸ Nat.gcd_dvd_left r d)
        congr 1
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
        have hrR : (r : ℝ) = ((r / g : ℕ) : ℝ) * (g : ℝ) := by exact_mod_cast hr_eq.symm
        have hdR : (d : ℝ) = (g : ℝ) * (e : ℝ) := by exact_mod_cast hge.symm
        rw [hrR, hdR]; field_simp [hgR]
    rw [← hpart]
    by_cases hd1 : d = 1
    · subst hd1; simp [ee_zero]
    · rw [ite_eq_right_iff.mpr (fun h => (hd1 h).elim)]
      have hne1 : ee ((a : ℝ) / (d : ℝ)) ≠ 1 := by
        intro h1
        unfold ee at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
          exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hreq : ((a : ℝ) / (d : ℝ) : ℂ) = (k : ℂ) := by
          have h' : (2 * (Real.pi : ℂ) * Complex.I) * (((a : ℝ) / (d : ℝ) : ℝ) : ℂ) =
              (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
            calc _ = 2 * (Real.pi : ℂ) * Complex.I * (((a : ℝ) / (d : ℝ) : ℝ) : ℂ) := by ring
              _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
              _ = _ := by ring
          simpa using mul_left_cancel₀ h2pi h'
        have hreal : (a : ℝ) / (d : ℝ) = (k : ℝ) := by exact_mod_cast hreq
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have ha_eq : (a : ℝ) = (k : ℝ) * (d : ℝ) := (div_eq_iff hdR).mp hreal
        have ha_int : a = k * (d : ℤ) := by exact_mod_cast ha_eq
        have hdvd : d ∣ a.natAbs := by
          refine ⟨k.natAbs, ?_⟩
          have := congrArg Int.natAbs ha_int
          simpa [Int.natAbs_mul, mul_comm] using this
        have hd_le1 : d ≤ 1 := by
          have hgcd1 := hcop_d.gcd_eq_one
          have hdiv1 : d ∣ Nat.gcd a.natAbs d := Nat.dvd_gcd hdvd (dvd_refl d)
          rw [hgcd1] at hdiv1; exact Nat.le_of_dvd one_pos hdiv1
        omega
      have hpow : ∀ r : ℕ, ee ((a : ℝ) * (r : ℝ) / (d : ℝ)) = (ee ((a : ℝ) / (d : ℝ))) ^ r := by
        intro r
        induction r with
        | zero => simp [ee_zero]
        | succ k ih =>
          rw [pow_succ, ← ih, ← ee_add]
          congr 1; push_cast; ring
      simp_rw [hpow]
      rw [geom_sum_eq hne1, ← hpow d]
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      rw [show (a : ℝ) * (d : ℝ) / (d : ℝ) = (a : ℝ) by field_simp [hdR], ee_int, sub_self, zero_div]
  -- Möbius inversion at q: R q = ∑_{d ∣ q} μ(d) * (∑_{e ∣ (q/d)} R e) = μ(q)
  have hinv : R q = ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (∑ e ∈ (q / d).divisors, R e) := by
    -- Direct double sum: ∑_{e ∣ q} R e * (∑_{d ∣ (q/e)} μ(d)) = R q
    have hswap : ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
          (∑ e ∈ (q / d).divisors, R e) =
        ∑ e ∈ q.divisors, R e * (∑ d ∈ (q / e).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      simp_rw [Finset.mul_sum]
      -- Both sides sum over pairs (d, e) with d * e ∣ q
      let S := (q.divisors ×ˢ q.divisors).filter (fun p => p.1 * p.2 ∣ q)
      have hL : ∑ d ∈ q.divisors, ∑ e ∈ (q / d).divisors,
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * R e =
          ∑ p ∈ S, ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * R p.2 := by
        have hsig : ∑ d ∈ q.divisors, ∑ e ∈ (q / d).divisors,
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) * R e =
            ∑ x ∈ q.divisors.sigma (fun d => (q / d).divisors),
              ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * R x.2 :=
          (Finset.sum_sigma q.divisors (fun d => (q / d).divisors)
            (fun x => ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * R x.2)).symm
        rw [hsig]
        refine Finset.sum_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_sigma] at hx
          have hd := (Nat.mem_divisors.mp hx.1).1
          have he := (Nat.mem_divisors.mp hx.2).1
          have hmul : x.1 * x.2 ∣ q := by
            obtain ⟨c, hc⟩ := he
            refine ⟨c, ?_⟩
            have h1 := Nat.mul_div_cancel' hd
            rw [← h1, hc]; ring
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1,
            Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left x.2 x.1) hmul, by omega⟩⟩, hmul⟩
        · intro x₁ _ x₂ _ h; cases x₁; cases x₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          refine ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp.1.1, ?_⟩, rfl⟩
          have hd := (Nat.mem_divisors.mp hp.1.1).1
          have hd_pos : 0 < p.1 := Nat.pos_of_dvd_of_pos hd (by omega)
          refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd_pos).ne'⟩
          obtain ⟨c, hc⟩ := hp.2
          refine ⟨c, ?_⟩
          have h1 := Nat.mul_div_cancel' hd
          exact Nat.eq_of_mul_eq_mul_left hd_pos (by linarith)
        · intro _ _; rfl
      have hR : ∑ e ∈ q.divisors, ∑ d ∈ (q / e).divisors,
            R e * ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
          ∑ p ∈ S, ((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * R p.2 := by
        have hsig : ∑ e ∈ q.divisors, ∑ d ∈ (q / e).divisors,
              R e * ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
            ∑ x ∈ q.divisors.sigma (fun e => (q / e).divisors),
              R x.1 * ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ) :=
          (Finset.sum_sigma q.divisors (fun e => (q / e).divisors)
            (fun x => R x.1 * ((ArithmeticFunction.moebius x.2 : ℤ) : ℂ))).symm
        rw [hsig]
        refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_sigma] at hx
          have he := (Nat.mem_divisors.mp hx.1).1
          have hd := (Nat.mem_divisors.mp hx.2).1
          have hmul : x.2 * x.1 ∣ q := by
            obtain ⟨c, hc⟩ := hd
            refine ⟨c, ?_⟩
            have h1 := Nat.mul_div_cancel' he
            rw [← h1, hc]; ring
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
            Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_right x.2 x.1) hmul, by omega⟩, hx.1⟩, hmul⟩
        · intro x₁ _ x₂ _ h; cases x₁; cases x₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product] at hp
          refine ⟨⟨p.2, p.1⟩, Finset.mem_sigma.mpr ⟨hp.1.2, ?_⟩, rfl⟩
          have he := (Nat.mem_divisors.mp hp.1.2).1
          have he_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos he (by omega)
          refine Nat.mem_divisors.mpr ⟨?_, (Nat.div_pos (Nat.le_of_dvd (by omega) he) he_pos).ne'⟩
          obtain ⟨c, hc⟩ := hp.2
          refine ⟨c, ?_⟩
          have h1 := Nat.mul_div_cancel' he
          exact Nat.eq_of_mul_eq_mul_left he_pos (by linarith)
        · intro _ _; ring
      rw [hL, hR]
    rw [hswap]
    have hmoeb : ∀ m : ℕ, 1 ≤ m →
        ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) = if m = 1 then (1 : ℂ) else 0 := by
      intro m _
      have hZ : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) = if m = 1 then 1 else 0 := by
        have h1 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
        exact h1
      exact_mod_cast hZ
    rw [Finset.sum_eq_single q]
    · rw [Nat.div_self (by omega), hmoeb 1 le_rfl, ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one]
    · intro e he hne
      have hed := (Nat.mem_divisors.mp he).1
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed (by omega)
      have hqe_gt1 : 1 < q / e := by
        have h1 : e < q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hed) hne
        have h2 := Nat.mul_div_cancel' hed
        by_contra hle; push Not at hle
        have hpos : 0 < q / e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he_pos
        have : q / e = 1 := by omega
        rw [this, mul_one] at h2; omega
      rw [hmoeb (q / e) (by omega), ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
    · intro hnot; exact (hnot (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩)).elim
  change R q = ((ArithmeticFunction.moebius q : ℤ) : ℂ)
  rw [hinv]
  rw [Finset.sum_eq_single q]
  · rw [Nat.div_self (by omega), hsum_div 1 (one_dvd q), ite_eq_left_iff.mpr fun h => (h rfl).elim, mul_one]
  · intro d hd hne
    have hdd := (Nat.mem_divisors.mp hd).1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdd (by omega)
    have hqd_gt1 : 1 < q / d := by
      have h1 : d < q := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdd) hne
      have h2 := Nat.mul_div_cancel' hdd
      by_contra hle; push Not at hle
      have hpos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdd) hd_pos
      have : q / d = 1 := by omega
      rw [this, mul_one] at h2; omega
    rw [hsum_div (q / d) (Nat.div_dvd_of_dvd hdd), ite_eq_right_iff.mpr (fun h => by omega), mul_zero]
  · intro hnot; exact (hnot (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩)).elim

/-- Gauss-like twisted sum `τ_a(χ) = ∑_{r < q, (r, q) = 1} ee(a r / q) χ⁻¹(r)`. -/
def tauA {q : ℕ} [NeZero q] (a : ℤ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
    ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * χ⁻¹ (r : ZMod q)

lemma tauA_one {q : ℕ} [NeZero q] {a : ℤ} (hcop : Nat.Coprime a.natAbs q) :
    tauA a (1 : DirichletCharacter ℂ q) = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  unfold tauA
  have h1 : ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (1 : DirichletCharacter ℂ q)⁻¹ (r : ZMod q) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hcop_r : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop_r
    rw [inv_one, MulChar.one_apply hu, mul_one]
  rw [h1]
  exact ramanujan_coprime_eq_moebius (Nat.pos_of_ne_zero (NeZero.ne q)) hcop

/-- Character expansion of `ee (a * n / q)` for `Nat.Coprime n q`. -/
lemma ee_div_eq_char_sum {q : ℕ} [NeZero q] (a : ℤ) {n : ℕ} (hcop : Nat.Coprime n q) :
    ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) =
      (1 / (Nat.totient q : ℂ)) * ∑ χ : DirichletCharacter ℂ q, tauA a χ * χ (n : ZMod q) := by
  have hq_pos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hphi_ne : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq_pos).ne'
  unfold tauA
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ∑ χ : DirichletCharacter ℂ q, ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * χ⁻¹ (r : ZMod q) * χ (n : ZMod q) =
        if r = n % q then ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * (Nat.totient q : ℂ) else 0 := by
    intro r hr
    have hcop_r : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have hr_lt : r < q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hpull : ∑ χ : DirichletCharacter ℂ q,
          ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * χ⁻¹ (r : ZMod q) * χ (n : ZMod q) =
        ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) * χ (n : ZMod q) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ => by ring
    rw [hpull]
    have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop_r
    have hχinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) = χ ((r : ZMod q)⁻¹) := by
      intro χ
      have hmul1 : (r : ZMod q)⁻¹ * (r : ZMod q) = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
      have h1 : χ ((r : ZMod q)⁻¹) * χ (r : ZMod q) = 1 := by
        rw [← map_mul, hmul1, map_one]
      have h2 : χ⁻¹ (r : ZMod q) * χ (r : ZMod q) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
      have hne : χ (r : ZMod q) ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
      exact mul_right_cancel₀ hne (h2.trans h1.symm)
    simp_rw [hχinv]
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) (a := (r : ZMod q)) (b := (n : ZMod q)) hu
    rw [horth]
    have heq_iff : (r : ZMod q) = (n : ZMod q) ↔ r = n % q := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr_lt]
    by_cases he : r = n % q
    · rw [ite_eq_left_iff.mpr fun hc => (hc (heq_iff.mpr he)).elim, ite_eq_left_iff.mpr fun hc => (hc he).elim]
    · rw [ite_eq_right_iff.mpr fun h => (he (heq_iff.mp h)).elim,
          ite_eq_right_iff.mpr fun h => (he h).elim, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  have hmem : n % q ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt n hq_pos, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  rw [Finset.sum_ite_eq' _ (n % q), ite_eq_left_iff.mpr fun hc => (hc hmem).elim]
  have hmod_ee : ee ((a : ℝ) * ((n % q : ℕ) : ℝ) / (q : ℝ)) = ee ((a : ℝ) * (n : ℝ) / (q : ℝ)) := by
    let k : ℕ := n / q
    have hdiv : (n : ℝ) = ((n % q : ℕ) : ℝ) + (k : ℝ) * (q : ℝ) := by
      have := (Nat.div_add_mod n q).symm
      have hR : (n : ℝ) = (q : ℝ) * (k : ℝ) + ((n % q : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [hdiv]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hsplit : (a : ℝ) * (((n % q : ℕ) : ℝ) + (k : ℝ) * (q : ℝ)) / (q : ℝ) =
        (a : ℝ) * ((n % q : ℕ) : ℝ) / (q : ℝ) + ((a * (k : ℤ) : ℤ) : ℝ) := by
      push_cast; field_simp [hqR]
    rw [hsplit, ee_add_int]
  rw [hmod_ee]
  field_simp [hphi_ne]

/-- Parseval identity for `tauA`: `∑ χ, ‖tauA a χ‖ ^ 2 = (φ(q) : ℝ) ^ 2`. -/
lemma sum_norm_sq_tauA {q : ℕ} [NeZero q] (a : ℤ) :
    ∑ χ : DirichletCharacter ℂ q, ‖tauA a χ‖ ^ 2 = ((Nat.totient q : ℝ) ^ 2) := by
  have hC : ((∑ χ : DirichletCharacter ℂ q, ‖tauA a χ‖ ^ 2 : ℝ) : ℂ) = ((Nat.totient q : ℝ) ^ 2 : ℂ) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ χ : DirichletCharacter ℂ q, ((‖tauA a χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∑ s ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * starRingEnd ℂ (ee ((a : ℝ) * (s : ℝ) / (q : ℝ))) *
            (χ⁻¹ (r : ZMod q) * χ (s : ZMod q)) := by
      intro χ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold tauA
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [map_mul]
      have hs_cop : Nat.Coprime s q := (Finset.mem_filter.mp hs).2
      have hconj_inv : starRingEnd ℂ (χ⁻¹ (s : ZMod q)) = χ (s : ZMod q) := by
        have hu : IsUnit (s : ZMod q) := (ZMod.isUnit_iff_coprime s q).mpr hs_cop
        rcases hu with ⟨u, hu_eq⟩
        rw [← hu_eq]
        have hnorm1 : ‖χ (u : ZMod q)‖ = 1 := χ.unit_norm_eq_one u
        have hmul1 : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]; simp
        have hinv_eq : χ⁻¹ (u : ZMod q) = starRingEnd ℂ (χ (u : ZMod q)) := by
          have h1' : χ (u : ZMod q) * χ⁻¹ (u : ZMod q) = 1 := by
            rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply u.isUnit]
          have hne : χ (u : ZMod q) ≠ 0 := by intro h0; rw [h0, zero_mul] at h1'; exact zero_ne_one h1'
          exact mul_left_cancel₀ hne (h1'.trans hmul1.symm)
        rw [hinv_eq, starRingEnd_self_apply]
      rw [hconj_inv]; ring
    rw [Finset.sum_congr rfl fun χ _ => h1 χ]
    rw [Finset.sum_comm]
    have hswap2 : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ∑ χ : DirichletCharacter ℂ q,
          ∑ s ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * starRingEnd ℂ (ee ((a : ℝ) * (s : ℝ) / (q : ℝ))) *
              (χ⁻¹ (r : ZMod q) * χ (s : ZMod q)) =
          (Nat.totient q : ℂ) := by
      intro r hr
      rw [Finset.sum_comm]
      have hinner : ∀ s ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ∑ χ : DirichletCharacter ℂ q,
            ee ((a : ℝ) * (r : ℝ) / (q : ℝ)) * starRingEnd ℂ (ee ((a : ℝ) * (s : ℝ) / (q : ℝ))) *
              (χ⁻¹ (r : ZMod q) * χ (s : ZMod q)) =
            if s = r then (Nat.totient q : ℂ) else 0 := by
        intro s hs
        rw [← Finset.mul_sum]
        have hu : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr (Finset.mem_filter.mp hr).2
        have hχinv : ∀ χ : DirichletCharacter ℂ q, χ⁻¹ (r : ZMod q) = χ ((r : ZMod q)⁻¹) := by
          intro χ
          have hmul1 : (r : ZMod q)⁻¹ * (r : ZMod q) = 1 := by
            rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
          have h1 : χ ((r : ZMod q)⁻¹) * χ (r : ZMod q) = 1 := by
            rw [← map_mul, hmul1, map_one]
          have h2 : χ⁻¹ (r : ZMod q) * χ (r : ZMod q) = 1 := by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
          have hne : χ (r : ZMod q) ≠ 0 := by intro h0; rw [h0, mul_zero] at h2; exact zero_ne_one h2
          exact mul_right_cancel₀ hne (h2.trans h1.symm)
        simp_rw [hχinv]
        rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hu]
        have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hs_lt := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
        have heq_iff : (r : ZMod q) = (s : ZMod q) ↔ s = r := by
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hs_lt, eq_comm]
        by_cases he : s = r
        · rw [ite_eq_left_iff.mpr fun hc => (hc (heq_iff.mpr he)).elim,
              ite_eq_left_iff.mpr fun hc => (hc he).elim, he, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, norm_ee]
          simp
        · rw [ite_eq_right_iff.mpr fun h => (he (heq_iff.mp h)).elim,
              ite_eq_right_iff.mpr fun h => (he h).elim, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ r, ite_eq_left_iff.mpr fun hc => (hc hr).elim]
    rw [Finset.sum_congr rfl hswap2, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = Nat.totient q := by
      simp [Nat.totient, Nat.coprime_comm]
    rw [hcard]; push_cast; ring
  exact Complex.ofReal_injective (by simpa using hC)

/-! ### Imprimitive character Selberg mean square on tent weights -/

/-- Prime-power difference between `χ` and `χ.primitiveCharacter` on `Icc 1 N`:
at most `6 * log (q + 2) * (log (N + 2)) ^ 2` in any sub-finset. -/
lemma norm_sum_vonMangoldt_noncoprime_le {q N : ℕ} (hq : 1 ≤ q) (hN : 2 ≤ N)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      6 * Real.log (q + 2 : ℝ) * (Real.log (N + 2 : ℝ)) ^ 2 := by
  let K := Nat.log 2 N + 1
  have hsub : (S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 K).image (fun k => p ^ k)) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnS, hncop, hlam⟩ := hn
    have hI := Finset.mem_Icc.mp (hS hnS)
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hlam
    rcases (isPrimePow_nat_iff n).mp hpp with ⟨p, k, hprime, hkpos, rfl⟩
    have hpdvd : p ∣ q := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p q := hprime.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_p.pow_left k)
    rw [Finset.mem_biUnion]
    refine ⟨p, Nat.mem_primeFactors.mpr ⟨hprime, hpdvd, by omega⟩, ?_⟩
    rw [Finset.mem_image]
    refine ⟨k, Finset.mem_Icc.mpr ⟨hkpos, ?_⟩, rfl⟩
    have h2k : 2 ^ k ≤ N := le_trans (Nat.pow_le_pow_left hprime.two_le k) hI.2
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2k
    omega
  have h1 : ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
      ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n := by
    have hrew : ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ) =
        ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          w n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      symm
      refine Finset.sum_subset (fun n hn => by
        rw [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩) ?_
      intro n hn hnot
      rw [Finset.mem_filter] at hn hnot
      have h0 : ArithmeticFunction.vonMangoldt n = 0 := by
        by_contra hne; exact hnot ⟨hn.1, hn.2, hne⟩
      simp [h0]
    rw [hrew]
    calc ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
        ≤ ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            ‖w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
            ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hw n)
  have h2 : ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n ≤
      ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) := by
    have hle_log : ∀ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
        ArithmeticFunction.vonMangoldt n ≤ Real.log (N + 2 : ℝ) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (hS (Finset.mem_filter.mp hn).1)
      exact le_trans ArithmeticFunction.vonMangoldt_le_log
        (Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast (by omega : n ≤ N + 2)))
    have hcard : (S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card ≤
        q.primeFactors.card * K := by
      calc _ ≤ (q.primeFactors.biUnion (fun p => (Finset.Icc 1 K).image (fun k => p ^ k))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ _p ∈ q.primeFactors, ((Finset.Icc 1 K).image (fun k => _p ^ k)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ q.primeFactors, (Finset.Icc 1 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = q.primeFactors.card * K := by simp
    calc ∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0),
          Real.log (N + 2 : ℝ) := Finset.sum_le_sum hle_log
      _ = ((S.filter (fun n => ¬ Nat.Coprime n q ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) *
          Real.log (N + 2 : ℝ) := by simp
      _ ≤ ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hpf_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q + 2 : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      have hprod : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (by omega) hprod
    have hlog := Real.log_le_log (by positivity) (show ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q + 2 : ℝ) by
      have : (2 ^ q.primeFactors.card : ℕ) ≤ q + 2 := by omega
      exact_mod_cast this)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    norm_num at hlog
    nlinarith
  have hK_le : (K : ℝ) ≤ 3 * Real.log (N + 2 : ℝ) := by
    have h2pow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog := Real.log_le_log (by positivity) (show (2 : ℝ) ^ (Nat.log 2 N) ≤ (N + 2 : ℝ) by linarith)
    rw [Real.log_pow] at hlog
    have hlogN2 : (1 : ℝ) ≤ Real.log (N + 2 : ℝ) := by
      have hN2 : (4 : ℝ) ≤ (N + 2 : ℝ) := by exact_mod_cast (show 4 ≤ N + 2 by omega)
      have : Real.exp 1 ≤ (N + 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    dsimp [K]; push_cast
    nlinarith
  calc ‖∑ n ∈ S.filter (fun n => ¬ Nat.Coprime n q), w n * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ ((q.primeFactors.card * K : ℕ) : ℝ) * Real.log (N + 2 : ℝ) := h1.trans h2
    _ = (q.primeFactors.card : ℝ) * (K : ℝ) * Real.log (N + 2 : ℝ) := by push_cast; ring
    _ ≤ (2 * Real.log (q + 2 : ℝ)) * (3 * Real.log (N + 2 : ℝ)) * Real.log (N + 2 : ℝ) := by
        have hnn1 : 0 ≤ Real.log (N + 2 : ℝ) := Real.log_nonneg (by linarith)
        have hnn2 : 0 ≤ Real.log (q + 2 : ℝ) := Real.log_nonneg (by
          have : (1 : ℝ) ≤ (q + 2 : ℝ) := by exact_mod_cast (show 1 ≤ q + 2 by omega)
          exact this)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hpf_le hK_le (Nat.cast_nonneg _) (by positivity)) hnn1
    _ = 6 * Real.log (q + 2 : ℝ) * (Real.log (N + 2 : ℝ)) ^ 2 := by ring

/-- Elementary lower bound on Euler's totient: `(q : ℝ) / (Nat.totient q : ℝ) ≤ 10 * (Real.log (q + 2 : ℝ)) ^ 2`. -/
lemma div_totient_le {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 30 * (Real.log (q + 2 : ℝ)) ^ 2 := by
  -- Use q / φ(q) = ∏_{p ∈ q.primeFactors} p / (p - 1) = ∏ (1 + 1/(p - 1)) ≤ exp (∑ 1/(p - 1))
  have hprod_eq : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    have hphi := Nat.totient_eq_mul_prod_factors q
    have hphiR : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have h1 : (Nat.totient q : ℚ) = (q : ℚ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℚ))⁻¹) := hphi
      have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
      simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using h2
    rw [hphiR]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hprod_ne : (∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : ((p : ℝ))⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    rw [div_mul_eq_div_div, div_self hq_ne, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp
  rw [hprod_eq]
  -- Bound ∏_{p | q} (1 + 1/(p-1)) ≤ exp (∑_{p | q} 1/(p-1)) ≤ exp (2 * ∑_{k=1}^{ω(q)} 1/k)
  have hexp_le : ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (∑ p ∈ q.primeFactors, 1 / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_real _ _ _ (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity) (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hrew : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp [hp1]; ring
    rw [hrew]
    linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
  have hsum_le : ∑ p ∈ q.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ≤
      1 + Real.log ((q.primeFactors.card + 1 : ℕ) : ℝ) := by
    let S := q.primeFactors
    let e := S.orderEmbOfFin rfl
    have hge_nat : ∀ k : ℕ, ∀ hk : k < S.card, k + 1 ≤ e ⟨k, hk⟩ - 1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hmem : e ⟨0, hk⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨0, hk⟩
        have hp2 := (Nat.prime_of_mem_primeFactors hmem).two_le
        omega
      | succ j ih =>
        intro hk
        have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hk⟩ :=
          e.strictMono (show (⟨j, by omega⟩ : Fin S.card) < ⟨j + 1, hk⟩ from Nat.lt_succ_self j)
        have hj := ih (by omega)
        omega
    have hsum_eq : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) = ∑ i : Fin S.card, (1 : ℝ) / ((e i : ℝ) - 1) := by
      rw [← Finset.sum_coe_sort S]
      symm
      exact Fintype.sum_equiv (Finset.orderIsoOfFin S rfl).toEquiv _ _ (fun _ => rfl)
    rw [hsum_eq]
    have h1 : ∑ i : Fin S.card, (1 : ℝ) / ((e i : ℝ) - 1) ≤
        ∑ i : Fin S.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hge := hge_nat i.1 i.2
      have hmem : e i ∈ S := Finset.orderEmbOfFin_mem S rfl i
      have hp2 := (Nat.prime_of_mem_primeFactors hmem).two_le
      have hsubR : ((e i - 1 : ℕ) : ℝ) = (e i : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ e i), Nat.cast_one]
      rw [← hsubR]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
    have h2 : ∑ i : Fin S.card, (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) =
        ∑ k ∈ Finset.Icc 1 S.card, (1 : ℝ) / (k : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ))]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro k hk; rw [Finset.mem_Icc] at hk; exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have h3 : ∑ k ∈ Finset.Icc 1 S.card, (1 : ℝ) / (k : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (S.card + 1), (1 : ℝ) / (k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ _)) (fun _ _ _ => by positivity)
    exact (h1.trans (h2 ▸ h3)).trans (sum_inv_Icc_le_one_add_log (S.card + 1) (by omega))
  -- exp (1 + log(ω(q) + 1)) = e * (ω(q) + 1) ≤ 3 * (2 * log(q+2) + 1) ≤ 30 * (log(q+2))^2
  have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) h1
  have hpf_le : (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q + 2 : ℝ) := by
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      have hprod : ∏ p ∈ q.primeFactors, p ∣ q := Nat.prod_primeFactors_dvd q
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ q := Nat.le_of_dvd (by omega) hprod
    have hlog := Real.log_le_log (by positivity) (show ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ (q + 2 : ℝ) by
      have : (2 ^ q.primeFactors.card : ℕ) ≤ q + 2 := by omega
      exact_mod_cast this)
    rw [Nat.cast_pow, Real.log_pow] at hlog
    norm_num at hlog
    nlinarith
  have hlogq1 : (1 : ℝ) ≤ Real.log (q + 2 : ℝ) := by
    have hq3 : (3 : ℝ) ≤ (q + 2 : ℝ) := by exact_mod_cast (show 3 ≤ q + 2 by omega)
    have : Real.exp 1 ≤ (q + 2 : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
  calc ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
      ≤ Real.exp (1 + Real.log ((q.primeFactors.card + 1 : ℕ) : ℝ)) :=
        hexp_le.trans (Real.exp_le_exp.mpr hsum_le)
    _ = Real.exp 1 * ((q.primeFactors.card + 1 : ℕ) : ℝ) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ 3 * (2 * Real.log (q + 2 : ℝ) + 1) := by
        push_cast
        have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos 1]
    _ ≤ 30 * (Real.log (q + 2 : ℝ)) ^ 2 := by nlinarith


end
end KcOmegaVeryShortAsymptotic.MinorArcs
end SphMS
