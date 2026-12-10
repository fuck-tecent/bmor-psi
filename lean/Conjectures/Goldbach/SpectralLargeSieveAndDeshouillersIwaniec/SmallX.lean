import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Main
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Identity
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SmallXCore
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.RemainderC
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.FourierKloosterman
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SmallXShift

/-!
# The small X bound (blueprint 3.22)

* `akerIdentity_rKl`: Cor. A.5 for the concrete remainder `rKl`, from `aker_mul_Zkl`.
* `sx_Rem_growth`: the linear growth bound for `RemR rKl` needed by `norm_Fstar_le`,
  from `norm_Rem_le'` and the large sieve `DISoft.conj1`.
* `Kfull_eq_shifted_Fstar`: assembly (2.1) for `F = Fstar M N a b rKl`, from
  `Kfull_eq_shifted_abstract`.
* `smallX_bound_proved`: `SmallXBoundStatement` of `Main`, via `smallX_core_eps` with
  `u t = Uv M a s_t`, `v t = Hp N b (conj s_t)`, `D t = Diag s_t`, `E t = Rem s_t`,
  `κ = η = ε/2` and `δ = deltaX ε X`.
-/

namespace DISoft.SR

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

/-! ## 1. The identity and the continuation of F -/

/-- Cor. A.5 for the concrete remainder `rKl`. -/
theorem akerIdentity_rKl : AkerIdentity rKl := by
  intro m n hm hn s hs
  exact aker_mul_Zkl hm hn hs

theorem sx_one_le_MN {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) : (1 : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
  have h : 1 ≤ M * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact_mod_cast h

/-- Linear growth of the remainder sum on `1/2 + δ ≤ Re s ≤ 3/2` (in fact bounded). -/
theorem sx_Rem_growth (M N : ℕ) (a b : ℕ → ℂ) (hM : 1 ≤ M) (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ CR : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 →
      ‖RemR M N a b rKl s‖ ≤ CR * (1 + |s.im|) := by
  obtain ⟨C, hC, hR⟩ := norm_Rem_le' DISoft.conj1
  have hla := idt_l2n_nonneg M a
  have hlb := idt_l2n_nonneg N b
  have hMN := sx_one_le_MN hM hN
  have hC4 : 0 ≤ C * (1/4 : ℝ) ^ (-2 : ℝ) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C * (1/4 : ℝ) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + 1 + 1/4 : ℝ) *
    l2n M a * l2n N b, fun s h1 h2 => ?_⟩
  have hs : s = 1/2 + ((s.re - 1/2 : ℝ) : ℂ) + (s.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hb := hR (s.re - 1/2) (1/4) s.im M N a b (by linarith) (by linarith) (by norm_num) le_rfl
    hM hN
  rw [← hs] at hb
  rw [RemR_rKl]
  have hexp : ((M * N : ℕ) : ℝ) ^ (1/2 + (s.re - 1/2) + 1/4) ≤
      ((M * N : ℕ) : ℝ) ^ (1/2 + 1 + 1/4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hMN (by linarith)
  have hK0 : 0 ≤ C * (1/4 : ℝ) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + 1 + 1/4 : ℝ) *
      l2n M a * l2n N b :=
    mul_nonneg (mul_nonneg (mul_nonneg hC4 (Real.rpow_nonneg (by linarith) _)) hla) hlb
  calc ‖Rem M N a b s‖
      ≤ C * (1/4 : ℝ) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + (s.re - 1/2) + 1/4) *
          l2n M a * l2n N b := hb
    _ ≤ C * (1/4 : ℝ) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + 1 + 1/4 : ℝ) *
          l2n M a * l2n N b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp hC4) hla) hlb
    _ ≤ C * (1/4 : ℝ) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + 1 + 1/4 : ℝ) *
          l2n M a * l2n N b * (1 + |s.im|) :=
        le_mul_of_one_le_right hK0 (by linarith [abs_nonneg s.im])

/-- Assembly (2.1) for `F = Fstar M N a b rKl`. -/
theorem Kfull_eq_shifted_Fstar {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {X : ℝ} {φ : ℝ → ℝ}
    {M N : ℕ} (a b : ℕ → ℂ) (hM : 1 ≤ M) (hN : 1 ≤ N) (hX : 0 < X) (hφ : ContDiff ℝ 4 φ)
    (hsupp : Function.support φ ⊆ Set.Icc (X / 2) (2 * X))
    (hder : ∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) :
    Kfull X φ M N a b = (1 / Real.pi) * ∫ t : ℝ,
      Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I)
        * Fstar M N a b rKl (1/2 + δ + t * Complex.I) :=
  Kfull_eq_shifted_abstract hδ hδ1 a b (Fstar M N a b rKl) hX hφ hsupp hder
    (fun _ hs => (Fser_eq_Fstar M N a b akerIdentity_rKl hs).symm)
    (differentiableOn_Fstar_rKl M N a b)
    (norm_Fstar_le M N a b rKl hδ (sx_Rem_growth M N a b hM hN hδ))

/-! ## 2. Auxiliary bounds -/

/-- Cauchy-Schwarz for the diagonal coefficient. -/
theorem sx_norm_diag_sum_le (M N : ℕ) (a b : ℕ → ℂ) :
    ‖∑ n ∈ Finset.Icc 1 (min M N), a n * b n‖ ≤ l2n M a * l2n N b := by
  have h1 : ‖∑ n ∈ Finset.Icc 1 (min M N), a n * b n‖ ≤
      ∑ n ∈ Finset.Icc 1 (min M N), ‖a n‖ * ‖b n‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun n _ => norm_mul _ _)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (min M N)) (fun n => ‖a n‖)
    (fun n => ‖b n‖)
  have hSa : ∑ n ∈ Finset.Icc 1 (min M N), ‖a n‖ ^ 2 ≤ ∑ n ∈ Finset.Icc 1 M, ‖a n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (min_le_left _ _))
      (fun _ _ _ => sq_nonneg _)
  have hSb : ∑ n ∈ Finset.Icc 1 (min M N), ‖b n‖ ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (min_le_right _ _))
      (fun _ _ _ => sq_nonneg _)
  have h3 : (∑ n ∈ Finset.Icc 1 (min M N), ‖a n‖ * ‖b n‖) ^ 2 ≤ (l2n M a * l2n N b) ^ 2 := by
    rw [mul_pow, idt_l2n_sq, idt_l2n_sq]
    exact h2.trans (mul_le_mul hSa hSb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero
    (mul_nonneg (idt_l2n_nonneg M a) (idt_l2n_nonneg N b)) h3)

theorem sx_sqrt_mul_rpow {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (κ : ℝ) :
    Real.sqrt (c * x ^ (1 + κ)) = Real.sqrt c * x ^ ((1 + κ) / 2) := by
  rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (x ^ (1 + κ)), ← Real.rpow_mul hx,
    show (1 + κ) * (1 / 2 : ℝ) = (1 + κ) / 2 by ring]

theorem sx_W_mul_W {κ : ℝ} (hκ : 0 < κ) (M N : ℕ) (a b : ℕ → ℂ) :
    (Real.sqrt ((4608000 / κ) * (M : ℝ) ^ (1 + κ)) * l2n M a) *
      (Real.sqrt ((4608000 / κ) * (N : ℝ) ^ (1 + κ)) * l2n N b)
      = (4608000 / κ) * ((M * N : ℕ) : ℝ) ^ ((1 + κ) / 2) * (l2n M a * l2n N b) := by
  have hc : (0 : ℝ) ≤ 4608000 / κ := by positivity
  rw [sx_sqrt_mul_rpow hc (Nat.cast_nonneg M), sx_sqrt_mul_rpow hc (Nat.cast_nonneg N),
    Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg N)]
  have hs : Real.sqrt (4608000 / κ) * Real.sqrt (4608000 / κ) = 4608000 / κ :=
    Real.mul_self_sqrt hc
  calc _ = (Real.sqrt (4608000 / κ) * Real.sqrt (4608000 / κ)) *
        ((M : ℝ) ^ ((1 + κ) / 2) * (N : ℝ) ^ ((1 + κ) / 2)) * (l2n M a * l2n N b) := by ring
    _ = _ := by rw [hs]

/-- The final real arithmetic. -/
theorem sx_final_arith {C0 CR ε L P P1 P2 e2 e2' W la lb : ℝ} (hC0 : 0 < C0) (hCR : 0 < CR)
    (hε : 0 < ε) (hε2 : ε ≤ 1/2) (he2 : e2 = (ε ^ 2)⁻¹) (he2' : e2' = 4 * e2) (hL : 1 ≤ L)
    (hP : 1 ≤ P) (hP1 : P1 ≤ P) (hP2 : P2 ≤ P) (hla : 0 ≤ la) (hlb : 0 ≤ lb)
    (hW : W = (4608000 / (ε / 2)) * P1 * (la * lb)) :
    C0 * (1 / ε * L * (W + W + W) + 24 * (la * lb) + CR * e2' * P2 * la * lb)
      ≤ C0 * (27648000 + 24 + 4 * CR) * e2 * L * P * la * lb := by
  have hab : 0 ≤ la * lb := mul_nonneg hla hlb
  have hεsq : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hE : 1 ≤ e2 := by
    rw [he2]
    have hp : 0 < ε ^ 2 := by positivity
    rw [le_inv_comm₀ one_pos hp, inv_one]
    linarith
  have hELP : 1 ≤ e2 * L * P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hE hL) hP
  have hEL0 : 0 ≤ e2 * L := by nlinarith
  have t1 : 1 / ε * L * (W + W + W) = 27648000 * (e2 * L * P1 * (la * lb)) := by
    rw [hW, he2]
    field_simp
    ring
  have t1' : e2 * L * P1 * (la * lb) ≤ e2 * L * P * (la * lb) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP1 hEL0) hab
  have t2 : la * lb ≤ e2 * L * P * (la * lb) := le_mul_of_one_le_left hab hELP
  have hP2' : P2 ≤ L * P := hP2.trans (le_mul_of_one_le_left (by linarith) hL)
  have t3 : CR * e2' * P2 * la * lb ≤ 4 * CR * (e2 * L * P * (la * lb)) := by
    have h4 : 0 ≤ 4 * CR * e2 := by nlinarith
    calc CR * e2' * P2 * la * lb = (4 * CR * e2) * P2 * (la * lb) := by rw [he2']; ring
      _ ≤ (4 * CR * e2) * (L * P) * (la * lb) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2' h4) hab
      _ = 4 * CR * (e2 * L * P * (la * lb)) := by ring
  rw [t1]
  calc C0 * (27648000 * (e2 * L * P1 * (la * lb)) + 24 * (la * lb) + CR * e2' * P2 * la * lb)
      ≤ C0 * (27648000 * (e2 * L * P * (la * lb)) + 24 * (e2 * L * P * (la * lb)) +
          4 * CR * (e2 * L * P * (la * lb))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC0.le
    _ = C0 * (27648000 + 24 + 4 * CR) * e2 * L * P * la * lb := by ring

/-! ## 3. The small X bound -/

/-- **Blueprint 3.22**: the small X half of conjunct 4. -/
theorem smallX_bound_proved : SmallXBoundStatement := by
  obtain ⟨C0, hC0, hcore⟩ := smallX_core_eps
  obtain ⟨CR, hCR, hRem⟩ := norm_Rem_le' DISoft.conj1
  refine ⟨C0 * (27648000 + 24 + 4 * CR), mul_pos hC0 (by linarith), ?_⟩
  intro ε X φ M N a b hε hε2 hX hX1 hM hN hφ hsupp hder
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = deltaX ε X := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact deltaX_pos hε X
  have hδε : δ ≤ ε / 2 := by rw [hδ]; exact min_le_left _ _
  have hδ1 : δ ≤ 1 := by linarith
  have hκ0 : 0 < ε / 2 := by positivity
  have hκ1 : ε / 2 ≤ 1 / 2 := by linarith
  have hla0 := idt_l2n_nonneg M a
  have hlb0 := idt_l2n_nonneg N b
  have hMN := sx_one_le_MN hM hN
  -- the vectors
  have hu : Continuous fun t : ℝ => Uv M a ((1 / 2 : ℂ) + δ + t * Complex.I) :=
    (differentiableOn_Uv M a).continuousOn.comp_continuous (continuous_sLine δ)
      (fun t => by
        show 0 < ((1 / 2 : ℂ) + δ + t * Complex.I).re
        rw [sLine_re]; linarith)
  have hv : Continuous fun t : ℝ => Hp N b (conj ((1 / 2 : ℂ) + δ + t * Complex.I)) :=
    (differentiableOn_Hp N b).continuousOn.comp_continuous
      (Complex.continuous_conj.comp (continuous_sLine δ))
      (fun t => by
        show -1 < (conj ((1 / 2 : ℂ) + δ + t * Complex.I)).re
        rw [Complex.conj_re, sLine_re]; linarith)
  have hU : ∀ t : ℝ, ‖Uv M a ((1 / 2 : ℂ) + δ + t * Complex.I)‖ ≤
      Real.sqrt ((4608000 / (ε / 2)) * (M : ℝ) ^ (1 + ε / 2)) * l2n M a := by
    intro t
    have hre := sLine_re δ t
    refine (norm_Uv_le' M a hκ0 hκ1 (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hla0
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hκ0.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hV : ∀ t : ℝ, ‖Hp N b (conj ((1 / 2 : ℂ) + δ + t * Complex.I))‖ ≤
      Real.sqrt ((4608000 / (ε / 2)) * (N : ℝ) ^ (1 + ε / 2)) * l2n N b := by
    intro t
    have hre : (conj ((1 / 2 : ℂ) + δ + t * Complex.I)).re = 1 / 2 + δ := by
      rw [Complex.conj_re, sLine_re]
    refine (norm_Hp_le' N b hκ0 hκ1 (by rw [hre]; linarith) (by rw [hre]; linarith)).trans ?_
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hlb0
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hκ0.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hU' : ∀ t : ℝ, |t| ≤ 1 → ‖Uv M a ((1 / 2 : ℂ) + δ + t * Complex.I) -
      Uv M a ((1 / 2 : ℂ) + δ + ((0 : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt ((4608000 / (ε / 2)) * (M : ℝ) ^ (1 + ε / 2)) * l2n M a * |t| := by
    intro t _
    have e0 : (1 / 2 : ℂ) + δ + ((0 : ℝ) : ℂ) * Complex.I = 1 / 2 + δ := by simp
    rw [e0]
    have h := norm_Udiff_le M a hκ0 hκ1 hδ0.le (by linarith) t
    have hsq : (Real.sqrt ((4608000 / (ε / 2)) * (M : ℝ) ^ (1 + ε / 2)) * l2n M a * |t|) ^ 2 =
        (4608000 / (ε / 2)) * t ^ 2 * (M : ℝ) ^ (1 + ε / 2) * l2n M a ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hla0) (abs_nonneg t)) (h.trans hsq.ge)
  have hV' : ∀ t : ℝ, |t| ≤ 1 → ‖Hp N b (conj ((1 / 2 : ℂ) + δ + t * Complex.I)) -
      Hp N b (conj ((1 / 2 : ℂ) + δ + ((0 : ℝ) : ℂ) * Complex.I))‖ ≤
      Real.sqrt ((4608000 / (ε / 2)) * (N : ℝ) ^ (1 + ε / 2)) * l2n N b * |t| := by
    intro t _
    have e0 : conj ((1 / 2 : ℂ) + δ + ((0 : ℝ) : ℂ) * Complex.I) = 1 / 2 + δ := by
      apply Complex.ext <;> simp
    rw [e0]
    have h := norm_Hdiff_le N b hκ0 hκ1 (by linarith : (-1 : ℝ) ≤ δ) hδ1 t
    have hsq : (Real.sqrt ((4608000 / (ε / 2)) * (N : ℝ) ^ (1 + ε / 2)) * l2n N b * |t|) ^ 2 =
        (4608000 / (ε / 2)) * t ^ 2 * (N : ℝ) ^ (1 + ε / 2) * l2n N b ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      ring
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hlb0) (abs_nonneg t)) (h.trans hsq.ge)
  -- diagonal and remainder
  have hDc : Continuous fun t : ℝ => Diag M N a b ((1 / 2 : ℂ) + δ + t * Complex.I) :=
    continuous_diag_line hδ0.le _
  have hD : ∀ t : ℝ, ‖Diag M N a b ((1 / 2 : ℂ) + δ + t * Complex.I)‖ ≤
      24 * (l2n M a * l2n N b) := by
    intro t
    unfold Diag
    exact (norm_diag_line_le hδ0.le hδ1 _ t).trans
      (mul_le_mul_of_nonneg_left (sx_norm_diag_sum_le M N a b) (by norm_num))
  have hEc : Continuous fun t : ℝ => Rem M N a b ((1 / 2 : ℂ) + δ + t * Complex.I) :=
    (differentiableOn_Rem M N a b).continuousOn.comp_continuous (continuous_sLine δ)
      (fun t => by
        show 1 / 2 < ((1 / 2 : ℂ) + δ + t * Complex.I).re
        rw [sLine_re]; linarith)
  have hE : ∀ t : ℝ, ‖Rem M N a b ((1 / 2 : ℂ) + δ + t * Complex.I)‖ ≤
      CR * (ε / 2) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1 / 2 + δ + ε / 2) * l2n M a * l2n N b :=
    fun t => hRem δ (ε / 2) t M N a b hδ0 hδ1 hκ0 (by linarith) hM hN
  -- the core estimate
  have key := hcore ε X φ (fun t : ℝ => Uv M a ((1 / 2 : ℂ) + δ + t * Complex.I))
    (fun t : ℝ => Hp N b (conj ((1 / 2 : ℂ) + δ + t * Complex.I)))
    (fun t : ℝ => Diag M N a b ((1 / 2 : ℂ) + δ + t * Complex.I))
    (fun t : ℝ => Rem M N a b ((1 / 2 : ℂ) + δ + t * Complex.I))
    (Real.sqrt ((4608000 / (ε / 2)) * (M : ℝ) ^ (1 + ε / 2)) * l2n M a)
    (Real.sqrt ((4608000 / (ε / 2)) * (N : ℝ) ^ (1 + ε / 2)) * l2n N b)
    (Real.sqrt ((4608000 / (ε / 2)) * (M : ℝ) ^ (1 + ε / 2)) * l2n M a)
    (Real.sqrt ((4608000 / (ε / 2)) * (N : ℝ) ^ (1 + ε / 2)) * l2n N b)
    (24 * (l2n M a * l2n N b))
    (CR * (ε / 2) ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1 / 2 + δ + ε / 2) * l2n M a * l2n N b)
    hε (by linarith) hX hφ hsupp hder hu hv hU hV hU' hV' hDc hD hEc hE
  rw [← hδ] at key
  -- the contour shift
  have hK : Kfull X φ M N a b = (1 / Real.pi : ℂ) * ∫ t : ℝ,
      Phi X φ (2 * δ + 2 * t * Complex.I) *
        ((4 * Real.pi / X : ℝ) : ℂ) ^ ((2 * δ : ℂ) + 2 * t * Complex.I) *
        ((DISoft.A ((1 / 2 : ℂ) + δ + t * Complex.I))⁻¹ *
          (4 * Real.pi * ((1 / 2 : ℂ) + δ + t * Complex.I) *
            ⟪Hp N b (conj ((1 / 2 : ℂ) + δ + t * Complex.I)),
              res Tc (lam ((1 / 2 : ℂ) + δ + t * Complex.I))
                (Uv M a ((1 / 2 : ℂ) + δ + t * Complex.I))⟫_ℂ -
            Diag M N a b ((1 / 2 : ℂ) + δ + t * Complex.I) -
            Rem M N a b ((1 / 2 : ℂ) + δ + t * Complex.I))) :=
    Kfull_eq_shifted_Fstar hδ0 hδ1 a b hM hN hX hφ hsupp hder
  rw [hK]
  refine key.trans ?_
  -- arithmetic
  have he2 : ε ^ (-2 : ℝ) = (ε ^ 2)⁻¹ := by rw [Real.rpow_neg hε.le, Real.rpow_two]
  have he2' : (ε / 2) ^ (-2 : ℝ) = 4 * ε ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hκ0.le, he2, Real.rpow_two]
    field_simp
    ring
  have hP : 1 ≤ ((M * N : ℕ) : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hMN (by linarith)
  have hP1 : ((M * N : ℕ) : ℝ) ^ ((1 + ε / 2) / 2) ≤ ((M * N : ℕ) : ℝ) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hMN (by linarith)
  have hP2 : ((M * N : ℕ) : ℝ) ^ (1 / 2 + δ + ε / 2) ≤ ((M * N : ℕ) : ℝ) ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hMN (by linarith)
  exact sx_final_arith hC0 hCR hε hε2 he2 he2' (by linarith [abs_nonneg (Real.log X)]) hP hP1 hP2
    hla0 hlb0 (sx_W_mul_W hκ0 M N a b)

end DISoft.SR
