import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.InterpAux4

/-!
Family INTERPOLATION: paper Section 3.6, proof of Lemma 3.1. From Hypothesis 1.1 (numerators on
the critical line) to numerators on the circles `|u| = |v| = η/8` around `s`, `t` and around
`1 - t`, `1 - s`. The interpolation is done one variable at a time (first `a` with `b` on the
critical line, then `b`), which needs only one-variable complex analysis and exactly the
one-variable continuation `Mcont` that Hypothesis 1.1 speaks about. Library tool:
`SquareStrip.polynomial_three_lines` (file `GouSquareTwistedReciprocalRatios/StripInterpolation`).
-/

namespace GouB2

open Complex.HadamardThreeLines

/-- Holomorphy of the error `Fq = R_q - M_q` in each numerator variable on the strips of width
`1/8` on either side of the critical line, with continuity up to the boundary (first lines of
the proof of Lemma 3.1). Proof: `L(·,χ)` is entire; under RH `invZeta` is holomorphic on
`Re > 1/2`; the Euler product `Aq` converges locally uniformly; at the only singular point
`a = 1 - b` (on the boundary line, `b` on the critical line) the limit exists by the verified
module `GouDirichletRemovableMainTerm`, which is where the height restriction comes from. -/
theorem Fq_diffContOnCl (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 16) (q : ℕ) [NeZero q]
    (hq : 1 < q) (s t : ℂ) (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) :
    (∀ b : ℂ, b.re = 1 / 2 →
        max |b.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) →
        DiffContOnCl ℂ (fun a => Fq q a b s t) (verticalStrip (1 / 2) (5 / 8)) ∧
        DiffContOnCl ℂ (fun a => Fq q a b s t) (verticalStrip (3 / 8) (1 / 2))) ∧
    (∀ a : ℂ, 1 / 2 < a.re → a.re ≤ 5 / 8 →
        DiffContOnCl ℂ (fun b => Fq q a b s t) (verticalStrip (1 / 2) (5 / 8))) ∧
    (∀ a : ℂ, 3 / 8 ≤ a.re → a.re < 1 / 2 →
        DiffContOnCl ℂ (fun b => Fq q a b s t) (verticalStrip (3 / 8) (1 / 2))) := by
  refine ⟨fun b hb hh => ?_, fun a ha1 ha2 => ?_, fun a ha1 ha2 => ?_⟩
  · have hM := interp_Mcont_differentiableOn hGRH η hη hη' q hq hb hs ht hh
    have hF : DifferentiableOn ℂ (fun a => Fq q a b s t)
        {a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} :=
      (interp_Rsum_differentiable_a q hq b s t).differentiableOn.sub hM
    constructor
    · refine (hF.mono ?_).diffContOnCl
      intro z hz
      have h := interp_closure_strip (by norm_num) hz
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · refine (hF.mono ?_).diffContOnCl
      intro z hz
      have h := interp_closure_strip (by norm_num) hz
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · refine DifferentiableOn.diffContOnCl (fun b hb => ?_)
    have h := interp_closure_strip (by norm_num) hb
    have hab : a + b ≠ 1 := by
      intro h1
      have h2 := congrArg Complex.re h1
      rw [Complex.add_re, Complex.one_re] at h2
      linarith [h.1]
    exact (((interp_Rsum_differentiable_b q hq a s t) b).sub
      (interp_Mcont_differentiableAt_b hGRH q hab (by linarith) (by linarith)
        (by linarith [h.1]) (by linarith [h.2]) (by rw [hs]; linarith)
        (by rw [ht]; linarith))).differentiableWithinAt
  · refine DifferentiableOn.diffContOnCl (fun b hb => ?_)
    have h := interp_closure_strip (by norm_num) hb
    have hab : a + b ≠ 1 := by
      intro h1
      have h2 := congrArg Complex.re h1
      rw [Complex.add_re, Complex.one_re] at h2
      linarith [h.2]
    exact (((interp_Rsum_differentiable_b q hq a s t) b).sub
      (interp_Mcont_differentiableAt_b hGRH q hab (by linarith) (by linarith)
        (by linarith [h.1]) (by linarith [h.2]) (by rw [hs]; linarith)
        (by rw [ht]; linarith))).differentiableWithinAt

/-- Polynomial bound for the two main terms away from the diagonal `a + b = 1` (main-term half of
(3.25)); the exponent `K` of `q` does not depend on `η`. Proof: `zeta_poly_bound`,
`inv_LFunction_bound` for `q = 1` (reciprocal zeta on `Re ≥ 13/16`), Stirling for `Xqe`, absolute
convergence of `Aq`, and `2^ω(q) ≤ q` for the finite Euler factors. -/
theorem rawH_poly_bound (hGRH : GRH) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → η < 1 / 16 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        η / 2 ≤ ‖a + b - 1‖ →
        ((b.re = 1 / 2 ∧ 5 / 16 ≤ a.re ∧ a.re ≤ 11 / 16) ∨
          (1 / 2 ≤ a.re ∧ a.re ≤ 5 / 8 ∧ 1 / 2 ≤ b.re ∧ b.re ≤ 5 / 8) ∨
          (3 / 8 ≤ a.re ∧ a.re ≤ 1 / 2 ∧ 3 / 8 ≤ b.re ∧ b.re ≤ 1 / 2)) →
        ‖rawH q a b s t‖ ≤ C * (q : ℝ) ^ K * (1 + |a.im| + |b.im| + |s.im| + |t.im|) ^ D := by
  obtain ⟨Cz, hCz, hZ⟩ := interp_ZqH_bound hGRH
  obtain ⟨Ch, hCh, hHq⟩ := interp_Hq_bound
  refine ⟨9, by norm_num, fun η hη hη' => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Cz * (7 / (η / 2)) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  refine ⟨A * 64 * (1 + Ch), by positivity, 8, by norm_num, ?_⟩
  intro q _ hq a b s t hs ht hab hreg
  have hq1 : 1 ≤ q := hq.le
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = 1 + |a.im| + |b.im| + |s.im| + |t.im| := ⟨_, rfl⟩
  rw [← hHh]
  have hna := abs_nonneg a.im
  have hnb := abs_nonneg b.im
  have hns := abs_nonneg s.im
  have hnt := abs_nonneg t.im
  have hH1 : 1 ≤ Hh := by rw [hHh]; linarith
  obtain ⟨ha1, ha2, hb1, hb2⟩ :
      5 / 16 ≤ a.re ∧ a.re ≤ 11 / 16 ∧ 5 / 16 ≤ b.re ∧ b.re ≤ 11 / 16 := by
    rcases hreg with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hδ : 0 < η / 2 := by linarith
  have hδ1 : η / 2 ≤ 1 := by linarith
  have hst : η / 2 ≤ ‖s + t - 1‖ := by
    have h := Complex.re_le_norm (s + t - 1)
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h
    rw [hs, ht] at h
    linarith
  have hab' : η / 2 ≤ ‖(1 - b) + (1 - a) - 1‖ := by
    have e : (1 - b) + (1 - a) - 1 = -(a + b - 1) := by ring
    rw [e, norm_neg]
    exact hab
  have p_ab : |a.im| + |b.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_ba : |b.im| + |a.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_st : |s.im| + |t.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_at : |a.im| + |t.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_bs : |b.im| + |s.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_bt : |b.im| + |t.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have p_as : |a.im| + |s.im| + 1 ≤ Hh := by rw [hHh]; linarith
  have hZ1 := hZ (η / 2) hδ hδ1 q hq1 a b s t (2 * Hh) hab hst
    (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re, hs, ht]; linarith)
    (by rw [Complex.add_re, ht]; linarith) (by rw [Complex.add_re, hs]; linarith)
    (by rw [Complex.add_im]; exact (interp_im_bound _ _ _ p_ab).1)
    (by rw [Complex.add_im]; exact (interp_im_bound _ _ _ p_st).1)
    (by rw [Complex.add_im]; exact (interp_im_bound _ _ _ p_at).1)
    (by rw [Complex.add_im]; exact (interp_im_bound _ _ _ p_bs).1)
  have hZ2 := hZ (η / 2) hδ hδ1 q hq1 (1 - b) (1 - a) s t (2 * Hh) hab' hst
    (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
    (by rw [Complex.add_re, hs, ht]; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; rw [ht]; linarith)
    (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; rw [hs]; linarith)
    (by simp only [Complex.add_im, Complex.sub_im, Complex.one_im]
        exact (interp_im_bound _ _ _ p_ba).2.2)
    (by rw [Complex.add_im]; exact (interp_im_bound _ _ _ p_st).1)
    (by simp only [Complex.add_im, Complex.sub_im, Complex.one_im]
        exact (interp_im_bound _ _ _ p_bt).2.1)
    (by simp only [Complex.add_im, Complex.sub_im, Complex.one_im]
        exact (interp_im_bound _ _ _ p_as).2.1)
  rw [← hA] at hZ1 hZ2
  have hab2 : (1 + |a.im|) * (1 + |b.im|) ≤ Hh ^ 2 := by
    calc (1 + |a.im|) * (1 + |b.im|) ≤ Hh * Hh :=
          mul_le_mul (by rw [hHh]; linarith) (by rw [hHh]; linarith) (by linarith)
            (by linarith)
      _ = Hh ^ 2 := by ring
  have hHb : ‖Hq q a b‖ ≤ Ch * (q : ℝ) ^ 3 * Hh ^ 2 :=
    (hHq q a b ha1 ha2 hb1 hb2).trans (mul_le_mul_of_nonneg_left hab2 (by positivity))
  have hcard := interp_card_prim_le q
  have e9 : (q : ℝ) ^ (9 : ℝ) = (q : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have e8 : Hh ^ (8 : ℝ) = Hh ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  rw [e9, e8]
  have hH0 : 0 < Hh := by linarith
  have m1 : (q : ℝ) ^ 7 * Hh ^ 6 ≤ (q : ℝ) ^ 9 * Hh ^ 8 :=
    mul_le_mul (pow_le_pow_right₀ hqr (by norm_num)) (pow_le_pow_right₀ hH1 (by norm_num))
      (by positivity) (by positivity)
  unfold rawH
  calc ‖((prim q).card : ℂ) * ZqH q a b s t + Hq q a b * ZqH q (1 - b) (1 - a) s t‖
      ≤ ‖((prim q).card : ℂ)‖ * ‖ZqH q a b s t‖ + ‖Hq q a b‖ * ‖ZqH q (1 - b) (1 - a) s t‖ := by
        rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (q : ℝ) * (A * (q : ℝ) ^ 6 * (2 * Hh) ^ 6) +
          (Ch * (q : ℝ) ^ 3 * Hh ^ 2) * (A * (q : ℝ) ^ 6 * (2 * Hh) ^ 6) := by
        rw [Complex.norm_natCast]; gcongr
    _ = 64 * A * ((q : ℝ) ^ 7 * Hh ^ 6) + 64 * A * Ch * ((q : ℝ) ^ 9 * Hh ^ 8) := by ring
    _ ≤ 64 * A * ((q : ℝ) ^ 9 * Hh ^ 8) + 64 * A * Ch * ((q : ℝ) ^ 9 * Hh ^ 8) := by
        have h := mul_le_mul_of_nonneg_left m1 (show (0 : ℝ) ≤ 64 * A by positivity)
        linarith
    _ = A * 64 * (1 + Ch) * (q : ℝ) ^ 9 * Hh ^ 8 := by ring

/-- Paper (3.25): polynomial bound for the error `Fq` on the regions used by the interpolation,
with an exponent `K` of `q` independent of `η`. Proof: ratio part from `LFunction_poly_bound` and
`inv_LFunction_bound` (with `ε = 1`); main part from `rawH_poly_bound`, and near `a + b = 1` from
the maximum principle on the circle `|a - (1 - b)| = η/2` (removable singularity as in
`Fq_diffContOnCl`). -/
theorem Fq_poly_bound (hGRH : GRH) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → η < 1 / 16 → ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
      ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, s.re = 1 / 2 + η → t.re = 1 / 2 + η →
        ((b.re = 1 / 2 ∧ 3 / 8 ≤ a.re ∧ a.re ≤ 5 / 8 ∧
            max |b.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))) ∨
          (1 / 2 + 7 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 + 9 * η / 8 ∧ 1 / 2 ≤ b.re ∧ b.re ≤ 5 / 8) ∨
          (1 / 2 - 9 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 - 7 * η / 8 ∧ 3 / 8 ≤ b.re ∧ b.re ≤ 1 / 2)) →
        ‖Fq q a b s t‖ ≤ C * (q : ℝ) ^ K * (1 + |a.im| + |b.im| + |s.im| + |t.im|) ^ D := by
  obtain ⟨K0, hK0, hraw⟩ := rawH_poly_bound hGRH
  refine ⟨K0 + 5, by linarith, fun η hη hη' => ?_⟩
  obtain ⟨C0, hC0, D0, hD0, hrawb⟩ := hraw η hη hη'
  obtain ⟨Cr, hCr, hRs⟩ := interp_Rsum_bound hGRH η hη
  have h2D : 0 < (2 : ℝ) ^ D0 := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C0 * 2 ^ D0 + 16 * Cr, by positivity, D0 + 4, by linarith, ?_⟩
  intro q _ hq a b s t hs ht hreg
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨Hh, hHh⟩ : ∃ Hh : ℝ, Hh = 1 + |a.im| + |b.im| + |s.im| + |t.im| := ⟨_, rfl⟩
  rw [← hHh]
  have hna := abs_nonneg a.im
  have hnb := abs_nonneg b.im
  have hns := abs_nonneg s.im
  have hnt := abs_nonneg t.im
  have hH1 : 1 ≤ Hh := by rw [hHh]; linarith
  have hH0 : 0 < Hh := by linarith
  have hab14 : 1 / 4 ≤ a.re ∧ 1 / 4 ≤ b.re := by
    rcases hreg with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      constructor <;> linarith
  have eq5 : (q : ℝ) ^ (5 : ℕ) ≤ (q : ℝ) ^ (K0 + 5) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hqr (by push_cast; linarith)
  have eH4 : Hh ^ (4 : ℕ) ≤ Hh ^ (D0 + 4) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hH1 (by push_cast; linarith)
  have eqK : (q : ℝ) ^ K0 ≤ (q : ℝ) ^ (K0 + 5) :=
    Real.rpow_le_rpow_of_exponent_le hqr (by linarith)
  have eHD : Hh ^ D0 ≤ Hh ^ (D0 + 4) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  have hqK5 : 0 < (q : ℝ) ^ (K0 + 5) := Real.rpow_pos_of_pos hq0 _
  have hHD4 : 0 < Hh ^ (D0 + 4) := Real.rpow_pos_of_pos hH0 _
  have hqK0 : 0 < (q : ℝ) ^ K0 := Real.rpow_pos_of_pos hq0 _
  have hHD0 : 0 < Hh ^ D0 := Real.rpow_pos_of_pos hH0 _
  have hX0 : 0 ≤ (q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4) := (mul_pos hqK5 hHD4).le
  have hR : ‖Rsum q a b s t‖ ≤ 16 * Cr * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := by
    have h := hRs q hq a b s t hab14.1 hab14.2 hs.ge ht.ge
    have h1 : (2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|)) ≤
        (2 * Hh) * (2 * Hh) * ((2 * Hh) * (2 * Hh)) := by
      have ha : 2 + |a.im| ≤ 2 * Hh := by rw [hHh]; linarith
      have hb : 2 + |b.im| ≤ 2 * Hh := by rw [hHh]; linarith
      have hs' : 2 + |s.im| ≤ 2 * Hh := by rw [hHh]; linarith
      have ht' : 2 + |t.im| ≤ 2 * Hh := by rw [hHh]; linarith
      gcongr
    calc ‖Rsum q a b s t‖ ≤ Cr * (q : ℝ) ^ 5 *
          ((2 + |a.im|) * (2 + |b.im|) * ((2 + |s.im|) * (2 + |t.im|))) := h
      _ ≤ Cr * (q : ℝ) ^ 5 * ((2 * Hh) * (2 * Hh) * ((2 * Hh) * (2 * Hh))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * Cr * ((q : ℝ) ^ 5 * Hh ^ 4) := by ring
      _ ≤ 16 * Cr * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul eq5 eH4 (by positivity) hqK5.le)
            (by positivity)
  have hstep : C0 * 2 ^ D0 * ((q : ℝ) ^ K0 * Hh ^ D0) ≤
      C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul eqK eHD hHD0.le hqK5.le) (by positivity)
  have hfar : η / 2 ≤ ‖a + b - 1‖ →
      ‖Mcont q a b s t‖ ≤ C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := by
    intro hab
    have hne : a + b ≠ 1 := by
      intro h
      rw [h, sub_self, norm_zero] at hab
      linarith
    rw [interp_Mcont_of_ne q hne]
    have hreg' : (b.re = 1 / 2 ∧ 5 / 16 ≤ a.re ∧ a.re ≤ 11 / 16) ∨
        (1 / 2 ≤ a.re ∧ a.re ≤ 5 / 8 ∧ 1 / 2 ≤ b.re ∧ b.re ≤ 5 / 8) ∨
        (3 / 8 ≤ a.re ∧ a.re ≤ 1 / 2 ∧ 3 / 8 ≤ b.re ∧ b.re ≤ 1 / 2) := by
      rcases hreg with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
      · exact Or.inl ⟨h1, by linarith, by linarith⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith, h3, h4⟩)
      · exact Or.inr (Or.inr ⟨by linarith, by linarith, h3, h4⟩)
    have h := hrawb q hq a b s t hs ht hab hreg'
    rw [← hHh] at h
    have h2 : (1 : ℝ) ≤ 2 ^ D0 := Real.one_le_rpow (by norm_num) hD0
    have h3 : 0 ≤ C0 * ((q : ℝ) ^ K0 * Hh ^ D0) := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    calc ‖rawH q a b s t‖ ≤ C0 * (q : ℝ) ^ K0 * Hh ^ D0 := h
      _ ≤ C0 * 2 ^ D0 * ((q : ℝ) ^ K0 * Hh ^ D0) := by linarith
      _ ≤ C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := hstep
  have hM : ‖Mcont q a b s t‖ ≤ C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := by
    rcases hreg with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · rcases le_or_gt (η / 2) ‖a + b - 1‖ with hab | hab
      · exact hfar hab
      · have h := interp_Mcont_near_bound hGRH η hη hη' C0 K0 D0 hC0 hD0 q hq hs ht h1 h4 hab
          (fun z hz hz1 hz2 => hrawb q hq z b s t hs ht hz (Or.inl ⟨h1, hz1, hz2⟩))
        rw [← hHh, Real.mul_rpow (by norm_num) hH0.le] at h
        calc ‖Mcont q a b s t‖ ≤ C0 * (q : ℝ) ^ K0 * (2 ^ D0 * Hh ^ D0) := h
          _ = C0 * 2 ^ D0 * ((q : ℝ) ^ K0 * Hh ^ D0) := by ring
          _ ≤ C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := hstep
    · apply hfar
      have h := Complex.re_le_norm (a + b - 1)
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h
      linarith
    · apply hfar
      have h := Complex.abs_re_le_norm (a + b - 1)
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h
      have h' := neg_abs_le (a.re + b.re - 1)
      linarith
  unfold Fq
  calc ‖Rsum q a b s t - Mcont q a b s t‖ ≤ ‖Rsum q a b s t‖ + ‖Mcont q a b s t‖ :=
        norm_sub_le _ _
    _ ≤ 16 * Cr * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) +
          C0 * 2 ^ D0 * ((q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4)) := add_le_add hR hM
    _ = (C0 * 2 ^ D0 + 16 * Cr) * (q : ℝ) ^ (K0 + 5) * Hh ^ (D0 + 4) := by ring

/-- First interpolation step (three lines in `a`, with `b` on the critical line): the bound of
Hypothesis 1.1 persists for `|Re a - 1/2| ≤ 9η/8` with an arbitrarily small loss in the exponent
once `η` is small (paper (3.26)). Proof: identify the `V` of the hypothesis with `Mcont` (uniqueness
of limits); apply `SquareStrip.polynomial_three_lines` to `ξ ↦ exp(ξ^2) Fq(a₀ ± ξ, b)` on
`0 ≤ Re ξ ≤ 1/8`, using `Fq_diffContOnCl`, the hypothesis for `|Im| ≤ 100 log 2q`, and `Fq_poly_bound`
with the Gaussian elsewhere; the loss is `9 η K`. -/
theorem ratios_halfline (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ a b s t : ℂ, s.re = 1 / 2 + η → t.re = 1 / 2 + η →
          |s.im| ≤ 10 * Real.log (2 * (q : ℝ)) → |t.im| ≤ 10 * Real.log (2 * (q : ℝ)) →
          b.re = 1 / 2 → |b.im| ≤ 90 * Real.log (2 * (q : ℝ)) →
          |a.re - 1 / 2| ≤ 9 * η / 8 → |a.im| ≤ 11 * Real.log (2 * (q : ℝ)) →
          ‖Fq q a b s t‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + |a.im| + |b.im| + |s.im| + |t.im|) ^ D := by
  intro ε hε
  obtain ⟨η₀, hη₀, B, hB, hrc⟩ := hRC
  obtain ⟨K, hK, hFp⟩ := Fq_poly_bound hGRH
  have hden : 0 < 2 * (9 * K + 1) := by linarith
  refine ⟨min (min η₀ (1 / 16)) (ε / (2 * (9 * K + 1))),
    lt_min (lt_min hη₀ (by norm_num)) (div_pos hε hden),
    (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  intro η hη hη1
  have hη0 : η < η₀ := lt_of_lt_of_le hη1 ((min_le_left _ _).trans (min_le_left _ _))
  have hη16 : η < 1 / 16 := lt_of_lt_of_le hη1 ((min_le_left _ _).trans (min_le_right _ _))
  have hηK : 9 * η * K ≤ ε / 2 := by
    have h1 : η < ε / (2 * (9 * K + 1)) := lt_of_lt_of_le hη1 (min_le_right _ _)
    rw [lt_div_iff₀ hden] at h1
    nlinarith
  obtain ⟨C1, hC1, hV⟩ := hrc η hη hη0 (ε / 2) (half_pos hε)
  obtain ⟨C2, hC2, D2, hD2, hpoly⟩ := hFp η hη hη16
  have hκ : 0 ≤ 1 - ω + ε / 2 := by linarith
  obtain ⟨C3, hC3, happ⟩ :=
    interp_apply K (1 - ω + ε / 2) C1 B C2 D2 hK hκ hC1.le hB hC2.le hD2
  refine ⟨C3, hC3, B + D2, by linarith, ?_⟩
  intro q _ hq a b s t hs ht hsi hti hb hbi har hai
  have hq1 : 1 ≤ q := hq.le
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hX0 : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = |a.im| + |b.im| + |s.im| + |t.im| := ⟨_, rfl⟩
  have hna := abs_nonneg a.im
  have hnb := abs_nonneg b.im
  have hns := abs_nonneg s.im
  have hnt := abs_nonneg t.im
  have hH0 : 0 ≤ H := by rw [hH]; linarith
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a.re - 1 / 2 = σ * |a.re - 1 / 2| := by
    rcases le_total 0 (a.re - 1 / 2) with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨hw0re, hw0im, hpt⟩ := interp_base_point a σ hsign
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℂ, w0 = ((1 / 2 : ℝ) : ℂ) + (a.im : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hw0] at hw0re hw0im hpt
  have hheights : max |b.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)) :=
    max_le (by linarith) (max_le (by linarith) (by linarith))
  have hdc := (Fq_diffContOnCl hGRH η hη hη16.le q hq s t hs ht).1 b hb hheights
  have hd : DiffContOnCl ℂ (fun ξ : ℂ => Fq q (w0 + (σ : ℂ) * ξ) b s t)
      (verticalStrip 0 (1 / 8)) := by
    rcases hσ with h | h
    · exact interp_strip_comp (fun z => Fq q z b s t) w0 hw0re σ (1 / 2) (5 / 8)
        (fun x h1 h2 => by rw [h]; constructor <;> linarith) hdc.1
    · exact interp_strip_comp (fun z => Fq q z b s t) w0 hw0re σ (3 / 8) (1 / 2)
        (fun x h1 h2 => by rw [h]; constructor <;> linarith) hdc.2
  have hqK : (0 : ℝ) ≤ (q : ℝ) ^ K := Real.rpow_nonneg (by linarith) _
  have hqκ : (0 : ℝ) ≤ (q : ℝ) ^ (1 - ω + ε / 2) := Real.rpow_nonneg (by linarith) _
  have hP : ∀ (w : ℂ) (x : ℝ), 0 ≤ x → x ≤ 1 / 8 → w.re = 1 / 2 + σ * x →
      ‖Fq q w b s t‖ ≤ C2 * (q : ℝ) ^ K * (1 + H + |w.im - w0.im|) ^ D2 := by
    intro w x hx0 hx1 hwre
    have hreg : 3 / 8 ≤ w.re ∧ w.re ≤ 5 / 8 := by
      rcases hσ with h | h <;> rw [h] at hwre <;> constructor <;> linarith
    have h := hpoly q hq w b s t hs ht (Or.inl ⟨hb, hreg.1, hreg.2, hheights⟩)
    have h5 := abs_sub_abs_le_abs_sub w.im a.im
    have hnw := abs_nonneg w.im
    refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hD2)
      (mul_nonneg hC2.le hqK))
    rw [hH, hw0im]
    linarith
  have hL : ∀ w : ℂ, w.re = 1 / 2 → |w.im - w0.im| ≤ 89 * Real.log (2 * (q : ℝ)) →
      ‖Fq q w b s t‖ ≤ C1 * (q : ℝ) ^ (1 - ω + ε / 2) * (1 + H + |w.im - w0.im|) ^ B := by
    intro w hwre hwim
    rw [hw0im] at hwim ⊢
    have h5 := abs_sub_abs_le_abs_sub w.im a.im
    have hnw := abs_nonneg w.im
    have hwi : |w.im| ≤ 100 * Real.log (2 * (q : ℝ)) := by linarith
    have hbox : box q η w b s t :=
      ⟨hwre, hb, hs, ht, max_le (max_le hwi (by linarith)) (max_le (by linarith) (by linarith))⟩
    obtain ⟨V, hVl, hVb⟩ := hV q hq w b s t hbox
    have hVM := interp_Mlim_eq_Mcont q hη hbox hVl
    rw [hVM] at hVb
    have hm : max (max |w.im| |b.im|) (max |s.im| |t.im|) ≤ |w.im| + |b.im| + |s.im| + |t.im| :=
      max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
    have hm0 : 0 ≤ max (max |w.im| |b.im|) (max |s.im| |t.im|) :=
      le_max_of_le_left (le_max_of_le_left hnw)
    refine hVb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hB)
      (mul_nonneg hC1.le hqκ))
    rw [hH]
    linarith
  have hres : ‖Fq q (w0 + (σ : ℂ) * ((|a.re - 1 / 2| : ℝ) : ℂ)) b s t‖ ≤
      C3 * (q : ℝ) ^ (1 - ω + ε / 2 + 8 * |a.re - 1 / 2| * K) * (1 + H) ^ (B + D2) :=
    happ q (fun z => Fq q z b s t) w0 σ H (89 * Real.log (2 * (q : ℝ))) |a.re - 1 / 2| hq1 hH0
      hw0re hσ (by linarith) (abs_nonneg _) (by linarith) hd hP hL
  rw [hpt] at hres
  have hexp : (q : ℝ) ^ (1 - ω + ε / 2 + 8 * |a.re - 1 / 2| * K) ≤ (q : ℝ) ^ (1 - ω + ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hqr
    have h1 := mul_le_mul_of_nonneg_right (show 8 * |a.re - 1 / 2| ≤ 9 * η by linarith) hK
    linarith
  have e : 1 + |a.im| + |b.im| + |s.im| + |t.im| = 1 + H := by rw [hH]; ring
  rw [e]
  exact hres.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC3.le)
    (Real.rpow_nonneg (by linarith) _))

/-- Lemma 3.1 of the paper, on the two tori: for `|u| = |v| = η/8` the ratios formula (3.2) holds
at the numerators `(s+u, t+v)` and `(1-t-v, 1-s-u)` with error `q^(1-ω+ε)`, for all small `η`.
On the tori the written main term `raw` has no junk value, so the statement uses `raw` itself.
Proof: second interpolation step (three lines in `b`, `a` fixed off the line) from
`ratios_halfline`, `Fq_diffContOnCl`, `Fq_poly_bound`; then `Mcont = rawH = raw` on the tori. -/
theorem ratios_offline (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (x y : ℝ) (u v : ℂ),
          |x| ≤ 10 * Real.log (2 * (q : ℝ)) → |y| ≤ 10 * Real.log (2 * (q : ℝ)) →
          ‖u‖ = η / 8 → ‖v‖ = η / 8 →
          ‖Rsum q (sg η x + u) (sg η y + v) (sg η x) (sg η y) -
              raw q (sg η x + u) (sg η y + v) (sg η x) (sg η y)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D ∧
          ‖Rsum q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y) -
              raw q (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D := by
  intro ε hε
  obtain ⟨η₁', hη₁'0, hη₁'16, hhalf⟩ :=
    ratios_halfline ω hω hω' hRC hGRH (ε / 2) (half_pos hε)
  obtain ⟨K, hK, hFp⟩ := Fq_poly_bound hGRH
  have hden : 0 < 2 * (9 * K + 1) := by linarith
  refine ⟨min η₁' (ε / (2 * (9 * K + 1))), lt_min hη₁'0 (div_pos hε hden),
    (min_le_left _ _).trans hη₁'16, ?_⟩
  intro η hη hη1
  have hηh : η < η₁' := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη16 : η < 1 / 16 := lt_of_lt_of_le hηh hη₁'16
  have hηK : 9 * η * K ≤ ε / 2 := by
    have h1 : η < ε / (2 * (9 * K + 1)) := lt_of_lt_of_le hη1 (min_le_right _ _)
    rw [lt_div_iff₀ hden] at h1
    nlinarith
  obtain ⟨C1, hC1, D1, hD1, hline⟩ := hhalf η hη hηh
  obtain ⟨C2, hC2, D2, hD2, hpoly⟩ := hFp η hη hη16
  have hκ : 0 ≤ 1 - ω + ε / 2 := by linarith
  obtain ⟨C3, hC3, happ⟩ :=
    interp_apply K (1 - ω + ε / 2) C1 D1 C2 D2 hK hκ hC1.le hD1 hC2.le hD2
  have hmain : ∀ (q : ℕ) [NeZero q], 1 < q → ∀ (a b s t : ℂ) (σ : ℝ), s.re = 1 / 2 + η →
      t.re = 1 / 2 + η →
      |s.im| ≤ 10 * Real.log (2 * (q : ℝ)) → |t.im| ≤ 10 * Real.log (2 * (q : ℝ)) →
      |a.im| ≤ 11 * Real.log (2 * (q : ℝ)) → |b.im| ≤ 11 * Real.log (2 * (q : ℝ)) →
      ((σ = 1 ∧ 1 / 2 + 7 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 + 9 * η / 8 ∧ 1 / 2 ≤ b.re ∧
          b.re ≤ 1 / 2 + 9 * η / 8) ∨
        (σ = -1 ∧ 1 / 2 - 9 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 - 7 * η / 8 ∧
          1 / 2 - 9 * η / 8 ≤ b.re ∧ b.re ≤ 1 / 2)) →
      ‖Fq q a b s t‖ ≤ C3 * (q : ℝ) ^ (1 - ω + ε) *
        (1 + |a.im| + |b.im| + |s.im| + |t.im|) ^ (D1 + D2) := by
    intro q _ hq a b s t σ hs ht hsi hti hai hbi hcase
    have hq1 : 1 ≤ q := hq.le
    have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hX0 : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
    obtain ⟨H, hH⟩ : ∃ H : ℝ, H = |a.im| + |b.im| + |s.im| + |t.im| := ⟨_, rfl⟩
    have hna := abs_nonneg a.im
    have hnb := abs_nonneg b.im
    have hns := abs_nonneg s.im
    have hnt := abs_nonneg t.im
    have hH0 : 0 ≤ H := by rw [hH]; linarith
    have hσ : σ = 1 ∨ σ = -1 := by
      rcases hcase with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    have har : |a.re - 1 / 2| ≤ 9 * η / 8 := by
      rcases hcase with ⟨_, h1, h2, _, _⟩ | ⟨_, h1, h2, _, _⟩ <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hbr : |b.re - 1 / 2| ≤ 9 * η / 8 := by
      rcases hcase with ⟨_, _, _, h3, h4⟩ | ⟨_, _, _, h3, h4⟩ <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsign : b.re - 1 / 2 = σ * |b.re - 1 / 2| := by
      rcases hcase with ⟨h0, _, _, h3, _⟩ | ⟨h0, _, _, _, h4⟩
      · rw [h0, abs_of_nonneg (show 0 ≤ b.re - 1 / 2 by linarith), one_mul]
      · rw [h0, abs_of_nonpos (show b.re - 1 / 2 ≤ 0 by linarith)]
        ring
    obtain ⟨hw0re, hw0im, hpt⟩ := interp_base_point b σ hsign
    obtain ⟨w0, hw0⟩ : ∃ w0 : ℂ, w0 = ((1 / 2 : ℝ) : ℂ) + (b.im : ℂ) * Complex.I := ⟨_, rfl⟩
    rw [← hw0] at hw0re hw0im hpt
    have hdc := Fq_diffContOnCl hGRH η hη hη16.le q hq s t hs ht
    have hd : DiffContOnCl ℂ (fun ξ : ℂ => Fq q a (w0 + (σ : ℂ) * ξ) s t)
        (verticalStrip 0 (1 / 8)) := by
      rcases hcase with ⟨h0, h1, h2, _, _⟩ | ⟨h0, h1, h2, _, _⟩
      · exact interp_strip_comp (fun z => Fq q a z s t) w0 hw0re σ (1 / 2) (5 / 8)
          (fun x hx1 hx2 => by rw [h0]; constructor <;> linarith)
          (hdc.2.1 a (by linarith) (by linarith))
      · exact interp_strip_comp (fun z => Fq q a z s t) w0 hw0re σ (3 / 8) (1 / 2)
          (fun x hx1 hx2 => by rw [h0]; constructor <;> linarith)
          (hdc.2.2 a (by linarith) (by linarith))
    have hqK : (0 : ℝ) ≤ (q : ℝ) ^ K := Real.rpow_nonneg (by linarith) _
    have hqκ : (0 : ℝ) ≤ (q : ℝ) ^ (1 - ω + ε / 2) := Real.rpow_nonneg (by linarith) _
    have hP : ∀ (w : ℂ) (x : ℝ), 0 ≤ x → x ≤ 1 / 8 → w.re = 1 / 2 + σ * x →
        ‖Fq q a w s t‖ ≤ C2 * (q : ℝ) ^ K * (1 + H + |w.im - w0.im|) ^ D2 := by
      intro w x hx0 hx1 hwre
      have hreg : (w.re = 1 / 2 ∧ 3 / 8 ≤ a.re ∧ a.re ≤ 5 / 8 ∧
            max |w.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))) ∨
          (1 / 2 + 7 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 + 9 * η / 8 ∧ 1 / 2 ≤ w.re ∧ w.re ≤ 5 / 8) ∨
          (1 / 2 - 9 * η / 8 ≤ a.re ∧ a.re ≤ 1 / 2 - 7 * η / 8 ∧ 3 / 8 ≤ w.re ∧
            w.re ≤ 1 / 2) := by
        rcases hcase with ⟨h0, h1, h2, _, _⟩ | ⟨h0, h1, h2, _, _⟩
        · rw [h0] at hwre
          exact Or.inr (Or.inl ⟨h1, h2, by linarith, by linarith⟩)
        · rw [h0] at hwre
          exact Or.inr (Or.inr ⟨h1, h2, by linarith, by linarith⟩)
      have h := hpoly q hq a w s t hs ht hreg
      have h5 := abs_sub_abs_le_abs_sub w.im b.im
      have hnw := abs_nonneg w.im
      refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hD2)
        (mul_nonneg hC2.le hqK))
      rw [hH, hw0im]
      linarith
    have hL : ∀ w : ℂ, w.re = 1 / 2 → |w.im - w0.im| ≤ 79 * Real.log (2 * (q : ℝ)) →
        ‖Fq q a w s t‖ ≤ C1 * (q : ℝ) ^ (1 - ω + ε / 2) * (1 + H + |w.im - w0.im|) ^ D1 := by
      intro w hwre hwim
      rw [hw0im] at hwim ⊢
      have h5 := abs_sub_abs_le_abs_sub w.im b.im
      have hnw := abs_nonneg w.im
      have h := hline q hq a w s t hs ht hsi hti hwre (by linarith) har hai
      refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) ?_ hD1)
        (mul_nonneg hC1.le hqκ))
      rw [hH]
      linarith
    have hres : ‖Fq q a (w0 + (σ : ℂ) * ((|b.re - 1 / 2| : ℝ) : ℂ)) s t‖ ≤
        C3 * (q : ℝ) ^ (1 - ω + ε / 2 + 8 * |b.re - 1 / 2| * K) * (1 + H) ^ (D1 + D2) :=
      happ q (fun z => Fq q a z s t) w0 σ H (79 * Real.log (2 * (q : ℝ))) |b.re - 1 / 2| hq1 hH0
        hw0re hσ le_rfl (abs_nonneg _) (by linarith) hd hP hL
    rw [hpt] at hres
    have hexp : (q : ℝ) ^ (1 - ω + ε / 2 + 8 * |b.re - 1 / 2| * K) ≤
        (q : ℝ) ^ (1 - ω + ε) := by
      apply Real.rpow_le_rpow_of_exponent_le hqr
      have h1 := mul_le_mul_of_nonneg_right (show 8 * |b.re - 1 / 2| ≤ 9 * η by linarith) hK
      linarith
    have e : 1 + |a.im| + |b.im| + |s.im| + |t.im| = 1 + H := by rw [hH]; ring
    rw [e]
    exact hres.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC3.le)
      (Real.rpow_nonneg (by linarith) _))
  have h3D : 0 < (3 : ℝ) ^ (D1 + D2) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C3 * 3 ^ (D1 + D2), by positivity, D1 + D2, by linarith, ?_⟩
  intro q _ hq x y u v hx hy hu hv
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hX1 : 1 / 2 ≤ Real.log (2 * (q : ℝ)) := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨hsre, hsim⟩ := interp_sg_re_im η x
  obtain ⟨htre, htim⟩ := interp_sg_re_im η y
  have hur := abs_le.mp ((Complex.abs_re_le_norm u).trans hu.le)
  have hui : |u.im| ≤ η / 8 := (Complex.abs_im_le_norm u).trans hu.le
  have hvr := abs_le.mp ((Complex.abs_re_le_norm v).trans hv.le)
  have hvi : |v.im| ≤ η / 8 := (Complex.abs_im_le_norm v).trans hv.le
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu
    linarith
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    linarith
  obtain ⟨ix1, ix2, ix3, ix4⟩ := interp_torus_im hη16.le hX1 x u.im hx hui
  obtain ⟨iy1, iy2, iy3, iy4⟩ := interp_torus_im hη16.le hX1 y v.im hy hvi
  have hnx := abs_nonneg x
  have hny := abs_nonneg y
  have hqe : (0 : ℝ) ≤ C3 * (q : ℝ) ^ (1 - ω + ε) :=
    mul_nonneg hC3.le (Real.rpow_nonneg (by linarith) _)
  have hfin : ∀ Z : ℝ, 0 ≤ Z → Z ≤ 3 * (1 + |x| + |y|) →
      C3 * (q : ℝ) ^ (1 - ω + ε) * Z ^ (D1 + D2) ≤
        C3 * 3 ^ (D1 + D2) * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ (D1 + D2) := by
    intro Z hZ0 hZ
    have h1 : Z ^ (D1 + D2) ≤ (3 * (1 + |x| + |y|)) ^ (D1 + D2) :=
      Real.rpow_le_rpow hZ0 hZ (by linarith)
    rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
    calc C3 * (q : ℝ) ^ (1 - ω + ε) * Z ^ (D1 + D2)
        ≤ C3 * (q : ℝ) ^ (1 - ω + ε) * (3 ^ (D1 + D2) * (1 + |x| + |y|) ^ (D1 + D2)) :=
          mul_le_mul_of_nonneg_left h1 hqe
      _ = C3 * 3 ^ (D1 + D2) * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ (D1 + D2) := by ring
  constructor
  · have hab : (sg η x + u) + (sg η y + v) ≠ 1 := interp_ne_one_of_re (by
      simp only [Complex.add_re]
      rw [hsre, htre]
      linarith [hur.1, hvr.1])
    have h1 : (sg η x + u) + sg η y ≠ 1 := interp_ne_one_of_re (by
      simp only [Complex.add_re]
      rw [hsre, htre]
      linarith [hur.1])
    have h2 : (sg η y + v) + sg η x ≠ 1 := interp_ne_one_of_re (by
      simp only [Complex.add_re]
      rw [hsre, htre]
      linarith [hvr.1])
    have h3 : 1 - (sg η y + v) + sg η y ≠ 1 := by
      intro h
      apply hv0
      linear_combination -h
    have h4 : 1 - (sg η x + u) + sg η x ≠ 1 := by
      intro h
      apply hu0
      linear_combination -h
    have hF := hmain q hq (sg η x + u) (sg η y + v) (sg η x) (sg η y) 1 hsre htre
      (by rw [hsim]; exact hx) (by rw [htim]; exact hy)
      (by rw [Complex.add_im, hsim]; exact ix1) (by rw [Complex.add_im, htim]; exact iy1)
      (Or.inl ⟨rfl, by rw [Complex.add_re, hsre]; linarith [hur.1],
        by rw [Complex.add_re, hsre]; linarith [hur.2],
        by rw [Complex.add_re, htre]; linarith [hvr.1],
        by rw [Complex.add_re, htre]; linarith [hvr.2]⟩)
    rw [interp_Fq_eq_raw q hab h1 h2 h3 h4] at hF
    refine hF.trans (hfin _ ?_ ?_)
    · positivity
    · rw [Complex.add_im, Complex.add_im, hsim, htim]
      linarith
  · have hab : (1 - (sg η y + v)) + (1 - (sg η x + u)) ≠ 1 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at h'
      rw [hsre, htre] at h'
      linarith [hur.1, hvr.1]
    have h1 : (1 - (sg η y + v)) + sg η y ≠ 1 := by
      intro h
      apply hv0
      linear_combination -h
    have h2 : (1 - (sg η x + u)) + sg η x ≠ 1 := by
      intro h
      apply hu0
      linear_combination -h
    have h3 : 1 - (1 - (sg η x + u)) + sg η y ≠ 1 := interp_ne_one_of_re (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
      rw [hsre, htre]
      linarith [hur.1])
    have h4 : 1 - (1 - (sg η y + v)) + sg η x ≠ 1 := interp_ne_one_of_re (by
      simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
      rw [hsre, htre]
      linarith [hvr.1])
    have hF := hmain q hq (1 - (sg η y + v)) (1 - (sg η x + u)) (sg η x) (sg η y) (-1) hsre htre
      (by rw [hsim]; exact hx) (by rw [htim]; exact hy)
      (by simp only [Complex.sub_im, Complex.one_im, Complex.add_im]
          rw [htim, zero_sub]; exact iy3)
      (by simp only [Complex.sub_im, Complex.one_im, Complex.add_im]
          rw [hsim, zero_sub]; exact ix3)
      (Or.inr ⟨rfl,
        by simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
           rw [htre]; linarith [hvr.2],
        by simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
           rw [htre]; linarith [hvr.1],
        by simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
           rw [hsre]; linarith [hur.2],
        by simp only [Complex.sub_re, Complex.one_re, Complex.add_re]
           rw [hsre]; linarith [hur.1]⟩)
    rw [interp_Fq_eq_raw q hab h1 h2 h3 h4] at hF
    refine hF.trans (hfin _ ?_ ?_)
    · positivity
    · simp only [Complex.sub_im, Complex.one_im, Complex.add_im]
      rw [hsim, htim, zero_sub, zero_sub]
      linarith

end GouB2
