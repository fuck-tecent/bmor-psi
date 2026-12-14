import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice1

/-!
# 4D Lattice-Point Counting in Residue Classes and Sectors for `Cyc5`

Uses the exact linear embedding determinant `|det heckeLin| = 5 √5 / 4` and polar-hyperbolic
Jacobian `1/4` from `Cyc5Lattice1` together with disjoint shifted `q`-cube packing `x + [0, q)⁴`
to prove:
* `hecke_weighted_primaryBall_count`: `O((1 + |λ| + |k₁| + |k₂|) (X^(3/4)/q³ + 1))` error for
  weighted residue-class primary sums
* `hecke_sector_lattice_count`: `O(N₂^(3/4))` error for sharp 4D sector counts
* `card_cPrimaryBall_le`: linear upper bound `#(cPrimaryBall N) ≤ C_ball * N`
* `sum_inv_cyc5Norm_unbounded`: divergence of `∑_{x primary} N(x)⁻¹`.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory Set

/-! ### Section 1: Shifted 4D `q`-Cubes and Disjointness -/

/-- Half-open 4D `q`-cube `heckeCoord x + [0, q)⁴` in `Fin 4 → ℝ`. -/
def heckeCube (q : ℕ) (x : Cyc5) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun i => Set.Ico (heckeCoord x i) (heckeCoord x i + (q : ℝ))

lemma measurableSet_heckeCube (q : ℕ) (x : Cyc5) : MeasurableSet (heckeCube q x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma mem_heckeCube_self {q : ℕ} (hq : 1 ≤ q) (x : Cyc5) :
    heckeCoord x ∈ heckeCube q x := by
  intro i _
  simp only [Set.mem_Ico, le_refl, true_and]
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  linarith

lemma volume_heckeCube (q : ℕ) (x : Cyc5) :
    volume (heckeCube q x) = ENNReal.ofReal ((q : ℝ) ^ 4) := by
  unfold heckeCube
  rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_four]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_mul (mul_nonneg hq0 hq0),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hq0 hq0) hq0)]
  congr 1; ring

lemma heckeCube_disjoint {q : ℕ} {r x y : Cyc5}
    (hx : (q : Cyc5) ∣ (x - r)) (hy : (q : Cyc5) ∣ (y - r)) (hne : x ≠ y) :
    Disjoint (heckeCube q x) (heckeCube q y) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hxy : (q : Cyc5) ∣ (x - y) := by
    have heq : x - y = (x - r) - (y - r) := by ring
    rw [heq]; exact dvd_sub hx hy
  have hdvd := (natCast_dvd_iff q (x - y)).mp hxy
  have hcoord : ∀ i : Fin 4, heckeCoord x i = heckeCoord y i := by
    intro i
    have h1 := hzx i (Set.mem_univ i)
    have h2 := hzy i (Set.mem_univ i)
    simp only [Set.mem_Ico] at h1 h2
    have hlt : |heckeCoord x i - heckeCoord y i| < (q : ℝ) := by
      rw [abs_lt]; constructor <;> linarith
    have hdiv_i : ∃ d : ℤ, heckeCoord x i - heckeCoord y i = ((q : ℤ) * d : ℤ) := by
      fin_cases i
      · rcases hdvd.1 with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        change (x.c0 : ℝ) - (y.c0 : ℝ) = ((q : ℤ) * d : ℤ)
        rw [Cyc5.sub_c0] at hd
        exact_mod_cast hd
      · rcases hdvd.2.1 with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        change (x.c1 : ℝ) - (y.c1 : ℝ) = ((q : ℤ) * d : ℤ)
        rw [Cyc5.sub_c1] at hd
        exact_mod_cast hd
      · rcases hdvd.2.2.1 with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        change (x.c2 : ℝ) - (y.c2 : ℝ) = ((q : ℤ) * d : ℤ)
        rw [Cyc5.sub_c2] at hd
        exact_mod_cast hd
      · rcases hdvd.2.2.2 with ⟨d, hd⟩
        refine ⟨d, ?_⟩
        change (x.c3 : ℝ) - (y.c3 : ℝ) = ((q : ℤ) * d : ℤ)
        rw [Cyc5.sub_c3] at hd
        exact_mod_cast hd
    rcases hdiv_i with ⟨d, hd⟩
    rw [hd] at hlt
    push_cast at hlt
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)] at hlt
    have hd0 : d = 0 := by
      by_contra hne0
      have hd1 : (1 : ℝ) ≤ |(d : ℝ)| := by
        have : (1 : ℤ) ≤ |d| := Int.one_le_abs hne0
        exact_mod_cast this
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith
    have hsub0 : heckeCoord x i - heckeCoord y i = 0 := by rw [hd, hd0]; simp
    linarith
  apply hne
  apply Cyc5.ext
  · exact_mod_cast (show (x.c0 : ℝ) = (y.c0 : ℝ) from hcoord 0)
  · exact_mod_cast (show (x.c1 : ℝ) = (y.c1 : ℝ) from hcoord 1)
  · exact_mod_cast (show (x.c2 : ℝ) = (y.c2 : ℝ) from hcoord 2)
  · exact_mod_cast (show (x.c3 : ℝ) = (y.c3 : ℝ) from hcoord 3)

lemma heckeEmb_sub_le_of_mem_heckeCube {q : ℕ} {x : Cyc5} {y : Fin 4 → ℝ}
    (hy : y ∈ heckeCube q x) :
    ‖heckeEmb1 y - emb1 x‖ ≤ 4 * (q : ℝ) ∧ ‖heckeEmb2 y - emb2 x‖ ≤ 4 * (q : ℝ) := by
  have hc : ∀ i : Fin 4, |y i - heckeCoord x i| ≤ (q : ℝ) := by
    intro i
    have hi := hy i (Set.mem_univ i)
    simp only [Set.mem_Ico] at hi
    rw [abs_of_nonneg (by linarith)]
    linarith
  rw [← heckeEmb1_coord, ← heckeEmb2_coord, ← heckeEmb1_sub, ← heckeEmb2_sub]
  constructor
  · calc ‖heckeEmb1 (y - heckeCoord x)‖
        ≤ |(y - heckeCoord x) 0| + |(y - heckeCoord x) 1| +
            |(y - heckeCoord x) 2| + |(y - heckeCoord x) 3| := norm_heckeEmb1_le _
      _ ≤ 4 * (q : ℝ) := by simp only [Pi.sub_apply]; linarith [hc 0, hc 1, hc 2, hc 3]
  · calc ‖heckeEmb2 (y - heckeCoord x)‖
        ≤ |(y - heckeCoord x) 0| + |(y - heckeCoord x) 1| +
            |(y - heckeCoord x) 2| + |(y - heckeCoord x) 3| := norm_heckeEmb2_le _
      _ ≤ 4 * (q : ℝ) := by simp only [Pi.sub_apply]; linarith [hc 0, hc 1, hc 2, hc 3]

/-! ### Section 2: Membership Characterization of 4D Sectors and Angle Perturbation -/

lemma mem_heckeSectorSet_iff {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN0 : 0 ≤ N1) (h1a : 0 ≤ th1a) (h1b : th1b ≤ 2 * Real.pi)
    (h2a : 0 ≤ th2a) (h2b : th2b ≤ 2 * Real.pi) (y : Fin 4 → ℝ) :
    y ∈ heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b ↔
      heckeEmb1 y ≠ 0 ∧ heckeEmb2 y ≠ 0 ∧
      N1 < ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 ∧
      ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 ≤ N2 ∧
      v1 ≤ Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) ∧
      Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) < v2 ∧
      th1a ≤ arg2Pi (heckeEmb1 y) ∧ arg2Pi (heckeEmb1 y) < th1b ∧
      th2a ≤ arg2Pi (heckeEmb2 y) ∧ arg2Pi (heckeEmb2 y) < th2b := by
  unfold heckeSectorSet
  rw [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨p, hp, hpeq⟩
    have h0 := hp 0 (Set.mem_univ 0)
    have h1 := hp 1 (Set.mem_univ 1)
    have h2 := hp 2 (Set.mem_univ 2)
    have h3 := hp 3 (Set.mem_univ 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h1 h2 h3
    have hy_eq : y = heckeLinEquiv.symm (heckePolar p) := by
      rw [hpeq, LinearEquiv.symm_apply_apply]
    have he1 : heckeEmb1 y = (((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) : ℝ) : ℂ) *
        Complex.exp ((p 2 : ℂ) * Complex.I) := by
      rw [hy_eq]; exact heckeEmb1_heckeLinEquiv_symm_polar
    have he2 : heckeEmb2 y = (((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) : ℝ) : ℂ) *
        Complex.exp ((p 3 : ℂ) * Complex.I) := by
      rw [hy_eq]; exact heckeEmb2_heckeLinEquiv_symm_polar
    have hp0 : 0 < p 0 := lt_of_le_of_lt hN0 h0.1
    have hr1 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
    have hr2 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
    have hn1 : ‖heckeEmb1 y‖ = (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) := by
      rw [he1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hn2 : ‖heckeEmb2 y‖ = (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) := by
      rw [he2, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr2.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hu : ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 = p 0 := by
      rw [hn1, hn2]
      have hexp : Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2) = 1 := by
        rw [← Real.exp_add, show p 1 / 2 + -(p 1) / 2 = 0 by ring, Real.exp_zero]
      have h4 : ((p 0) ^ (1 / 4 : ℝ)) ^ 4 = p 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      calc ((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)) ^ 2 *
            ((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)) ^ 2
          = ((p 0) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2)) ^ 2 := by ring
        _ = p 0 := by rw [hexp, h4]; ring
    have hv : Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) = p 1 := by
      rw [hn1, hn2, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hp0 _).ne',
        ← Real.exp_sub, Real.log_exp]
      ring
    have harg_eq : ∀ {r θ : ℝ} {w : ℂ}, 0 < r → 0 ≤ θ → θ < 2 * Real.pi →
        w = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) → arg2Pi w = θ := by
      intro r θ w hr hθ0 hθ2 hw
      have hw0 : w ≠ 0 := by
        rw [hw]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
      have hnw : ‖w‖ = r := by
        rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp : Complex.exp ((arg2Pi w : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
        have h1 := exp_arg2Pi_mul_I w hw0
        rw [hnw] at h1
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (h1.trans hw)
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨m, hm⟩
      have him := congrArg Complex.im hm
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
        Complex.im_ofNat, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
      have ha1 := arg2Pi_nonneg w
      have ha2 := arg2Pi_lt_two_pi w
      have hpi : 0 < 2 * Real.pi := by positivity
      have hm_lt : m < 1 := by exact_mod_cast (by nlinarith : (m : ℝ) < 1)
      have hm_gt : -1 < m := by exact_mod_cast (by nlinarith : (-1 : ℝ) < (m : ℝ))
      have hm0 : m = 0 := by omega
      subst hm0; simp at him; exact him
    have ht1 : arg2Pi (heckeEmb1 y) = p 2 :=
      harg_eq hr1 (le_trans h1a h2.1) (lt_of_lt_of_le h2.2 h1b) he1
    have ht2 : arg2Pi (heckeEmb2 y) = p 3 :=
      harg_eq hr2 (le_trans h2a h3.1) (lt_of_lt_of_le h3.2 h2b) he2
    refine ⟨norm_pos_iff.mp (by rw [hn1]; exact hr1), norm_pos_iff.mp (by rw [hn2]; exact hr2),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu]; exact h0.1
    · rw [hu]; exact h0.2
    · rw [hv]; exact h1.1
    · rw [hv]; exact h1.2
    · rw [ht1]; exact h2.1
    · rw [ht1]; exact h2.2
    · rw [ht2]; exact h3.1
    · rw [ht2]; exact h3.2
  · rintro ⟨hw1, hw2, hu1, hu2, hv1, hv2, ht1a, ht1b, ht2a, ht2b⟩
    let u := ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2
    let v := Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖)
    let p : Fin 4 → ℝ := ![u, v, arg2Pi (heckeEmb1 y), arg2Pi (heckeEmb2 y)]
    refine ⟨p, ?_, ?_⟩
    · intro i _
      fin_cases i
      · exact ⟨hu1, hu2⟩
      · exact ⟨hv1, hv2⟩
      · exact ⟨ht1a, ht1b⟩
      · exact ⟨ht2a, ht2b⟩
    · have h1pos : 0 < ‖heckeEmb1 y‖ := norm_pos_iff.mpr hw1
      have h2pos : 0 < ‖heckeEmb2 y‖ := norm_pos_iff.mpr hw2
      have hupos : 0 < u := mul_pos (sq_pos_of_pos h1pos) (sq_pos_of_pos h2pos)
      have hu4 : u ^ (1 / 4 : ℝ) = Real.sqrt (‖heckeEmb1 y‖ * ‖heckeEmb2 y‖) := by
        have hsq : (u ^ (1 / 4 : ℝ)) ^ 2 = ‖heckeEmb1 y‖ * ‖heckeEmb2 y‖ := by
          have h4 : ((u ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (‖heckeEmb1 y‖ * ‖heckeEmb2 y‖) ^ 2 := by
            calc ((u ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (u ^ (1 / 4 : ℝ)) ^ 4 := by ring
              _ = u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hupos.le]; norm_num
              _ = (‖heckeEmb1 y‖ * ‖heckeEmb2 y‖) ^ 2 := by dsimp [u]; ring
          exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h4
        rw [← hsq, Real.sqrt_sq (by positivity)]
      have hexp1 : Real.exp (v / 2) = Real.sqrt (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) := by
        have hsq : Real.exp (v / 2) ^ 2 = ‖heckeEmb1 y‖ / ‖heckeEmb2 y‖ := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (v / 2) = v by push_cast; ring,
            Real.exp_log (div_pos h1pos h2pos)]
        rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
      have hexp2 : Real.exp (-v / 2) = Real.sqrt (‖heckeEmb2 y‖ / ‖heckeEmb1 y‖) := by
        have hsq : Real.exp (-v / 2) ^ 2 = ‖heckeEmb2 y‖ / ‖heckeEmb1 y‖ := by
          rw [← Real.exp_nat_mul, show (2 : ℕ) * (-v / 2) = -v by push_cast; ring,
            Real.exp_neg, Real.exp_log (div_pos h1pos h2pos), inv_div]
        rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
      have hr1 : u ^ (1 / 4 : ℝ) * Real.exp (v / 2) = ‖heckeEmb1 y‖ := by
        rw [hu4, hexp1, ← Real.sqrt_mul (by positivity)]
        have : ‖heckeEmb1 y‖ * ‖heckeEmb2 y‖ * (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) = ‖heckeEmb1 y‖ ^ 2 := by
          field_simp
        rw [this, Real.sqrt_sq h1pos.le]
      have hr2 : u ^ (1 / 4 : ℝ) * Real.exp (-v / 2) = ‖heckeEmb2 y‖ := by
        rw [hu4, hexp2, ← Real.sqrt_mul (by positivity)]
        have : ‖heckeEmb1 y‖ * ‖heckeEmb2 y‖ * (‖heckeEmb2 y‖ / ‖heckeEmb1 y‖) = ‖heckeEmb2 y‖ ^ 2 := by
          field_simp
        rw [this, Real.sqrt_sq h2pos.le]
      have hre1 : (heckeEmb1 y).re = ‖heckeEmb1 y‖ * Real.cos (arg2Pi (heckeEmb1 y)) := by
        have := congrArg Complex.re (exp_arg2Pi_mul_I (heckeEmb1 y) hw1)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at this
        exact this.symm
      have him1 : (heckeEmb1 y).im = ‖heckeEmb1 y‖ * Real.sin (arg2Pi (heckeEmb1 y)) := by
        have := congrArg Complex.im (exp_arg2Pi_mul_I (heckeEmb1 y) hw1)
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at this
        exact this.symm
      have hre2 : (heckeEmb2 y).re = ‖heckeEmb2 y‖ * Real.cos (arg2Pi (heckeEmb2 y)) := by
        have := congrArg Complex.re (exp_arg2Pi_mul_I (heckeEmb2 y) hw2)
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at this
        exact this.symm
      have him2 : (heckeEmb2 y).im = ‖heckeEmb2 y‖ * Real.sin (arg2Pi (heckeEmb2 y)) := by
        have := congrArg Complex.im (exp_arg2Pi_mul_I (heckeEmb2 y) hw2)
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at this
        exact this.symm
      ext i
      fin_cases i
      · change u ^ (1 / 4 : ℝ) * Real.exp (v / 2) * Real.cos (arg2Pi (heckeEmb1 y)) = (heckeLinEquiv y) 0
        rw [hr1, heckeLinEquiv_apply, heckeLin_apply_0, hre1]
      · change u ^ (1 / 4 : ℝ) * Real.exp (v / 2) * Real.sin (arg2Pi (heckeEmb1 y)) = (heckeLinEquiv y) 1
        rw [hr1, heckeLinEquiv_apply, heckeLin_apply_1, him1]
      · change u ^ (1 / 4 : ℝ) * Real.exp (-v / 2) * Real.cos (arg2Pi (heckeEmb2 y)) = (heckeLinEquiv y) 2
        rw [hr2, heckeLinEquiv_apply, heckeLin_apply_2, hre2]
      · change u ^ (1 / 4 : ℝ) * Real.exp (-v / 2) * Real.sin (arg2Pi (heckeEmb2 y)) = (heckeLinEquiv y) 3
        rw [hr2, heckeLinEquiv_apply, heckeLin_apply_3, him2]

lemma mem_heckePrimarySet_coord_iff {X : ℝ} (hX : 0 ≤ X) (x : Cyc5) :
    heckeCoord x ∈ heckePrimarySet X ↔ IsPrimary x ∧ (cyc5Norm x : ℝ) ≤ X := by
  unfold heckePrimarySet
  rw [mem_heckeSectorSet_iff le_rfl le_rfl (by linarith [Real.pi_pos]) le_rfl le_rfl,
      heckeEmb1_coord, heckeEmb2_coord, ← cyc5Norm_cast]
  constructor
  · rintro ⟨hw1, _, hNpos, hNle, hv1, hv2, _, ht1b, _, _⟩
    have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at hw1
    have h2pos : 0 < ‖emb2 x‖ := norm_pos_iff.mpr (emb2_ne_zero hx0)
    have h1pos : 0 < ‖emb1 x‖ := norm_pos_iff.mpr hw1
    have hge1 : 1 ≤ ‖emb1 x‖ / ‖emb2 x‖ := by
      rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log (div_pos h1pos h2pos)] at hv1
    have hlt2 : ‖emb1 x‖ / ‖emb2 x‖ < phi ^ 2 := by
      have h := Real.exp_lt_exp.mpr hv2
      rw [Real.exp_log (div_pos h1pos h2pos)] at h
      have hp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
        rw [show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
          ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
      rwa [hp2] at h
    exact ⟨⟨hx0, (one_le_div h2pos).mp hge1, (div_lt_iff₀ h2pos).mp hlt2, ht1b⟩, hNle⟩
  · rintro ⟨hp, hNle⟩
    have hv := heckeV_bounds_of_isPrimary hp
    have hNpos : (0 : ℝ) < (cyc5Norm x : ℝ) := by exact_mod_cast cyc5Norm_pos hp.1
    exact ⟨emb1_ne_zero hp.1, emb2_ne_zero hp.1, hNpos, hNle, hv.1, hv.2,
      arg2Pi_nonneg _, hp.2.2.2, arg2Pi_nonneg _, arg2Pi_lt_two_pi _⟩

/-- Angle perturbation bound on the circle: if `‖w‖, ‖w'‖ ≥ R > 0`, then `arg2Pi w` and
`arg2Pi w'` differ modulo `2π` by at most `π * ‖w - w'‖ / R`. -/
lemma arg2Pi_dist_mod_two_pi_le {w w' : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : R ≤ ‖w‖) (hw' : R ≤ ‖w'‖) :
    |arg2Pi w - arg2Pi w'| ≤ Real.pi * ‖w - w'‖ / R ∨
    |arg2Pi w - arg2Pi w' - 2 * Real.pi| ≤ Real.pi * ‖w - w'‖ / R ∨
    |arg2Pi w - arg2Pi w' + 2 * Real.pi| ≤ Real.pi * ‖w - w'‖ / R := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hw)
  have hw0' : w' ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR hw')
  -- Bound ‖exp(i θ) - exp(i θ')‖ = ‖w/‖w‖ - w'/‖w'‖‖ ≤ 2 ‖w - w'‖ / R
  have hexp_diff : ‖Complex.exp ((arg2Pi w : ℂ) * Complex.I) -
      Complex.exp ((arg2Pi w' : ℂ) * Complex.I)‖ ≤ 2 * ‖w - w'‖ / R := by
    have h1 : Complex.exp ((arg2Pi w : ℂ) * Complex.I) = w / (‖w‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hw).ne'), mul_comm]
      exact exp_arg2Pi_mul_I w hw0
    have h2 : Complex.exp ((arg2Pi w' : ℂ) * Complex.I) = w' / (‖w'‖ : ℂ) := by
      rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hw').ne'), mul_comm]
      exact exp_arg2Pi_mul_I w' hw0'
    rw [h1, h2]
    have hsplit : w / (‖w‖ : ℂ) - w' / (‖w'‖ : ℂ) =
        (w - w') / (‖w‖ : ℂ) + (w' / (‖w'‖ : ℂ)) * (((‖w'‖ - ‖w‖ : ℝ) : ℂ) / (‖w‖ : ℂ)) := by
      have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hw).ne'
      have hnw' : (‖w'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hR hw').ne'
      field_simp; push_cast; ring
    rw [hsplit]
    have hnu' : ‖w' / (‖w'‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (lt_of_lt_of_le hR hw').ne']
    calc ‖(w - w') / (‖w‖ : ℂ) + (w' / (‖w'‖ : ℂ)) * (((‖w'‖ - ‖w‖ : ℝ) : ℂ) / (‖w‖ : ℂ))‖
        ≤ ‖(w - w') / (‖w‖ : ℂ)‖ + ‖(w' / (‖w'‖ : ℂ)) * (((‖w'‖ - ‖w‖ : ℝ) : ℂ) / (‖w‖ : ℂ))‖ :=
          norm_add_le _ _
      _ = ‖w - w'‖ / ‖w‖ + |‖w'‖ - ‖w‖| / ‖w‖ := by
          rw [norm_mul, hnu', one_mul, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg w), Real.norm_eq_abs]
      _ ≤ ‖w - w'‖ / ‖w‖ + ‖w - w'‖ / ‖w‖ := by
          gcongr; rw [abs_sub_comm]; exact abs_norm_sub_norm_le w w'
      _ = 2 * ‖w - w'‖ / ‖w‖ := by ring
      _ ≤ 2 * ‖w - w'‖ / R := div_le_div_of_nonneg_left (by positivity) hR hw
  -- Choose shift δ ∈ {d, d - 2π, d + 2π} lying in [-π, π]
  set d := arg2Pi w - arg2Pi w'
  have hd_lo : -(2 * Real.pi) < d := by linarith [arg2Pi_nonneg w, arg2Pi_lt_two_pi w']
  have hd_hi : d < 2 * Real.pi := by linarith [arg2Pi_lt_two_pi w, arg2Pi_nonneg w']
  have hsin_chord : ∀ t : ℝ, |t| ≤ Real.pi →
      (2 / Real.pi) * |t| ≤ ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ := by
    intro t ht
    have hnorm_eq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
      have hfactor : Complex.exp ((t : ℂ) * Complex.I) - 1 =
          Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) *
            (Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) - Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I)) := by
        rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
        have he1 : (((t / 2 : ℝ) : ℂ) * Complex.I) + (((t / 2 : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
          push_cast; ring
        have he2 : (((t / 2 : ℝ) : ℂ) * Complex.I) + (((-(t / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
          push_cast; ring
        rw [he1, he2, Complex.exp_zero]
      rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsin : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(t / 2) : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.sin (t / 2) : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]; ring
        · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.sin_neg]; ring
      rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hnorm_eq]
    have hhalf : |t / 2| ≤ Real.pi / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hjordan : (2 / Real.pi) * |t / 2| ≤ Real.sin |t / 2| := by
      exact Real.mul_le_sin (abs_nonneg _) hhalf
    have habs_sin : Real.sin |t / 2| = |Real.sin (t / 2)| := by
      rcases le_or_gt 0 (t / 2) with h | h
      · have hle_pi : t / 2 ≤ Real.pi := by linarith [(abs_le.mp hhalf).2, Real.pi_pos]
        rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle_pi)]
      · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (by
          have : 0 ≤ Real.sin (-(t / 2)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [(abs_le.mp hhalf).1, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith)]
    rw [← habs_sin]
    have h1 : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h1] at hjordan ⊢
    linarith
  have hchord_shift : ∀ m : ℤ,
      ‖Complex.exp (((d + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) - 1‖ =
      ‖Complex.exp ((arg2Pi w : ℂ) * Complex.I) - Complex.exp ((arg2Pi w' : ℂ) * Complex.I)‖ := by
    intro m
    have h1 : Complex.exp (((d + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((d : ℂ) * Complex.I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have hm : Complex.exp (↑((m : ℝ) * (2 * Real.pi)) * Complex.I) = 1 := by
        have : (↑((m : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [hm, mul_one]
    rw [h1]
    have h2 : Complex.exp ((arg2Pi w : ℂ) * Complex.I) - Complex.exp ((arg2Pi w' : ℂ) * Complex.I) =
        Complex.exp ((arg2Pi w' : ℂ) * Complex.I) * (Complex.exp ((d : ℂ) * Complex.I) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      have harg : (arg2Pi w' : ℂ) * Complex.I + (d : ℂ) * Complex.I = (arg2Pi w : ℂ) * Complex.I := by
        dsimp [d]; push_cast; ring
      rw [harg]
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hscale : ∀ x : ℝ, (2 / Real.pi) * x ≤ 2 * ‖w - w'‖ / R → x ≤ Real.pi * ‖w - w'‖ / R := by
    intro x hle
    have h1 := mul_le_mul_of_nonneg_left hle (div_nonneg hpi.le (by norm_num : (0 : ℝ) ≤ 2))
    have hL : Real.pi / 2 * (2 / Real.pi * x) = x := by field_simp
    have hR' : Real.pi / 2 * (2 * ‖w - w'‖ / R) = Real.pi * ‖w - w'‖ / R := by field_simp
    rw [hL, hR'] at h1; exact h1
  by_cases h1 : |d| ≤ Real.pi
  · left
    have hc := hsin_chord d h1
    have h0 := hchord_shift 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h0
    rw [h0] at hc
    exact hscale |d| (hc.trans hexp_diff)
  · rw [not_le] at h1
    rcases lt_or_gt_of_ne (show d ≠ 0 by intro h0; rw [h0, abs_zero] at h1; linarith) with hdneg | hdpos
    · right; right
      have hab : |d + 2 * Real.pi| ≤ Real.pi := by
        rw [abs_of_neg hdneg] at h1
        rw [abs_le]; constructor <;> linarith
      have hc := hsin_chord (d + 2 * Real.pi) hab
      have h0 := hchord_shift 1
      simp only [Int.cast_one, one_mul] at h0
      rw [h0] at hc
      exact hscale |d + 2 * Real.pi| (hc.trans hexp_diff)
    · right; left
      have hab : |d - 2 * Real.pi| ≤ Real.pi := by
        rw [abs_of_pos hdpos] at h1
        rw [abs_le]; constructor <;> linarith
      have hc := hsin_chord (d - 2 * Real.pi) hab
      have h0 := hchord_shift (-1)
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at h0
      rw [h0] at hc
      exact hscale |d - 2 * Real.pi| (hc.trans hexp_diff)

/-! ### Section 3: Thin Boundary Slab Volume Bounds and `u^(-1/4)` Integral -/

lemma lintegral_rpow_neg_quarter_Ioc {U : ℝ} (hU : 0 ≤ U) :
    (∫⁻ u in Set.Ioc (0 : ℝ) U, ENNReal.ofReal (u ^ (-(1 / 4 : ℝ)))) =
      ENNReal.ofReal ((4 / 3 : ℝ) * U ^ (3 / 4 : ℝ)) := by
  have hint : IntegrableOn (fun u : ℝ => u ^ (-(1 / 4 : ℝ))) (Set.Ioc 0 U) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hU]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))
  have hnn : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) U)), 0 ≤ u ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact Real.rpow_nonneg hu.1.le _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hU,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ)))]
  rw [show (-(1 / 4 : ℝ)) + 1 = 3 / 4 by norm_num, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0)]
  congr 1; ring

/-- Generic measure-preserving equivalence `(Fin 4 → ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ`. -/
noncomputable def heckeFin4Equiv : (Fin 4 → ℝ) ≃ᵐ (ℝ × (ℝ × (ℝ × ℝ))) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              (MeasurableEquiv.funUnique (Fin 1) ℝ))))))

lemma heckeFin4Equiv_apply (p : Fin 4 → ℝ) : heckeFin4Equiv p = (p 0, (p 1, (p 2, p 3))) := rfl

lemma volume_preserving_heckeFin4Equiv :
    MeasurePreserving heckeFin4Equiv volume (volume.prod (volume.prod (volume.prod volume))) := by
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
  refine (MeasurePreserving.id volume).prod ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans ?_
  exact (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)

lemma volume_heckeLinEquiv_preimage_polar_image_le {E : Set (Fin 4 → ℝ)}
    (hE : MeasurableSet E)
    (hsub : E ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi}) :
    volume (heckeLinEquiv ⁻¹' (heckePolar '' E)) = ENNReal.ofReal (1 / (5 * Real.sqrt 5)) * volume E := by
  rw [volume_preimage_heckeLinEquiv]
  have hpol : volume (heckePolar '' E) = ENNReal.ofReal (1 / 4) * volume E := by
    rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hE
      (fun p hp => (hasFDerivAt_heckePolar (hsub hp).1).hasFDerivWithinAt)
      (injOn_heckePolar.mono hsub)]
    have hcongr : ∀ p ∈ E, ENNReal.ofReal |(heckePolarDeriv p).det| = ENNReal.ofReal (1 / 4) :=
      fun p hp => by rw [abs_det_heckePolarDeriv (hsub hp).1]
    rw [setLIntegral_congr_fun hE hcongr, setLIntegral_const]
  rw [hpol, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- Volume of a thin 4D polar slab where coordinate `1` lies within `L * u^(-1/4)` of `c`. -/
lemma volume_param_slab1 {U L c : ℝ} (hU : 0 ≤ U) (hL : 0 ≤ L) :
    volume {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ |p 1 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ)) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)} ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * (2 * Real.pi) ^ 2 * L * U ^ (3 / 4 : ℝ)) := by
  set T : Set (ℝ × ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ioc 0 U ∧ |q.2.1 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ)) ∧
      q.2.2.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ q.2.2.2 ∈ Set.Ico 0 (2 * Real.pi)}
  have hpre : heckeFin4Equiv ⁻¹' T =
      {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ |p 1 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ)) ∧
        p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)} := by
    ext p; rfl
  rw [← hpre, volume_preserving_heckeFin4Equiv.measure_preimage_emb heckeFin4Equiv.measurableEmbedding]
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Set.Ioc 0 U} :=
      measurableSet_Ioc.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | |q.2.1 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h3 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 ∈ Set.Ico 0 (2 * Real.pi)} :=
      measurableSet_Ico.preimage (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h4 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.2 ∈ Set.Ico 0 (2 * Real.pi)} :=
      measurableSet_Ico.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  rw [Measure.prod_apply hT_meas]
  have hslice : ∀ u : ℝ,
      (volume.prod (volume.prod volume)) (Prod.mk u ⁻¹' T) ≤
        (Set.Ioc (0 : ℝ) U).indicator (fun u =>
          ENNReal.ofReal (2 * L * (2 * Real.pi) ^ 2) * ENNReal.ofReal (u ^ (-(1 / 4 : ℝ)))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) U
    · rw [Set.indicator_of_mem hu]
      have hsub : Prod.mk u ⁻¹' T ⊆
          Set.Icc (c - L * u ^ (-(1 / 4 : ℝ))) (c + L * u ^ (-(1 / 4 : ℝ))) ×ˢ
          (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Ico 0 (2 * Real.pi)) := by
        intro z hz
        rcases hz with ⟨_, hzc, hz2, hz3⟩
        exact ⟨⟨by linarith [(abs_sub_le_iff.mp hzc).2], by linarith [(abs_sub_le_iff.mp hzc).1]⟩,
          hz2, hz3⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico]
      simp only [sub_zero, show c + L * u ^ (-(1 / 4 : ℝ)) - (c - L * u ^ (-(1 / 4 : ℝ))) =
        2 * L * u ^ (-(1 / 4 : ℝ)) by ring]
      have hnn1 : 0 ≤ 2 * L * u ^ (-(1 / 4 : ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hu.1.le _)
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          ← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hu]
      have hemp : Prod.mk u ⁻¹' T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hu hz.1
      rw [hemp, measure_empty]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_neg_quarter_Ioc hU, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-- Volume of a thin 4D polar slab where coordinate `2` lies within `L * u^(-1/4)` of `c`. -/
lemma volume_param_slab2 {U L a b c : ℝ} (hU : 0 ≤ U) (hL : 0 ≤ L) (hab : a ≤ b) :
    volume {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ p 1 ∈ Set.Icc a b ∧
      |p 2 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ)) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)} ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * (b - a) * (2 * Real.pi) * L * U ^ (3 / 4 : ℝ)) := by
  set T : Set (ℝ × ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ioc 0 U ∧ q.2.1 ∈ Set.Icc a b ∧
      |q.2.2.1 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ)) ∧ q.2.2.2 ∈ Set.Ico 0 (2 * Real.pi)}
  have hpre : heckeFin4Equiv ⁻¹' T =
      {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ p 1 ∈ Set.Icc a b ∧
        |p 2 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ)) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)} := by
    ext p; rfl
  rw [← hpre, volume_preserving_heckeFin4Equiv.measure_preimage_emb heckeFin4Equiv.measurableEmbedding]
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Set.Ioc 0 U} :=
      measurableSet_Ioc.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc a b} :=
      measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
    have h3 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | |q.2.2.1 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    have h4 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.2 ∈ Set.Ico 0 (2 * Real.pi)} :=
      measurableSet_Ico.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
    exact h1.inter (h2.inter (h3.inter h4))
  rw [Measure.prod_apply hT_meas]
  have hslice : ∀ u : ℝ,
      (volume.prod (volume.prod volume)) (Prod.mk u ⁻¹' T) ≤
        (Set.Ioc (0 : ℝ) U).indicator (fun u =>
          ENNReal.ofReal (2 * L * (b - a) * (2 * Real.pi)) * ENNReal.ofReal (u ^ (-(1 / 4 : ℝ)))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) U
    · rw [Set.indicator_of_mem hu]
      have hsub : Prod.mk u ⁻¹' T ⊆
          Set.Icc a b ×ˢ
          (Set.Icc (c - L * u ^ (-(1 / 4 : ℝ))) (c + L * u ^ (-(1 / 4 : ℝ))) ×ˢ Set.Ico 0 (2 * Real.pi)) := by
        intro z hz
        rcases hz with ⟨_, hz1, hzc, hz3⟩
        exact ⟨hz1, ⟨by linarith [(abs_sub_le_iff.mp hzc).2], by linarith [(abs_sub_le_iff.mp hzc).1]⟩, hz3⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, Real.volume_Ico]
      simp only [sub_zero, show c + L * u ^ (-(1 / 4 : ℝ)) - (c - L * u ^ (-(1 / 4 : ℝ))) =
        2 * L * u ^ (-(1 / 4 : ℝ)) by ring]
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hnn1 : 0 ≤ 2 * L * u ^ (-(1 / 4 : ℝ)) := mul_nonneg (by linarith) (Real.rpow_nonneg hu.1.le _)
      rw [← ENNReal.ofReal_mul hnn1, ← ENNReal.ofReal_mul hba, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hu]
      have hemp : Prod.mk u ⁻¹' T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hu hz.1
      rw [hemp, measure_empty]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_neg_quarter_Ioc hU, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-- Volume of a thin 4D polar slab where coordinate `3` lies within `L * u^(-1/4)` of `c`. -/
lemma volume_param_slab3 {U L a b c : ℝ} (hU : 0 ≤ U) (hL : 0 ≤ L) (hab : a ≤ b) :
    volume {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ p 1 ∈ Set.Icc a b ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ |p 3 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ))} ≤
      ENNReal.ofReal ((8 / 3 : ℝ) * (b - a) * (2 * Real.pi) * L * U ^ (3 / 4 : ℝ)) := by
  set T : Set (ℝ × ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ Set.Ioc 0 U ∧ q.2.1 ∈ Set.Icc a b ∧
      q.2.2.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ |q.2.2.2 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ))}
  have hpre : heckeFin4Equiv ⁻¹' T =
      {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 U ∧ p 1 ∈ Set.Icc a b ∧
        p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ |p 3 - c| ≤ L * (p 0) ^ (-(1 / 4 : ℝ))} := by
    ext p; rfl
  rw [← hpre, volume_preserving_heckeFin4Equiv.measure_preimage_emb heckeFin4Equiv.measurableEmbedding]
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ Set.Ioc 0 U} :=
      measurableSet_Ioc.preimage measurable_fst
    have h2 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.1 ∈ Set.Icc a b} :=
      measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
    have h3 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 ∈ Set.Ico 0 (2 * Real.pi)} :=
      measurableSet_Ico.preimage (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have h4 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | |q.2.2.2 - c| ≤ L * q.1 ^ (-(1 / 4 : ℝ))} :=
      measurableSet_le (by fun_prop) (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  rw [Measure.prod_apply hT_meas]
  have hslice : ∀ u : ℝ,
      (volume.prod (volume.prod volume)) (Prod.mk u ⁻¹' T) ≤
        (Set.Ioc (0 : ℝ) U).indicator (fun u =>
          ENNReal.ofReal (2 * L * (b - a) * (2 * Real.pi)) * ENNReal.ofReal (u ^ (-(1 / 4 : ℝ)))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioc (0 : ℝ) U
    · rw [Set.indicator_of_mem hu]
      have hsub : Prod.mk u ⁻¹' T ⊆
          Set.Icc a b ×ˢ
          (Set.Ico 0 (2 * Real.pi) ×ˢ Set.Icc (c - L * u ^ (-(1 / 4 : ℝ))) (c + L * u ^ (-(1 / 4 : ℝ)))) := by
        intro z hz
        rcases hz with ⟨_, hz1, hz2, hzc⟩
        exact ⟨hz1, hz2, ⟨by linarith [(abs_sub_le_iff.mp hzc).2], by linarith [(abs_sub_le_iff.mp hzc).1]⟩⟩
      refine (measure_mono hsub).trans_eq ?_
      rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico, Real.volume_Icc]
      simp only [sub_zero, show c + L * u ^ (-(1 / 4 : ℝ)) - (c - L * u ^ (-(1 / 4 : ℝ))) =
        2 * L * u ^ (-(1 / 4 : ℝ)) by ring]
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
          ← ENNReal.ofReal_mul hba, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · rw [Set.indicator_of_notMem hu]
      have hemp : Prod.mk u ⁻¹' T = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hz => hu hz.1
      rw [hemp, measure_empty]
  refine (lintegral_mono hslice).trans ?_
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul _ (by fun_prop),
      lintegral_rpow_neg_quarter_Ioc hU, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-- Integral of `(‖emb1 x‖² ‖emb2 x‖²)^(-1/4)` over `heckePrimarySet X`. -/
lemma lintegral_u_neg_quarter_primarySet {X : ℝ} (hX : 0 ≤ X) :
    (∫⁻ x in heckePrimarySet X, ENNReal.ofReal ((‖heckeEmb1 x‖ ^ 2 * ‖heckeEmb2 x‖ ^ 2) ^ (-(1 / 4 : ℝ)))) =
      ENNReal.ofReal ((4 / 3 : ℝ) * cyc5Rho * X ^ (3 / 4 : ℝ)) := by
  set S := heckeParamBox 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)
  have hS_sub : S ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
    intro p hp
    have h0 := hp 0 (Set.mem_univ 0)
    have h2 := hp 2 (Set.mem_univ 2)
    have h3 := hp 3 (Set.mem_univ 3)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h2 h3
    exact ⟨h0.1, h2.1, lt_of_lt_of_le h2.2 (by linarith [Real.pi_pos]), h3.1, h3.2⟩
  let g : (Fin 4 → ℝ) → ENNReal := fun w =>
    ENNReal.ofReal ((‖heckeEmb1 (heckeLinEquiv.symm w)‖ ^ 2 *
      ‖heckeEmb2 (heckeLinEquiv.symm w)‖ ^ 2) ^ (-(1 / 4 : ℝ)))
  have hmeas_img : MeasurableSet (heckePolar '' S) :=
    MeasureTheory.measurable_image_of_fderivWithin
      (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
      (fun p hp => (hasFDerivAt_heckePolar (hS_sub hp).1).hasFDerivWithinAt)
      (injOn_heckePolar.mono hS_sub)
  have hmeas_pre : MeasurableSet (heckeLinEquiv ⁻¹' (heckePolar '' S)) :=
    heckeLinEquiv.toContinuousLinearMap.continuous.measurable hmeas_img
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hmeas_pre (fun _ _ => heckeLinEquiv.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    heckeLinEquiv.injective.injOn g
  have himg_eq : (⇑heckeLinEquiv.toContinuousLinearMap) '' (heckeLinEquiv ⁻¹' (heckePolar '' S)) =
      heckePolar '' S := Set.image_preimage_eq _ heckeLinEquiv.surjective
  rw [himg_eq] at hlin
  have hdet : |(heckeLinEquiv.toContinuousLinearMap).det| = 5 * Real.sqrt 5 / 4 := by
    change |LinearMap.det heckeLin| = _; exact abs_det_heckeLin
  simp only [hdet, g, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at hlin
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlin
  have hchg1 :
      (∫⁻ x in heckePrimarySet X, ENNReal.ofReal ((‖heckeEmb1 x‖ ^ 2 * ‖heckeEmb2 x‖ ^ 2) ^ (-(1 / 4 : ℝ)))) =
      ENNReal.ofReal (4 / (5 * Real.sqrt 5)) * ∫⁻ w in heckePolar '' S, g w := by
    change (∫⁻ x in heckeLinEquiv ⁻¹' (heckePolar '' S),
      ENNReal.ofReal ((‖heckeEmb1 x‖ ^ 2 * ‖heckeEmb2 x‖ ^ 2) ^ (-(1 / 4 : ℝ)))) = _
    rw [hlin, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : (4 / (5 * Real.sqrt 5)) * (5 * Real.sqrt 5 / 4) = 1 := by
      have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    rw [h1, ENNReal.ofReal_one, one_mul]
  rw [hchg1]
  have hpol := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
    (fun p hp => (hasFDerivAt_heckePolar (hS_sub hp).1).hasFDerivWithinAt)
    (injOn_heckePolar.mono hS_sub) g
  rw [hpol]
  have hcongr : ∀ p ∈ S,
      ENNReal.ofReal |(heckePolarDeriv p).det| * g (heckePolar p) =
      ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((p 0) ^ (-(1 / 4 : ℝ))) := by
    intro p hp
    rw [abs_det_heckePolarDeriv (hS_sub hp).1]
    congr 1
    dsimp only [g]
    rw [heckeEmb1_heckeLinEquiv_symm_polar, heckeEmb2_heckeLinEquiv_symm_polar]
    have hp0 := (hS_sub hp).1
    have hr1 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
    have hr2 : 0 < (p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) (Real.exp_pos _)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hr1.le, Real.norm_of_nonneg hr2.le,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
    have hu : ((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)) ^ 2 *
        ((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)) ^ 2 = p 0 := by
      have he : Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2) = 1 := by
        rw [← Real.exp_add, show p 1 / 2 + -(p 1) / 2 = 0 by ring, Real.exp_zero]
      have h4 : ((p 0) ^ (1 / 4 : ℝ)) ^ 4 = p 0 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      calc ((p 0) ^ (1 / 4 : ℝ) * Real.exp (p 1 / 2)) ^ 2 *
            ((p 0) ^ (1 / 4 : ℝ) * Real.exp (-(p 1) / 2)) ^ 2
          = ((p 0) ^ (1 / 4 : ℝ)) ^ 4 * (Real.exp (p 1 / 2) * Real.exp (-(p 1) / 2)) ^ 2 := by ring
        _ = p 0 := by rw [he, h4]; ring
    rw [hu]
  rw [setLIntegral_congr_fun (measurableSet_heckeParamBox _ _ _ _ _ _ _ _) hcongr,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  set R := Set.Ioc (0 : ℝ) X ×ˢ (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
    (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi)))
  have hpre : heckeFin4Equiv ⁻¹' R = S := by
    ext p
    rw [Set.mem_preimage, heckeFin4Equiv_apply]
    constructor
    · intro hp i _
      rcases hp with ⟨h0, h1, h2, h3⟩
      fin_cases i <;> assumption
    · intro hp
      exact ⟨hp 0 (Set.mem_univ 0), hp 1 (Set.mem_univ 1),
        hp 2 (Set.mem_univ 2), hp 3 (Set.mem_univ 3)⟩
  have hS_int : (∫⁻ p in S, ENNReal.ofReal ((p 0) ^ (-(1 / 4 : ℝ)))) =
      ENNReal.ofReal ((4 / 3 : ℝ) * X ^ (3 / 4 : ℝ) * (2 * Real.log phi) * (2 * Real.pi / 10) * (2 * Real.pi)) := by
    rw [← hpre]
    have hcomp : ∀ p : Fin 4 → ℝ, ENNReal.ofReal ((p 0) ^ (-(1 / 4 : ℝ))) =
        (fun q : ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal (q.1 ^ (-(1 / 4 : ℝ)))) (heckeFin4Equiv p) :=
      fun _ => rfl
    simp_rw [hcomp]
    rw [volume_preserving_heckeFin4Equiv.setLIntegral_comp_preimage_emb heckeFin4Equiv.measurableEmbedding
      (fun q : ℝ × ℝ × ℝ × ℝ => ENNReal.ofReal (q.1 ^ (-(1 / 4 : ℝ)))) R]
    rw [show R = Set.Ioc (0 : ℝ) X ×ˢ
        (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
          (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi))) from rfl]
    rw [← Measure.prod_restrict]
    rw [MeasureTheory.lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (by fun_prop)]
    rw [lintegral_rpow_neg_quarter_Ioc hX]
    have hT : (volume.prod (volume.prod volume))
        (Set.Ico (0 : ℝ) (2 * Real.log phi) ×ˢ
          (Set.Ico (0 : ℝ) (2 * Real.pi / 10) ×ˢ Set.Ico (0 : ℝ) (2 * Real.pi))) =
        ENNReal.ofReal ((2 * Real.log phi) * (2 * Real.pi / 10) * (2 * Real.pi)) := by
      rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, Real.volume_Ico]
      simp only [sub_zero]
      have hlog_nn : 0 ≤ 2 * Real.log phi := mul_nonneg (by norm_num) (Real.log_pos phi_gt_one).le
      rw [← mul_assoc, ← ENNReal.ofReal_mul hlog_nn, ← ENNReal.ofReal_mul (mul_nonneg hlog_nn (by positivity))]
    rw [hT, ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [hS_int, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold cyc5Rho
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring

/-! ### Section 4: Unified 4D Weighted Sector Counting via Shifted `q`-Cube Packing -/

/-- Sharp finite set of primary `Cyc5` elements in a 4D polar-hyperbolic sector. -/
noncomputable def cPrimarySector (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) : Finset Cyc5 := by
  classical
  exact (cPrimaryBall ⌊max N2 0⌋₊).filter fun x =>
    N1 < (cyc5Norm x : ℝ) ∧ (cyc5Norm x : ℝ) ≤ N2 ∧
    v1 ≤ heckeV x ∧ heckeV x < v2 ∧
    th1a ≤ heckeTh1 x ∧ heckeTh1 x < th1b ∧
    th2a ≤ heckeTh2 x ∧ heckeTh2 x < th2b

lemma mem_cPrimarySector_iff {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN0 : 0 ≤ N1) (hN : N1 ≤ N2)
    (hv1 : 0 ≤ v1) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2b : th2b ≤ 2 * Real.pi) (x : Cyc5) :
    x ∈ cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b ↔
      heckeCoord x ∈ heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b := by
  classical
  have hN2nn : 0 ≤ N2 := le_trans hN0 hN
  rw [mem_heckeSectorSet_iff hN0 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b]
  simp only [cPrimarySector, Finset.mem_filter, mem_cPrimaryBall, max_eq_left hN2nn,
    heckeEmb1_coord, heckeEmb2_coord, ← cyc5Norm_cast, heckeV, heckeTh1, heckeTh2]
  constructor
  · rintro ⟨⟨hp, _⟩, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨emb1_ne_zero hp.1, emb2_ne_zero hp.1, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨he1, _, h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hx0 : x ≠ 0 := fun h0 => by subst h0; simp at he1
    have h1p : 0 < ‖emb1 x‖ := norm_pos_iff.mpr he1
    have h2p : 0 < ‖emb2 x‖ := norm_pos_iff.mpr (emb2_ne_zero hx0)
    have hge1 : 1 ≤ ‖emb1 x‖ / ‖emb2 x‖ := by
      have : 0 ≤ Real.log (‖emb1 x‖ / ‖emb2 x‖) := le_trans hv1 h3
      rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log (div_pos h1p h2p)] at this
    have hlt2 : ‖emb1 x‖ / ‖emb2 x‖ < phi ^ 2 := by
      have : Real.log (‖emb1 x‖ / ‖emb2 x‖) < 2 * Real.log phi := lt_of_lt_of_le h4 hv2
      have hex := Real.exp_lt_exp.mpr this
      rw [Real.exp_log (div_pos h1p h2p)] at hex
      have hp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
        rw [show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
          ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
      rwa [hp2] at hex
    have hfloor : cyc5Norm x ≤ ⌊N2⌋₊ := Nat.le_floor h2
    exact ⟨⟨⟨hx0, (one_le_div h2p).mp hge1, (div_lt_iff₀ h2p).mp hlt2, lt_of_lt_of_le h6 h1b⟩, hfloor⟩,
      h1, h2, h3, h4, h5, h6, h7, h8⟩

open Classical in
/-- Elementary bound on the number of `Cyc5` points in a residue class mod `q` whose coordinates
satisfy `|cᵢ| ≤ B`. -/
lemma card_residue_box_le (q : ℕ) (hq : 1 ≤ q) (r : Cyc5) (B : ℕ) :
    (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
      Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).image
      (fun p : (ℤ × ℤ) × (ℤ × ℤ) => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5)) |>.filter
      (fun x => (q : Cyc5) ∣ (x - r))).card ≤ (2 * B / q + 2) ^ 4 := by
  classical
  have h1d : ∀ (a : ℤ), ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - a))).card ≤
      2 * B / q + 2 := by
    intro a
    let S1 := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - a))
    let f : ℤ → ℕ := fun t => ((t + (B : ℤ)).toNat) / q
    have hinj : Set.InjOn f (S1 : Set ℤ) := by
      intro t1 ht1 t2 ht2 hfeq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ht1 ht2
      have hdvd : (q : ℤ) ∣ (t1 - t2) := by
        have : t1 - t2 = (t1 - a) - (t2 - a) := by ring
        rw [this]; exact dvd_sub ht1.2 ht2.2
      have hmod : (t1 + B).toNat % q = (t2 + B).toNat % q := by
        rcases hdvd with ⟨k, hk⟩
        have h1 : ((t1 + B).toNat : ℤ) = t1 + B := Int.toNat_of_nonneg (by omega)
        have h2 : ((t2 + B).toNat : ℤ) = t2 + B := Int.toNat_of_nonneg (by omega)
        have hdiff : ((t1 + B).toNat : ℤ) - ((t2 + B).toNat : ℤ) = (q : ℤ) * k := by omega
        have hmodz : ((t1 + B).toNat : ℤ) % (q : ℤ) = ((t2 + B).toNat : ℤ) % (q : ℤ) := by
          have : ((t1 + B).toNat : ℤ) = ((t2 + B).toNat : ℤ) + (q : ℤ) * k := by omega
          rw [this, Int.add_mul_emod_self_left]
        exact_mod_cast hmodz
      have hnat : (t1 + B).toNat = (t2 + B).toNat := by
        have h1 := Nat.div_add_mod (t1 + B).toNat q
        have h2 := Nat.div_add_mod (t2 + B).toNat q
        dsimp only [f] at hfeq
        rw [hfeq, hmod] at h1
        exact h1.symm.trans h2
      have h1z : ((t1 + B).toNat : ℤ) = t1 + B := Int.toNat_of_nonneg (by omega)
      have h2z : ((t2 + B).toNat : ℤ) = t2 + B := Int.toNat_of_nonneg (by omega)
      omega
    have hmaps : S1.image f ⊆ Finset.range (2 * B / q + 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [Finset.mem_range]
      have hle : (t + (B : ℤ)).toNat ≤ 2 * B := by omega
      have hdiv := Nat.div_le_div_right (c := q) hle
      dsimp only [f]
      omega
    calc S1.card = (S1.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 * B / q + 2)).card := Finset.card_le_card hmaps
      _ = 2 * B / q + 2 := Finset.card_range _
  let T0 := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - r.c0))
  let T1 := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - r.c1))
  let T2 := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - r.c2))
  let T3 := (Finset.Icc (-(B : ℤ)) (B : ℤ)).filter (fun t => (q : ℤ) ∣ (t - r.c3))
  have hsub :
      (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
        Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).image
        (fun p => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5)) |>.filter
        (fun x => (q : Cyc5) ∣ (x - r))) ⊆
      ((T0 ×ˢ T1) ×ˢ (T2 ×ˢ T3)).image (fun p => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5)) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_image] at hx
    rcases hx with ⟨⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, hmem, rfl⟩, hdvd⟩
    have hd := (natCast_dvd_iff q _).mp hdvd
    simp only [Cyc5.sub_c0, Cyc5.sub_c1, Cyc5.sub_c2, Cyc5.sub_c3] at hd
    simp only [Finset.mem_product, Finset.mem_Icc] at hmem
    refine Finset.mem_image.mpr ⟨((x0, x1), (x2, x3)), ?_, rfl⟩
    simp only [T0, T1, T2, T3, Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hmem.1.1, hd.1⟩, ⟨hmem.1.2, hd.2.1⟩⟩, ⟨⟨hmem.2.1, hd.2.2.1⟩, ⟨hmem.2.2, hd.2.2.2⟩⟩⟩
  calc _ ≤ (((T0 ×ˢ T1) ×ˢ (T2 ×ˢ T3)).image (fun p => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5))).card :=
        Finset.card_le_card hsub
    _ ≤ ((T0 ×ˢ T1) ×ˢ (T2 ×ˢ T3)).card := Finset.card_image_le
    _ = T0.card * T1.card * (T2.card * T3.card) := by simp [Finset.card_product]
    _ ≤ (2 * B / q + 2) * (2 * B / q + 2) * ((2 * B / q + 2) * (2 * B / q + 2)) := by
        gcongr
        · exact h1d r.c0
        · exact h1d r.c1
        · exact h1d r.c2
        · exact h1d r.c3
    _ = (2 * B / q + 2) ^ 4 := by ring

noncomputable def heckeBadCore1 (q : ℕ) (N2 : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹'
    (Set.univ.pi ![Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)), Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)),
                   Set.Icc (-(3 * N2 ^ (1 / 4 : ℝ))) (3 * N2 ^ (1 / 4 : ℝ)),
                   Set.Icc (-(3 * N2 ^ (1 / 4 : ℝ))) (3 * N2 ^ (1 / 4 : ℝ))])

noncomputable def heckeBadCore2 (q : ℕ) (N2 : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹'
    (Set.univ.pi ![Set.Icc (-(3 * N2 ^ (1 / 4 : ℝ))) (3 * N2 ^ (1 / 4 : ℝ)),
                   Set.Icc (-(3 * N2 ^ (1 / 4 : ℝ))) (3 * N2 ^ (1 / 4 : ℝ)),
                   Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)), Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ))])

noncomputable def heckeBadUSlab (q : ℕ) (N0 N2 : ℝ) : Set (Fin 4 → ℝ) :=
  heckeSectorSet (max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)))
    (N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) (-2) (2 * Real.log phi + 3) 0 (2 * Real.pi) 0 (2 * Real.pi)

noncomputable def heckeBadVSlab (q : ℕ) (N2 c : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹' (heckePolar ''
    {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ |p 1 - c| ≤ 256 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ)) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)})

noncomputable def heckeBadTh1Slab (q : ℕ) (N2 c : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹' (heckePolar ''
    {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ |p 2 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ)) ∧
      p 3 ∈ Set.Ico 0 (2 * Real.pi)})

noncomputable def heckeBadTh2Slab (q : ℕ) (N2 c : ℝ) : Set (Fin 4 → ℝ) :=
  heckeLinEquiv ⁻¹' (heckePolar ''
    {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi) ∧
      |p 3 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))})

noncomputable def heckeBadSet (q : ℕ) (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ) : Set (Fin 4 → ℝ) :=
  heckeBadCore1 q N2 ∪ heckeBadCore2 q N2 ∪ heckeBadUSlab q N1 N2 ∪ heckeBadUSlab q N2 N2 ∪
  heckeBadVSlab q N2 v1 ∪ heckeBadVSlab q N2 v2 ∪
  heckeBadTh1Slab q N2 th1a ∪ heckeBadTh1Slab q N2 th1b ∪ heckeBadTh1Slab q N2 0 ∪ heckeBadTh1Slab q N2 (2 * Real.pi) ∪
  heckeBadTh2Slab q N2 th2a ∪ heckeBadTh2Slab q N2 th2b ∪ heckeBadTh2Slab q N2 0 ∪ heckeBadTh2Slab q N2 (2 * Real.pi)

set_option maxHeartbeats 1200000 in
lemma hecke_bdy_point_mem_badSet
    {q : ℕ} (hq : 1 ≤ q) {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN1 : 0 ≤ N1) (hN2 : 1 ≤ N2)
    (hv1 : 0 ≤ v1) (hv2 : v2 ≤ 2 * Real.log phi)
    (h1a : 0 ≤ th1a) (h1b : th1b ≤ 2 * Real.pi / 10)
    (h2a : 0 ≤ th2a) (h2b : th2b ≤ 2 * Real.pi)
    (hsmall : 100 * (q : ℝ) < N2 ^ (1 / 4 : ℝ))
    {x : Cyc5} {y1 z : Fin 4 → ℝ}
    (hy1_cube : y1 ∈ heckeCube q x)
    (hy1_S : y1 ∈ heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b)
    (hx_not_int : ¬(heckeCube q x ⊆ heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b ∧
      40 * (q : ℝ) ≤ ‖emb1 x‖ ∧ 40 * (q : ℝ) ≤ ‖emb2 x‖))
    (hz_cube : z ∈ heckeCube q x) :
    z ∈ heckeBadSet q N1 N2 v1 v2 th1a th1b th2a th2b := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN2pos : (0 : ℝ) < N2 := by linarith
  set S := heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b
  set R0 : ℝ := N2 ^ (1 / 4 : ℝ)
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hN2pos _
  have hR0_pow4 : R0 ^ 4 = N2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN2pos.le]; norm_num
  have hR0_pow3 : R0 ^ 3 = N2 ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN2pos.le]; norm_num
  set Core1 := heckeBadCore1 q N2
  set Core2 := heckeBadCore2 q N2
  set U_slab1 := heckeBadUSlab q N1 N2
  set U_slab2 := heckeBadUSlab q N2 N2
  let mkVSlab := heckeBadVSlab q N2
  let mkTh1Slab := heckeBadTh1Slab q N2
  let mkTh2Slab := heckeBadTh2Slab q N2
  change z ∈ Core1 ∪ Core2 ∪ U_slab1 ∪ U_slab2 ∪ mkVSlab v1 ∪ mkVSlab v2 ∪
    mkTh1Slab th1a ∪ mkTh1Slab th1b ∪ mkTh1Slab 0 ∪ mkTh1Slab (2 * Real.pi) ∪
    mkTh2Slab th2a ∪ mkTh2Slab th2b ∪ mkTh2Slab 0 ∪ mkTh2Slab (2 * Real.pi)
  have hS1 := (mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b y1).mp hy1_S
  have h1p1 : 0 < ‖heckeEmb1 y1‖ := norm_pos_iff.mpr hS1.1
  have h2p1 : 0 < ‖heckeEmb2 y1‖ := norm_pos_iff.mpr hS1.2.1
  have hge1_y1 : 1 ≤ ‖heckeEmb1 y1‖ / ‖heckeEmb2 y1‖ := by
    have : 0 ≤ Real.log (‖heckeEmb1 y1‖ / ‖heckeEmb2 y1‖) := le_trans hv1 hS1.2.2.2.2.1
    rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log (div_pos h1p1 h2p1)] at this
  have hlt2_y1 : ‖heckeEmb1 y1‖ / ‖heckeEmb2 y1‖ < phi ^ 2 := by
    have : Real.log (‖heckeEmb1 y1‖ / ‖heckeEmb2 y1‖) < 2 * Real.log phi :=
      lt_of_lt_of_le hS1.2.2.2.2.2.1 hv2
    have hex := Real.exp_lt_exp.mpr this
    rw [Real.exp_log (div_pos h1p1 h2p1)] at hex
    have hp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
      rw [show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
        ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
    rwa [hp2] at hex
  have hy1_norm2 : ‖heckeEmb2 y1‖ ≤ R0 := by
    have h4 : ‖heckeEmb2 y1‖ ^ 4 ≤ R0 ^ 4 := by
      rw [hR0_pow4]
      have hle : ‖heckeEmb2 y1‖ ≤ ‖heckeEmb1 y1‖ := (one_le_div h2p1).mp hge1_y1
      have hsq : ‖heckeEmb2 y1‖ ^ 2 ≤ ‖heckeEmb1 y1‖ ^ 2 := by nlinarith only [hle, h2p1]
      calc ‖heckeEmb2 y1‖ ^ 4 = ‖heckeEmb2 y1‖ ^ 2 * ‖heckeEmb2 y1‖ ^ 2 := by ring
        _ ≤ ‖heckeEmb1 y1‖ ^ 2 * ‖heckeEmb2 y1‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ ≤ N2 := hS1.2.2.2.1
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hR0_pos.le h4
  have hy1_norm1 : ‖heckeEmb1 y1‖ ≤ phi * R0 := by
    have h4 : ‖heckeEmb1 y1‖ ^ 4 ≤ (phi * R0) ^ 4 := by
      rw [mul_pow, hR0_pow4]
      have h1lt : ‖heckeEmb1 y1‖ < phi ^ 2 * ‖heckeEmb2 y1‖ := (div_lt_iff₀ h2p1).mp hlt2_y1
      have hsq : ‖heckeEmb1 y1‖ ^ 2 ≤ phi ^ 4 * ‖heckeEmb2 y1‖ ^ 2 := by
        have := sq_le_sq' (by nlinarith only [h1p1, h2p1, sq_pos_of_pos phi_pos]) h1lt.le
        simpa [mul_pow, ← pow_mul] using this
      calc ‖heckeEmb1 y1‖ ^ 4 = ‖heckeEmb1 y1‖ ^ 2 * ‖heckeEmb1 y1‖ ^ 2 := by ring
        _ ≤ ‖heckeEmb1 y1‖ ^ 2 * (phi ^ 4 * ‖heckeEmb2 y1‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = phi ^ 4 * (‖heckeEmb1 y1‖ ^ 2 * ‖heckeEmb2 y1‖ ^ 2) := by ring
        _ ≤ phi ^ 4 * N2 := mul_le_mul_of_nonneg_left hS1.2.2.2.1 (by positivity)
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_pos phi_pos hR0_pos).le h4
  have hdz := heckeEmb_sub_le_of_mem_heckeCube hz_cube
  have hdy1 := heckeEmb_sub_le_of_mem_heckeCube hy1_cube
  have hzy1_1 : ‖heckeEmb1 z - heckeEmb1 y1‖ ≤ 8 * (q : ℝ) := by
    calc ‖heckeEmb1 z - heckeEmb1 y1‖
        = ‖(heckeEmb1 z - emb1 x) - (heckeEmb1 y1 - emb1 x)‖ := by congr 1; ring
      _ ≤ ‖heckeEmb1 z - emb1 x‖ + ‖heckeEmb1 y1 - emb1 x‖ := norm_sub_le _ _
      _ ≤ 8 * (q : ℝ) := by linarith only [hdz.1, hdy1.1]
  have hzy1_2 : ‖heckeEmb2 z - heckeEmb2 y1‖ ≤ 8 * (q : ℝ) := by
    calc ‖heckeEmb2 z - heckeEmb2 y1‖
        = ‖(heckeEmb2 z - emb2 x) - (heckeEmb2 y1 - emb2 x)‖ := by congr 1; ring
      _ ≤ ‖heckeEmb2 z - emb2 x‖ + ‖heckeEmb2 y1 - emb2 x‖ := norm_sub_le _ _
      _ ≤ 8 * (q : ℝ) := by linarith only [hdz.2, hdy1.2]
  have hz_norm1 : ‖heckeEmb1 z‖ ≤ 3 * R0 := by
    have hsub := norm_sub_norm_le (heckeEmb1 z) (heckeEmb1 y1)
    nlinarith only [hsub, hzy1_1, hy1_norm1, phi_bounds.2, hR0_pos, hsmall]
  have hz_norm2 : ‖heckeEmb2 z‖ ≤ 3 * R0 := by
    have hsub := norm_sub_norm_le (heckeEmb2 z) (heckeEmb2 y1)
    linarith only [hsub, hzy1_2, hy1_norm2, hsmall]
  by_cases hcore1 : ‖emb1 x‖ < 40 * (q : ℝ)
  · -- z ∈ Core1
    have hz1_le : ‖heckeEmb1 z‖ ≤ 44 * (q : ℝ) := by
      have := norm_sub_norm_le (heckeEmb1 z) (emb1 x); linarith [hdz.1]
    have hmem_c1 : z ∈ Core1 := by
      intro i _
      fin_cases i
      · simp only [heckeLinEquiv_apply, heckeLin_apply_0, Matrix.cons_val_zero, Set.mem_Icc]
        exact abs_le.mp ((Complex.abs_re_le_norm _).trans hz1_le)
      · simp only [heckeLinEquiv_apply, heckeLin_apply_1, Matrix.cons_val_one, Matrix.head_cons, Set.mem_Icc]
        exact abs_le.mp ((Complex.abs_im_le_norm _).trans hz1_le)
      · simp only [heckeLinEquiv_apply, heckeLin_apply_2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Set.mem_Icc]
        exact abs_le.mp ((Complex.abs_re_le_norm _).trans hz_norm2)
      · simp only [heckeLinEquiv_apply, heckeLin_apply_3, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Set.mem_Icc]
        exact abs_le.mp ((Complex.abs_im_le_norm _).trans hz_norm2)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hmem_c1))))))))))))
  · push_neg at hcore1
    by_cases hcore2 : ‖emb2 x‖ < 40 * (q : ℝ)
    · have hz2_le : ‖heckeEmb2 z‖ ≤ 44 * (q : ℝ) := by
        have := norm_sub_norm_le (heckeEmb2 z) (emb2 x); linarith [hdz.2]
      have hmem_c2 : z ∈ Core2 := by
        intro i _
        fin_cases i
        · simp only [heckeLinEquiv_apply, heckeLin_apply_0, Matrix.cons_val_zero, Set.mem_Icc]
          exact abs_le.mp ((Complex.abs_re_le_norm _).trans hz_norm1)
        · simp only [heckeLinEquiv_apply, heckeLin_apply_1, Matrix.cons_val_one, Matrix.head_cons, Set.mem_Icc]
          exact abs_le.mp ((Complex.abs_im_le_norm _).trans hz_norm1)
        · simp only [heckeLinEquiv_apply, heckeLin_apply_2, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Set.mem_Icc]
          exact abs_le.mp ((Complex.abs_re_le_norm _).trans hz2_le)
        · simp only [heckeLinEquiv_apply, heckeLin_apply_3, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Set.mem_Icc]
          exact abs_le.mp ((Complex.abs_im_le_norm _).trans hz2_le)
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hmem_c2))))))))))))
    · push_neg at hcore2
      -- Now 40 q ≤ ‖emb1 x‖ and 40 q ≤ ‖emb2 x‖, so heckeCube q x is NOT ⊆ S!
      have hnot_sub : ¬ (heckeCube q x ⊆ S) := by
        intro hsub; exact hx_not_int ⟨hsub, hcore1, hcore2⟩
      rw [Set.not_subset] at hnot_sub
      rcases hnot_sub with ⟨y2, hy2_cube, hy2_notS⟩
      -- Uniform norm comparison across all w ∈ heckeCube q x
      have hcube_norms : ∀ w ∈ heckeCube q x,
          36 * (q : ℝ) ≤ ‖heckeEmb1 w‖ ∧ 36 * (q : ℝ) ≤ ‖heckeEmb2 w‖ ∧
          (9 / 10 : ℝ) * ‖emb1 x‖ ≤ ‖heckeEmb1 w‖ ∧ ‖heckeEmb1 w‖ ≤ (11 / 10 : ℝ) * ‖emb1 x‖ ∧
          (9 / 10 : ℝ) * ‖emb2 x‖ ≤ ‖heckeEmb2 w‖ ∧ ‖heckeEmb2 w‖ ≤ (11 / 10 : ℝ) * ‖emb2 x‖ := by
        intro w hw
        have hdw := heckeEmb_sub_le_of_mem_heckeCube hw
        have h1a' := norm_sub_norm_le (emb1 x) (heckeEmb1 w)
        have h1b' := norm_sub_norm_le (heckeEmb1 w) (emb1 x)
        have h2a' := norm_sub_norm_le (emb2 x) (heckeEmb2 w)
        have h2b' := norm_sub_norm_le (heckeEmb2 w) (emb2 x)
        rw [norm_sub_rev] at h1a' h2a'
        exact ⟨by linarith [hdw.1], by linarith [hdw.2], by linarith [hdw.1],
          by linarith [hdw.1], by linarith [hdw.2], by linarith [hdw.2]⟩
      have hz_n := hcube_norms z hz_cube
      have hy1_n := hcube_norms y1 hy1_cube
      have hy2_n := hcube_norms y2 hy2_cube
      set uz := ‖heckeEmb1 z‖ ^ 2 * ‖heckeEmb2 z‖ ^ 2
      set vz := Real.log (‖heckeEmb1 z‖ / ‖heckeEmb2 z‖)
      have hz1_pos : 0 < ‖heckeEmb1 z‖ := by linarith
      have hz2_pos : 0 < ‖heckeEmb2 z‖ := by linarith
      have huz_pos : 0 < uz := mul_pos (sq_pos_of_pos hz1_pos) (sq_pos_of_pos hz2_pos)
      have hz_ratio_lo : (1 / 4 : ℝ) ≤ ‖heckeEmb1 z‖ / ‖heckeEmb2 z‖ := by
        rw [le_div_iff₀ hz2_pos]
        have h1 : ‖heckeEmb2 y1‖ ≤ ‖heckeEmb1 y1‖ := (one_le_div h2p1).mp hge1_y1
        have ha : ‖heckeEmb1 y1‖ ≤ 2 * ‖heckeEmb1 z‖ := by
          linarith only [hz_n.2.2.1, hy1_n.2.2.2.1, norm_nonneg (emb1 x)]
        have hb : ‖heckeEmb2 z‖ ≤ 2 * ‖heckeEmb2 y1‖ := by
          linarith only [hz_n.2.2.2.2.2, hy1_n.2.2.2.2.1, norm_nonneg (emb2 x)]
        linarith only [h1, ha, hb]
      have hz_ratio_hi : ‖heckeEmb1 z‖ / ‖heckeEmb2 z‖ ≤ 4 * phi ^ 2 := by
        rw [div_le_iff₀ hz2_pos]
        have h1 : ‖heckeEmb1 y1‖ < phi ^ 2 * ‖heckeEmb2 y1‖ := (div_lt_iff₀ h2p1).mp hlt2_y1
        have hp2 : 0 < phi ^ 2 := sq_pos_of_pos phi_pos
        have ha : ‖heckeEmb1 z‖ ≤ 2 * ‖heckeEmb1 y1‖ := by
          linarith only [hz_n.2.2.2.1, hy1_n.2.2.1, norm_nonneg (emb1 x)]
        have hb : ‖heckeEmb2 y1‖ ≤ 2 * ‖heckeEmb2 z‖ := by
          linarith only [hz_n.2.2.2.2.1, hy1_n.2.2.2.2.2, norm_nonneg (emb2 x)]
        nlinarith only [h1, hp2, ha, hb]
      have huz_le : uz ≤ 16 * N2 := by
        have h1 : ‖heckeEmb1 z‖ ≤ 2 * ‖heckeEmb1 y1‖ := by
          linarith only [hz_n.2.2.2.1, hy1_n.2.2.1, norm_nonneg (emb1 x)]
        have h2 : ‖heckeEmb2 z‖ ≤ 2 * ‖heckeEmb2 y1‖ := by
          linarith only [hz_n.2.2.2.2.2, hy1_n.2.2.2.2.1, norm_nonneg (emb2 x)]
        have hsq1 : ‖heckeEmb1 z‖ ^ 2 ≤ 4 * ‖heckeEmb1 y1‖ ^ 2 := by nlinarith only [h1, hz1_pos, h1p1]
        have hsq2 : ‖heckeEmb2 z‖ ^ 2 ≤ 4 * ‖heckeEmb2 y1‖ ^ 2 := by nlinarith only [h2, hz2_pos, h2p1]
        calc uz = ‖heckeEmb1 z‖ ^ 2 * ‖heckeEmb2 z‖ ^ 2 := rfl
          _ ≤ (4 * ‖heckeEmb1 y1‖ ^ 2) * (4 * ‖heckeEmb2 y1‖ ^ 2) :=
              mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
          _ = 16 * (‖heckeEmb1 y1‖ ^ 2 * ‖heckeEmb2 y1‖ ^ 2) := by ring
          _ ≤ 16 * N2 := by linarith only [hS1.2.2.2.1]
      have hvz_lo : -2 ≤ vz := by
        have hexp : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have he2 : (4 : ℝ) ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith only [he1]
          rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
        calc (-2 : ℝ) = Real.log (Real.exp (-2)) := (Real.log_exp _).symm
          _ ≤ Real.log (1 / 4) := Real.log_le_log (Real.exp_pos _) hexp
          _ ≤ vz := Real.log_le_log (by norm_num) hz_ratio_lo
      have hvz_hi : vz ≤ 2 * Real.log phi + 2 := by
        have h4le : (4 : ℝ) ≤ Real.exp 2 := by
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]; nlinarith only [he1]
        have hp2 : Real.exp (2 * Real.log phi + 2) = phi ^ 2 * Real.exp 2 := by
          rw [Real.exp_add, show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
            ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
        calc vz ≤ Real.log (4 * phi ^ 2) := Real.log_le_log (div_pos hz1_pos hz2_pos) hz_ratio_hi
          _ ≤ Real.log (phi ^ 2 * Real.exp 2) :=
              Real.log_le_log (mul_pos (by norm_num) (sq_pos_of_pos phi_pos))
                (by nlinarith only [h4le, sq_pos_of_pos phi_pos])
          _ = 2 * Real.log phi + 2 := by rw [← hp2, Real.log_exp]
      -- Lower bound on ‖heckeEmb1 w‖, ‖heckeEmb2 w‖ in terms of uz^(1/4) for all w ∈ heckeCube q x
      have huz4_pos : 0 < uz ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos huz_pos _
      have huz4_pow4 : (uz ^ (1 / 4 : ℝ)) ^ 4 = uz := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul huz_pos.le]; norm_num
      have hz1_ge : (1 / 2 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ ‖heckeEmb1 z‖ := by
        have h4 : ((1 / 2 : ℝ) * uz ^ (1 / 4 : ℝ)) ^ 4 ≤ ‖heckeEmb1 z‖ ^ 4 := by
          rw [mul_pow, huz4_pow4]
          have h2le : ‖heckeEmb2 z‖ ≤ 4 * ‖heckeEmb1 z‖ := by
            have h := (le_div_iff₀ hz2_pos).mp hz_ratio_lo; linarith only [h]
          have hsq : ‖heckeEmb2 z‖ ^ 2 ≤ 16 * ‖heckeEmb1 z‖ ^ 2 := by
            nlinarith only [h2le, hz1_pos, hz2_pos]
          dsimp [uz]
          have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖heckeEmb1 z‖)
          linarith only [this]
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hz1_pos.le h4
      have hz2_ge : (1 / 4 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ ‖heckeEmb2 z‖ := by
        have h4 : ((1 / 4 : ℝ) * uz ^ (1 / 4 : ℝ)) ^ 4 ≤ ‖heckeEmb2 z‖ ^ 4 := by
          rw [mul_pow, huz4_pow4]
          have hphi2 : phi ^ 2 < 4 := by rw [phi_sq]; linarith only [phi_bounds.2]
          have h1le : ‖heckeEmb1 z‖ ≤ 16 * ‖heckeEmb2 z‖ := by
            have h := (div_le_iff₀ hz2_pos).mp hz_ratio_hi
            nlinarith only [h, hphi2, hz2_pos]
          have hsq : ‖heckeEmb1 z‖ ^ 2 ≤ 256 * ‖heckeEmb2 z‖ ^ 2 := by
            nlinarith only [h1le, hz1_pos, hz2_pos]
          dsimp [uz]
          have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖heckeEmb2 z‖)
          linarith only [this]
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hz2_pos.le h4
      have hw_ge : ∀ w ∈ heckeCube q x,
          (1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ ‖heckeEmb1 w‖ ∧
          (1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ ‖heckeEmb2 w‖ := by
        intro w hw
        have hn := hcube_norms w hw
        constructor
        · linarith only [hn.2.2.1, hz_n.2.2.2.1, hz1_ge, norm_nonneg (emb1 x)]
        · linarith only [hn.2.2.2.2.1, hz_n.2.2.2.2.2, hz2_ge, norm_nonneg (emb2 x)]
      -- Polar representation of z
      have hz_polar : ∃ pz : Fin 4 → ℝ,
          pz 0 = uz ∧ pz 1 = vz ∧ pz 2 = arg2Pi (heckeEmb1 z) ∧ pz 3 = arg2Pi (heckeEmb2 z) ∧
          heckeLinEquiv z = heckePolar pz := by
        have hmem_full : z ∈ heckeSectorSet 0 (16 * N2) (-2) (2 * Real.log phi + 3) 0 (2 * Real.pi) 0 (2 * Real.pi) := by
          rw [mem_heckeSectorSet_iff le_rfl le_rfl le_rfl le_rfl le_rfl]
          exact ⟨norm_pos_iff.mp hz1_pos, norm_pos_iff.mp hz2_pos, huz_pos, huz_le, hvz_lo, by linarith,
            arg2Pi_nonneg _, arg2Pi_lt_two_pi _, arg2Pi_nonneg _, arg2Pi_lt_two_pi _⟩
        rcases hmem_full with ⟨pz, hpz, hpeq⟩
        -- Wait: we know pz explicitly!
        refine ⟨![uz, vz, arg2Pi (heckeEmb1 z), arg2Pi (heckeEmb2 z)], rfl, rfl, rfl, rfl, ?_⟩
        -- Exact same algebra as in mem_heckeSectorSet_iff
        have hu4 : uz ^ (1 / 4 : ℝ) = Real.sqrt (‖heckeEmb1 z‖ * ‖heckeEmb2 z‖) := by
          have hsq : (uz ^ (1 / 4 : ℝ)) ^ 2 = ‖heckeEmb1 z‖ * ‖heckeEmb2 z‖ := by
            have h4 : ((uz ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (‖heckeEmb1 z‖ * ‖heckeEmb2 z‖) ^ 2 := by
              calc ((uz ^ (1 / 4 : ℝ)) ^ 2) ^ 2 = (uz ^ (1 / 4 : ℝ)) ^ 4 := by ring
                _ = uz := huz4_pow4
                _ = (‖heckeEmb1 z‖ * ‖heckeEmb2 z‖) ^ 2 := by dsimp [uz]; ring
            exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h4
          rw [← hsq, Real.sqrt_sq (by positivity)]
        have hexp1 : Real.exp (vz / 2) = Real.sqrt (‖heckeEmb1 z‖ / ‖heckeEmb2 z‖) := by
          have hsq : Real.exp (vz / 2) ^ 2 = ‖heckeEmb1 z‖ / ‖heckeEmb2 z‖ := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (vz / 2) = vz by push_cast; ring,
              Real.exp_log (div_pos hz1_pos hz2_pos)]
          rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
        have hexp2 : Real.exp (-vz / 2) = Real.sqrt (‖heckeEmb2 z‖ / ‖heckeEmb1 z‖) := by
          have hsq : Real.exp (-vz / 2) ^ 2 = ‖heckeEmb2 z‖ / ‖heckeEmb1 z‖ := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (-vz / 2) = -vz by push_cast; ring,
              Real.exp_neg, Real.exp_log (div_pos hz1_pos hz2_pos), inv_div]
          rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
        have hr1 : uz ^ (1 / 4 : ℝ) * Real.exp (vz / 2) = ‖heckeEmb1 z‖ := by
          rw [hu4, hexp1, ← Real.sqrt_mul (by positivity)]
          have : ‖heckeEmb1 z‖ * ‖heckeEmb2 z‖ * (‖heckeEmb1 z‖ / ‖heckeEmb2 z‖) = ‖heckeEmb1 z‖ ^ 2 := by
            field_simp
          rw [this, Real.sqrt_sq hz1_pos.le]
        have hr2 : uz ^ (1 / 4 : ℝ) * Real.exp (-vz / 2) = ‖heckeEmb2 z‖ := by
          rw [hu4, hexp2, ← Real.sqrt_mul (by positivity)]
          have : ‖heckeEmb1 z‖ * ‖heckeEmb2 z‖ * (‖heckeEmb2 z‖ / ‖heckeEmb1 z‖) = ‖heckeEmb2 z‖ ^ 2 := by
            field_simp
          rw [this, Real.sqrt_sq hz2_pos.le]
        have hre1 : (heckeEmb1 z).re = ‖heckeEmb1 z‖ * Real.cos (arg2Pi (heckeEmb1 z)) := by
          have := congrArg Complex.re (exp_arg2Pi_mul_I (heckeEmb1 z) (norm_pos_iff.mp hz1_pos))
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at this
          exact this.symm
        have him1 : (heckeEmb1 z).im = ‖heckeEmb1 z‖ * Real.sin (arg2Pi (heckeEmb1 z)) := by
          have := congrArg Complex.im (exp_arg2Pi_mul_I (heckeEmb1 z) (norm_pos_iff.mp hz1_pos))
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at this
          exact this.symm
        have hre2 : (heckeEmb2 z).re = ‖heckeEmb2 z‖ * Real.cos (arg2Pi (heckeEmb2 z)) := by
          have := congrArg Complex.re (exp_arg2Pi_mul_I (heckeEmb2 z) (norm_pos_iff.mp hz2_pos))
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at this
          exact this.symm
        have him2 : (heckeEmb2 z).im = ‖heckeEmb2 z‖ * Real.sin (arg2Pi (heckeEmb2 z)) := by
          have := congrArg Complex.im (exp_arg2Pi_mul_I (heckeEmb2 z) (norm_pos_iff.mp hz2_pos))
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, add_zero] at this
          exact this.symm
        ext i
        fin_cases i
        · change (heckeLinEquiv z) 0 = uz ^ (1 / 4 : ℝ) * Real.exp (vz / 2) * Real.cos (arg2Pi (heckeEmb1 z))
          rw [heckeLinEquiv_apply, heckeLin_apply_0, hre1, hr1]
        · change (heckeLinEquiv z) 1 = uz ^ (1 / 4 : ℝ) * Real.exp (vz / 2) * Real.sin (arg2Pi (heckeEmb1 z))
          rw [heckeLinEquiv_apply, heckeLin_apply_1, him1, hr1]
        · change (heckeLinEquiv z) 2 = uz ^ (1 / 4 : ℝ) * Real.exp (-vz / 2) * Real.cos (arg2Pi (heckeEmb2 z))
          rw [heckeLinEquiv_apply, heckeLin_apply_2, hre2, hr2]
        · change (heckeLinEquiv z) 3 = uz ^ (1 / 4 : ℝ) * Real.exp (-vz / 2) * Real.sin (arg2Pi (heckeEmb2 z))
          rw [heckeLinEquiv_apply, heckeLin_apply_3, him2, hr2]
      rcases hz_polar with ⟨pz, hpz0, hpz1, hpz2, hpz3, hpz_eq⟩
      -- Perturbation bounds between any w ∈ {y1, y2} and z
      have hdiff_w : ∀ w ∈ heckeCube q x,
          |‖heckeEmb1 z‖ ^ 2 * ‖heckeEmb2 z‖ ^ 2 - ‖heckeEmb1 w‖ ^ 2 * ‖heckeEmb2 w‖ ^ 2| ≤
            2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) ∧
          |vz - Real.log (‖heckeEmb1 w‖ / ‖heckeEmb2 w‖)| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) ∧
          (|arg2Pi (heckeEmb1 z) - arg2Pi (heckeEmb1 w)| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) ∨
           |arg2Pi (heckeEmb1 z) - arg2Pi (heckeEmb1 w) - 2 * Real.pi| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) ∨
           |arg2Pi (heckeEmb1 z) - arg2Pi (heckeEmb1 w) + 2 * Real.pi| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) ∧
          (|arg2Pi (heckeEmb2 z) - arg2Pi (heckeEmb2 w)| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) ∨
           |arg2Pi (heckeEmb2 z) - arg2Pi (heckeEmb2 w) - 2 * Real.pi| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) ∨
           |arg2Pi (heckeEmb2 z) - arg2Pi (heckeEmb2 w) + 2 * Real.pi| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) := by
        intro w hw
        have hdw := heckeEmb_sub_le_of_mem_heckeCube hw
        have hzw1 : ‖heckeEmb1 z - heckeEmb1 w‖ ≤ 8 * (q : ℝ) := by
          calc ‖heckeEmb1 z - heckeEmb1 w‖ = ‖(heckeEmb1 z - emb1 x) - (heckeEmb1 w - emb1 x)‖ := by congr 1; ring
            _ ≤ ‖heckeEmb1 z - emb1 x‖ + ‖heckeEmb1 w - emb1 x‖ := norm_sub_le _ _
            _ ≤ 8 * (q : ℝ) := by linarith only [hdz.1, hdw.1]
        have hzw2 : ‖heckeEmb2 z - heckeEmb2 w‖ ≤ 8 * (q : ℝ) := by
          calc ‖heckeEmb2 z - heckeEmb2 w‖ = ‖(heckeEmb2 z - emb2 x) - (heckeEmb2 w - emb2 x)‖ := by congr 1; ring
            _ ≤ ‖heckeEmb2 z - emb2 x‖ + ‖heckeEmb2 w - emb2 x‖ := norm_sub_le _ _
            _ ≤ 8 * (q : ℝ) := by linarith only [hdz.2, hdw.2]
        have hw1_le : ‖heckeEmb1 w‖ ≤ 4 * R0 := by
          have h := norm_sub_norm_le (heckeEmb1 w) (heckeEmb1 z); rw [norm_sub_rev] at h
          linarith only [h, hzw1, hz_norm1, hsmall]
        have hw2_le : ‖heckeEmb2 w‖ ≤ 4 * R0 := by
          have h := norm_sub_norm_le (heckeEmb2 w) (heckeEmb2 z); rw [norm_sub_rev] at h
          linarith only [h, hzw2, hz_norm2, hsmall]
        have hwg := hw_ge w hw
        have hzg := hw_ge z hz_cube
        have hR_pos : 0 < (1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ) := by positivity
        have hinv_u : ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ))⁻¹ = 8 * uz ^ (-(1 / 4 : ℝ)) := by
          rw [mul_inv, Real.rpow_neg huz_pos.le]; norm_num
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- u-perturbation
          have hd1 : |‖heckeEmb1 z‖ - ‖heckeEmb1 w‖| ≤ 8 * (q : ℝ) :=
            (abs_norm_sub_norm_le _ _).trans hzw1
          have hd2 : |‖heckeEmb2 z‖ - ‖heckeEmb2 w‖| ≤ 8 * (q : ℝ) :=
            (abs_norm_sub_norm_le _ _).trans hzw2
          have hsplit : ‖heckeEmb1 z‖ ^ 2 * ‖heckeEmb2 z‖ ^ 2 - ‖heckeEmb1 w‖ ^ 2 * ‖heckeEmb2 w‖ ^ 2 =
              (‖heckeEmb1 z‖ - ‖heckeEmb1 w‖) * (‖heckeEmb1 z‖ + ‖heckeEmb1 w‖) * ‖heckeEmb2 z‖ ^ 2 +
              ‖heckeEmb1 w‖ ^ 2 * (‖heckeEmb2 z‖ - ‖heckeEmb2 w‖) * (‖heckeEmb2 z‖ + ‖heckeEmb2 w‖) := by ring
          rw [hsplit]
          calc |((‖heckeEmb1 z‖ - ‖heckeEmb1 w‖) * (‖heckeEmb1 z‖ + ‖heckeEmb1 w‖) * ‖heckeEmb2 z‖ ^ 2) +
                (‖heckeEmb1 w‖ ^ 2 * (‖heckeEmb2 z‖ - ‖heckeEmb2 w‖) * (‖heckeEmb2 z‖ + ‖heckeEmb2 w‖))|
              ≤ |(‖heckeEmb1 z‖ - ‖heckeEmb1 w‖) * (‖heckeEmb1 z‖ + ‖heckeEmb1 w‖) * ‖heckeEmb2 z‖ ^ 2| +
                |‖heckeEmb1 w‖ ^ 2 * (‖heckeEmb2 z‖ - ‖heckeEmb2 w‖) * (‖heckeEmb2 z‖ + ‖heckeEmb2 w‖)| := abs_add_le _ _
            _ = |‖heckeEmb1 z‖ - ‖heckeEmb1 w‖| * (‖heckeEmb1 z‖ + ‖heckeEmb1 w‖) * ‖heckeEmb2 z‖ ^ 2 +
                ‖heckeEmb1 w‖ ^ 2 * |‖heckeEmb2 z‖ - ‖heckeEmb2 w‖| * (‖heckeEmb2 z‖ + ‖heckeEmb2 w‖) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_mul,
                    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
                    abs_of_nonneg (sq_nonneg ‖heckeEmb2 z‖),
                    abs_of_nonneg (sq_nonneg ‖heckeEmb1 w‖)]
            _ ≤ (8 * (q : ℝ)) * (3 * R0 + 4 * R0) * (3 * R0) ^ 2 +
                (4 * R0) ^ 2 * (8 * (q : ℝ)) * (3 * R0 + 4 * R0) := by gcongr
            _ = 1400 * (q : ℝ) * R0 ^ 3 := by ring
            _ ≤ 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by
                rw [hR0_pow3]
                have hnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
                linarith only [hnn]
        · -- v-perturbation
          have hlog_lip : ∀ {a b : ℝ}, (1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ a →
              (1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ) ≤ b →
              |Real.log a - Real.log b| ≤ |a - b| / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) := by
            intro a b ha hb
            have ha0 : 0 < a := lt_of_lt_of_le hR_pos ha
            have hb0 : 0 < b := lt_of_lt_of_le hR_pos hb
            rcases le_total a b with hab | hba
            · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha0 hab)),
                abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, ← Real.log_div hb0.ne' ha0.ne']
              calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
                _ = (b - a) / a := by field_simp
                _ ≤ (b - a) / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hR_pos ha
            · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb0 hba)),
                abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha0.ne' hb0.ne']
              calc Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
                _ = (a - b) / b := by field_simp
                _ ≤ (a - b) / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hR_pos hb
          have hw1p : 0 < ‖heckeEmb1 w‖ := lt_of_lt_of_le hR_pos hwg.1
          have hw2p : 0 < ‖heckeEmb2 w‖ := lt_of_lt_of_le hR_pos hwg.2
          calc |vz - Real.log (‖heckeEmb1 w‖ / ‖heckeEmb2 w‖)|
              = |(Real.log ‖heckeEmb1 z‖ - Real.log ‖heckeEmb1 w‖) -
                 (Real.log ‖heckeEmb2 z‖ - Real.log ‖heckeEmb2 w‖)| := by
                  dsimp [vz]
                  rw [Real.log_div hz1_pos.ne' hz2_pos.ne', Real.log_div hw1p.ne' hw2p.ne']
                  exact congrArg abs (by ring)
            _ ≤ |Real.log ‖heckeEmb1 z‖ - Real.log ‖heckeEmb1 w‖| +
                |Real.log ‖heckeEmb2 z‖ - Real.log ‖heckeEmb2 w‖| := abs_sub _ _
            _ ≤ |‖heckeEmb1 z‖ - ‖heckeEmb1 w‖| / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) +
                |‖heckeEmb2 z‖ - ‖heckeEmb2 w‖| / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) := by
                  exact add_le_add (hlog_lip hzg.1 hwg.1) (hlog_lip hzg.2 hwg.2)
            _ ≤ (8 * (q : ℝ)) / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) +
                (8 * (q : ℝ)) / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) := by
                  gcongr
                  · exact (abs_norm_sub_norm_le _ _).trans hzw1
                  · exact (abs_norm_sub_norm_le _ _).trans hzw2
            _ = 128 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by rw [div_eq_mul_inv, hinv_u]; ring
            _ ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by
                have hnn : 0 ≤ (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg huz_pos.le _)
                linarith only [hnn]
        · -- θ₁-perturbation
          have harg := arg2Pi_dist_mod_two_pi_le hR_pos hzg.1 hwg.1
          have hbound : Real.pi * ‖heckeEmb1 z - heckeEmb1 w‖ / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) ≤
              256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, hinv_u]
            have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
            calc Real.pi * ‖heckeEmb1 z - heckeEmb1 w‖ * (8 * uz ^ (-(1 / 4 : ℝ)))
                ≤ 4 * (8 * (q : ℝ)) * (8 * uz ^ (-(1 / 4 : ℝ))) := by gcongr
              _ = 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
          rcases harg with h | h | h
          · exact Or.inl (h.trans hbound)
          · exact Or.inr (Or.inl (h.trans hbound))
          · exact Or.inr (Or.inr (h.trans hbound))
        · -- θ₂-perturbation
          have harg := arg2Pi_dist_mod_two_pi_le hR_pos hzg.2 hwg.2
          have hbound : Real.pi * ‖heckeEmb2 z - heckeEmb2 w‖ / ((1 / 8 : ℝ) * uz ^ (1 / 4 : ℝ)) ≤
              256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, hinv_u]
            have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
            calc Real.pi * ‖heckeEmb2 z - heckeEmb2 w‖ * (8 * uz ^ (-(1 / 4 : ℝ)))
                ≤ 4 * (8 * (q : ℝ)) * (8 * uz ^ (-(1 / 4 : ℝ))) := by gcongr
              _ = 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
          rcases harg with h | h | h
          · exact Or.inl (h.trans hbound)
          · exact Or.inr (Or.inl (h.trans hbound))
          · exact Or.inr (Or.inr (h.trans hbound))
      -- Helper: if θ(y1) and θ(y2) are on opposite sides of c, then θ(z) is within 2δ of c, 0, or 2π
      have hangle_cross : ∀ {a1 a2 az c δ : ℝ},
          0 ≤ a1 → a1 < 2 * Real.pi → 0 ≤ a2 → a2 < 2 * Real.pi →
          0 ≤ az → az < 2 * Real.pi → 0 ≤ δ →
          ((a2 < c ∧ c ≤ a1) ∨ (a1 < c ∧ c ≤ a2)) →
          (|az - a1| ≤ δ ∨ |az - a1 - 2 * Real.pi| ≤ δ ∨ |az - a1 + 2 * Real.pi| ≤ δ) →
          (|az - a2| ≤ δ ∨ |az - a2 - 2 * Real.pi| ≤ δ ∨ |az - a2 + 2 * Real.pi| ≤ δ) →
          |az - c| ≤ 2 * δ ∨ |az - 0| ≤ 2 * δ ∨ |az - 2 * Real.pi| ≤ 2 * δ := by
        intro a1 a2 az c δ ha10 ha12 ha20 ha22 haz0 haz2 hδ hcross h1 h2
        rcases h1 with h1 | h1 | h1
        · rcases h2 with h2 | h2 | h2
          · left
            rw [abs_le] at h1 h2 ⊢
            rcases hcross with ⟨hca, hcb⟩ | ⟨hca, hcb⟩ <;> constructor <;> linarith
          · right; right
            rw [abs_le] at h2 ⊢; constructor <;> linarith
          · right; left
            rw [abs_le] at h2 ⊢; constructor <;> linarith
        · right; right
          rw [abs_le] at h1 ⊢; constructor <;> linarith
        · right; left
          rw [abs_le] at h1 ⊢; constructor <;> linarith
      -- Now apply ¬ (y2 ∈ S) to find which of the 8 boundary inequalities fails!
      have hd1 := hdiff_w y1 hy1_cube
      have hd2 := hdiff_w y2 hy2_cube
      have hy2_ne1 : heckeEmb1 y2 ≠ 0 := norm_pos_iff.mp (by linarith [hy2_n.1])
      have hy2_ne2 : heckeEmb2 y2 ≠ 0 := norm_pos_iff.mp (by linarith [hy2_n.2.1])
      rw [mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b] at hy2_notS
      have hfail :
          ‖heckeEmb1 y2‖ ^ 2 * ‖heckeEmb2 y2‖ ^ 2 ≤ N1 ∨
          N2 < ‖heckeEmb1 y2‖ ^ 2 * ‖heckeEmb2 y2‖ ^ 2 ∨
          Real.log (‖heckeEmb1 y2‖ / ‖heckeEmb2 y2‖) < v1 ∨
          v2 ≤ Real.log (‖heckeEmb1 y2‖ / ‖heckeEmb2 y2‖) ∨
          arg2Pi (heckeEmb1 y2) < th1a ∨ th1b ≤ arg2Pi (heckeEmb1 y2) ∨
          arg2Pi (heckeEmb2 y2) < th2a ∨ th2b ≤ arg2Pi (heckeEmb2 y2) := by
        by_contra hall
        push_neg at hall
        exact hy2_notS ⟨hy2_ne1, hy2_ne2, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1,
          hall.2.2.2.2.1, hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2⟩
      have hmkV : ∀ c, |vz - c| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) → z ∈ mkVSlab c := by
        intro c hc
        exact ⟨pz, ⟨⟨by rw [hpz0]; exact huz_pos, by rw [hpz0]; exact huz_le⟩, by rwa [hpz0, hpz1],
          ⟨by rw [hpz2]; exact arg2Pi_nonneg _, by rw [hpz2]; exact arg2Pi_lt_two_pi _⟩,
          ⟨by rw [hpz3]; exact arg2Pi_nonneg _, by rw [hpz3]; exact arg2Pi_lt_two_pi _⟩⟩,
          hpz_eq.symm⟩
      have hmkT1 : ∀ c, |arg2Pi (heckeEmb1 z) - c| ≤ 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) → z ∈ mkTh1Slab c := by
        intro c hc
        exact ⟨pz, ⟨⟨by rw [hpz0]; exact huz_pos, by rw [hpz0]; exact huz_le⟩,
          ⟨by rw [hpz1]; exact hvz_lo, by rw [hpz1]; exact hvz_hi⟩,
          ⟨by rw [hpz2]; exact arg2Pi_nonneg _, by rw [hpz2]; exact arg2Pi_lt_two_pi _⟩,
          by rwa [hpz0, hpz2],
          ⟨by rw [hpz3]; exact arg2Pi_nonneg _, by rw [hpz3]; exact arg2Pi_lt_two_pi _⟩⟩,
          hpz_eq.symm⟩
      have hmkT2 : ∀ c, |arg2Pi (heckeEmb2 z) - c| ≤ 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) → z ∈ mkTh2Slab c := by
        intro c hc
        exact ⟨pz, ⟨⟨by rw [hpz0]; exact huz_pos, by rw [hpz0]; exact huz_le⟩,
          ⟨by rw [hpz1]; exact hvz_lo, by rw [hpz1]; exact hvz_hi⟩,
          ⟨by rw [hpz2]; exact arg2Pi_nonneg _, by rw [hpz2]; exact arg2Pi_lt_two_pi _⟩,
          ⟨by rw [hpz3]; exact arg2Pi_nonneg _, by rw [hpz3]; exact arg2Pi_lt_two_pi _⟩,
          by rwa [hpz0, hpz3]⟩,
          hpz_eq.symm⟩
      rcases hfail with hf | hf | hf | hf | hf | hf | hf | hf
      · -- u(y2) ≤ N1 < u(y1) ⇒ z ∈ U_slab1
        have hz_u : z ∈ U_slab1 := by
          dsimp only [U_slab1, heckeBadUSlab]
          rw [mem_heckeSectorSet_iff (le_max_left _ _) le_rfl le_rfl le_rfl le_rfl]
          have h1 := (abs_le.mp hd1.1).1
          have h2 := (abs_le.mp hd2.1).2
          have hu_lo : max 0 (N1 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) < uz := by
            rw [max_lt_iff]; exact ⟨huz_pos, by linarith only [h1, hS1.2.2.1]⟩
          have hu_hi : uz ≤ N1 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by linarith only [h2, hf]
          exact ⟨norm_pos_iff.mp hz1_pos, norm_pos_iff.mp hz2_pos, hu_lo, hu_hi, hvz_lo,
            by linarith only [hvz_hi], arg2Pi_nonneg _, arg2Pi_lt_two_pi _, arg2Pi_nonneg _, arg2Pi_lt_two_pi _⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz_u)))))))))))
      · -- u(y1) ≤ N2 < u(y2) ⇒ z ∈ U_slab2
        have hz_u : z ∈ U_slab2 := by
          dsimp only [U_slab2, heckeBadUSlab]
          rw [mem_heckeSectorSet_iff (le_max_left _ _) le_rfl le_rfl le_rfl le_rfl]
          have h1 := (abs_le.mp hd1.1).2
          have h2 := (abs_le.mp hd2.1).1
          have hu_lo : max 0 (N2 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) < uz := by
            rw [max_lt_iff]; exact ⟨huz_pos, by linarith⟩
          have hu_hi : uz ≤ N2 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by linarith [hS1.2.2.2.1]
          exact ⟨norm_pos_iff.mp hz1_pos, norm_pos_iff.mp hz2_pos, hu_lo, hu_hi, hvz_lo,
            by linarith [hvz_hi], arg2Pi_nonneg _, arg2Pi_lt_two_pi _, arg2Pi_nonneg _, arg2Pi_lt_two_pi _⟩
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hz_u))))))))))
      · -- v(y2) < v1 ≤ v(y1) ⇒ z ∈ mkVSlab v1
        have hvc : |vz - v1| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by
          have h1 := abs_le.mp hd1.2.1; have h2 := abs_le.mp hd2.2.1
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hf, hS1.2.2.2.2.1]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkV v1 hvc))))))))))
      · -- v(y1) < v2 ≤ v(y2) ⇒ z ∈ mkVSlab v2
        have hvc : |vz - v2| ≤ 256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by
          have h1 := abs_le.mp hd1.2.1; have h2 := abs_le.mp hd2.2.1
          rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hf, hS1.2.2.2.2.2.1]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkV v2 hvc)))))))))
      · -- th1(y2) < th1a ≤ th1(y1)
        have hc := hangle_cross (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _)
          (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (by positivity)
          (Or.inl ⟨hf, hS1.2.2.2.2.2.2.1⟩) hd1.2.2.1 hd2.2.2.1
        have h512 : 2 * (256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) = 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
        rw [h512] at hc
        rcases hc with h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 th1a h))))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 0 h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 (2 * Real.pi) h)))))
      · -- th1(y1) < th1b ≤ th1(y2)
        have hc := hangle_cross (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _)
          (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (by positivity)
          (Or.inr ⟨hS1.2.2.2.2.2.2.2.1, hf⟩) hd1.2.2.1 hd2.2.2.1
        have h512 : 2 * (256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) = 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
        rw [h512] at hc
        rcases hc with h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 th1b h)))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 0 h))))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hmkT1 (2 * Real.pi) h)))))
      · -- th2(y2) < th2a ≤ th2(y1)
        have hc := hangle_cross (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _)
          (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (by positivity)
          (Or.inl ⟨hf, hS1.2.2.2.2.2.2.2.2.1⟩) hd1.2.2.2 hd2.2.2.2
        have h512 : 2 * (256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) = 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
        rw [h512] at hc
        rcases hc with h | h | h
        · exact Or.inl (Or.inl (Or.inl (Or.inr (hmkT2 th2a h))))
        · exact Or.inl (Or.inr (hmkT2 0 h))
        · exact Or.inr (hmkT2 (2 * Real.pi) h)
      · -- th2(y1) < th2b ≤ th2(y2)
        have hc := hangle_cross (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _)
          (arg2Pi_lt_two_pi _) (arg2Pi_nonneg _) (arg2Pi_lt_two_pi _) (by positivity)
          (Or.inr ⟨hS1.2.2.2.2.2.2.2.2.2, hf⟩) hd1.2.2.2 hd2.2.2.2
        have h512 : 2 * (256 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ))) = 512 * (q : ℝ) * uz ^ (-(1 / 4 : ℝ)) := by ring
        rw [h512] at hc
        rcases hc with h | h | h
        · exact Or.inl (Or.inl (Or.inr (hmkT2 th2b h)))
        · exact Or.inl (Or.inr (hmkT2 0 h))
        · exact Or.inr (hmkT2 (2 * Real.pi) h)
-- Now bound volume(BadSet) ≤ 10^8 * q * N2^(3/4)!

end Cyc5Mitsui
