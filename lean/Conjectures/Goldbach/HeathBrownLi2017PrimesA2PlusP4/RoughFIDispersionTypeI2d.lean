import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2c
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiDual
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.QuadLargeSieveHBLi

/-!
# Type I Dispersion Fixed-z Separated Jacobi Cancellation: Regimes B & C (`RoughFIDispersionTypeI2d`)

Proves the two core analytic bounds for the swapped (`r = q_odd / d < R_cut`) regimes:
1. **Regime C (`1 ≤ r_sf < R_small`)**:
   - `sum_gridSquare_regimeC_le`: single-square cancellation of `gSpin w₂ * (w₂.im / r_b) * (w₂.re / r_a)`
     by summing `w₂.im` along arithmetic progressions mod `q_im' = 2^(e' + 2) * m_det * r_b` via
     `abs_sum_jacobi_arithProg_le` (`RoughFIDispersionTypeI2a`), separating out the sparse square
     real-part fibers counted by `card_square_coprimePart_le` (`RoughFIDispersionTypeI2a`).
   - `regimeC_allSquares_le`: sums over all interior grid squares with `≤ N` squares per `x`-column.
2. **Regime B (`R_small ≤ r_sf < R_cut`)**:
   - `regimeB_dyadic_key_bilinear_le`: exact zero-loss partitioned bilinear L2 bound for ANY
     partition key `κ : GaussianInt → ι` and ANY `L2` operator bound `B_tot`.
   - `regimeB_dyadic_pv_le` and `regimeB_dyadic_qls_le`: concrete instantiations with
     `primal_jacobi_line_l2_pv` and `primal_jacobi_line_l2_qls` +
     `heath_brown_quad_large_sieve_uniform_box`.
   - `regimeB_dyadic_range_le`: dyadic union over all `r_cop ∈ [R_lo, R_cut)` with `τ(r_cop) ≤ T_τ`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Regime C Single-Square and All-Squares Bounds -/

/-- Helper: if `w.re` is odd and `¬ IsPrimitive w`, then `gSpin w = 0`. -/
lemma gSpin_eq_zero_of_not_primitive {w : GaussianInt} (hodd : Odd w.re.natAbs)
    (hnp : ¬ IsPrimitive w) : gSpin w = 0 := by
  unfold gSpin
  have hgcd_ne1 : Int.gcd w.re w.im ≠ 1 := hnp
  have hre_ne : w.re ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at hodd; exact absurd hodd (by decide)
  have hgcd_pos : 0 < Int.gcd w.re w.im := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hre_ne)
  have hgcd_gt1 : 1 < Int.gcd w.re w.im := by omega
  have hgcd_comm : Int.gcd w.im w.re.natAbs = Int.gcd w.re w.im := by
    rw [Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  have hnot_cop : ¬ Nat.Coprime w.im.natAbs w.re.natAbs := by
    intro hcop
    have h1 : Int.gcd w.re w.im = 1 := by
      rw [Int.gcd_def, Nat.gcd_comm]; exact hcop
    exact hgcd_ne1 h1
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd w.re w.im ≠ 1)
  have hp_re : p ∣ w.re.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_im : p ∣ w.im.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hp_imZ : (p : ℤ) ∣ w.im := Int.natCast_dvd.mpr hp_im
  have hre_eq : w.re.natAbs = p * (w.re.natAbs / p) := (Nat.mul_div_cancel' hp_re).symm
  have hre_pos : 0 < w.re.natAbs := Int.natAbs_pos.mpr hre_ne
  have hdiv_ne : w.re.natAbs / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hre_pos hp_re) hp_prime.pos).ne'
  rw [hre_eq, jacobiSym.mul_right' _ hp_prime.ne_zero hdiv_ne]
  have hjp : jacobiSym w.im p = 0 := by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp_prime.ne_zero, ?_⟩
    have hd : p ∣ Int.gcd w.im p := Nat.dvd_gcd hp_im (dvd_refl p)
    intro hcop
    have h1 : Int.gcd w.im p = 1 := hcop
    rw [h1] at hd; exact hp_prime.not_dvd_one hd
  rw [hjp, zero_mul]

/-- Helper: `coprimePart (a * b) q = coprimePart a q` whenever `b ∣ q` (`a, b, q ≥ 1`). -/
lemma coprimePart_mul_of_dvd {a b q : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hdvd : b ∣ q) :
    coprimePart (a * b) q = coprimePart a q := by
  unfold coprimePart
  have ha_ne : a ≠ 0 := by omega
  have hb_ne : b ≠ 0 := by omega
  have hpf_eq : (a * b).primeFactors.filter (fun p => ¬ p ∣ q) =
      a.primeFactors.filter (fun p => ¬ p ∣ q) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, mul_eq_zero, not_or]
    constructor
    · rintro ⟨⟨hp, hpab, _, _⟩, hnd⟩
      rcases hp.dvd_mul.mp hpab with hpa | hpb
      · exact ⟨⟨hp, hpa, ha_ne⟩, hnd⟩
      · exact absurd (dvd_trans hpb hdvd) hnd
    · rintro ⟨⟨hp, hpa, _⟩, hnd⟩
      exact ⟨⟨hp, dvd_mul_of_dvd_left hpa b, ha_ne, hb_ne⟩, hnd⟩
  rw [hpf_eq]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hnd : ¬ p ∣ q := (Finset.mem_filter.mp hp).2
  have hnd_b : ¬ p ∣ b := fun h => hnd (dvd_trans h hdvd)
  have hfb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd_b
  rw [Nat.factorization_mul ha_ne hb_ne, Finsupp.add_apply, hfb0, add_zero]

/-- **Regime C Single-Square Cancellation Bound**:
for fixed `w₁`, odd `m_det ≥ 1` (combining `g, s², k², r_a`), odd `r_b ≥ 1`, `e' : ℕ`,
on a single grid square `gridSquare L L_sq ix iy`, sets `q_im := 2^(e' + 2) * m_det * r_b`
and bounds the `w₂`-sum of `gSpin w₂ * (w₂.im / r_b) * (w₂.re / r_a)` by separating
`x = w₂.re` into square-`coprimePart` columns (trivial bound `L_sq` each) and non-square
columns (1D Pólya-Vinogradov via `abs_sum_jacobi_arithProg_le`). -/
theorem sum_gridSquare_regimeC_le {L L_sq ix iy e' m_det r_a r_b : ℕ}
    (hm : 1 ≤ m_det) (hrb : 1 ≤ r_b) (hrb_odd : Odd r_b)
    {w₁ : GaussianInt} (hw₁_odd : Odd w₁.re.natAbs) :
    let x₀ := gridOrigin L L_sq ix
    let q_im := 2 ^ (e' + 2) * m_det * r_b
    |∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
           (m_det : ℤ) ∣ detIm w₁ w₂ then
          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
        else 0| ≤
      ∑ px ∈ Finset.range L_sq,
        let a := x₀ + (px : ℤ)
        if Odd a.natAbs then
          if IsSquare (coprimePart a.natAbs q_im) then
            (L_sq : ℝ)
          else
            (q_im : ℝ) * (((a.natAbs * r_b).divisors.card : ℝ) *
              Real.sqrt ((a.natAbs * r_b : ℕ) : ℝ) *
              (Real.log ((a.natAbs * r_b : ℕ) : ℝ) + 1))
        else 0 := by
  dsimp only
  set x₀ := gridOrigin L L_sq ix
  set y₀ := gridOrigin L L_sq iy
  set q_im := 2 ^ (e' + 2) * m_det * r_b
  have hqim_pos : 1 ≤ q_im := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) hm) hrb
  have hsq_eq : (∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (r_b : ℤ) ∣ w₂.re ∧ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
           (m_det : ℤ) ∣ detIm w₁ w₂ then
          (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_a : ℝ)
        else 0) =
      ∑ px ∈ Finset.range L_sq, ∑ py ∈ Finset.range L_sq,
        let a := x₀ + (px : ℤ)
        let b := y₀ + (py : ℤ)
        if (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
           (r_b : ℤ) ∣ a ∧ ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧
           (m_det : ℤ) ∣ (w₁.im * a - w₁.re * b) then
          (jacobiSym b a.natAbs : ℝ) * (jacobiSym b r_b : ℝ) * (jacobiSym a r_a : ℝ)
        else 0 := by
    unfold gridSquare
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ h
      have h1 : gridOrigin L L_sq ix + (p₁.1 : ℤ) = gridOrigin L L_sq ix + (p₂.1 : ℤ) := congrArg Zsqrtd.re h
      have h2 : gridOrigin L L_sq iy + (p₁.2 : ℤ) = gridOrigin L L_sq iy + (p₂.2 : ℤ) := congrArg Zsqrtd.im h
      ext <;> omega), Finset.sum_product]
    refine Finset.sum_congr rfl fun px _ => Finset.sum_congr rfl fun py _ => ?_
    simp [detIm, gSpin, x₀, y₀]
  rw [hsq_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun px _ => ?_
  set a := x₀ + (px : ℤ)
  by_cases ha_odd : Odd a.natAbs
  · rw [ite_eq_left ha_odd]
    have ha_pos : 1 ≤ a.natAbs := by
      by_contra h0; push Not at h0
      have : a.natAbs = 0 := by omega
      rw [this] at ha_odd; exact absurd ha_odd (by decide)
    by_cases hsq : IsSquare (coprimePart a.natAbs q_im)
    · rw [ite_eq_left hsq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm1 : ∀ py ∈ Finset.range L_sq,
          |let b := y₀ + (py : ℤ)
           if (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
              (r_b : ℤ) ∣ a ∧ ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧
              (m_det : ℤ) ∣ (w₁.im * a - w₁.re * b) then
             (jacobiSym b a.natAbs : ℝ) * (jacobiSym b r_b : ℝ) * (jacobiSym a r_a : ℝ)
           else 0| ≤ (1 : ℝ) := fun py _ => by
        dsimp only
        split_ifs
        · rw [abs_mul, abs_mul]
          have h1 : |(jacobiSym (y₀ + (py : ℤ)) a.natAbs : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (y₀ + (py : ℤ)) a.natAbs with h | h | h <;> simp [h]
          have h2 : |(jacobiSym (y₀ + (py : ℤ)) r_b : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (y₀ + (py : ℤ)) r_b with h | h | h <;> simp [h]
          have h3 : |(jacobiSym a r_a : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy a r_a with h | h | h <;> simp [h]
          calc |(jacobiSym (y₀ + (py : ℤ)) a.natAbs : ℝ)| * |(jacobiSym (y₀ + (py : ℤ)) r_b : ℝ)| *
                |(jacobiSym a r_a : ℝ)|
              ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3
                (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        · rw [abs_zero]; norm_num
      refine (Finset.sum_le_sum hterm1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hsq]
      set m := a.natAbs * r_b
      have hm_pos : 1 ≤ m := Nat.mul_pos ha_pos hrb
      have hm_odd : Odd m := ha_odd.mul hrb_odd
      have hrb_dvd_qim : r_b ∣ q_im := ⟨2 ^ (e' + 2) * m_det, by dsimp only [q_im]; ring⟩
      have hnsq_m : ¬ IsSquare (coprimePart m q_im) := by
        rwa [coprimePart_mul_of_dvd ha_pos hrb hrb_dvd_qim]
      let P_y : ℤ → Prop := fun b =>
        (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
        (r_b : ℤ) ∣ a ∧ ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧
        (m_det : ℤ) ∣ (w₁.im * a - w₁.re * b)
      have hP_shift : ∀ (b : ℤ) (j : ℕ), P_y (b + (q_im : ℤ) * (j : ℤ)) ↔ P_y b := by
        intro b j
        have h4_dvd : (4 : ℤ) ∣ (q_im : ℤ) := by
          have : 4 ∣ 2 ^ (e' + 2) := ⟨2 ^ e', by rw [pow_add]; ring⟩
          exact Int.natCast_dvd_natCast.mpr (dvd_trans this ⟨m_det * r_b, by dsimp only [q_im]; ring⟩)
        have h2e_dvd : ((2 ^ e' : ℕ) : ℤ) ∣ (q_im : ℤ) := by
          have : 2 ^ e' ∣ 2 ^ (e' + 2) := ⟨4, by rw [pow_add]; ring⟩
          exact Int.natCast_dvd_natCast.mpr (dvd_trans this ⟨m_det * r_b, by dsimp only [q_im]; ring⟩)
        have hmd_dvd : (m_det : ℤ) ∣ (q_im : ℤ) :=
          Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 2) * r_b, by dsimp only [q_im]; ring⟩
        have hm4 : (b + (q_im : ℤ) * (j : ℤ)) % 4 = b % 4 := by
          rcases h4_dvd with ⟨c, hc⟩
          have : b + (q_im : ℤ) * (j : ℤ) = b + 4 * (c * (j : ℤ)) := by rw [hc]; ring
          rw [this, Int.add_mul_emod_self_left]
        have hdet : w₁.im * a - w₁.re * (b + (q_im : ℤ) * (j : ℤ)) =
            (w₁.im * a - w₁.re * b) + (q_im : ℤ) * (-(w₁.re * (j : ℤ))) := by ring
        dsimp only [P_y]
        rw [hm4, hdet, dvd_add_left (dvd_mul_of_dvd_left h2e_dvd _),
            dvd_add_left (dvd_mul_of_dvd_left hmd_dvd _)]
      have hfactor : (∑ py ∈ Finset.range L_sq,
            if P_y (y₀ + (py : ℤ)) then
              (jacobiSym (y₀ + (py : ℤ)) a.natAbs : ℝ) * (jacobiSym (y₀ + (py : ℤ)) r_b : ℝ) *
                (jacobiSym a r_a : ℝ)
            else 0) =
          (jacobiSym a r_a : ℝ) *
            ∑ py ∈ Finset.range L_sq,
              if P_y (y₀ + (py : ℤ)) then (jacobiSym (y₀ + (py : ℤ)) m : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun py _ => ?_
        split_ifs
        · have hj : jacobiSym (y₀ + (py : ℤ)) m =
              jacobiSym (y₀ + (py : ℤ)) a.natAbs * jacobiSym (y₀ + (py : ℤ)) r_b :=
            jacobiSym.mul_right' (y₀ + (py : ℤ)) (by omega) (by omega)
          rw [hj]; push_cast; ring
        · ring
      change |∑ py ∈ Finset.range L_sq,
          if P_y (y₀ + (py : ℤ)) then
            (jacobiSym (y₀ + (py : ℤ)) a.natAbs : ℝ) * (jacobiSym (y₀ + (py : ℤ)) r_b : ℝ) *
              (jacobiSym a r_a : ℝ)
          else 0| ≤ _
      rw [hfactor, abs_mul]
      have hj_ra : |(jacobiSym a r_a : ℝ)| ≤ 1 := by
        rcases jacobiSym.trichotomy a r_a with h | h | h <;> simp [h]
      refine (mul_le_mul_of_nonneg_right hj_ra (abs_nonneg _)).trans ?_
      rw [one_mul, sum_range_mod_partition hqim_pos L_sq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_r : ∀ r_y ∈ Finset.range q_im,
          |∑ j ∈ Finset.range (if r_y < L_sq then (L_sq - 1 - r_y) / q_im + 1 else 0),
            if P_y (y₀ + ((r_y + q_im * j : ℕ) : ℤ)) then
              (jacobiSym (y₀ + ((r_y + q_im * j : ℕ) : ℤ)) m : ℝ)
            else 0| ≤
          (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
        intro r_y _
        set L_b := if r_y < L_sq then (L_sq - 1 - r_y) / q_im + 1 else 0
        set b₀ := y₀ + (r_y : ℤ)
        have hrew : (∑ j ∈ Finset.range L_b,
            if P_y (y₀ + ((r_y + q_im * j : ℕ) : ℤ)) then
              (jacobiSym (y₀ + ((r_y + q_im * j : ℕ) : ℤ)) m : ℝ)
            else 0) =
          ∑ j ∈ Finset.range L_b,
            if P_y b₀ then (jacobiSym (b₀ + (q_im : ℤ) * (j : ℤ)) m : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hy : y₀ + ((r_y + q_im * j : ℕ) : ℤ) = b₀ + (q_im : ℤ) * (j : ℤ) := by
            dsimp only [b₀]; push_cast; ring
          simp only [hy, hP_shift b₀ j]
        rw [hrew]
        by_cases hP : P_y b₀
        · simp only [hP, ite_true]
          exact abs_sum_jacobi_arithProg_le hm_odd hm_pos hqim_pos hnsq_m b₀ L_b
        · simp only [hP, ite_false, Finset.sum_const_zero, abs_zero]
          have hlog_nn : 0 ≤ Real.log (m : ℝ) + 1 := by
            have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
            have := Real.log_nonneg h1; linarith
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog_nn
      refine (Finset.sum_le_sum hper_r).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [ite_eq_right ha_odd]
    have hzero : (∑ py ∈ Finset.range L_sq,
        let b := y₀ + (py : ℤ)
        if (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
           (r_b : ℤ) ∣ a ∧ ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧
           (m_det : ℤ) ∣ (w₁.im * a - w₁.re * b) then
          (jacobiSym b a.natAbs : ℝ) * (jacobiSym b r_b : ℝ) * (jacobiSym a r_a : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun py _ => ?_
      dsimp only
      split_ifs with hcond
      · exfalso
        have h8 : ((8 : ℕ) : ℤ) ∣ (w₁.re - a) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; exact sub_eq_zero.mpr hcond.1
        rcases h8 with ⟨c, hc⟩
        have hodd1 : w₁.re % 2 = 1 ∨ w₁.re % 2 = -1 := by
          have := Nat.odd_iff.mp hw₁_odd
          rcases Int.natAbs_eq w₁.re with hpos | hneg <;> omega
        have ha_odd' : Odd a.natAbs := by
          rw [Nat.odd_iff]
          rcases Int.natAbs_eq a with hpos | hneg <;> omega
        exact ha_odd ha_odd'
      · rfl
    rw [hzero, abs_zero]

/-! ## Section 2: Regime B Exact Partitioned Bilinear L2 Engine -/

/-- Helper: for odd `d ≥ 1` and `a : ℤ`, if `jacobiSym a d ≠ 0`, then `Nat.Coprime d a.natAbs`. -/
lemma coprime_of_jacobiSym_ne_zero {d : ℕ} (hd : 1 ≤ d) {a : ℤ}
    (hj : jacobiSym a d ≠ 0) : Nat.Coprime d a.natAbs := by
  by_contra hnc
  have hgcd_gt1 : 1 < Nat.gcd d a.natAbs := by
    have hpos : 0 < Nat.gcd d a.natAbs := Nat.gcd_pos_of_pos_left _ (by omega)
    have hne : Nat.gcd d a.natAbs ≠ 1 := hnc
    omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd d a.natAbs ≠ 1)
  have hp_d : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
  have hp_a : p ∣ a.natAbs := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
  have hd_eq : d = p * (d / p) := (Nat.mul_div_cancel' hp_d).symm
  have hdiv_ne : d / p ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hp_d) hp_prime.pos).ne'
  rw [hd_eq, jacobiSym.mul_right' _ hp_prime.ne_zero hdiv_ne] at hj
  have hjp : jacobiSym a p = 0 := by
    rw [jacobiSym.eq_zero_iff]
    refine ⟨hp_prime.ne_zero, ?_⟩
    intro hcop
    have hd1 : p ∣ Int.gcd a p := Nat.dvd_gcd hp_a (dvd_refl p)
    have h1 : Int.gcd a p = 1 := hcop
    rw [h1] at hd1; exact hp_prime.not_dvd_one hd1
  rw [hjp, zero_mul] at hj
  exact hj rfl

/-- Helper: for `d ≥ 1` and `w : GaussianInt` with `Nat.Coprime d w.re.natAbs`,
there is a unique `t ∈ Finset.range d` such that `(d : ℤ) ∣ (w.im - (t : ℤ) * w.re)`. -/
lemma exists_unique_slope_mod {d : ℕ} (hd : 1 ≤ d) {w : GaussianInt}
    (hcop : Nat.Coprime d w.re.natAbs) :
    let t₀ := ((w.im : ZMod d) * (w.re : ZMod d)⁻¹).val
    t₀ ∈ Finset.range d ∧
    (d : ℤ) ∣ (w.im - (t₀ : ℤ) * w.re) ∧
    ∀ t ∈ Finset.range d, (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) → t = t₀ := by
  dsimp only
  have : NeZero d := ⟨by omega⟩
  set t₀ := ((w.im : ZMod d) * (w.re : ZMod d)⁻¹).val
  have hu : IsUnit (w.re : ZMod d) := by
    have huN : IsUnit ((w.re.natAbs : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
    rcases Int.natAbs_eq w.re with hpos | hneg
    · rwa [hpos, Int.cast_natCast]
    · have heq : (w.re : ZMod d) = -((w.re.natAbs : ℕ) : ZMod d) := by
        have h1 : w.re = -(w.re.natAbs : ℤ) := by omega
        conv_lhs => rw [h1]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [heq]; exact huN.neg
  have hinv : (w.re : ZMod d) * (w.re : ZMod d)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  refine ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have ht : (t₀ : ZMod d) = (w.im : ZMod d) * (w.re : ZMod d)⁻¹ := ZMod.natCast_zmod_val _
    rw [ht]
    calc (w.im : ZMod d) - (w.im : ZMod d) * (w.re : ZMod d)⁻¹ * (w.re : ZMod d)
        = (w.im : ZMod d) - (w.im : ZMod d) * ((w.re : ZMod d) * (w.re : ZMod d)⁻¹) := by ring
      _ = 0 := by rw [hinv]; ring
  · intro t ht ht_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht_dvd
    push_cast at ht_dvd
    have heq : (t : ZMod d) * (w.re : ZMod d) = (w.im : ZMod d) := (sub_eq_zero.mp ht_dvd).symm
    have ht_zmod : (t : ZMod d) = (w.im : ZMod d) * (w.re : ZMod d)⁻¹ := by
      calc (t : ZMod d) = (t : ZMod d) * ((w.re : ZMod d) * (w.re : ZMod d)⁻¹) := by rw [hinv, mul_one]
        _ = ((t : ZMod d) * (w.re : ZMod d)) * (w.re : ZMod d)⁻¹ := by ring
        _ = (w.im : ZMod d) * (w.re : ZMod d)⁻¹ := by rw [heq]
    have hlt : t < d := Finset.mem_range.mp ht
    rw [← ZMod.val_natCast_of_lt hlt, ht_zmod]

/-- **Master Partitioned Bilinear L2 Bound (Regime B)**:
for ANY partition key `κ : GaussianInt → ι` and ANY `L2` operator bound `B_tot` on
`oddSqfDyadicDiv D T_τ`, achieves ZERO-LOSS partitioning over `κ`:
`|∑_{d ∈ Dset} ∑_{w₁, w₂ ∈ W, κ w₁ = κ w₂, d ∣ detIm w₁ w₂} α w₁ β w₂ (w₁.re / d) (w₂.re / d)|`
`≤ B_tot * √(∑_{w ∈ W} α(w)²) * √(∑_{w ∈ W} β(w)²)`. -/
theorem regimeB_dyadic_key_bilinear_le {M D T_τ : ℕ} (hD : 1 ≤ D)
    {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι)
    (α β : GaussianInt → ℝ)
    {B_tot : ℝ} (hB_nn : 0 ≤ B_tot)
    (hL2 : ∀ f : ℤ × ℤ → ℂ,
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        B_tot * ∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                       Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ), ‖f ab‖ ^ 2) :
    |∑ d ∈ oddSqfDyadicDiv D T_τ,
      ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ primaryPrimitiveSet M,
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
          else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) := by
  set W := primaryPrimitiveSet M
  set L := Nat.sqrt (2 * M)
  set Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  set Dset := oddSqfDyadicDiv D T_τ
  set Keys := W.image κ
  -- Step 1: Partition `(w₁, w₂)` by `k₀ = κ w₁ = κ w₂`
  have hpart_keys :
      (∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W,
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
          else 0) =
      ∑ k₀ ∈ Keys,
        ∑ d ∈ Dset,
          ∑ w₁ ∈ W.filter (fun w => κ w = k₀),
            ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
              if (d : ℤ) ∣ detIm w₁ w₂ then
                α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
              else 0 := by
    have h1 : ∀ d ∈ Dset,
        (∑ w₁ ∈ W, ∑ w₂ ∈ W,
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
            else 0) =
        ∑ k₀ ∈ Keys,
          ∑ w₁ ∈ W.filter (fun w => κ w = k₀),
            ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
              if (d : ℤ) ∣ detIm w₁ w₂ then
                α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
              else 0 := by
      intro d _
      have hmaps : ∀ w₁ ∈ W, κ w₁ ∈ Keys := fun w₁ hw₁ => Finset.mem_image_of_mem κ hw₁
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun w₁ hw₁ => ?_
      have hk1 : κ w₁ = k₀ := (Finset.mem_filter.mp hw₁).2
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases h2 : κ w₂ = k₀
      · by_cases hd : (d : ℤ) ∣ detIm w₁ w₂ <;> simp [hk1, h2, hd]
      · have h2' : k₀ ≠ κ w₂ := Ne.symm h2
        by_cases hd : (d : ℤ) ∣ detIm w₁ w₂ <;> simp [hk1, h2, h2', hd]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hpart_keys]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  -- Step 2: Bound each fiber `W_k = W.filter (κ · = k₀)` using `hL2` + Cauchy-Schwarz over `(d, t)`
  have hfiber_le : ∀ k₀ ∈ Keys,
      |∑ d ∈ Dset,
        ∑ w₁ ∈ W.filter (fun w => κ w = k₀),
          ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
            else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
        Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) := by
    intro k₀ _
    set Wk := W.filter (fun w => κ w = k₀)
    -- Step 2a: Exact algebraic identity rewriting `d ∣ detIm w₁ w₂` via unique slope `t < d`
    have hslope_id : ∀ d ∈ Dset,
        (∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk,
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
            else 0) =
        ∑ t ∈ Finset.range d,
          (∑ w₁ ∈ Wk, if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
          (∑ w₂ ∈ Wk, if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) := by
      intro d hd
      have hd_geD : D ≤ d := (Finset.mem_filter.mp hd).2.1
      have hd1 : 1 ≤ d := by omega
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases hj1 : jacobiSym w₁.re d = 0
      · simp [hj1]
      · have hcop1 : Nat.Coprime d w₁.re.natAbs := coprime_of_jacobiSym_ne_zero hd1 hj1
        obtain ⟨ht₀_mem, ht₀_dvd, ht₀_uniq⟩ := exists_unique_slope_mod hd1 hcop1
        set t₀ := ((w₁.im : ZMod d) * (w₁.re : ZMod d)⁻¹).val
        have hrhs : (∑ t ∈ Finset.range d,
            (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
            (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0)) =
            (α w₁ * (jacobiSym w₁.re d : ℝ)) *
              (if (d : ℤ) ∣ (w₂.im - (t₀ : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) := by
          rw [Finset.sum_eq_single t₀]
          · rw [ite_eq_left ht₀_dvd]
          · intro t ht hne
            have hnot : ¬ (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) := fun h => hne (ht₀_uniq t ht h)
            rw [ite_eq_right hnot, zero_mul]
          · intro hnot; exact absurd ht₀_mem hnot
        rw [hrhs]
        have hiff := dvd_detIm_iff_slope_sub hd1 hcop1 (w₂ := w₂)
        dsimp only at hiff
        by_cases hdet : (d : ℤ) ∣ detIm w₁ w₂
        · rw [ite_eq_left hdet, ite_eq_left (hiff.mp hdet)]; ring
        · rw [ite_eq_right hdet, ite_eq_right (fun h => hdet (hiff.mpr h)), mul_zero]
    rw [Finset.sum_congr rfl hslope_id]
    -- Step 2b: Define complex box functions `f₁, f₂ : ℤ × ℤ → ℂ` supported on `Wk`
    let f₁ : ℤ × ℤ → ℂ := fun ab =>
      if (⟨ab.1, ab.2⟩ : GaussianInt) ∈ Wk then (α ⟨ab.1, ab.2⟩ : ℂ) else 0
    let f₂ : ℤ × ℤ → ℂ := fun ab =>
      if (⟨ab.1, ab.2⟩ : GaussianInt) ∈ Wk then (β ⟨ab.1, ab.2⟩ : ℂ) else 0
    have hWk_sub_box : ∀ w ∈ Wk, (w.re, w.im) ∈ Box := fun w hw => by
      obtain ⟨h1, h2, h3, h4⟩ := primaryPrimitiveSet_coords_le (Finset.mem_filter.mp hw).1
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
    have hsum_box_eq : ∀ (g : GaussianInt → ℝ) (F : ℤ × ℤ → ℂ),
        (∀ ab, F ab = if (⟨ab.1, ab.2⟩ : GaussianInt) ∈ Wk then (g ⟨ab.1, ab.2⟩ : ℂ) else 0) →
        ∀ (d t : ℕ),
          |∑ w ∈ Wk, if (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) then g w * (jacobiSym w.re d : ℝ) else 0| =
          ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then F ab * (jacobiSym ab.1 d : ℂ) else 0‖ := by
      intro g F hF d t
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      congr 1
      have hsub_im : Wk.image (fun w => (w.re, w.im)) ⊆ Box := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨w, hw, rfl⟩
        exact hWk_sub_box w hw
      have hzero_out : ∀ ab ∈ Box, ab ∉ Wk.image (fun w => (w.re, w.im)) →
          (if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then F ab * (jacobiSym ab.1 d : ℂ) else 0) = 0 := by
        intro ab _ hnot
        have hnotW : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ Wk := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, hmem, rfl⟩)
        rw [hF ab, ite_eq_right hnotW, zero_mul, ite_self]
      rw [← Finset.sum_subset hsub_im hzero_out]
      rw [Finset.sum_image (by
        intro a _ b _ h; cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)]
      push_cast
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hF (w.re, w.im), ite_eq_left hw]
      split_ifs <;> simp
    have hnorm_sq_eq : ∀ (g : GaussianInt → ℝ) (F : ℤ × ℤ → ℂ),
        (∀ ab, F ab = if (⟨ab.1, ab.2⟩ : GaussianInt) ∈ Wk then (g ⟨ab.1, ab.2⟩ : ℂ) else 0) →
        (∑ ab ∈ Box, ‖F ab‖ ^ 2) = ∑ w ∈ Wk, (g w) ^ 2 := by
      intro g F hF
      have hsub_im : Wk.image (fun w => (w.re, w.im)) ⊆ Box := by
        intro ab hab; rcases Finset.mem_image.mp hab with ⟨w, hw, rfl⟩; exact hWk_sub_box w hw
      have hzero_out : ∀ ab ∈ Box, ab ∉ Wk.image (fun w => (w.re, w.im)) → ‖F ab‖ ^ 2 = 0 := by
        intro ab _ hnot
        have hnotW : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ Wk := fun hmem =>
          hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, hmem, rfl⟩)
        rw [hF ab, ite_eq_right hnotW, norm_zero, zero_pow (by norm_num)]
      rw [← Finset.sum_subset hsub_im hzero_out]
      rw [Finset.sum_image (by
        intro a _ b _ h; cases a; cases b; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hF (w.re, w.im), ite_eq_left hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    -- Step 2c: Cauchy-Schwarz over `(d, t) ∈ Dset.sigma Finset.range`
    let g₁ : ℕ → ℕ → ℝ := fun d t =>
      ∑ w₁ ∈ Wk, if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0
    let g₂ : ℕ → ℕ → ℝ := fun d t =>
      ∑ w₂ ∈ Wk, if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0
    set I_dt := Dset.sigma Finset.range
    have hrew_sig : (∑ d ∈ Dset, ∑ t ∈ Finset.range d, g₁ d t * g₂ d t) =
        ∑ p ∈ I_dt, g₁ p.1 p.2 * g₂ p.1 p.2 :=
      (Finset.sum_sigma Dset Finset.range (fun p => g₁ p.1 p.2 * g₂ p.1 p.2)).symm
    change |∑ d ∈ Dset, ∑ t ∈ Finset.range d, g₁ d t * g₂ d t| ≤ _
    rw [hrew_sig]
    let A_p : (Σ _ : ℕ, ℕ) → ℝ := fun p => |g₁ p.1 p.2|
    let B_p : (Σ _ : ℕ, ℕ) → ℝ := fun p => |g₂ p.1 p.2|
    have htri : |∑ p ∈ I_dt, g₁ p.1 p.2 * g₂ p.1 p.2| ≤ ∑ p ∈ I_dt, A_p p * B_p p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_dt A_p B_p
    have hA_sq : (∑ p ∈ I_dt, (A_p p) ^ 2) ≤ B_tot * ∑ w ∈ Wk, (α w) ^ 2 := by
      have hsig : (∑ p ∈ I_dt, (A_p p) ^ 2) = ∑ d ∈ Dset, ∑ t ∈ Finset.range d, (A_p ⟨d, t⟩) ^ 2 :=
        Finset.sum_sigma Dset Finset.range (fun p => (A_p p) ^ 2)
      rw [hsig]
      have heq : (∑ d ∈ Dset, ∑ t ∈ Finset.range d, (A_p ⟨d, t⟩) ^ 2) =
          ∑ d ∈ Dset, ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f₁ ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by
          dsimp only [A_p, g₁]; rw [hsum_box_eq α f₁ (fun _ => rfl) d t]
      rw [heq, ← hnorm_sq_eq α f₁ (fun _ => rfl)]
      exact hL2 f₁
    have hB_sq : (∑ p ∈ I_dt, (B_p p) ^ 2) ≤ B_tot * ∑ w ∈ Wk, (β w) ^ 2 := by
      have hsig : (∑ p ∈ I_dt, (B_p p) ^ 2) = ∑ d ∈ Dset, ∑ t ∈ Finset.range d, (B_p ⟨d, t⟩) ^ 2 :=
        Finset.sum_sigma Dset Finset.range (fun p => (B_p p) ^ 2)
      rw [hsig]
      have heq : (∑ d ∈ Dset, ∑ t ∈ Finset.range d, (B_p ⟨d, t⟩) ^ 2) =
          ∑ d ∈ Dset, ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f₂ ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => by
          dsimp only [B_p, g₂]; rw [hsum_box_eq β f₂ (fun _ => rfl) d t]
      rw [heq, ← hnorm_sq_eq β f₂ (fun _ => rfl)]
      exact hL2 f₂
    have hsum_nn : 0 ≤ ∑ p ∈ I_dt, A_p p * B_p p :=
      Finset.sum_nonneg (fun p _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hα_nn : 0 ≤ ∑ w ∈ Wk, (α w) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hβ_nn : 0 ≤ ∑ w ∈ Wk, (β w) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq_le : (∑ p ∈ I_dt, A_p p * B_p p) ^ 2 ≤
        (B_tot * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2) * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2)) ^ 2 := by
      refine hcs.trans ?_
      have hBsq_nn : 0 ≤ ∑ p ∈ I_dt, (B_p p) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      calc (∑ p ∈ I_dt, (A_p p) ^ 2) * (∑ p ∈ I_dt, (B_p p) ^ 2)
          ≤ (B_tot * ∑ w ∈ Wk, (α w) ^ 2) * (B_tot * ∑ w ∈ Wk, (β w) ^ 2) :=
            mul_le_mul hA_sq hB_sq hBsq_nn (mul_nonneg hB_nn hα_nn)
        _ = (B_tot * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2) * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hα_nn, Real.sq_sqrt hβ_nn]; ring
    have hrhs_nn : 0 ≤ B_tot * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2) * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2) :=
      mul_nonneg (mul_nonneg hB_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    exact htri.trans (by nlinarith)
  -- Step 3: Sum over `k₀ ∈ Keys` using Cauchy-Schwarz across disjoint fibers
  refine (Finset.sum_le_sum hfiber_le).trans ?_
  have hpull : (∑ k₀ ∈ Keys,
      B_tot * Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
        Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) =
      B_tot * ∑ k₀ ∈ Keys,
        Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hpull, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB_nn
  have hcs_k := Finset.sum_mul_sq_le_sq_mul_sq Keys
    (fun k₀ => Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2))
    (fun k₀ => Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2))
  have hpart_α : (∑ k₀ ∈ Keys, (Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2)) ^ 2) =
      ∑ w ∈ W, (α w) ^ 2 := by
    have h1 : ∀ k₀ ∈ Keys,
        (Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2)) ^ 2 =
          ∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2 := fun k₀ _ =>
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem κ hw) _
  have hpart_β : (∑ k₀ ∈ Keys, (Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) ^ 2) =
      ∑ w ∈ W, (β w) ^ 2 := by
    have h1 : ∀ k₀ ∈ Keys,
        (Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) ^ 2 =
          ∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2 := fun k₀ _ =>
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    rw [Finset.sum_congr rfl h1]
    exact Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem κ hw) _
  rw [hpart_α, hpart_β] at hcs_k
  have hα_nn : 0 ≤ ∑ w ∈ W, (α w) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hβ_nn : 0 ≤ ∑ w ∈ W, (β w) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hlhs_nn : 0 ≤ ∑ k₀ ∈ Keys,
      Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
        Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrhs_nn : 0 ≤ Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (∑ k₀ ∈ Keys,
      Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
        Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hα_nn, Real.sq_sqrt hβ_nn]
    exact hcs_k
  nlinarith

/-- **Regime B Off-Diagonal Bound (stripping `detIm w₁ w₂ = 0`)**:
combines `regimeB_dyadic_key_bilinear_le` with the `≤ 288 * M * D` diagonal bound
(via `card_w2_of_detIm_eq_le` at `m = 0`). -/
theorem regimeB_dyadic_key_offdiag_le {M D T_τ : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι)
    (α β : GaussianInt → ℝ)
    (hα1 : ∀ w ∈ primaryPrimitiveSet M, |α w| ≤ 1)
    (hβ1 : ∀ w ∈ primaryPrimitiveSet M, |β w| ≤ 1)
    {B_tot : ℝ} (hB_nn : 0 ≤ B_tot)
    (hL2 : ∀ f : ℤ × ℤ → ℂ,
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        B_tot * ∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                       Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ), ‖f ab‖ ^ 2) :
    |∑ d ∈ oddSqfDyadicDiv D T_τ,
      ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
          else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
      288 * (M : ℝ) * (D : ℝ) := by
  set W := primaryPrimitiveSet M
  set Dset := oddSqfDyadicDiv D T_τ
  let F : ℕ → GaussianInt → GaussianInt → ℝ := fun d w₁ w₂ =>
    if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
      α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
    else 0
  have hsplit :
      (∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0), F d w₁ w₂) =
      (∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W, F d w₁ w₂) -
      (∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    have hdisj : Disjoint (W.filter (fun w₂ => detIm w₁ w₂ ≠ 0))
        (W.filter (fun w₂ => detIm w₁ w₂ = 0)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
    have hunion : W.filter (fun w₂ => detIm w₁ w₂ ≠ 0) ∪ W.filter (fun w₂ => detIm w₁ w₂ = 0) = W := by
      ext w₂; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit]
  have htri : |(∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W, F d w₁ w₂) -
      (∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂)| ≤
      |∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W, F d w₁ w₂| +
      |∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂| :=
    abs_sub _ _
  refine htri.trans (add_le_add (regimeB_dyadic_key_bilinear_le hD κ α β hB_nn hL2) ?_)
  -- Bound the `detIm w₁ w₂ = 0` diagonal by `288 * M * D`
  have hdiag : |∑ d ∈ Dset, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂| ≤
      288 * (M : ℝ) * (D : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hcard_D : Dset.card ≤ D := by
      have hsub : Dset ⊆ Finset.Icc D (2 * D - 1) := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_odd, hd_ge, _⟩
        have hd_le : d ≤ 2 * D - 1 := by
          unfold oddSqf at hd_odd
          simp only [Finset.mem_filter, Finset.mem_Icc] at hd_odd
          exact hd_odd.1.2
        exact Finset.mem_Icc.mpr ⟨hd_ge, hd_le⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hper_d : ∀ d ∈ Dset,
        |∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂| ≤ 288 * (M : ℝ) := by
      intro d _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_w1 : ∀ w₁ ∈ W,
          |∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), F d w₁ w₂| ≤ 18 := by
        intro w₁ hw₁
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hpt : ∀ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0), |F d w₁ w₂| ≤ 1 := fun w₂ hw₂ => by
          have hw₂W := (Finset.mem_filter.mp hw₂).1
          dsimp only [F]
          split_ifs
          · rw [abs_mul, abs_mul, abs_mul]
            have h1 := hα1 w₁ hw₁
            have h2 := hβ1 w₂ hw₂W
            have h3 : |(jacobiSym w₁.re d : ℝ)| ≤ 1 := by
              rcases jacobiSym.trichotomy w₁.re d with h | h | h <;> simp [h]
            have h4 : |(jacobiSym w₂.re d : ℝ)| ≤ 1 := by
              rcases jacobiSym.trichotomy w₂.re d with h | h | h <;> simp [h]
            calc |α w₁| * |β w₂| * |(jacobiSym w₁.re d : ℝ)| * |(jacobiSym w₂.re d : ℝ)|
                ≤ 1 * 1 * 1 * 1 := mul_le_mul
                  (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) h3 (abs_nonneg _) (by norm_num))
                  h4 (abs_nonneg _) (by norm_num)
              _ = 1 := by norm_num
          · rw [abs_zero]; norm_num
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (W.filter (fun w₂ => detIm w₁ w₂ = 0)).card ≤ 18 := by
          have heq : W.filter (fun w₂ => detIm w₁ w₂ = 0) =
              W.filter (fun w₂ => (detIm w₁ w₂).natAbs = 0) := by
            ext w₂; simp only [Finset.mem_filter, Int.natAbs_eq_zero]
          rw [heq]; exact card_w2_of_detIm_eq_le hM hw₁ (m := 0)
        exact_mod_cast hc
      refine (Finset.sum_le_sum hper_w1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardW : (W.card : ℝ) ≤ 16 * (M : ℝ) := by
        exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
      nlinarith
    refine (Finset.sum_le_sum hper_d).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcR : (Dset.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard_D
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith
  exact hdiag

/-- **Regime B Instantiation 1 (Pólya-Vinogradov, for `R_small / ... ≤ D ≤ M^(1/5)`)**:
directly plugs `primal_jacobi_line_l2_pv` into `regimeB_dyadic_key_offdiag_le`. -/
theorem regimeB_dyadic_pv_le {M D T_τ D₀ : ℕ}
    (hM : 1 ≤ M) (hD : 1 ≤ D) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * D)
    {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι)
    (α β : GaussianInt → ℝ)
    (hα1 : ∀ w ∈ primaryPrimitiveSet M, |α w| ≤ 1)
    (hβ1 : ∀ w ∈ primaryPrimitiveSet M, |β w| ≤ 1) :
    let L := Nat.sqrt (2 * M)
    let L_f := 2 * L + 2
    let M_pv : ℝ := (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
      16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_pv
    |∑ d ∈ oddSqfDyadicDiv D T_τ,
      ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
          else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
      288 * (M : ℝ) * (D : ℝ) := by
  dsimp only
  have hlog_nn : 0 ≤ Real.log ((2 * (D : ℝ)) ^ 2) := by
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    exact Real.log_nonneg (by nlinarith)
  have hB_nn : 0 ≤
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * (((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * (((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + 12 * (D : ℝ))) +
      4 * ((((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + (D₀ : ℝ) ^ 6 / (4 * ((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ)))) *
        ((T_τ : ℝ) / (D : ℝ)) *
        ((D₀ : ℝ) * (2 * ((Nat.sqrt (2 * M) : ℕ) : ℝ) + 1) +
          16 * (T_τ : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)) := by
    positivity
  exact regimeB_dyadic_key_offdiag_le hM hD κ α β hα1 hβ1 hB_nn
    (fun f => primal_jacobi_line_l2_pv (L := Nat.sqrt (2 * M)) hD hD₀ hD₀_le f)

/-- **Regime B Instantiation 2 (Heath-Brown Quadratic Large Sieve, for `M^(1/5) < D < R_cut`)**:
directly plugs `primal_jacobi_line_l2_qls` + `heath_brown_quad_large_sieve_uniform_box`
into `regimeB_dyadic_key_offdiag_le`. -/
theorem regimeB_dyadic_qls_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (M D T_τ D₀ : ℕ),
      1 ≤ M → 1 ≤ D → 1 ≤ D₀ → D₀ ≤ 2 * D →
      ∀ {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι) (α β : GaussianInt → ℝ),
        (∀ w ∈ primaryPrimitiveSet M, |α w| ≤ 1) →
        (∀ w ∈ primaryPrimitiveSet M, |β w| ≤ 1) →
        let L := Nat.sqrt (2 * M)
        let L_f := 2 * L + 2
        let K : ℝ := ((L : ℝ) * (2 * (D : ℝ))) ^ ε
        let M_qls : ℝ := (D₀ : ℝ) +
          4 * C * K * (4 * (D₀ : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D : ℝ)) * M_qls
        |∑ d ∈ oddSqfDyadicDiv D T_τ,
          ∑ w₁ ∈ primaryPrimitiveSet M,
            ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
              if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
                α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
              else 0| ≤
          B_tot * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
          288 * (M : ℝ) * (D : ℝ) := by
  obtain ⟨C, hC_pos, hHB⟩ := heath_brown_quad_large_sieve_uniform_box hε
  refine ⟨C, hC_pos, fun M D T_τ D₀ hM hD hD₀ hD₀_le ι _ κ α β hα1 hβ1 => ?_⟩
  dsimp only
  have hL1 : 1 ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * M)
  have hK_nn : 0 ≤ (((Nat.sqrt (2 * M) : ℕ) : ℝ) * (2 * (D : ℝ))) ^ ε := by positivity
  have hB_nn : 0 ≤
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * (((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + 12 * (D : ℝ)) ^ 2 +
          48 * (D : ℝ) * (((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + 12 * (D : ℝ))) +
      4 * ((((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ) + (D₀ : ℝ) ^ 6 / (4 * ((2 * Nat.sqrt (2 * M) + 2 : ℕ) : ℝ)))) *
        ((T_τ : ℝ) / (D : ℝ)) *
        ((D₀ : ℝ) + 4 * C * ((((Nat.sqrt (2 * M) : ℕ) : ℝ) * (2 * (D : ℝ))) ^ ε) *
          (4 * (D₀ : ℝ) * ((Nat.sqrt (2 * M) : ℕ) : ℝ) +
            ((Nat.log 2 (Nat.sqrt (2 * M)) + 1 : ℕ) : ℝ) * Real.sqrt ((Nat.sqrt (2 * M) : ℕ) : ℝ) * (2 * (D : ℝ)))) := by
    positivity
  exact regimeB_dyadic_key_offdiag_le hM hD κ α β hα1 hβ1 hB_nn
    (fun f => primal_jacobi_line_l2_qls (L := Nat.sqrt (2 * M)) hD hD₀ hD₀_le hC_pos.le hK_nn
      (hHB (Nat.sqrt (2 * M)) D hL1 hD) f)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
