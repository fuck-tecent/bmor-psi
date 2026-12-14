import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice3

/-!
# 4D Box-to-Sector Tiling Reduction for `Cyc5`

Reduces `BoxSiegelWalfiszProp` (Siegel-Walfisz in any 4D coordinate box `rectBox4 ⊆ primeBox z`)
to `SectorSiegelWalfiszProp` (Siegel-Walfisz in 4D polar-hyperbolic sectors `cPrimarySector`)
via:
1. Partitioning `rectBox4 ⊆ primeBox z` into `130` disjoint unit-shift pieces `(j, k) ∈ Fin 10 × [-6, 6]`.
2. Tiling `[N/15000, N] × [0, 2 log φ) × [0, 2π/10) × [0, 2π)` into `M^4` uniform grid sectors
   with `M = ⌊(log N)^(A + 3)⌋₊ + 1`.
3. Applying `SectorSiegelWalfiszProp` and `hecke_sector_lattice_count` on interior cells.
4. Bounding all boundary-cell points via a coordinate-diameter estimate placing `y * u` into
   the `8` thin integer face slabs of `rectBox4`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Sector Siegel-Walfisz Interface and Elementary Bounds -/

open scoped Classical in
/-- Sharp 4D polar-hyperbolic sector Siegel-Walfisz interface. -/
def SectorSiegelWalfiszProp : Prop :=
  ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 10 ^ 6 ≤ X0 ∧
    ∀ (X : ℝ), X0 ≤ X →
      ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ B →
        ∀ (r : Cyc5), IsCoprime r (q : Cyc5) →
          ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
            1 ≤ N1 → N1 ≤ N2 → N2 ≤ X →
            0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
            0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
            0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
            |(∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
                (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
              heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b /
                (cyc5Rho * (cTotientNat q : ℝ))| ≤
              C * X / (Real.log X) ^ A

lemma sw_cTotientNat_pos {q : ℕ} (hq : 1 ≤ q) : 1 ≤ cTotientNat q := by
  classical
  unfold cTotientNat
  apply Finset.card_pos.mpr
  rcases eq_or_lt_of_le hq with rfl | hq2
  · refine ⟨(((0, 0), 0), 0), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨by simp, ?_⟩
    change IsCoprime (0 : Cyc5) (1 : Cyc5)
    exact isCoprime_one_right
  · refine ⟨(((1, 0), 0), 0), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hq2, by omega⟩, by omega⟩, by omega⟩
    · change IsCoprime (1 : Cyc5) (q : Cyc5)
      exact isCoprime_one_left

lemma sw_log_pow_le_rpow_quarter (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → (Real.log X) ^ k ≤ C * X ^ (1 / 4 : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, by norm_num, fun X hX => ?_⟩
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hX (by norm_num)
  · refine ⟨((4 * (k : ℝ)) ^ k), by positivity, fun X hX => ?_⟩
    have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : Real.log (X ^ (1 / (4 * (k : ℝ)))) ≤ X ^ (1 / (4 * (k : ℝ))) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hXpos (1 / (4 * (k : ℝ))))
      linarith
    rw [Real.log_rpow hXpos] at hstep
    have hlog_le : Real.log X ≤ (4 * (k : ℝ)) * X ^ (1 / (4 * (k : ℝ))) := by
      have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 4 * (k : ℝ) by positivity)
      have hcancel : (4 * (k : ℝ)) * (1 / (4 * (k : ℝ)) * Real.log X) = Real.log X := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    have hpow := pow_le_pow_left₀ (Real.log_nonneg hX) hlog_le k
    rw [mul_pow, ← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hXpos.le] at hpow
    have hexp : 1 / (4 * (k : ℝ)) * (k : ℝ) = (1 / 4 : ℝ) := by field_simp
    rwa [hexp] at hpow

lemma sw_exp_diff_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)),
        abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    have h1 := Real.add_one_le_exp (a - b)
    have h2 : 1 - Real.exp (a - b) ≤ b - a := by linarith
    calc Real.exp b - Real.exp a
        = Real.exp b * (1 - Real.exp (a - b)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
      _ ≤ Real.exp M * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
        abs_of_nonneg (sub_nonneg.mpr hba)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : 1 - Real.exp (b - a) ≤ a - b := by linarith
    calc Real.exp a - Real.exp b
        = Real.exp a * (1 - Real.exp (b - a)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
      _ ≤ Real.exp M * (a - b) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba)

lemma sw_cexp_I_diff_le (t1 t2 : ℝ) :
    ‖Complex.exp ((t1 : ℂ) * Complex.I) - Complex.exp ((t2 : ℂ) * Complex.I)‖ ≤ |t1 - t2| := by
  set d : ℝ := t1 - t2
  have hfac : Complex.exp ((t1 : ℂ) * Complex.I) - Complex.exp ((t2 : ℂ) * Complex.I) =
      Complex.exp (((t2 + d / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((d / 2 : ℝ) : ℂ) * Complex.I) -
         Complex.exp (((-(d / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((t2 + d / 2 : ℝ) : ℂ) * Complex.I + ((d / 2 : ℝ) : ℂ) * Complex.I =
        (t1 : ℂ) * Complex.I := by dsimp [d]; push_cast; ring
    have h2 : ((t2 + d / 2 : ℝ) : ℂ) * Complex.I + ((-(d / 2) : ℝ) : ℂ) * Complex.I =
        (t2 : ℂ) * Complex.I := by dsimp [d]; push_cast; ring
    rw [h1, h2]
  have hsin : Complex.exp (((d / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(d / 2) : ℝ) : ℂ) * Complex.I) =
      ((2 * Real.sin (d / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]; ring
    · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Real.sin_neg]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hsin, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * |Real.sin (d / 2)|
      ≤ 2 * |d / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |d| := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring

lemma sw_rpow_quarter_diff_le {u0 u1 u2 : ℝ} (hu0 : 0 < u0) (h1 : u0 ≤ u1) (h2 : u0 ≤ u2) :
    |u1 ^ (1 / 4 : ℝ) - u2 ^ (1 / 4 : ℝ)| ≤ |u1 - u2| / (4 * u0 ^ (3 / 4 : ℝ)) := by
  set a := u1 ^ (1 / 4 : ℝ)
  set b := u2 ^ (1 / 4 : ℝ)
  set c := u0 ^ (1 / 4 : ℝ)
  have hcpos : 0 < c := Real.rpow_pos_of_pos hu0 _
  have ha : c ≤ a := Real.rpow_le_rpow hu0.le h1 (by norm_num)
  have hb : c ≤ b := Real.rpow_le_rpow hu0.le h2 (by norm_num)
  have ha4 : a ^ 4 = u1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans hu0.le h1)]; norm_num
  have hb4 : b ^ 4 = u2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_trans hu0.le h2)]; norm_num
  have hc3 : c ^ 3 = u0 ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hsum_ge : 4 * c ^ 3 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
    have h1' : c ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ hcpos.le ha 3
    have h2' : c ^ 3 ≤ a ^ 2 * b := by
      calc c ^ 3 = c ^ 2 * c := by ring
        _ ≤ a ^ 2 * b := mul_le_mul (pow_le_pow_left₀ hcpos.le ha 2) hb hcpos.le (by positivity)
    have h3' : c ^ 3 ≤ a * b ^ 2 := by
      calc c ^ 3 = c * c ^ 2 := by ring
        _ ≤ a * b ^ 2 := mul_le_mul ha (pow_le_pow_left₀ hcpos.le hb 2) (by positivity) (by linarith)
    have h4' : c ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hcpos.le hb 3
    linarith
  have hden_pos : 0 < 4 * u0 ^ (3 / 4 : ℝ) := by positivity
  rw [le_div_iff₀ hden_pos, ← hc3]
  have hfac : u1 - u2 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by
    rw [← ha4, ← hb4]; ring
  have hsum_nn : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by linarith [pow_pos hcpos 3]
  rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
  exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)

/-! ### Section 2: Finite Unit-Shift Partition of `rectBox4 ⊆ primeBox z` -/

/-- The `130` concrete unit shifts `(j, k) ∈ Fin 10 × [-6, 6]`. -/
def swUnitIdx : Finset (Fin 10 × ℤ) :=
  (Finset.univ : Finset (Fin 10)) ×ˢ Finset.Icc (-6 : ℤ) 6

/-- The unit `(-ζ)^j * φ^k : Cyc5` indexed by `(j, k)`. -/
def swUnitShift (idx : Fin 10 × ℤ) : Cyc5 :=
  negZeta ^ idx.1.val * phiZpow idx.2

lemma sw_isUnit_unitShift (idx : Fin 10 × ℤ) : IsUnit (swUnitShift idx) :=
  (isUnit_negZeta.pow idx.1.val).mul (isUnit_phiZpow idx.2)

/-- Explicit inverse of `swUnitShift idx`. -/
def swUnitShiftInv (idx : Fin 10 × ℤ) : Cyc5 :=
  negZeta ^ ((10 - idx.1.val) % 10) * phiZpow (-idx.2)

lemma sw_unitShift_mul_inv (idx : Fin 10 × ℤ) :
    swUnitShift idx * swUnitShiftInv idx = 1 := by
  unfold swUnitShift swUnitShiftInv
  have hphi : phiZpow idx.2 * phiZpow (-idx.2) = 1 := by
    rw [← phiZpow_add, add_neg_cancel, phiZpow_zero]
  have hnz_all : ∀ j : Fin 10, negZeta ^ j.val * negZeta ^ ((10 - j.val) % 10) = 1 := by
    intro j; fin_cases j <;> rfl
  have hnz := hnz_all idx.1
  calc (negZeta ^ idx.1.val * phiZpow idx.2) *
        (negZeta ^ ((10 - idx.1.val) % 10) * phiZpow (-idx.2))
      = (negZeta ^ idx.1.val * negZeta ^ ((10 - idx.1.val) % 10)) *
        (phiZpow idx.2 * phiZpow (-idx.2)) := by ring
    _ = 1 * 1 := by rw [hnz, hphi]
    _ = 1 := one_mul 1

lemma sw_isUnit_unitShiftInv (idx : Fin 10 × ℤ) : IsUnit (swUnitShiftInv idx) :=
  (isUnit_negZeta.pow _).mul (isUnit_phiZpow _)

lemma sw_negZeta_pow_inj : ∀ j1 j2 : Fin 10, negZeta ^ j1.val = negZeta ^ j2.val → j1 = j2 := by
  have hord : ∀ k : Fin 10, negZeta ^ k.val = 1 → k.val = 0 := by
    intro k hk
    fin_cases k
    · rfl
    all_goals exact absurd hk (by decide)
  intro j1 j2 h
  have hinv : ∀ j : Fin 10, negZeta ^ j.val * negZeta ^ ((10 - j.val) % 10) = 1 := by
    intro j; fin_cases j <;> rfl
  have hmul : negZeta ^ (j1.val + (10 - j2.val) % 10) = 1 := by
    rw [pow_add, h, hinv j2]
  have hmod : negZeta ^ ((j1.val + (10 - j2.val) % 10) % 10) = 1 := by
    have hdiv := Nat.div_add_mod (j1.val + (10 - j2.val) % 10) 10
    have h1 : negZeta ^ (j1.val + (10 - j2.val) % 10) =
        (negZeta ^ 10) ^ ((j1.val + (10 - j2.val) % 10) / 10) *
          negZeta ^ ((j1.val + (10 - j2.val) % 10) % 10) := by
      rw [← pow_mul, ← pow_add, hdiv]
    rw [hmul, negZeta_pow_ten, one_pow, one_mul] at h1
    exact h1.symm
  have h0 := hord ⟨(j1.val + (10 - j2.val) % 10) % 10, Nat.mod_lt _ (by omega)⟩ hmod
  have hj1 := j1.isLt
  have hj2 := j2.isLt
  simp only at h0
  exact Fin.ext (by omega)

lemma sw_unitShift_inj {idx1 idx2 : Fin 10 × ℤ}
    (heq : swUnitShift idx1 = swUnitShift idx2) : idx1 = idx2 := by
  have hnorm : phi ^ idx1.2 = phi ^ idx2.2 := by
    have h := congrArg (fun w => ‖emb1 w‖) heq
    simp only [swUnitShift, map_mul, norm_mul, norm_emb1_negZeta_pow, one_mul,
      norm_emb1_phiZpow] at h
    exact h
  have hk : idx1.2 = idx2.2 := by
    rcases lt_trichotomy idx1.2 idx2.2 with hlt | heq' | hgt
    · exact absurd hnorm (ne_of_lt (zpow_lt_zpow_right₀ phi_gt_one hlt))
    · exact heq'
    · exact absurd hnorm.symm (ne_of_lt (zpow_lt_zpow_right₀ phi_gt_one hgt))
  have hj_pow : negZeta ^ idx1.1.val = negZeta ^ idx2.1.val := by
    unfold swUnitShift at heq
    rw [hk] at heq
    have hmul := congrArg (· * phiZpow (-idx2.2)) heq
    have hphi : phiZpow idx2.2 * phiZpow (-idx2.2) = 1 := by
      rw [← phiZpow_add, add_neg_cancel, phiZpow_zero]
    simpa only [mul_assoc, hphi, mul_one] using hmul
  have hj : idx1.1 = idx2.1 := sw_negZeta_pow_inj idx1.1 idx2.1 hj_pow
  exact Prod.ext hj hk

lemma sw_card_unitIdx : swUnitIdx.card = 130 := by
  unfold swUnitIdx
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have h13 : (Finset.Icc (-6 : ℤ) 6).card = 13 := by decide
  rw [h13]

lemma sw_norm_emb_unitShift_le {idx : Fin 10 × ℤ} (hidx : idx ∈ swUnitIdx) :
    ‖emb1 (swUnitShift idx)‖ ≤ 20 ∧ ‖emb2 (swUnitShift idx)‖ ≤ 20 := by
  rw [swUnitIdx, Finset.mem_product, Finset.mem_Icc] at hidx
  have hphi6 : phi ^ (6 : ℕ) ≤ 20 := by
    have hlt : phi ≤ 1.62 := phi_bounds.2.le
    calc phi ^ 6 ≤ (1.62 : ℝ) ^ 6 := pow_le_pow_left₀ phi_pos.le hlt 6
      _ ≤ 20 := by norm_num
  have h1 : ‖emb1 (swUnitShift idx)‖ = phi ^ idx.2 := by
    simp only [swUnitShift, map_mul, norm_mul, norm_emb1_negZeta_pow, one_mul, norm_emb1_phiZpow]
  have h2 : ‖emb2 (swUnitShift idx)‖ = phi ^ (-idx.2) := by
    simp only [swUnitShift, map_mul, norm_mul, norm_emb2_negZeta_pow, one_mul, norm_emb2_phiZpow]
  rw [h1, h2]
  constructor
  · calc phi ^ idx.2 ≤ phi ^ (6 : ℤ) := zpow_le_zpow_right₀ phi_gt_one.le hidx.2.2
      _ = phi ^ (6 : ℕ) := by norm_cast
      _ ≤ 20 := hphi6
  · calc phi ^ (-idx.2) ≤ phi ^ (6 : ℤ) := zpow_le_zpow_right₀ phi_gt_one.le (by omega)
      _ = phi ^ (6 : ℕ) := by norm_cast
      _ ≤ 20 := hphi6

/-- The primary preimage of `B` under multiplication by `swUnitShift idx`. -/
noncomputable def swPrimarySlice (N : ℕ) (B : Finset Cyc5) (idx : Fin 10 × ℤ) : Finset Cyc5 :=
  (cPrimaryBall N).filter (fun y => y * swUnitShift idx ∈ B)

open scoped Classical in
lemma sw_partition_box {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    {B : Finset Cyc5} (hB : B ⊆ primeBox z) (q : ℕ) (r : Cyc5) :
    (B.card : ℝ) = ∑ idx ∈ swUnitIdx, ((swPrimarySlice (cyc5Norm z) B idx).card : ℝ) ∧
    (∑ x ∈ B.filter (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) =
      ∑ idx ∈ swUnitIdx,
        ∑ y ∈ (swPrimarySlice (cyc5Norm z) B idx).filter
          (fun y => (q : Cyc5) ∣ (y - r * swUnitShiftInv idx)), cLambda y := by
  let f : (Fin 10 × ℤ) → Finset Cyc5 :=
    fun idx => (swPrimarySlice (cyc5Norm z) B idx).image (fun y => y * swUnitShift idx)
  have hdisj : (swUnitIdx : Set (Fin 10 × ℤ)).PairwiseDisjoint f := by
    intro idx1 _ idx2 _ hne
    change Disjoint (f idx1) (f idx2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, hyeq⟩
    have hp1 : IsPrimary y1 := (mem_cPrimaryBall.mp (Finset.mem_filter.mp hy1).1).1
    have hp2 : IsPrimary y2 := (mem_cPrimaryBall.mp (Finset.mem_filter.mp hy2).1).1
    have hass : Associated y2 y1 := by
      refine ⟨(sw_isUnit_unitShift idx2).unit * (sw_isUnit_unitShiftInv idx1).unit, ?_⟩
      calc y2 * ((sw_isUnit_unitShift idx2).unit * (sw_isUnit_unitShiftInv idx1).unit : Cyc5)
          = (y2 * swUnitShift idx2) * swUnitShiftInv idx1 := by
              simp only [Units.val_mul, IsUnit.unit_spec]; ring
        _ = (y1 * swUnitShift idx1) * swUnitShiftInv idx1 := by rw [hyeq]
        _ = y1 * (swUnitShift idx1 * swUnitShiftInv idx1) := by ring
        _ = y1 := by rw [sw_unitShift_mul_inv, mul_one]
    have hy12 : y2 = y1 := by
      rw [← toPrimary_eq_self hp2, ← toPrimary_eq_self hp1]
      exact toPrimary_eq_of_associated hass
    rw [hy12] at hyeq
    have hu_eq : swUnitShift idx2 = swUnitShift idx1 :=
      mul_left_cancel₀ hp1.1 hyeq
    exact hne (sw_unitShift_inj hu_eq).symm
  have hcov : swUnitIdx.biUnion f = B := by
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨idx, _, hx⟩
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      exact (Finset.mem_filter.mp hy).2
    · intro hxB
      have hxP := hB hxB
      obtain ⟨j, k, hklo, hkhi, hxeq⟩ := unit_shift_of_mem_primeBox hz hN hxP
      have hx0 := ne_zero_of_mem_primeBox hz hN hxP
      refine ⟨(j, k), Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_Icc.mpr ⟨hklo, hkhi⟩⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨toPrimary x, ?_, ?_⟩
      · rw [swPrimarySlice, Finset.mem_filter, mem_cPrimaryBall]
        refine ⟨⟨isPrimary_toPrimary hx0, ?_⟩, ?_⟩
        · rw [cyc5Norm_toPrimary]
          exact (cyc5Norm_bounds_of_mem_primeBox hz hN hxP).2
        · change toPrimary x * (negZeta ^ j.val * phiZpow k) ∈ B
          rwa [← hxeq]
      · exact hxeq.symm
  have hinj : ∀ idx : Fin 10 × ℤ, Function.Injective (fun y : Cyc5 => y * swUnitShift idx) := by
    intro idx y1 y2 h
    have hmul := congrArg (· * swUnitShiftInv idx) h
    simpa only [mul_assoc, sw_unitShift_mul_inv, mul_one] using hmul
  constructor
  · have hc : B.card = ∑ idx ∈ swUnitIdx, (swPrimarySlice (cyc5Norm z) B idx).card := by
      conv_lhs => rw [← hcov]
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun idx _ => ?_
      exact Finset.card_image_of_injective _ (hinj idx)
    exact_mod_cast hc
  · have hfilt_eq : B.filter (fun x => (q : Cyc5) ∣ (x - r)) =
        swUnitIdx.biUnion (fun idx => (f idx).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
      rw [← hcov, Finset.filter_biUnion]
    have hdisj_f : (swUnitIdx : Set (Fin 10 × ℤ)).PairwiseDisjoint
        (fun idx => (f idx).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
      intro i1 h1 i2 h2 hne
      exact (hdisj h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [hfilt_eq, Finset.sum_biUnion hdisj_f]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have himg_filt : (f idx).filter (fun x => (q : Cyc5) ∣ (x - r)) =
        ((swPrimarySlice (cyc5Norm z) B idx).filter
          (fun y => (q : Cyc5) ∣ (y - r * swUnitShiftInv idx))).image
          (fun y => y * swUnitShift idx) := by
      ext x
      simp only [f, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hdvd⟩
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        rcases hdvd with ⟨w, hw⟩
        refine ⟨w * swUnitShiftInv idx, ?_⟩
        calc y - r * swUnitShiftInv idx
            = (y * swUnitShift idx - r) * swUnitShiftInv idx := by
                rw [sub_mul, mul_assoc, sw_unitShift_mul_inv, mul_one]
          _ = ((q : Cyc5) * w) * swUnitShiftInv idx := by rw [hw]
          _ = (q : Cyc5) * (w * swUnitShiftInv idx) := by ring
      · rintro ⟨y, ⟨hy, hdvd⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        rcases hdvd with ⟨w, hw⟩
        refine ⟨w * swUnitShift idx, ?_⟩
        calc y * swUnitShift idx - r
            = (y - r * swUnitShiftInv idx) * swUnitShift idx := by
                rw [sub_mul, mul_assoc, mul_comm (swUnitShiftInv idx), sw_unitShift_mul_inv, mul_one]
          _ = ((q : Cyc5) * w) * swUnitShift idx := by rw [hw]
          _ = (q : Cyc5) * (w * swUnitShift idx) := by ring
    rw [himg_filt, Finset.sum_image (fun a _ b _ h => hinj idx h)]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact cLambda_of_associated ⟨(sw_isUnit_unitShiftInv idx).unit, by
      simp [IsUnit.unit_spec, mul_assoc, sw_unitShift_mul_inv]⟩

/-! ### Section 3: Uniform 4D Grid Tiling and Coordinate-Diameter Bound -/

/-- 1D uniform partition of `(a, b]` into `M` half-open subintervals `(a + i*h, a + (i+1)*h]`. -/
lemma sw_mem_grid_Ioc {a b x : ℝ} {M : ℕ} (hM : 1 ≤ M) (hab : a < b)
    (hx1 : a < x) (hx2 : x ≤ b) :
    ∃ i : Fin M,
      a + (i.val : ℝ) * (b - a) / (M : ℝ) < x ∧
      x ≤ a + ((i.val + 1 : ℕ) : ℝ) * (b - a) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hba : 0 < b - a := sub_pos.mpr hab
  let t : ℝ := (x - a) * (M : ℝ) / (b - a)
  have ht_pos : 0 < t := div_pos (mul_pos (sub_pos.mpr hx1) hMpos) hba
  have ht_le : t ≤ (M : ℝ) := by
    rw [div_le_iff₀ hba]
    linarith [mul_le_mul_of_nonneg_right (sub_le_sub_right hx2 a) hMpos.le]
  let k : ℕ := Nat.ceil t
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht_pos).ne'
  have hkM : k ≤ M := Nat.ceil_le.mpr ht_le
  refine ⟨⟨k - 1, by omega⟩, ?_, ?_⟩
  · have hlt : ((k - 1 : ℕ) : ℝ) < t := by
      by_contra hge
      push Not at hge
      have hceil : k ≤ k - 1 := Nat.ceil_le.mpr hge
      omega
    have hmul := (lt_div_iff₀ hba).mp hlt
    have hdiv := (div_lt_iff₀ hMpos).mpr (by linarith : ((k - 1 : ℕ) : ℝ) * (b - a) < (x - a) * (M : ℝ))
    linarith
  · have hle : t ≤ (k : ℝ) := Nat.le_ceil t
    have hmul := (div_le_iff₀ hba).mp hle
    have hdiv := (le_div_iff₀ hMpos).mpr (by linarith : (x - a) * (M : ℝ) ≤ (k : ℝ) * (b - a))
    have hks : ((k - 1 + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
    rw [hks]
    linarith

/-- 1D uniform partition of `[0, L)` into `M` half-open subintervals `[i*L/M, (i+1)*L/M)`. -/
lemma sw_mem_grid_Ico {L x : ℝ} {M : ℕ} (hM : 1 ≤ M) (hL : 0 < L)
    (hx1 : 0 ≤ x) (hx2 : x < L) :
    ∃ i : Fin M,
      (i.val : ℝ) * L / (M : ℝ) ≤ x ∧
      x < ((i.val + 1 : ℕ) : ℝ) * L / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let t : ℝ := x * (M : ℝ) / L
  have ht_nn : 0 ≤ t := div_nonneg (mul_nonneg hx1 hMpos.le) hL.le
  have ht_lt : t < (M : ℝ) := by
    rw [div_lt_iff₀ hL]
    linarith [mul_lt_mul_of_pos_right hx2 hMpos]
  let k : ℕ := ⌊t⌋₊
  have hkM : k < M := by
    have hfl : (k : ℝ) ≤ t := Nat.floor_le ht_nn
    exact_mod_cast lt_of_le_of_lt hfl ht_lt
  refine ⟨⟨k, hkM⟩, ?_, ?_⟩
  · have hfl : (k : ℝ) ≤ t := Nat.floor_le ht_nn
    have hmul := (le_div_iff₀ hL).mp hfl
    exact (div_le_iff₀ hMpos).mpr (by linarith)
  · have hlt : t < ((k + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
    have hmul := (div_lt_iff₀ hL).mp hlt
    exact (lt_div_iff₀ hMpos).mpr (by linarith)

/-- Cell endpoint helpers for the `M^4` grid on `[N_lo, N] × [0, 2 log φ) × [0, 2π/10) × [0, 2π)`. -/
noncomputable def swGridU (N : ℝ) (M : ℕ) (i : ℕ) : ℝ :=
  N / 15000 + (i : ℝ) * (N - N / 15000) / (M : ℝ)

noncomputable def swGridV (M : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * (2 * Real.log phi) / (M : ℝ)

noncomputable def swGridT1 (M : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * (2 * Real.pi / 10) / (M : ℝ)

noncomputable def swGridT2 (M : ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) * (2 * Real.pi) / (M : ℝ)

/-- A single 4D polar-hyperbolic grid cell indexed by `m ∈ (Fin M × Fin M) × (Fin M × Fin M)`. -/
noncomputable def swGridCell (N : ℝ) (M : ℕ) (m : (Fin M × Fin M) × (Fin M × Fin M)) : Finset Cyc5 :=
  cPrimarySector
    (swGridU N M m.1.1.val) (swGridU N M (m.1.1.val + 1))
    (swGridV M m.1.2.val) (swGridV M (m.1.2.val + 1))
    (swGridT1 M m.2.1.val) (swGridT1 M (m.2.1.val + 1))
    (swGridT2 M m.2.2.val) (swGridT2 M (m.2.2.val + 1))

/-- Volume of a single 4D grid cell. -/
noncomputable def swGridCellVol (N : ℝ) (M : ℕ) (m : (Fin M × Fin M) × (Fin M × Fin M)) : ℝ :=
  heckeSectorVol
    (swGridU N M m.1.1.val) (swGridU N M (m.1.1.val + 1))
    (swGridV M m.1.2.val) (swGridV M (m.1.2.val + 1))
    (swGridT1 M m.2.1.val) (swGridT1 M (m.2.1.val + 1))
    (swGridT2 M m.2.2.val) (swGridT2 M (m.2.2.val + 1))

lemma sw_grid_endpoints {N : ℝ} {M : ℕ} (hN : 15000 ≤ N) (hM : 1 ≤ M)
    (m : (Fin M × Fin M) × (Fin M × Fin M)) :
    1 ≤ swGridU N M m.1.1.val ∧ swGridU N M m.1.1.val ≤ swGridU N M (m.1.1.val + 1) ∧
    swGridU N M (m.1.1.val + 1) ≤ N ∧
    0 ≤ swGridV M m.1.2.val ∧ swGridV M m.1.2.val ≤ swGridV M (m.1.2.val + 1) ∧
    swGridV M (m.1.2.val + 1) ≤ 2 * Real.log phi ∧
    0 ≤ swGridT1 M m.2.1.val ∧ swGridT1 M m.2.1.val ≤ swGridT1 M (m.2.1.val + 1) ∧
    swGridT1 M (m.2.1.val + 1) ≤ 2 * Real.pi / 10 ∧
    0 ≤ swGridT2 M m.2.2.val ∧ swGridT2 M m.2.2.val ≤ swGridT2 M (m.2.2.val + 1) ∧
    swGridT2 M (m.2.2.val + 1) ≤ 2 * Real.pi := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog : 0 < 2 * Real.log phi := mul_pos (by norm_num) (Real.log_pos phi_gt_one)
  have hpi10 : 0 < 2 * Real.pi / 10 := by positivity
  have hpi : 0 < 2 * Real.pi := by positivity
  have hspan : 0 ≤ N - N / 15000 := by linarith
  have hdiv_le : ∀ (i : Fin M) (L : ℝ), 0 ≤ L → ((i.val + 1 : ℕ) : ℝ) * L / (M : ℝ) ≤ L := by
    intro i L hL
    rw [div_le_iff₀ hMpos]
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast i.isLt
    calc ((i.val + 1 : ℕ) : ℝ) * L ≤ (M : ℝ) * L := mul_le_mul_of_nonneg_right hi hL
      _ = L * (M : ℝ) := mul_comm _ _
  have hmono : ∀ (i : ℕ) (L : ℝ), 0 ≤ L → (i : ℝ) * L / (M : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * L / (M : ℝ) := by
    intro i L hL
    have hi : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ i
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi hL) hMpos.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold swGridU
    have hnn : 0 ≤ (m.1.1.val : ℝ) * (N - N / 15000) / (M : ℝ) := by positivity
    linarith
  · unfold swGridU; linarith [hmono m.1.1.val (N - N / 15000) hspan]
  · unfold swGridU; linarith [hdiv_le m.1.1 (N - N / 15000) hspan]
  · unfold swGridV; positivity
  · unfold swGridV; exact hmono m.1.2.val (2 * Real.log phi) hlog.le
  · unfold swGridV; exact hdiv_le m.1.2 (2 * Real.log phi) hlog.le
  · unfold swGridT1; positivity
  · unfold swGridT1; exact hmono m.2.1.val (2 * Real.pi / 10) hpi10.le
  · unfold swGridT1; exact hdiv_le m.2.1 (2 * Real.pi / 10) hpi10.le
  · unfold swGridT2; positivity
  · unfold swGridT2; exact hmono m.2.2.val (2 * Real.pi) hpi.le
  · unfold swGridT2; exact hdiv_le m.2.2 (2 * Real.pi) hpi.le

lemma sw_gridCell_disjoint {N : ℝ} {M : ℕ} (hN : 15000 ≤ N) (hM : 1 ≤ M) :
    (Set.univ : Set ((Fin M × Fin M) × (Fin M × Fin M))).PairwiseDisjoint (swGridCell N M) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog : 0 < 2 * Real.log phi := mul_pos (by norm_num) (Real.log_pos phi_gt_one)
  have hspan : 0 < N - N / 15000 := by linarith
  have hsep : ∀ {i j : ℕ} {a L : ℝ}, i < j → 0 < L →
      a + ((i + 1 : ℕ) : ℝ) * L / (M : ℝ) ≤ a + (j : ℝ) * L / (M : ℝ) := by
    intro i j a L hij hL
    have hij' : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    have hdiv : ((i + 1 : ℕ) : ℝ) * L / (M : ℝ) ≤ (j : ℝ) * L / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij' hL.le) hMpos.le
    linarith
  intro m1 _ m2 _ hne
  change Disjoint (swGridCell N M m1) (swGridCell N M m2)
  rw [Finset.disjoint_left]
  intro y hy1 hy2
  classical
  simp only [swGridCell, cPrimarySector, Finset.mem_filter] at hy1 hy2
  apply hne
  rcases m1 with ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
  rcases m2 with ⟨⟨b0, b1⟩, ⟨b2, b3⟩⟩
  have h0 : a0 = b0 := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have hs := hsep hlt hspan (a := N / 15000)
      unfold swGridU at hy1 hy2; linarith [hy1.2.2.1, hy2.2.1]
    · have hs := hsep hgt hspan (a := N / 15000)
      unfold swGridU at hy1 hy2; linarith [hy2.2.2.1, hy1.2.1]
  have h1 : a1 = b1 := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have hs := hsep hlt hlog (a := 0)
      unfold swGridV at hy1 hy2; linarith [hy1.2.2.2.2.1, hy2.2.2.2.1]
    · have hs := hsep hgt hlog (a := 0)
      unfold swGridV at hy1 hy2; linarith [hy2.2.2.2.2.1, hy1.2.2.2.1]
  have h2 : a2 = b2 := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have hs := hsep hlt (by positivity : 0 < 2 * Real.pi / 10) (a := 0)
      unfold swGridT1 at hy1 hy2; linarith [hy1.2.2.2.2.2.2.1, hy2.2.2.2.2.2.1]
    · have hs := hsep hgt (by positivity : 0 < 2 * Real.pi / 10) (a := 0)
      unfold swGridT1 at hy1 hy2; linarith [hy2.2.2.2.2.2.1, hy1.2.2.2.2.2.1]
  have h3 : a3 = b3 := by
    by_contra h
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have hs := hsep hlt (by positivity : 0 < 2 * Real.pi) (a := 0)
      unfold swGridT2 at hy1 hy2; linarith [hy1.2.2.2.2.2.2.2.2, hy2.2.2.2.2.2.2.2.1]
    · have hs := hsep hgt (by positivity : 0 < 2 * Real.pi) (a := 0)
      unfold swGridT2 at hy1 hy2; linarith [hy2.2.2.2.2.2.2.2, hy1.2.2.2.2.2.2.2.1]
  subst h0; subst h1; subst h2; subst h3; rfl

lemma sw_slice_subset_grid {z : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    {B : Finset Cyc5} (hB : B ⊆ primeBox z) {idx : Fin 10 × ℤ} {M : ℕ} (hM : 1 ≤ M) :
    swPrimarySlice (cyc5Norm z) B idx ⊆
      (Finset.univ : Finset ((Fin M × Fin M) × (Fin M × Fin M))).biUnion
        (swGridCell (cyc5Norm z : ℝ) M) := by
  classical
  intro y hy
  rw [swPrimarySlice, Finset.mem_filter, mem_cPrimaryBall] at hy
  rcases hy with ⟨⟨hp, hNy_le⟩, hyuB⟩
  have hbounds := cyc5Norm_bounds_of_mem_primeBox hz hN (hB hyuB)
  have hnorm_eq : cyc5Norm y = cyc5Norm (y * swUnitShift idx) :=
    cyc5Norm_of_associated ⟨(sw_isUnit_unitShift idx).unit, by simp [IsUnit.unit_spec]⟩
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hNy_gt : (cyc5Norm z : ℝ) / 15000 < (cyc5Norm y : ℝ) := by
    rw [hnorm_eq]; linarith [hbounds.1]
  have hNy_leR : (cyc5Norm y : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast hNy_le
  obtain ⟨m0, hm0a, hm0b⟩ := sw_mem_grid_Ioc hM (by linarith : (cyc5Norm z : ℝ) / 15000 < (cyc5Norm z : ℝ))
    hNy_gt hNy_leR
  have hv := heckeV_bounds_of_isPrimary hp
  obtain ⟨m1, hm1a, hm1b⟩ := sw_mem_grid_Ico hM (mul_pos (by norm_num) (Real.log_pos phi_gt_one))
    hv.1 hv.2
  obtain ⟨m2, hm2a, hm2b⟩ := sw_mem_grid_Ico hM (by positivity : 0 < 2 * Real.pi / 10)
    (arg2Pi_nonneg (emb1 y)) hp.2.2.2
  obtain ⟨m3, hm3a, hm3b⟩ := sw_mem_grid_Ico hM (by positivity : 0 < 2 * Real.pi)
    (arg2Pi_nonneg (emb2 y)) (arg2Pi_lt_two_pi (emb2 y))
  rw [Finset.mem_biUnion]
  refine ⟨((m0, m1), (m2, m3)), Finset.mem_univ _, ?_⟩
  rw [swGridCell, cPrimarySector, Finset.mem_filter, mem_cPrimaryBall]
  have hN15_real : (15000 : ℝ) ≤ (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 15000 ≤ cyc5Norm z)
  have hend := sw_grid_endpoints hN15_real hM ((m0, m1), (m2, m3))
  have hfloor_le : cyc5Norm y ≤ ⌊max (swGridU (cyc5Norm z : ℝ) M (m0.val + 1)) 0⌋₊ := by
    rw [max_eq_left (by linarith [hend.1, hend.2.1])]
    exact Nat.le_floor hm0b
  exact ⟨⟨hp, hfloor_le⟩, hm0a, hm0b, hm1a, hm1b, hm2a, hm2b, hm3a, hm3b⟩

set_option maxHeartbeats 600000 in
/-- Coordinate diameter bound for `y * swUnitShift idx` across any single 4D grid cell. -/
lemma sw_cell_coord_diameter {N : ℝ} {M : ℕ} (hN : 15000 ≤ N) (hM : 1 ≤ M)
    {idx : Fin 10 × ℤ} (hidx : idx ∈ swUnitIdx)
    {m : (Fin M × Fin M) × (Fin M × Fin M)} {y1 y2 : Cyc5}
    (hy1 : y1 ∈ swGridCell N M m) (hy2 : y2 ∈ swGridCell N M m) :
    let D : ℝ := 2 * 10 ^ 5 * N ^ (1 / 4 : ℝ) / (M : ℝ)
    |((y1 * swUnitShift idx).c0 : ℝ) - ((y2 * swUnitShift idx).c0 : ℝ)| ≤ D ∧
    |((y1 * swUnitShift idx).c1 : ℝ) - ((y2 * swUnitShift idx).c1 : ℝ)| ≤ D ∧
    |((y1 * swUnitShift idx).c2 : ℝ) - ((y2 * swUnitShift idx).c2 : ℝ)| ≤ D ∧
    |((y1 * swUnitShift idx).c3 : ℝ) - ((y2 * swUnitShift idx).c3 : ℝ)| ≤ D := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : 0 < N := by linarith
  have hRpos : 0 < N ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
  simp only [swGridCell, cPrimarySector, Finset.mem_filter, mem_cPrimaryBall] at hy1 hy2
  rcases hy1 with ⟨⟨hp1, _⟩, hu1a, hu1b, hv1a, hv1b, ht11a, ht11b, ht12a, ht12b⟩
  rcases hy2 with ⟨⟨hp2, _⟩, hu2a, hu2b, hv2a, hv2b, ht21a, ht21b, ht22a, ht22b⟩
  have hend := sw_grid_endpoints hN hM m
  -- Widths of each coordinate interval
  have hdu : |(cyc5Norm y1 : ℝ) - (cyc5Norm y2 : ℝ)| ≤ N / (M : ℝ) := by
    have hw : swGridU N M (m.1.1.val + 1) - swGridU N M m.1.1.val = (N - N / 15000) / (M : ℝ) := by
      unfold swGridU; push_cast; ring
    have hdiff : |(cyc5Norm y1 : ℝ) - (cyc5Norm y2 : ℝ)| ≤ swGridU N M (m.1.1.val + 1) - swGridU N M m.1.1.val := by
      rw [abs_le]; constructor <;> linarith
    calc |(cyc5Norm y1 : ℝ) - (cyc5Norm y2 : ℝ)|
        ≤ (N - N / 15000) / (M : ℝ) := by linarith
      _ ≤ N / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hdv : |heckeV y1 - heckeV y2| ≤ 2 / (M : ℝ) := by
    have hw : swGridV M (m.1.2.val + 1) - swGridV M m.1.2.val = (2 * Real.log phi) / (M : ℝ) := by
      unfold swGridV; push_cast; ring
    have hlog1 : Real.log phi ≤ 1 := by
      have h1 : phi ≤ Real.exp 1 := by linarith [phi_bounds.2, Real.add_one_le_exp (1 : ℝ)]
      calc Real.log phi ≤ Real.log (Real.exp 1) := Real.log_le_log phi_pos h1
        _ = 1 := Real.log_exp 1
    have hdiff : |heckeV y1 - heckeV y2| ≤ swGridV M (m.1.2.val + 1) - swGridV M m.1.2.val := by
      rw [abs_le]; constructor <;> linarith
    calc |heckeV y1 - heckeV y2| ≤ (2 * Real.log phi) / (M : ℝ) := by linarith
      _ ≤ 2 / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hdt1 : |heckeTh1 y1 - heckeTh1 y2| ≤ 1 / (M : ℝ) := by
    have hw : swGridT1 M (m.2.1.val + 1) - swGridT1 M m.2.1.val = (2 * Real.pi / 10) / (M : ℝ) := by
      unfold swGridT1; push_cast; ring
    have hdiff : |heckeTh1 y1 - heckeTh1 y2| ≤ swGridT1 M (m.2.1.val + 1) - swGridT1 M m.2.1.val := by
      rw [abs_le]; constructor <;> linarith
    calc |heckeTh1 y1 - heckeTh1 y2| ≤ (2 * Real.pi / 10) / (M : ℝ) := by linarith
      _ ≤ 1 / (M : ℝ) := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hMpos.le
  have hdt2 : |heckeTh2 y1 - heckeTh2 y2| ≤ 8 / (M : ℝ) := by
    have hw : swGridT2 M (m.2.2.val + 1) - swGridT2 M m.2.2.val = (2 * Real.pi) / (M : ℝ) := by
      unfold swGridT2; push_cast; ring
    have hdiff : |heckeTh2 y1 - heckeTh2 y2| ≤ swGridT2 M (m.2.2.val + 1) - swGridT2 M m.2.2.val := by
      rw [abs_le]; constructor <;> linarith
    calc |heckeTh2 y1 - heckeTh2 y2| ≤ (2 * Real.pi) / (M : ℝ) := by linarith
      _ ≤ 8 / (M : ℝ) := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hMpos.le
  -- Bound |u1^(1/4) - u2^(1/4)| ≤ 1000 * N^(1/4) / M
  have hu0_pos : 0 < N / 15000 := by positivity
  have hu1_ge : N / 15000 ≤ (cyc5Norm y1 : ℝ) := by
    have : N / 15000 ≤ swGridU N M m.1.1.val := by
      unfold swGridU
      have hnn : 0 ≤ (m.1.1.val : ℝ) * (N - N / 15000) / (M : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hMpos.le
      linarith
    linarith
  have hu2_ge : N / 15000 ≤ (cyc5Norm y2 : ℝ) := by
    have : N / 15000 ≤ swGridU N M m.1.1.val := by
      unfold swGridU
      have hnn : 0 ≤ (m.1.1.val : ℝ) * (N - N / 15000) / (M : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hMpos.le
      linarith
    linarith
  have hdu4 : |(cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)| ≤
      1000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    have h1 := sw_rpow_quarter_diff_le hu0_pos hu1_ge hu2_ge
    have h15000 : (15000 : ℝ) ^ (3 / 4 : ℝ) ≤ 4000 := by
      have h4 : ((15000 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 ≤ (4000 : ℝ) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h4
    have hden : (N / 15000) ^ (3 / 4 : ℝ) = N ^ (3 / 4 : ℝ) / (15000 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.div_rpow hNpos.le (by norm_num) _
    have hNdiv : N / N ^ (3 / 4 : ℝ) = N ^ (1 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos]; norm_num
    calc |(cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)|
        ≤ |(cyc5Norm y1 : ℝ) - (cyc5Norm y2 : ℝ)| / (4 * (N / 15000) ^ (3 / 4 : ℝ)) := h1
      _ ≤ (N / (M : ℝ)) / (4 * (N / 15000) ^ (3 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right hdu (by positivity)
      _ = ((15000 : ℝ) ^ (3 / 4 : ℝ) / 4) * ((N / N ^ (3 / 4 : ℝ)) / (M : ℝ)) := by
          rw [hden]; field_simp
      _ = ((15000 : ℝ) ^ (3 / 4 : ℝ) / 4) * (N ^ (1 / 4 : ℝ) / (M : ℝ)) := by rw [hNdiv]
      _ ≤ 1000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
          have hnn : 0 ≤ N ^ (1 / 4 : ℝ) / (M : ℝ) := by positivity
          have hle : (15000 : ℝ) ^ (3 / 4 : ℝ) / 4 ≤ 1000 := by linarith
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right hle hnn
  -- Polar factorization of ‖emb1 y‖ and ‖emb2 y‖
  have hnorm_polar : ∀ y : Cyc5, IsPrimary y →
      ‖emb1 y‖ = (cyc5Norm y : ℝ) ^ (1 / 4 : ℝ) * Real.exp (heckeV y / 2) ∧
      ‖emb2 y‖ = (cyc5Norm y : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(heckeV y) / 2) := by
    intro y hy
    have h1p : 0 < ‖emb1 y‖ := norm_pos_iff.mpr (emb1_ne_zero hy.1)
    have h2p : 0 < ‖emb2 y‖ := norm_pos_iff.mpr (emb2_ne_zero hy.1)
    have hN_eq : (cyc5Norm y : ℝ) = (‖emb1 y‖ * ‖emb2 y‖) ^ 2 := by
      rw [cyc5Norm_cast y]; ring
    have hu4 : (cyc5Norm y : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (‖emb1 y‖ * ‖emb2 y‖) := by
      rw [hN_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
      congr 1; norm_num
    have hex1 : Real.exp (heckeV y / 2) = Real.sqrt (‖emb1 y‖ / ‖emb2 y‖) := by
      have hsq : Real.exp (heckeV y / 2) ^ 2 = ‖emb1 y‖ / ‖emb2 y‖ := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (heckeV y / 2) = heckeV y by push_cast; ring]
        exact Real.exp_log (div_pos h1p h2p)
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    have hex2 : Real.exp (-(heckeV y) / 2) = Real.sqrt (‖emb2 y‖ / ‖emb1 y‖) := by
      have hsq : Real.exp (-(heckeV y) / 2) ^ 2 = ‖emb2 y‖ / ‖emb1 y‖ := by
        rw [← Real.exp_nat_mul, show (2 : ℕ) * (-(heckeV y) / 2) = -(heckeV y) by push_cast; ring,
          Real.exp_neg, heckeV, Real.exp_log (div_pos h1p h2p), inv_div]
      rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
    rw [hu4, hex1, hex2, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    constructor
    · rw [show ‖emb1 y‖ * ‖emb2 y‖ * (‖emb1 y‖ / ‖emb2 y‖) = ‖emb1 y‖ ^ 2 by field_simp,
        Real.sqrt_sq h1p.le]
    · rw [show ‖emb1 y‖ * ‖emb2 y‖ * (‖emb2 y‖ / ‖emb1 y‖) = ‖emb2 y‖ ^ 2 by field_simp,
        Real.sqrt_sq h2p.le]
  have hp1_pol := hnorm_polar y1 hp1
  have hp2_pol := hnorm_polar y2 hp2
  have hu1_le : (cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans hu1b hend.2.2.1) (by norm_num)
  have hu2_le : (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) ≤ N ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans hu2b hend.2.2.1) (by norm_num)
  have hv1_b := heckeV_bounds_of_isPrimary hp1
  have hv2_b := heckeV_bounds_of_isPrimary hp2
  have hexp_phi : Real.exp (Real.log phi) = phi := Real.exp_log phi_pos
  have hexp_half1_le : Real.exp (heckeV y1 / 2) ≤ 2 := by
    calc Real.exp (heckeV y1 / 2) ≤ Real.exp (Real.log phi) := Real.exp_le_exp.mpr (by linarith [hv1_b.2])
      _ = phi := hexp_phi
      _ ≤ 2 := by linarith [phi_bounds.2]
  have hexp_half2_le : Real.exp (heckeV y2 / 2) ≤ 2 := by
    calc Real.exp (heckeV y2 / 2) ≤ Real.exp (Real.log phi) := Real.exp_le_exp.mpr (by linarith [hv2_b.2])
      _ = phi := hexp_phi
      _ ≤ 2 := by linarith [phi_bounds.2]
  have hexp_neg1_le : Real.exp (-(heckeV y1) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [hv1_b.1])
  have hexp_neg2_le : Real.exp (-(heckeV y2) / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [hv2_b.1])
  -- Bound |‖emb1 y1‖ - ‖emb1 y2‖| and |‖emb2 y1‖ - ‖emb2 y2‖|
  have hdn1 : |‖emb1 y1‖ - ‖emb1 y2‖| ≤ 2004 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    rw [hp1_pol.1, hp2_pol.1]
    have hsplit : (cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (heckeV y1 / 2) -
        (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (heckeV y2 / 2) =
        ((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (heckeV y1 / 2) +
        (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2)) := by ring
    rw [hsplit]
    have hed : |Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2)| ≤ 2 / (M : ℝ) := by
      have h := sw_exp_diff_le (a := heckeV y1 / 2) (b := heckeV y2 / 2) (M := Real.log phi)
        (by linarith [hv1_b.2]) (by linarith [hv2_b.2])
      rw [hexp_phi] at h
      have hdiv2 : |heckeV y1 / 2 - heckeV y2 / 2| = |heckeV y1 - heckeV y2| / 2 := by
        rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hdiv2] at h
      calc |Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2)|
          ≤ phi * (|heckeV y1 - heckeV y2| / 2) := h
        _ ≤ 2 * ((2 / (M : ℝ)) / 2) := by
            gcongr
            · linarith [phi_bounds.2]
        _ = 2 / (M : ℝ) := by ring
    calc |((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (heckeV y1 / 2) +
          (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2))|
        ≤ |((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (heckeV y1 / 2)| +
          |(cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2))| := abs_add_le _ _
      _ = |(cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)| * Real.exp (heckeV y1 / 2) +
          (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * |Real.exp (heckeV y1 / 2) - Real.exp (heckeV y2 / 2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
              abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ ≤ (1000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 2 + N ^ (1 / 4 : ℝ) * (2 / (M : ℝ)) := by gcongr
      _ ≤ 2004 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
          have hnn : 0 ≤ N ^ (1 / 4 : ℝ) / (M : ℝ) := by positivity
          have : (1000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 2 + N ^ (1 / 4 : ℝ) * (2 / (M : ℝ)) =
              2002 * (N ^ (1 / 4 : ℝ) / (M : ℝ)) := by ring
          rw [this, mul_div_assoc]; linarith
  have hdn2 : |‖emb2 y1‖ - ‖emb2 y2‖| ≤ 1002 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    rw [hp1_pol.2, hp2_pol.2]
    have hsplit : (cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(heckeV y1) / 2) -
        (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(heckeV y2) / 2) =
        ((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(heckeV y1) / 2) +
        (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2)) := by ring
    rw [hsplit]
    have hed : |Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2)| ≤ 1 / (M : ℝ) := by
      have h := sw_exp_diff_le (a := -(heckeV y1) / 2) (b := -(heckeV y2) / 2) (M := 0)
        (by linarith [hv1_b.1]) (by linarith [hv2_b.1])
      rw [Real.exp_zero, one_mul] at h
      have hdiv2 : |-(heckeV y1) / 2 - -(heckeV y2) / 2| = |heckeV y1 - heckeV y2| / 2 := by
        rw [show -(heckeV y1) / 2 - -(heckeV y2) / 2 = -((heckeV y1 - heckeV y2) / 2) by ring,
          abs_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [hdiv2] at h
      calc |Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2)|
          ≤ |heckeV y1 - heckeV y2| / 2 := h
        _ ≤ (2 / (M : ℝ)) / 2 := div_le_div_of_nonneg_right hdv (by norm_num)
        _ = 1 / (M : ℝ) := by ring
    calc |((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(heckeV y1) / 2) +
          (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2))|
        ≤ |((cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp (-(heckeV y1) / 2)| +
          |(cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * (Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2))| := abs_add_le _ _
      _ = |(cyc5Norm y1 : ℝ) ^ (1 / 4 : ℝ) - (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ)| * Real.exp (-(heckeV y1) / 2) +
          (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * |Real.exp (-(heckeV y1) / 2) - Real.exp (-(heckeV y2) / 2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
              abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      _ ≤ (1000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 1 + N ^ (1 / 4 : ℝ) * (1 / (M : ℝ)) := by gcongr
      _ ≤ 1002 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
          have hnn : 0 ≤ N ^ (1 / 4 : ℝ) / (M : ℝ) := by positivity
          have : (1000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 1 + N ^ (1 / 4 : ℝ) * (1 / (M : ℝ)) =
              1001 * (N ^ (1 / 4 : ℝ) / (M : ℝ)) := by ring
          rw [this, mul_div_assoc]; linarith
  -- Bound ‖emb1 y1 - emb1 y2‖ and ‖emb2 y1 - emb2 y2‖
  have hn1_le : ‖emb1 y2‖ ≤ 2 * N ^ (1 / 4 : ℝ) := by
    rw [hp2_pol.1]
    calc (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (heckeV y2 / 2)
        ≤ N ^ (1 / 4 : ℝ) * 2 := mul_le_mul hu2_le hexp_half2_le (Real.exp_pos _).le hRpos.le
      _ = 2 * N ^ (1 / 4 : ℝ) := mul_comm _ _
  have hn2_le : ‖emb2 y2‖ ≤ N ^ (1 / 4 : ℝ) := by
    rw [hp2_pol.2]
    calc (cyc5Norm y2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-(heckeV y2) / 2)
        ≤ N ^ (1 / 4 : ℝ) * 1 := mul_le_mul hu2_le hexp_neg2_le (Real.exp_pos _).le hRpos.le
      _ = N ^ (1 / 4 : ℝ) := mul_one _
  have hemb_diff : ∀ (w1 w2 : ℂ), w1 ≠ 0 → w2 ≠ 0 →
      ‖w1 - w2‖ ≤ |‖w1‖ - ‖w2‖| + ‖w2‖ * |arg2Pi w1 - arg2Pi w2| := by
    intro w1 w2 hw1 hw2
    have h1 := exp_arg2Pi_mul_I w1 hw1
    have h2 := exp_arg2Pi_mul_I w2 hw2
    have hsp : w1 - w2 =
        (((‖w1‖ - ‖w2‖ : ℝ) : ℂ) * Complex.exp ((arg2Pi w1 : ℂ) * Complex.I)) +
        ((‖w2‖ : ℂ) * (Complex.exp ((arg2Pi w1 : ℂ) * Complex.I) - Complex.exp ((arg2Pi w2 : ℂ) * Complex.I))) := by
      conv_lhs => rw [← h1, ← h2]
      push_cast; ring
    rw [hsp]
    calc ‖(((‖w1‖ - ‖w2‖ : ℝ) : ℂ) * Complex.exp ((arg2Pi w1 : ℂ) * Complex.I)) +
          ((‖w2‖ : ℂ) * (Complex.exp ((arg2Pi w1 : ℂ) * Complex.I) - Complex.exp ((arg2Pi w2 : ℂ) * Complex.I)))‖
        ≤ ‖(((‖w1‖ - ‖w2‖ : ℝ) : ℂ) * Complex.exp ((arg2Pi w1 : ℂ) * Complex.I))‖ +
          ‖(‖w2‖ : ℂ) * (Complex.exp ((arg2Pi w1 : ℂ) * Complex.I) - Complex.exp ((arg2Pi w2 : ℂ) * Complex.I))‖ :=
            norm_add_le _ _
      _ = |‖w1‖ - ‖w2‖| + ‖w2‖ * ‖Complex.exp ((arg2Pi w1 : ℂ) * Complex.I) - Complex.exp ((arg2Pi w2 : ℂ) * Complex.I)‖ := by
            rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ |‖w1‖ - ‖w2‖| + ‖w2‖ * |arg2Pi w1 - arg2Pi w2| := by
            gcongr; exact sw_cexp_I_diff_le _ _
  have hd_e1 : ‖emb1 y1 - emb1 y2‖ ≤ 3000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    calc ‖emb1 y1 - emb1 y2‖
        ≤ |‖emb1 y1‖ - ‖emb1 y2‖| + ‖emb1 y2‖ * |arg2Pi (emb1 y1) - arg2Pi (emb1 y2)| :=
          hemb_diff _ _ (emb1_ne_zero hp1.1) (emb1_ne_zero hp2.1)
      _ ≤ 2004 * N ^ (1 / 4 : ℝ) / (M : ℝ) + (2 * N ^ (1 / 4 : ℝ)) * (1 / (M : ℝ)) := by
          gcongr; exact hdt1
      _ = 2006 * (N ^ (1 / 4 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 3000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
          have hnn : 0 ≤ N ^ (1 / 4 : ℝ) / (M : ℝ) := by positivity
          rw [mul_div_assoc]; linarith
  have hd_e2 : ‖emb2 y1 - emb2 y2‖ ≤ 3000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    calc ‖emb2 y1 - emb2 y2‖
        ≤ |‖emb2 y1‖ - ‖emb2 y2‖| + ‖emb2 y2‖ * |arg2Pi (emb2 y1) - arg2Pi (emb2 y2)| :=
          hemb_diff _ _ (emb2_ne_zero hp1.1) (emb2_ne_zero hp2.1)
      _ ≤ 1002 * N ^ (1 / 4 : ℝ) / (M : ℝ) + N ^ (1 / 4 : ℝ) * (8 / (M : ℝ)) := by
          gcongr; exact hdt2
      _ = 1010 * (N ^ (1 / 4 : ℝ) / (M : ℝ)) := by ring
      _ ≤ 3000 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
          have hnn : 0 ≤ N ^ (1 / 4 : ℝ) / (M : ℝ) := by positivity
          rw [mul_div_assoc]; linarith
  -- Multiply by unit shift u and pass to integer coordinates via coord_sq_sum_le_two_normSq_sum!
  set diff : Cyc5 := y1 * swUnitShift idx - y2 * swUnitShift idx
  have hu_b := sw_norm_emb_unitShift_le hidx
  have hd1u : ‖emb1 diff‖ ≤ 6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    have heq : emb1 diff = (emb1 y1 - emb1 y2) * emb1 (swUnitShift idx) := by
      dsimp [diff]; rw [map_sub, map_mul, map_mul]; ring
    rw [heq, norm_mul]
    calc ‖emb1 y1 - emb1 y2‖ * ‖emb1 (swUnitShift idx)‖
        ≤ (3000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 20 := by gcongr; exact hu_b.1
      _ = 6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by ring
  have hd2u : ‖emb2 diff‖ ≤ 6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by
    have heq : emb2 diff = (emb2 y1 - emb2 y2) * emb2 (swUnitShift idx) := by
      dsimp [diff]; rw [map_sub, map_mul, map_mul]; ring
    rw [heq, norm_mul]
    calc ‖emb2 y1 - emb2 y2‖ * ‖emb2 (swUnitShift idx)‖
        ≤ (3000 * N ^ (1 / 4 : ℝ) / (M : ℝ)) * 20 := by gcongr; exact hu_b.2
      _ = 6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ) := by ring
  set D : ℝ := 2 * 10 ^ 5 * N ^ (1 / 4 : ℝ) / (M : ℝ)
  have hDnn : 0 ≤ D := by positivity
  have hsq_sum : (diff.c0 : ℝ) ^ 2 + (diff.c1 : ℝ) ^ 2 + (diff.c2 : ℝ) ^ 2 + (diff.c3 : ℝ) ^ 2 ≤ D ^ 2 := by
    calc (diff.c0 : ℝ) ^ 2 + (diff.c1 : ℝ) ^ 2 + (diff.c2 : ℝ) ^ 2 + (diff.c3 : ℝ) ^ 2
        ≤ 2 * (‖emb1 diff‖ ^ 2 + ‖emb2 diff‖ ^ 2) := coord_sq_sum_le_two_normSq_sum diff
      _ ≤ 2 * ((6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ)) ^ 2 +
               (6 * 10 ^ 4 * N ^ (1 / 4 : ℝ) / (M : ℝ)) ^ 2) := by gcongr
      _ = (144 * 10 ^ 8) * (N ^ (1 / 4 : ℝ) / (M : ℝ)) ^ 2 := by ring
      _ ≤ (400 * 10 ^ 8) * (N ^ (1 / 4 : ℝ) / (M : ℝ)) ^ 2 := by
          have hnn : 0 ≤ (N ^ (1 / 4 : ℝ) / (M : ℝ)) ^ 2 := by positivity
          linarith
      _ = D ^ 2 := by dsimp [D]; ring
  have hcoord : ∀ t : ℝ, t ^ 2 ≤ D ^ 2 → |t| ≤ D := fun t ht => abs_le_of_sq_le_sq ht hDnn
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [diff, Cyc5.sub_c0, Int.cast_sub] using
      hcoord (diff.c0 : ℝ) (by linarith only [hsq_sum, sq_nonneg (diff.c1 : ℝ), sq_nonneg (diff.c2 : ℝ), sq_nonneg (diff.c3 : ℝ)])
  · simpa only [diff, Cyc5.sub_c1, Int.cast_sub] using
      hcoord (diff.c1 : ℝ) (by linarith only [hsq_sum, sq_nonneg (diff.c0 : ℝ), sq_nonneg (diff.c2 : ℝ), sq_nonneg (diff.c3 : ℝ)])
  · simpa only [diff, Cyc5.sub_c2, Int.cast_sub] using
      hcoord (diff.c2 : ℝ) (by linarith only [hsq_sum, sq_nonneg (diff.c0 : ℝ), sq_nonneg (diff.c1 : ℝ), sq_nonneg (diff.c3 : ℝ)])
  · simpa only [diff, Cyc5.sub_c3, Int.cast_sub] using
      hcoord (diff.c3 : ℝ) (by linarith only [hsq_sum, sq_nonneg (diff.c0 : ℝ), sq_nonneg (diff.c1 : ℝ), sq_nonneg (diff.c2 : ℝ)])

/-! ### Section 4: Boundary Face-Slab Counting and Final Box-to-Sector Reduction -/

/-- Upper bound on the number of elements of a `rectBox4 ⊆ primeBox z` lying within integer
distance `W` of at least one of the 8 boundary faces of `rectBox4`. -/
lemma sw_card_box_face_slabs_le {z : Cyc5} (hN : 10 ^ 8 ≤ cyc5Norm z)
    {a0 b0 a1 b1 a2 b2 a3 b3 : ℤ}
    (hB : rectBox4 a0 b0 a1 b1 a2 b2 a3 b3 ⊆ primeBox z) (W : ℕ) :
    ((rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).filter (fun x =>
        x.c0 ≤ a0 + (W : ℤ) ∨ b0 - (W : ℤ) ≤ x.c0 ∨
        x.c1 ≤ a1 + (W : ℤ) ∨ b1 - (W : ℤ) ≤ x.c1 ∨
        x.c2 ≤ a2 + (W : ℤ) ∨ b2 - (W : ℤ) ≤ x.c2 ∨
        x.c3 ≤ a3 + (W : ℤ) ∨ b3 - (W : ℤ) ≤ x.c3)).card ≤
      8 * (W + 1) * (2 * boxHalfWidth z + 1) ^ 3 := by
  classical
  set B := rectBox4 a0 b0 a1 b1 a2 b2 a3 b3
  rcases Finset.eq_empty_or_nonempty B with hEmpty | ⟨x0, hx0⟩
  · rw [hEmpty]; simp
  · have hx0m := mem_rectBox4.mp hx0
    have hside0 : (Finset.Icc a0 b0).card ≤ 2 * boxHalfWidth z + 1 := by
      have hsub : Finset.Icc a0 b0 ⊆
          Finset.Icc ((boxCenter z).c0 - (boxHalfWidth z : ℤ)) ((boxCenter z).c0 + (boxHalfWidth z : ℤ)) := by
        intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        have hxB : (⟨t, x0.c1, x0.c2, x0.c3⟩ : Cyc5) ∈ B :=
          mem_rectBox4.mpr ⟨ht.1, ht.2, hx0m.2.2.1, hx0m.2.2.2.1, hx0m.2.2.2.2.1, hx0m.2.2.2.2.2.1,
            hx0m.2.2.2.2.2.2.1, hx0m.2.2.2.2.2.2.2⟩
        have hP := mem_primeBox.mp (hB hxB)
        exact ⟨hP.1, hP.2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]; omega
    have hside1 : (Finset.Icc a1 b1).card ≤ 2 * boxHalfWidth z + 1 := by
      have hsub : Finset.Icc a1 b1 ⊆
          Finset.Icc ((boxCenter z).c1 - (boxHalfWidth z : ℤ)) ((boxCenter z).c1 + (boxHalfWidth z : ℤ)) := by
        intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        have hxB : (⟨x0.c0, t, x0.c2, x0.c3⟩ : Cyc5) ∈ B :=
          mem_rectBox4.mpr ⟨hx0m.1, hx0m.2.1, ht.1, ht.2, hx0m.2.2.2.2.1, hx0m.2.2.2.2.2.1,
            hx0m.2.2.2.2.2.2.1, hx0m.2.2.2.2.2.2.2⟩
        have hP := mem_primeBox.mp (hB hxB)
        exact ⟨hP.2.2.1, hP.2.2.2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]; omega
    have hside2 : (Finset.Icc a2 b2).card ≤ 2 * boxHalfWidth z + 1 := by
      have hsub : Finset.Icc a2 b2 ⊆
          Finset.Icc ((boxCenter z).c2 - (boxHalfWidth z : ℤ)) ((boxCenter z).c2 + (boxHalfWidth z : ℤ)) := by
        intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        have hxB : (⟨x0.c0, x0.c1, t, x0.c3⟩ : Cyc5) ∈ B :=
          mem_rectBox4.mpr ⟨hx0m.1, hx0m.2.1, hx0m.2.2.1, hx0m.2.2.2.1, ht.1, ht.2,
            hx0m.2.2.2.2.2.2.1, hx0m.2.2.2.2.2.2.2⟩
        have hP := mem_primeBox.mp (hB hxB)
        exact ⟨hP.2.2.2.2.1, hP.2.2.2.2.2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]; omega
    have hside3 : (Finset.Icc a3 b3).card ≤ 2 * boxHalfWidth z + 1 := by
      have hsub : Finset.Icc a3 b3 ⊆
          Finset.Icc ((boxCenter z).c3 - (boxHalfWidth z : ℤ)) ((boxCenter z).c3 + (boxHalfWidth z : ℤ)) := by
        intro t ht
        rw [Finset.mem_Icc] at ht ⊢
        have hxB : (⟨x0.c0, x0.c1, x0.c2, t⟩ : Cyc5) ∈ B :=
          mem_rectBox4.mpr ⟨hx0m.1, hx0m.2.1, hx0m.2.2.1, hx0m.2.2.2.1, hx0m.2.2.2.2.1,
            hx0m.2.2.2.2.2.1, ht.1, ht.2⟩
        have hP := mem_primeBox.mp (hB hxB)
        exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩
      refine (Finset.card_le_card hsub).trans ?_
      rw [Int.card_Icc]; omega
    have hrect_card : ∀ l0 u0 l1 u1 l2 u2 l3 u3 : ℤ,
        (rectBox4 l0 u0 l1 u1 l2 u2 l3 u3).card ≤
          (Finset.Icc l0 u0).card * (Finset.Icc l1 u1).card *
          (Finset.Icc l2 u2).card * (Finset.Icc l3 u3).card := by
      intro l0 u0 l1 u1 l2 u2 l3 u3
      unfold rectBox4
      refine Finset.card_image_le.trans ?_
      simp [Finset.card_product]
    have hW_card1 : ∀ a : ℤ, (Finset.Icc a (a + (W : ℤ))).card = W + 1 := fun a => by
      rw [Int.card_Icc]; omega
    have hW_card2 : ∀ b : ℤ, (Finset.Icc (b - (W : ℤ)) b).card = W + 1 := fun b => by
      rw [Int.card_Icc]; omega
    let S0L := rectBox4 a0 (a0 + W) a1 b1 a2 b2 a3 b3
    let S0R := rectBox4 (b0 - W) b0 a1 b1 a2 b2 a3 b3
    let S1L := rectBox4 a0 b0 a1 (a1 + W) a2 b2 a3 b3
    let S1R := rectBox4 a0 b0 (b1 - W) b1 a2 b2 a3 b3
    let S2L := rectBox4 a0 b0 a1 b1 a2 (a2 + W) a3 b3
    let S2R := rectBox4 a0 b0 a1 b1 (b2 - W) b2 a3 b3
    let S3L := rectBox4 a0 b0 a1 b1 a2 b2 a3 (a3 + W)
    let S3R := rectBox4 a0 b0 a1 b1 a2 b2 (b3 - W) b3
    have hcov : B.filter (fun x =>
        x.c0 ≤ a0 + (W : ℤ) ∨ b0 - (W : ℤ) ≤ x.c0 ∨
        x.c1 ≤ a1 + (W : ℤ) ∨ b1 - (W : ℤ) ≤ x.c1 ∨
        x.c2 ≤ a2 + (W : ℤ) ∨ b2 - (W : ℤ) ≤ x.c2 ∨
        x.c3 ≤ a3 + (W : ℤ) ∨ b3 - (W : ℤ) ≤ x.c3) ⊆
        ((((((S0L ∪ S0R) ∪ S1L) ∪ S1R) ∪ S2L) ∪ S2R) ∪ S3L) ∪ S3R := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨hxB, hor⟩
      have hm := mem_rectBox4.mp hxB
      simp only [Finset.mem_union]
      rcases hor with h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (mem_rectBox4.mpr ⟨hm.1, h, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨h, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, hm.2.2.1, h, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, h, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, h, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩))))
      · exact Or.inl (Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, h, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2⟩)))
      · exact Or.inl (Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, h⟩))
      · exact Or.inr
          (mem_rectBox4.mpr ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, h, hm.2.2.2.2.2.2.2⟩)
    let K := (W + 1) * (2 * boxHalfWidth z + 1) ^ 3
    have h0L : S0L.card ≤ K := by
      calc S0L.card ≤ (Finset.Icc a0 (a0 + W)).card * (Finset.Icc a1 b1).card *
              (Finset.Icc a2 b2).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (W + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card1]; gcongr
        _ = K := by dsimp [K]; ring
    have h0R : S0R.card ≤ K := by
      calc S0R.card ≤ (Finset.Icc (b0 - W) b0).card * (Finset.Icc a1 b1).card *
              (Finset.Icc a2 b2).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (W + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card2]; gcongr
        _ = K := by dsimp [K]; ring
    have h1L : S1L.card ≤ K := by
      calc S1L.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc a1 (a1 + W)).card *
              (Finset.Icc a2 b2).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (W + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card1]; gcongr
        _ = K := by dsimp [K]; ring
    have h1R : S1R.card ≤ K := by
      calc S1R.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc (b1 - W) b1).card *
              (Finset.Icc a2 b2).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (W + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card2]; gcongr
        _ = K := by dsimp [K]; ring
    have h2L : S2L.card ≤ K := by
      calc S2L.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc a1 b1).card *
              (Finset.Icc a2 (a2 + W)).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (W + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card1]; gcongr
        _ = K := by dsimp [K]; ring
    have h2R : S2R.card ≤ K := by
      calc S2R.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc a1 b1).card *
              (Finset.Icc (b2 - W) b2).card * (Finset.Icc a3 b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (W + 1) * (2 * boxHalfWidth z + 1) := by
              rw [hW_card2]; gcongr
        _ = K := by dsimp [K]; ring
    have h3L : S3L.card ≤ K := by
      calc S3L.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc a1 b1).card *
              (Finset.Icc a2 b2).card * (Finset.Icc a3 (a3 + W)).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (W + 1) := by
              rw [hW_card1]; gcongr
        _ = K := by dsimp [K]; ring
    have h3R : S3R.card ≤ K := by
      calc S3R.card ≤ (Finset.Icc a0 b0).card * (Finset.Icc a1 b1).card *
              (Finset.Icc a2 b2).card * (Finset.Icc (b3 - W) b3).card := hrect_card _ _ _ _ _ _ _ _
        _ ≤ (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (2 * boxHalfWidth z + 1) * (W + 1) := by
              rw [hW_card2]; gcongr
        _ = K := by dsimp [K]; ring
    have hunion : (((((((S0L ∪ S0R) ∪ S1L) ∪ S1R) ∪ S2L) ∪ S2R) ∪ S3L) ∪ S3R).card ≤
        S0L.card + S0R.card + S1L.card + S1R.card + S2L.card + S2R.card + S3L.card + S3R.card := by
      have h1 := Finset.card_union_le ((((((S0L ∪ S0R) ∪ S1L) ∪ S1R) ∪ S2L) ∪ S2R) ∪ S3L) S3R
      have h2 := Finset.card_union_le (((((S0L ∪ S0R) ∪ S1L) ∪ S1R) ∪ S2L) ∪ S2R) S3L
      have h3 := Finset.card_union_le ((((S0L ∪ S0R) ∪ S1L) ∪ S1R) ∪ S2L) S2R
      have h4 := Finset.card_union_le (((S0L ∪ S0R) ∪ S1L) ∪ S1R) S2L
      have h5 := Finset.card_union_le ((S0L ∪ S0R) ∪ S1L) S1R
      have h6 := Finset.card_union_le (S0L ∪ S0R) S1L
      have h7 := Finset.card_union_le S0L S0R
      omega
    have htot := (Finset.card_le_card hcov).trans hunion
    have : 8 * (W + 1) * (2 * boxHalfWidth z + 1) ^ 3 = 8 * K := by dsimp [K]; ring
    omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
/-- **4D Box-to-Sector Tiling Reduction**: sharp 4D polar-hyperbolic sector Siegel-Walfisz
implies 4D coordinate-box Siegel-Walfisz for every sub-box `rectBox4 ⊆ primeBox z`. -/
theorem box_siegel_walfisz_of_sector_sw (hSec : SectorSiegelWalfiszProp) :
    BoxSiegelWalfiszProp := by
  classical
  intro A B
  -- Request Sector SW with exponent A' = 5 * A + 16 so M^4 ≈ (log N)^(4A + 12) leaves ≥ (log N)^A!
  obtain ⟨C_sec, hC_sec, X0, hX0, hSW⟩ := hSec (5 * A + 16) B
  obtain ⟨C_lat, hC_lat, hLat⟩ := hecke_sector_lattice_count
  -- Explicit polylog vs N^(1/4) bounds for the two O(N^(3/4) * polylog) terms
  obtain ⟨C_log1, hC_log1, hLog1⟩ := sw_log_pow_le_rpow_quarter (5 * A + 12)
  obtain ⟨C_log2, hC_log2, hLog2⟩ := sw_log_pow_le_rpow_quarter (A + 1)
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  -- Choose N0 ≥ max(10^8, ⌈X0⌉₊) so log N ≥ 18 > 1 and N ≥ X0
  let N0 : ℕ := max (10 ^ 8) (Nat.ceil X0 + 1)
  let C_slice : ℝ := 16 * C_sec + 16 * C_lat * C_log1 / cyc5Rho +
    (2 * 10 ^ 6 + 16 * C_log2) * (1 + 1 / cyc5Rho)
  refine ⟨130 * C_slice, by positivity, N0, le_max_left _ _, ?_⟩
  intro z hz hNz a0 b0 a1 b1 a2 b2 a3 b3 hB q hq hqB r hcop
  set B_box := rectBox4 a0 b0 a1 b1 a2 b2 a3 b3
  set N : ℕ := cyc5Norm z
  have hN8 : 10 ^ 8 ≤ N := le_trans (le_max_left _ _) hNz
  have hNX0 : X0 ≤ (N : ℝ) := by
    have h1 : Nat.ceil X0 + 1 ≤ N := le_trans (le_max_right _ _) hNz
    have h2 : X0 ≤ (Nat.ceil X0 : ℝ) := Nat.le_ceil X0
    have h3 : (Nat.ceil X0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil X0 ≤ N)
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN15 : (15000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 15000 ≤ N)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by
      have : (N : ℝ) ≥ 10 ^ 8 := by exact_mod_cast hN8
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  -- Partition B_box across the 130 unit shifts
  have hpart := sw_partition_box hz hN8 hB q r
  rw [hpart.1, hpart.2, Finset.sum_div, ← Finset.sum_sub_distrib]
  -- Prove the slice bound for each fixed unit shift idx ∈ swUnitIdx
  have hslice_bound : ∀ idx ∈ swUnitIdx,
      |(∑ y ∈ (swPrimarySlice N B_box idx).filter
          (fun y => (q : Cyc5) ∣ (y - r * swUnitShiftInv idx)), cLambda y) -
        ((swPrimarySlice N B_box idx).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
        C_slice * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
    intro idx hidx
    set S_u := swPrimarySlice N B_box idx
    set r' := r * swUnitShiftInv idx
    have hcop' : IsCoprime r' (q : Cyc5) :=
      hcop.mul_left ⟨swUnitShift idx, 0, by rw [sw_unitShift_mul_inv]; simp⟩
    -- Grid parameter M = ⌊(log N)^(A + 3)⌋₊ + 1
    let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (A + 3)⌋₊ + 1
    have hM1 : 1 ≤ M := by omega
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM_gt : (Real.log (N : ℝ)) ^ (A + 3) < (M : ℝ) := by
      simpa only [M, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ (A + 3))
    have hM_le : (M : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (A + 3) := by
      have hfl : (⌊(Real.log (N : ℝ)) ^ (A + 3)⌋₊ : ℝ) ≤ (Real.log (N : ℝ)) ^ (A + 3) :=
        Nat.floor_le (by positivity)
      have h1le : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (A + 3) := one_le_pow₀ hlog_ge1
      simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    have hM4_le : ((M : ℝ) ^ 4) ≤ 16 * (Real.log (N : ℝ)) ^ (4 * A + 12) := by
      calc (M : ℝ) ^ 4 ≤ (2 * (Real.log (N : ℝ)) ^ (A + 3)) ^ 4 :=
            pow_le_pow_left₀ hMpos.le hM_le 4
        _ = 16 * (Real.log (N : ℝ)) ^ (4 * A + 12) := by
            rw [mul_pow, ← pow_mul]; norm_num; congr 2; ring
    -- Partition the M^4 grid into interior cells and boundary cells
    let Grid : Finset ((Fin M × Fin M) × (Fin M × Fin M)) := Finset.univ
    let IntGrid := Grid.filter (fun m => swGridCell (N : ℝ) M m ⊆ S_u)
    let BdyGrid := Grid.filter (fun m => ¬(swGridCell (N : ℝ) M m ⊆ S_u) ∧
      (swGridCell (N : ℝ) M m ∩ S_u).Nonempty)
    let P_int : Finset Cyc5 := IntGrid.biUnion (swGridCell (N : ℝ) M)
    let P_bdy : Finset Cyc5 := S_u \ P_int
    have hInt_sub : P_int ⊆ S_u := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨m, hm, hym⟩
      exact (Finset.mem_filter.mp hm).2 hym
    have hdisj_int : (IntGrid : Set ((Fin M × Fin M) × (Fin M × Fin M))).PairwiseDisjoint
        (swGridCell (N : ℝ) M) :=
      (sw_gridCell_disjoint hN15 hM1).subset (Set.subset_univ _)
    -- Split both the prime sum and cardinality into P_int and P_bdy
    have hcard_split : (S_u.card : ℝ) =
        (∑ m ∈ IntGrid, ((swGridCell (N : ℝ) M m).card : ℝ)) + (P_bdy.card : ℝ) := by
      have h1 : S_u = P_int ∪ P_bdy := (Finset.union_sdiff_of_subset hInt_sub).symm
      have h2 : S_u.card = P_int.card + P_bdy.card := by
        rw [h1, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
      rw [h2, Finset.card_biUnion hdisj_int]
      push_cast; rfl
    have hsum_split :
        (∑ y ∈ S_u.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) =
        (∑ m ∈ IntGrid, ∑ y ∈ (swGridCell (N : ℝ) M m).filter
          (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) +
        (∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) := by
      have h1 : S_u = P_int ∪ P_bdy := (Finset.union_sdiff_of_subset hInt_sub).symm
      have hfilt : S_u.filter (fun y => (q : Cyc5) ∣ (y - r')) =
          P_int.filter (fun y => (q : Cyc5) ∣ (y - r')) ∪
          P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')) := by
        conv_lhs => rw [h1]
        exact Finset.filter_union _ _ _
      have hdisj_pb : Disjoint (P_int.filter (fun y => (q : Cyc5) ∣ (y - r')))
          (P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r'))) :=
        disjoint_sdiff_self_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hfilt, Finset.sum_union hdisj_pb]
      congr 1
      rw [show P_int.filter (fun y => (q : Cyc5) ∣ (y - r')) =
          IntGrid.biUnion (fun m => (swGridCell (N : ℝ) M m).filter (fun y => (q : Cyc5) ∣ (y - r'))) from
          Finset.filter_biUnion _ _ _]
      exact Finset.sum_biUnion fun m1 h1 m2 h2 hne =>
        (hdisj_int h1 h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    -- Step A: Interior SW error over IntGrid
    have hInt_card_le : (IntGrid.card : ℝ) ≤ (M : ℝ) ^ 4 := by
      have h1 : IntGrid.card ≤ Grid.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : Grid.card = M ^ 4 := by
        simp only [Grid, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      rw [h2] at h1; exact_mod_cast h1
    have htot_ge1 : (1 : ℝ) ≤ (cTotientNat q : ℝ) := by exact_mod_cast sw_cTotientNat_pos hq
    have hInt_sw :
        |(∑ m ∈ IntGrid, ∑ y ∈ (swGridCell (N : ℝ) M m).filter
            (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
          (∑ m ∈ IntGrid, swGridCellVol (N : ℝ) M m) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
          16 * C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc |∑ m ∈ IntGrid, ((∑ y ∈ (swGridCell (N : ℝ) M m).filter
              (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
              swGridCellVol (N : ℝ) M m / (cyc5Rho * (cTotientNat q : ℝ)))|
          ≤ ∑ m ∈ IntGrid, |(∑ y ∈ (swGridCell (N : ℝ) M m).filter
              (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
              swGridCellVol (N : ℝ) M m / (cyc5Rho * (cTotientNat q : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ IntGrid, (C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * A + 16)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            have hend := sw_grid_endpoints hN15 hM1 m
            exact hSW (N : ℝ) hNX0 q hq hqB r' hcop'
              _ _ _ _ _ _ _ _
              hend.1 hend.2.1 hend.2.2.1
              hend.2.2.2.1 hend.2.2.2.2.1 hend.2.2.2.2.2.1
              hend.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.1
              hend.2.2.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.2.2.2
        _ = (IntGrid.card : ℝ) * (C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * A + 16)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (16 * (Real.log (N : ℝ)) ^ (4 * A + 12)) *
              (C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ (5 * A + 16)) := by
            gcongr; exact hInt_card_le.trans hM4_le
        _ = 16 * C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 4) := by
            have hpow_split : (Real.log (N : ℝ)) ^ (5 * A + 16) =
                (Real.log (N : ℝ)) ^ (4 * A + 12) * (Real.log (N : ℝ)) ^ (A + 4) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow_split]; field_simp
        _ ≤ 16 * C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
            have hpow_le : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ (A + 4) :=
              pow_le_pow_right₀ hlog_ge1 (by omega)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    -- Step B: Interior lattice-point vs volume error over IntGrid
    have hInt_lat :
        |(∑ m ∈ IntGrid, swGridCellVol (N : ℝ) M m) / (cyc5Rho * (cTotientNat q : ℝ)) -
          (∑ m ∈ IntGrid, ((swGridCell (N : ℝ) M m).card : ℝ)) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
          (16 * C_lat * C_log1 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have hden_pos : 0 < cyc5Rho * (cTotientNat q : ℝ) := by positivity
      rw [← sub_div, abs_div, abs_of_pos hden_pos, ← Finset.sum_sub_distrib]
      have hsum_lat : |∑ m ∈ IntGrid, (swGridCellVol (N : ℝ) M m - ((swGridCell (N : ℝ) M m).card : ℝ))| ≤
          16 * C_lat * (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ) := by
        calc |∑ m ∈ IntGrid, (swGridCellVol (N : ℝ) M m - ((swGridCell (N : ℝ) M m).card : ℝ))|
            ≤ ∑ m ∈ IntGrid, |swGridCellVol (N : ℝ) M m - ((swGridCell (N : ℝ) M m).card : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ IntGrid, (C_lat * (N : ℝ) ^ (3 / 4 : ℝ)) := by
              refine Finset.sum_le_sum fun m _ => ?_
              have hend := sw_grid_endpoints hN15 hM1 m
              have h1 := hLat _ _ _ _ _ _ _ _
                (by linarith [hend.1]) hend.2.1 (by linarith [hend.1, hend.2.1])
                hend.2.2.2.1 hend.2.2.2.2.1 hend.2.2.2.2.2.1
                hend.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.1
                hend.2.2.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.2.2.1 hend.2.2.2.2.2.2.2.2.2.2.2
              rw [abs_sub_comm] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by linarith [hend.1, hend.2.1]) hend.2.2.1 (by norm_num)) hC_lat.le)
          _ = (IntGrid.card : ℝ) * (C_lat * (N : ℝ) ^ (3 / 4 : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (16 * (Real.log (N : ℝ)) ^ (4 * A + 12)) * (C_lat * (N : ℝ) ^ (3 / 4 : ℝ)) := by
              gcongr; exact hInt_card_le.trans hM4_le
          _ = 16 * C_lat * (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
      have hpoly := hLog1 (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
      have hNmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hnum_le : (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ) ≤
          C_log1 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        rw [le_div_iff₀ (by positivity)]
        calc (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ) * (Real.log (N : ℝ)) ^ A
            = (Real.log (N : ℝ)) ^ (5 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ) := by
                rw [mul_right_comm, ← pow_add]; congr 2; omega
          _ ≤ (C_log1 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) := by gcongr
          _ = C_log1 * (N : ℝ) := by rw [mul_assoc, hNmul]
      calc |∑ m ∈ IntGrid, (swGridCellVol (N : ℝ) M m - ((swGridCell (N : ℝ) M m).card : ℝ))| /
              (cyc5Rho * (cTotientNat q : ℝ))
          ≤ (16 * C_lat * (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ)) / cyc5Rho := by
              calc _ ≤ (16 * C_lat * (Real.log (N : ℝ)) ^ (4 * A + 12) * (N : ℝ) ^ (3 / 4 : ℝ)) /
                        (cyc5Rho * (cTotientNat q : ℝ)) :=
                      div_le_div_of_nonneg_right hsum_lat hden_pos.le
                _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hrho
                      (by nlinarith)
        _ ≤ (16 * C_lat * (C_log1 * (N : ℝ) / (Real.log (N : ℝ)) ^ A)) / cyc5Rho := by
              rw [mul_assoc (16 * C_lat)]
              gcongr
        _ = (16 * C_lat * C_log1 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    -- Step C: Boundary-point count via the 8 thin integer face slabs of B_box!
    let W : ℕ := Nat.ceil (2 * 10 ^ 5 * (N : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ))
    have hPbdy_card : (P_bdy.card : ℝ) ≤
        2 * 10 ^ 6 * (N : ℝ) / (M : ℝ) + 16 * (N : ℝ) ^ (3 / 4 : ℝ) := by
      -- Map P_bdy injectively by y ↦ y * swUnitShift idx into the 8 face slabs of B_box!
      have hsub_slabs : P_bdy.image (fun y => y * swUnitShift idx) ⊆
          B_box.filter (fun x =>
            x.c0 ≤ a0 + (W : ℤ) ∨ b0 - (W : ℤ) ≤ x.c0 ∨
            x.c1 ≤ a1 + (W : ℤ) ∨ b1 - (W : ℤ) ≤ x.c1 ∨
            x.c2 ≤ a2 + (W : ℤ) ∨ b2 - (W : ℤ) ≤ x.c2 ∨
            x.c3 ≤ a3 + (W : ℤ) ∨ b3 - (W : ℤ) ≤ x.c3) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rw [Finset.mem_sdiff] at hy
        rcases hy with ⟨hySu, hy_not_int⟩
        have hyB : y * swUnitShift idx ∈ B_box := (Finset.mem_filter.mp hySu).2
        rw [Finset.mem_filter]
        refine ⟨hyB, ?_⟩
        -- y lies in some grid cell m; since y ∉ P_int, m ∉ IntGrid, so ∃ y2 ∈ cell m with y2 ∉ S_u!
        have hcov_y := sw_slice_subset_grid hz hN8 hB hM1 hySu
        rcases Finset.mem_biUnion.mp hcov_y with ⟨m, _, hym⟩
        have hnot_sub : ¬(swGridCell (N : ℝ) M m ⊆ S_u) := by
          intro hsub
          exact hy_not_int (Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hsub⟩, hym⟩)
        rw [Finset.not_subset] at hnot_sub
        rcases hnot_sub with ⟨y2, hy2m, hy2_not_Su⟩
        -- y2 ∈ cPrimaryBall N automatically because swGridU ≤ N, so y2 * u ∉ B_box!
        have hy2_ball : y2 ∈ cPrimaryBall N := by
          have hend := sw_grid_endpoints hN15 hM1 m
          simp only [swGridCell, cPrimarySector, Finset.mem_filter, mem_cPrimaryBall] at hy2m
          rw [mem_cPrimaryBall]
          exact ⟨hy2m.1.1, by exact_mod_cast (le_trans hy2m.2.2.1 hend.2.2.1)⟩
        have hy2_not_B : y2 * swUnitShift idx ∉ B_box := fun h =>
          hy2_not_Su (Finset.mem_filter.mpr ⟨hy2_ball, h⟩)
        have hdiam := sw_cell_coord_diameter hN15 hM1 hidx hym hy2m
        have hW_ge : 2 * 10 ^ 5 * (N : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ) ≤ (W : ℝ) := Nat.le_ceil _
        have hd0 : |((y * swUnitShift idx).c0 : ℝ) - ((y2 * swUnitShift idx).c0 : ℝ)| ≤ (W : ℝ) :=
          hdiam.1.trans hW_ge
        have hd1 : |((y * swUnitShift idx).c1 : ℝ) - ((y2 * swUnitShift idx).c1 : ℝ)| ≤ (W : ℝ) :=
          hdiam.2.1.trans hW_ge
        have hd2 : |((y * swUnitShift idx).c2 : ℝ) - ((y2 * swUnitShift idx).c2 : ℝ)| ≤ (W : ℝ) :=
          hdiam.2.2.1.trans hW_ge
        have hd3 : |((y * swUnitShift idx).c3 : ℝ) - ((y2 * swUnitShift idx).c3 : ℝ)| ≤ (W : ℝ) :=
          hdiam.2.2.2.trans hW_ge
        have hzd : ∀ c1 c2 : ℤ, |(c1 : ℝ) - (c2 : ℝ)| ≤ (W : ℝ) →
            c1 - c2 ≤ (W : ℤ) ∧ c2 - c1 ≤ (W : ℤ) := by
          intro c1 c2 h
          rw [abs_le] at h
          exact ⟨by exact_mod_cast h.2, by exact_mod_cast (show (c2 : ℝ) - (c1 : ℝ) ≤ (W : ℝ) by linarith)⟩
        have hz0 := hzd _ _ hd0
        have hz1 := hzd _ _ hd1
        have hz2 := hzd _ _ hd2
        have hz3 := hzd _ _ hd3
        rw [mem_rectBox4] at hy2_not_B
        by_contra hnone
        push Not at hnone
        exact hy2_not_B ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
      have hinj_u : Function.Injective (fun y : Cyc5 => y * swUnitShift idx) := by
        intro y1 y2 h
        have hmul := congrArg (· * swUnitShiftInv idx) h
        simpa only [mul_assoc, sw_unitShift_mul_inv, mul_one] using hmul
      have hcard_nat : P_bdy.card ≤ 8 * (W + 1) * (2 * boxHalfWidth z + 1) ^ 3 := by
        rw [← Finset.card_image_of_injective P_bdy hinj_u]
        exact (Finset.card_le_card hsub_slabs).trans (sw_card_box_face_slabs_le hN8 hB W)
      have hside_le : (2 * (boxHalfWidth z : ℝ) + 1) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hH : (boxHalfWidth z : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) / 40 := Nat.floor_le (by positivity)
        have hr4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (N : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have hr100 : (100 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
          have h1 : (100 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by rw [hr4]; exact_mod_cast hN8
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h1
        linarith
      have hside3 : (2 * (boxHalfWidth z : ℝ) + 1) ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        calc (2 * (boxHalfWidth z : ℝ) + 1) ^ 3 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) hside_le 3
          _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hW_le : (W : ℝ) + 1 ≤ 2 * 10 ^ 5 * (N : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ) + 2 := by
        have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * 10 ^ 5 * (N : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ))).le
        dsimp only [W]
        linarith
      have hNmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc (P_bdy.card : ℝ)
          ≤ (8 * ((W : ℝ) + 1)) * (2 * (boxHalfWidth z : ℝ) + 1) ^ 3 := by
              exact_mod_cast hcard_nat
        _ ≤ (8 * (2 * 10 ^ 5 * (N : ℝ) ^ (1 / 4 : ℝ) / (M : ℝ) + 2)) * (N : ℝ) ^ (3 / 4 : ℝ) := by
              gcongr
        _ = 16 * 10 ^ 5 * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) / (M : ℝ) +
              16 * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ = 16 * 10 ^ 5 * (N : ℝ) / (M : ℝ) + 16 * (N : ℝ) ^ (3 / 4 : ℝ) := by rw [hNmul]
        _ ≤ 2 * 10 ^ 6 * (N : ℝ) / (M : ℝ) + 16 * (N : ℝ) ^ (3 / 4 : ℝ) := by
              have hnn : 0 ≤ (N : ℝ) / (M : ℝ) := by positivity
              have : 16 * 10 ^ 5 * (N : ℝ) / (M : ℝ) = 1600000 * ((N : ℝ) / (M : ℝ)) := by ring
              have : 2 * 10 ^ 6 * (N : ℝ) / (M : ℝ) = 2000000 * ((N : ℝ) / (M : ℝ)) := by ring
              linarith
    -- Bound P_bdy * log N ≤ (2*10^6 + 16*C_log2) * N / (log N)^A
    have hPbdy_log : (P_bdy.card : ℝ) * Real.log (N : ℝ) ≤
        (2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have hterm1 : (2 * 10 ^ 6 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) ≤
          2 * 10 ^ 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        have hM_ge : (Real.log (N : ℝ)) ^ (A + 1) ≤ (M : ℝ) :=
          (pow_le_pow_right₀ hlog_ge1 (by omega : A + 1 ≤ A + 3)).trans hM_gt.le
        calc (2 * 10 ^ 6 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ)
            ≤ (2 * 10 ^ 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 1)) * Real.log (N : ℝ) := by gcongr
          _ = 2 * 10 ^ 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
              rw [pow_succ]; field_simp; ring
      have hterm2 : (16 * (N : ℝ) ^ (3 / 4 : ℝ)) * Real.log (N : ℝ) ≤
          16 * C_log2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        have hpoly := hLog2 (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
        have hNmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]; norm_num
        rw [le_div_iff₀ (by positivity)]
        calc 16 * (N : ℝ) ^ (3 / 4 : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ A
            = 16 * ((Real.log (N : ℝ)) ^ (A + 1) * (N : ℝ) ^ (3 / 4 : ℝ)) := by
                rw [pow_succ]; ring
          _ ≤ 16 * ((C_log2 * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
          _ = 16 * C_log2 * (N : ℝ) := by rw [mul_assoc C_log2, hNmul]; ring
      calc (P_bdy.card : ℝ) * Real.log (N : ℝ)
          ≤ (2 * 10 ^ 6 * (N : ℝ) / (M : ℝ) + 16 * (N : ℝ) ^ (3 / 4 : ℝ)) * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right hPbdy_card hlog_pos.le
        _ = (2 * 10 ^ 6 * (N : ℝ) / (M : ℝ)) * Real.log (N : ℝ) +
            (16 * (N : ℝ) ^ (3 / 4 : ℝ)) * Real.log (N : ℝ) := add_mul _ _ _
        _ ≤ 2 * 10 ^ 6 * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
            16 * C_log2 * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by linarith [hterm1, hterm2]
        _ = (2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    have hPbdy_sum : |∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y| ≤
        (2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have hnn : 0 ≤ ∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y :=
        Finset.sum_nonneg fun y _ => cLambda_nonneg y
      rw [abs_of_nonneg hnn]
      calc ∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y
          ≤ ∑ _y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), Real.log (N : ℝ) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hySu : y ∈ S_u := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
              have hyBall := mem_cPrimaryBall.mp (Finset.mem_filter.mp hySu).1
              have hle1 := cLambda_le_log_cyc5Norm y
              have hle2 : Real.log (cyc5Norm y : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast cyc5Norm_pos hyBall.1.1) (by exact_mod_cast hyBall.2)
              exact hle1.trans hle2
        _ = ((P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r'))).card : ℝ) * Real.log (N : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (P_bdy.card : ℝ) * Real.log (N : ℝ) := by
              gcongr; exact Finset.filter_subset _ _
        _ ≤ (2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := hPbdy_log
    have hPbdy_main : |(P_bdy.card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
        ((2 * 10 ^ 6 + 16 * C_log2) / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have hden_pos : 0 < cyc5Rho * (cTotientNat q : ℝ) := by positivity
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
      calc (P_bdy.card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))
          ≤ (P_bdy.card : ℝ) / cyc5Rho :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hrho (by nlinarith)
        _ ≤ ((P_bdy.card : ℝ) * Real.log (N : ℝ)) / cyc5Rho := by
            gcongr; exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog_ge1
        _ ≤ ((2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A) / cyc5Rho := by
            gcongr
        _ = ((2 * 10 ^ 6 + 16 * C_log2) / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
    -- Combine all 4 pieces via triangle inequality!
    rw [hsum_split, hcard_split, add_div]
    have hrew :
        ((∑ m ∈ IntGrid, ∑ y ∈ (swGridCell (N : ℝ) M m).filter
            (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) +
          ∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
        ((∑ m ∈ IntGrid, ((swGridCell (N : ℝ) M m).card : ℝ)) / (cyc5Rho * (cTotientNat q : ℝ)) +
          (P_bdy.card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))) =
        (((∑ m ∈ IntGrid, ∑ y ∈ (swGridCell (N : ℝ) M m).filter
            (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
          (∑ m ∈ IntGrid, swGridCellVol (N : ℝ) M m) / (cyc5Rho * (cTotientNat q : ℝ))) +
        ((∑ m ∈ IntGrid, swGridCellVol (N : ℝ) M m) / (cyc5Rho * (cTotientNat q : ℝ)) -
          (∑ m ∈ IntGrid, ((swGridCell (N : ℝ) M m).card : ℝ)) / (cyc5Rho * (cTotientNat q : ℝ)))) +
        ((∑ y ∈ P_bdy.filter (fun y => (q : Cyc5) ∣ (y - r')), cLambda y) -
          (P_bdy.card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))) := by ring
    rw [hrew]
    have hsum_rhs :
        16 * C_sec * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
        (16 * C_lat * C_log1 / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
        ((2 * 10 ^ 6 + 16 * C_log2) * (N : ℝ) / (Real.log (N : ℝ)) ^ A +
         ((2 * 10 ^ 6 + 16 * C_log2) / cyc5Rho) * (N : ℝ) / (Real.log (N : ℝ)) ^ A) =
        C_slice * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      dsimp [C_slice]; ring
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_sub _ _)).trans ?_)
    linarith only [hInt_sw, hInt_lat, hPbdy_sum, hPbdy_main, hsum_rhs]
  -- Sum the 130 unit-shift slice bounds!
  calc |∑ idx ∈ swUnitIdx, ((∑ y ∈ (swPrimarySlice N B_box idx).filter
          (fun y => (q : Cyc5) ∣ (y - r * swUnitShiftInv idx)), cLambda y) -
          ((swPrimarySlice N B_box idx).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ)))|
      ≤ ∑ idx ∈ swUnitIdx, |(∑ y ∈ (swPrimarySlice N B_box idx).filter
          (fun y => (q : Cyc5) ∣ (y - r * swUnitShiftInv idx)), cLambda y) -
          ((swPrimarySlice N B_box idx).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx ∈ swUnitIdx, (C_slice * (N : ℝ) / (Real.log (N : ℝ)) ^ A) :=
        Finset.sum_le_sum hslice_bound
    _ = (swUnitIdx.card : ℝ) * (C_slice * (N : ℝ) / (Real.log (N : ℝ)) ^ A) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = 130 * C_slice * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        rw [sw_card_unitIdx]; push_cast; ring

end Cyc5Mitsui
