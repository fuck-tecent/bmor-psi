import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIExactIntegralAux
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIJacobiReciprocity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI1

/-!
# Type I Dispersion Fixed-z Separated Jacobi Helpers (`RoughFIDispersionTypeI2a`)

Provides the three algebraic, character-sum, and geometric foundations needed for the fixed-`z`
separated `d ≥ 2` Jacobi cancellation in `RoughFIDispersionTypeI2b`:
1. `dotRe_pos_of_boxDensityF_pos`: strict positivity of `dotRe w₁ w₂` whenever both `boxDensityF`
   values are positive at the same `z ∈ ℝ × ℝ`.
2. `jacobiSym_canonicalLam2_dvd_split`: exact factorization of `(canonicalLam2 w₁ w₂ / d)` for
   any odd squarefree `d ∣ q_odd` into `d_b = gcd(d, |w₁.re|)` and `d_a = d / d_b`.
3. `projLineKey` and `dvd_detIm_iff_projLineKey_eq`: exact zero-loss partitioning of primitive
   Gaussian integers by projective lines in `ℙ¹(ℤ / g ℤ)` for odd squarefree `g`.
4. `abs_sum_jacobi_arithProg_le` and `card_odd_square_coprime_part_le`: 1D Pólya-Vinogradov
   cancellation along arithmetic progressions `b₀ + q₀ * j` and square-part counting.
5. Axis-aligned grid tiling of `[-L, L]²` for `boxDensityF X z₀ H w z` with explicit boundary
   square count `card_boundary_squares_le`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Geometric Positivity, Divisor Split, and Projective-Line Partition -/

/-- Every `w ∈ primaryPrimitiveSet M` lies in `[-L, L] × [-L, L]` where `L = Nat.sqrt (2 * M)`. -/
lemma primaryPrimitiveSet_coords_le {M : ℕ} {w : GaussianInt}
    (hw : w ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M);
    -(L : ℤ) ≤ w.re ∧ w.re ≤ (L : ℤ) ∧ -(L : ℤ) ≤ w.im ∧ w.im ≤ (L : ℤ) := by
  dsimp only
  have hnorm_le : w.norm ≤ (2 * M : ℤ) := (mem_primaryPrimitiveSet_iff.mp hw).2.1
  have hre_sq : w.re.natAbs ^ 2 ≤ 2 * M := by
    have h1 : w.re ^ 2 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.im]
    have h2 : (w.re.natAbs : ℤ) ^ 2 ≤ (2 * M : ℤ) := by
      rw [Int.natAbs_sq]; linarith
    exact_mod_cast h2
  have him_sq : w.im.natAbs ^ 2 ≤ 2 * M := by
    have h1 : w.im ^ 2 ≤ w.norm := by rw [gnorm_eq]; nlinarith [sq_nonneg w.re]
    have h2 : (w.im.natAbs : ℤ) ^ 2 ≤ (2 * M : ℤ) := by
      rw [Int.natAbs_sq]; linarith
    exact_mod_cast h2
  have hre_le : w.re.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using hre_sq)
  have him_le : w.im.natAbs ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by simpa [sq] using him_sq)
  have hre_abs : |w.re| ≤ (Nat.sqrt (2 * M) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hre_le
  have him_abs : |w.im| ≤ (Nat.sqrt (2 * M) : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast him_le
  exact ⟨(abs_le.mp hre_abs).1, (abs_le.mp hre_abs).2, (abs_le.mp him_abs).1, (abs_le.mp him_abs).2⟩

/-- Real dot-product identity:
`reProdR w₁ z * reProdR w₂ z + imProdR w₁ z * imProdR w₂ z = (dotRe w₁ w₂ : ℝ) * (z.1² + z.2²)`. -/
lemma reProdR_imProdR_dot_eq (w₁ w₂ : GaussianInt) (z : ℝ × ℝ) :
    reProdR w₁ z * reProdR w₂ z + imProdR w₁ z * imProdR w₂ z =
      (dotRe w₁ w₂ : ℝ) * (z.1 ^ 2 + z.2 ^ 2) := by
  unfold reProdR imProdR dotRe
  push_cast
  ring

/-- If `0 < boxDensityF X z₀ H w z`, then `2 ≤ reProdR w z` and `0 < imProdR w z`. -/
lemma reProdR_imProdR_pos_of_boxDensityF_pos {X z₀ H : ℕ} {w : GaussianInt} {z : ℝ × ℝ}
    (hpos : 0 < boxDensityF X z₀ H w z) :
    (2 : ℝ) ≤ reProdR w z ∧ 0 < imProdR w z := by
  unfold boxDensityF at hpos
  by_cases hre : (2 : ℝ) ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ)
  · rw [ite_eq_left hre] at hpos
    refine ⟨hre.1, ?_⟩
    by_contra hnot
    have hzero : (∑ j ∈ Finset.range H,
        if (subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2
        then ((subRoughs X z₀ H j).card : ℝ) / subSqLen X H j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hsq_nn : 0 ≤ (subLeft X H j : ℝ) ^ 2 := sq_nonneg _
      have hcond : ¬ ((subLeft X H j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X H j : ℝ) ^ 2) := by
        intro hc; linarith
      exact ite_eq_right hcond
    linarith
  · rw [ite_eq_right hre] at hpos
    linarith

/-- Whenever `0 < boxDensityF X z₀ H w₁ z` and `0 < boxDensityF X z₀ H w₂ z`,
we automatically have `0 < dotRe w₁ w₂` (both `w₁ * z` and `w₂ * z` lie in the first quadrant). -/
theorem dotRe_pos_of_boxDensityF_pos {X z₀ H : ℕ} {w₁ w₂ : GaussianInt} {z : ℝ × ℝ}
    (h1 : 0 < boxDensityF X z₀ H w₁ z) (h2 : 0 < boxDensityF X z₀ H w₂ z) :
    0 < dotRe w₁ w₂ := by
  obtain ⟨hr1, hi1⟩ := reProdR_imProdR_pos_of_boxDensityF_pos h1
  obtain ⟨hr2, hi2⟩ := reProdR_imProdR_pos_of_boxDensityF_pos h2
  have hprod_pos : 0 < reProdR w₁ z * reProdR w₂ z + imProdR w₁ z * imProdR w₂ z := by
    have ha : 0 < reProdR w₁ z * reProdR w₂ z := mul_pos (by linarith) (by linarith)
    have hb : 0 < imProdR w₁ z * imProdR w₂ z := mul_pos hi1 hi2
    linarith
  rw [reProdR_imProdR_dot_eq] at hprod_pos
  have hz_nn : 0 ≤ z.1 ^ 2 + z.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hdotR : (0 : ℝ) < (dotRe w₁ w₂ : ℝ) := by
    by_contra hle
    push Not at hle
    have : (dotRe w₁ w₂ : ℝ) * (z.1 ^ 2 + z.2 ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hz_nn
    linarith
  exact_mod_cast hdotR

/-- Exact factorization of `jacobiSym (canonicalLam2 w₁ w₂) d` for ANY odd squarefree `d ∣ q_odd`:
writing `d_b = Nat.gcd d w₁.re.natAbs` and `d_a = d / d_b`, we have `d = d_b * d_a`,
`d_b` divides both `w₁.re.natAbs` and `w₂.re.natAbs`, `d_a` is coprime to both, and
`jacobiSym (canonicalLam2 w₁ w₂) d = (w₁.im / d_b) * (w₂.im / d_b) * (w₁.re / d_a) * (w₂.re / d_a)`. -/
theorem jacobiSym_canonicalLam2_dvd_split {M d : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) (hd_pos : 1 ≤ d) (_hodd : Odd d) (hsqf : Squarefree d)
    (hd_dvd : d ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) :
    let d_b := Nat.gcd d w₁.re.natAbs
    let d_a := d / d_b
    d = d_b * d_a ∧
    d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs ∧
    Nat.Coprime d_a w₁.re.natAbs ∧ Nat.Coprime d_a w₂.re.natAbs ∧
    jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d =
      jacobiSym w₁.im d_b * jacobiSym w₂.im d_b * jacobiSym w₁.re d_a * jacobiSym w₂.re d_a := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set e := q.factorization 2
  set q_odd := q / 2 ^ e
  set d_b := Nat.gcd d w₁.re.natAbs
  set d_a := d / d_b
  have hprim₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2
  have hprim₂ := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.2
  have hsp := canonicalLam2_spec hw₁ hw₂ hdet
  dsimp only at hsp
  have hcong : gaussPairCong2 q (canonicalLam2 w₁ w₂) w₁ w₂ := hsp.2.2.2.2
  have hd_dvd_q : d ∣ q := dvd_trans hd_dvd (Nat.ordCompl_dvd q 2)
  have hdb_dvd_d : d_b ∣ d := Nat.gcd_dvd_left d w₁.re.natAbs
  have hdb_dvd_re1 : d_b ∣ w₁.re.natAbs := Nat.gcd_dvd_right d w₁.re.natAbs
  have hd_eq : d = d_b * d_a := (Nat.mul_div_cancel' hdb_dvd_d).symm
  have hdb_pos : 1 ≤ d_b := Nat.pos_of_dvd_of_pos hdb_dvd_d (by omega)
  have hda_pos : 1 ≤ d_a := Nat.div_pos (Nat.le_of_dvd (by omega) hdb_dvd_d) hdb_pos
  have hdb_dvd_re2 : d_b ∣ w₂.re.natAbs := by
    have hdb_z_re1 : (d_b : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr hdb_dvd_re1
    have hdb_z_det : (d_b : ℤ) ∣ detIm w₁ w₂ := Int.natCast_dvd.mpr (dvd_trans hdb_dvd_d hd_dvd_q)
    have hdb_z_mul : (d_b : ℤ) ∣ w₁.im * w₂.re := by
      have hsub : w₁.im * w₂.re = detIm w₁ w₂ + w₁.re * w₂.im := by unfold detIm; ring
      rw [hsub]; exact dvd_add hdb_z_det (dvd_mul_of_dvd_left hdb_z_re1 _)
    have hcop_im1 : Nat.Coprime d_b w₁.im.natAbs := by
      have h1 : Nat.Coprime w₁.re.natAbs w₁.im.natAbs := by
        simpa [IsPrimitive, Int.gcd_def] using hprim₁
      exact h1.coprime_dvd_left hdb_dvd_re1
    have hdb_mul_nat : d_b ∣ w₁.im.natAbs * w₂.re.natAbs := by
      have h := Int.natCast_dvd.mp hdb_z_mul
      rwa [Int.natAbs_mul] at h
    exact hcop_im1.dvd_of_dvd_mul_left hdb_mul_nat
  have hcop_ab : Nat.Coprime d_b d_a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    exact hp.not_isUnit (hsqf p (by
      rw [hd_eq]; exact mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left _ _)) (dvd_trans hpg (Nat.gcd_dvd_right _ _))))
  have hcop_da_re1 : Nat.Coprime d_a w₁.re.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hp_da : p ∣ d_a := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp_re1 : p ∣ w₁.re.natAbs := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_db : p ∣ d_b := Nat.dvd_gcd (dvd_trans hp_da ⟨d_b, by rw [mul_comm]; exact hd_eq⟩) hp_re1
    exact hp.not_dvd_one (hcop_ab.gcd_eq_one ▸ Nat.dvd_gcd hp_db hp_da)
  have hcop_da_re2 : Nat.Coprime d_a w₂.re.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hp_da : p ∣ d_a := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hp_re2 : p ∣ w₂.re.natAbs := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hp_z_re2 : (p : ℤ) ∣ w₂.re := Int.natCast_dvd.mpr hp_re2
    have hp_z_det : (p : ℤ) ∣ detIm w₁ w₂ :=
      Int.natCast_dvd.mpr (dvd_trans hp_da (dvd_trans ⟨d_b, by rw [mul_comm]; exact hd_eq⟩ hd_dvd_q))
    have hp_z_mul : (p : ℤ) ∣ w₁.re * w₂.im := by
      have hsub : w₁.re * w₂.im = w₁.im * w₂.re - detIm w₁ w₂ := by unfold detIm; ring
      rw [hsub]; exact dvd_sub (dvd_mul_of_dvd_right hp_z_re2 _) hp_z_det
    have hcop_im2 : Nat.Coprime p w₂.im.natAbs := by
      have h1 : Nat.Coprime w₂.re.natAbs w₂.im.natAbs := by
        simpa [IsPrimitive, Int.gcd_def] using hprim₂
      exact h1.coprime_dvd_left hp_re2
    have hp_mul_nat : p ∣ w₁.re.natAbs * w₂.im.natAbs := by
      have h := Int.natCast_dvd.mp hp_z_mul
      rwa [Int.natAbs_mul] at h
    have hp_re1 : p ∣ w₁.re.natAbs := hcop_im2.dvd_of_dvd_mul_right hp_mul_nat
    exact hp.not_dvd_one (hcop_da_re1.gcd_eq_one ▸ Nat.dvd_gcd hp_da hp_re1)
  have hjac_mul_gen : ∀ (n : ℕ) (a : ℤ), 1 ≤ n → Squarefree n →
      (∀ p ∈ n.primeFactors, jacobiSym (canonicalLam2 w₁ w₂ : ℤ) p = jacobiSym a p) →
      jacobiSym (canonicalLam2 w₁ w₂ : ℤ) n = jacobiSym a n := by
    intro n a hn1 hnsqf hpt
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
        set m' := m / p
        have hmm' : m = p * m' := (Nat.mul_div_cancel' hpm).symm
        have hm'_pos : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
        have hm'_lt : m' < m := by
          calc m' = 1 * m' := (one_mul _).symm
            _ < p * m' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
            _ = m := hmm'.symm
        have hsq' : Squarefree m' := hnsqf.squarefree_of_dvd ⟨p, by rw [mul_comm]; exact hmm'⟩
        have hpt' : ∀ r ∈ m'.primeFactors, jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r = jacobiSym a r := by
          intro r hr
          refine hpt r (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
            dvd_trans (Nat.mem_primeFactors.mp hr).2.1 ⟨p, by rw [mul_comm]; exact hmm'⟩, by omega⟩)
        have hih := ih m' hm'_lt hm'_pos hsq' hpt'
        have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
        rw [hmm', jacobiSym.mul_right' _ hp.ne_zero (by omega),
          jacobiSym.mul_right' _ hp.ne_zero (by omega), hpt p hp_mem, hih]
  have hjac_db : jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d_b = jacobiSym (w₁.im * w₂.im) d_b := by
    refine hjac_mul_gen d_b (w₁.im * w₂.im) hdb_pos (hsqf.squarefree_of_dvd hdb_dvd_d) ?_
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hp_db := (Nat.mem_primeFactors.mp hp).2.1
    have hp_q : p ∣ q := dvd_trans hp_db (dvd_trans hdb_dvd_d hd_dvd_q)
    have hp_re1 : (p : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr (dvd_trans hp_db hdb_dvd_re1)
    have h1 := jacobiSym_lam2_prime hpr hp_q hprim₁ hcong
    rwa [ite_eq_left hp_re1] at h1
  have hjac_da : jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d_a = jacobiSym (w₁.re * w₂.re) d_a := by
    refine hjac_mul_gen d_a (w₁.re * w₂.re) hda_pos (hsqf.squarefree_of_dvd ⟨d_b, by rw [mul_comm]; exact hd_eq⟩) ?_
    intro p hp
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hp_da := (Nat.mem_primeFactors.mp hp).2.1
    have hp_q : p ∣ q := dvd_trans hp_da (dvd_trans ⟨d_b, by rw [mul_comm]; exact hd_eq⟩ hd_dvd_q)
    have hp_nre1 : ¬ (p : ℤ) ∣ w₁.re := fun h =>
      hpr.not_dvd_one (hcop_da_re1.gcd_eq_one ▸ Nat.dvd_gcd hp_da (Int.natCast_dvd.mp h))
    have h1 := jacobiSym_lam2_prime hpr hp_q hprim₁ hcong
    rwa [ite_eq_right hp_nre1] at h1
  refine ⟨hd_eq, hdb_dvd_re1, hdb_dvd_re2, hcop_da_re1, hcop_da_re2, ?_⟩
  have hdb_ne : d_b ≠ 0 := by omega
  have hda_ne : d_a ≠ 0 := by omega
  rw [hd_eq, jacobiSym.mul_right' _ hdb_ne hda_ne, hjac_db, hjac_da,
    jacobiSym.mul_left w₁.im w₂.im d_b, jacobiSym.mul_left w₁.re w₂.re d_a]
  ring

/-- Canonical projective-line key in `ℙ¹(ℤ / g ℤ)` for any `g ≥ 1` and `w : GaussianInt`:
records `d = gcd(g, |w.re|)` and the unique slope `w.im * w.re⁻¹ mod (g / d)`. -/
noncomputable def projLineKey (g : ℕ) (w : GaussianInt) : ℕ × ℕ :=
  let d := Nat.gcd g w.re.natAbs
  let g' := g / d
  (d, ((w.im : ZMod g') * (w.re : ZMod g')⁻¹).val)

private lemma zmod_slope_val_congr {a b : ℕ} (h : a = b) (x y : ℤ) :
    ((x : ZMod a) * (y : ZMod a)⁻¹).val = ((x : ZMod b) * (y : ZMod b)⁻¹).val := by
  subst h; rfl

/-- **Zero-loss projective-line equivalence**: for any squarefree `g ≥ 1` and primitive `w₁, w₂`,
`(g : ℤ) ∣ detIm w₁ w₂ ↔ projLineKey g w₁ = projLineKey g w₂`. -/
theorem dvd_detIm_iff_projLineKey_eq {g : ℕ} (hg : 1 ≤ g) (hsqf : Squarefree g)
    {w₁ w₂ : GaussianInt} (hprim₁ : IsPrimitive w₁) (hprim₂ : IsPrimitive w₂) :
    (g : ℤ) ∣ detIm w₁ w₂ ↔ projLineKey g w₁ = projLineKey g w₂ := by
  set d₁ := Nat.gcd g w₁.re.natAbs
  set d₂ := Nat.gcd g w₂.re.natAbs
  set g₁ := g / d₁
  set g₂ := g / d₂
  have hd1_dvd : d₁ ∣ g := Nat.gcd_dvd_left _ _
  have hd2_dvd : d₂ ∣ g := Nat.gcd_dvd_left _ _
  have hg1_pos : 1 ≤ g₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hd1_dvd) (Nat.pos_of_dvd_of_pos hd1_dvd (by omega))
  have hg2_pos : 1 ≤ g₂ := Nat.div_pos (Nat.le_of_dvd (by omega) hd2_dvd) (Nat.pos_of_dvd_of_pos hd2_dvd (by omega))
  have hgg1 : g = d₁ * g₁ := (Nat.mul_div_cancel' hd1_dvd).symm
  have hgg2 : g = d₂ * g₂ := (Nat.mul_div_cancel' hd2_dvd).symm
  have hcop_d1_g1 : Nat.Coprime d₁ g₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    exact hp.not_isUnit (hsqf p (by rw [hgg1]; exact mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left _ _)) (dvd_trans hpg (Nat.gcd_dvd_right _ _))))
  have hcop_g1_re1 : Nat.Coprime g₁ w₁.re.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have h1 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have h2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ d₁ := Nat.dvd_gcd (dvd_trans h1 ⟨d₁, by rw [mul_comm]; exact hgg1⟩) h2
    exact hp.not_dvd_one (hcop_d1_g1.gcd_eq_one ▸ Nat.dvd_gcd h3 h1)
  have hcop_g2_re2 : Nat.Coprime g₂ w₂.re.natAbs := by
    have hcop_d2_g2 : Nat.Coprime d₂ g₂ := by
      rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      exact hp.not_isUnit (hsqf p (by rw [hgg2]; exact mul_dvd_mul (dvd_trans hpg (Nat.gcd_dvd_left _ _)) (dvd_trans hpg (Nat.gcd_dvd_right _ _))))
    rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have h1 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have h2 := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have h3 : p ∣ d₂ := Nat.dvd_gcd (dvd_trans h1 ⟨d₂, by rw [mul_comm]; exact hgg2⟩) h2
    exact hp.not_dvd_one (hcop_d2_g2.gcd_eq_one ▸ Nat.dvd_gcd h3 h1)
  have hcop_d1_im1 : Nat.Coprime d₁ w₁.im.natAbs := by
    have h1 : Nat.Coprime w₁.re.natAbs w₁.im.natAbs := by simpa [IsPrimitive, Int.gcd_def] using hprim₁
    exact h1.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  have hcop_d2_im2 : Nat.Coprime d₂ w₂.im.natAbs := by
    have h1 : Nat.Coprime w₂.re.natAbs w₂.im.natAbs := by simpa [IsPrimitive, Int.gcd_def] using hprim₂
    exact h1.coprime_dvd_left (Nat.gcd_dvd_right _ _)
  constructor
  · intro hdvd
    have hd1_dvd_d2 : d₁ ∣ d₂ := by
      refine Nat.dvd_gcd hd1_dvd ?_
      have hz1 : (d₁ : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hzdet : (d₁ : ℤ) ∣ detIm w₁ w₂ := dvd_trans (Int.natCast_dvd_natCast.mpr hd1_dvd) hdvd
      have hzmul : (d₁ : ℤ) ∣ w₁.im * w₂.re := by
        have : w₁.im * w₂.re = detIm w₁ w₂ + w₁.re * w₂.im := by unfold detIm; ring
        rw [this]; exact dvd_add hzdet (dvd_mul_of_dvd_left hz1 _)
      have hnat : d₁ ∣ w₁.im.natAbs * w₂.re.natAbs := by
        have h := Int.natCast_dvd.mp hzmul; rwa [Int.natAbs_mul] at h
      exact hcop_d1_im1.dvd_of_dvd_mul_left hnat
    have hd2_dvd_d1 : d₂ ∣ d₁ := by
      refine Nat.dvd_gcd hd2_dvd ?_
      have hz2 : (d₂ : ℤ) ∣ w₂.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hzdet : (d₂ : ℤ) ∣ detIm w₁ w₂ := dvd_trans (Int.natCast_dvd_natCast.mpr hd2_dvd) hdvd
      have hzmul : (d₂ : ℤ) ∣ w₁.re * w₂.im := by
        have : w₁.re * w₂.im = w₁.im * w₂.re - detIm w₁ w₂ := by unfold detIm; ring
        rw [this]; exact dvd_sub (dvd_mul_of_dvd_right hz2 _) hzdet
      have hnat : d₂ ∣ w₁.re.natAbs * w₂.im.natAbs := by
        have h := Int.natCast_dvd.mp hzmul; rwa [Int.natAbs_mul] at h
      exact hcop_d2_im2.dvd_of_dvd_mul_right hnat
    have hd_eq : d₁ = d₂ := Nat.dvd_antisymm hd1_dvd_d2 hd2_dvd_d1
    unfold projLineKey
    dsimp only
    change (d₁, ((w₁.im : ZMod g₁) * (w₁.re : ZMod g₁)⁻¹).val) =
      (d₂, ((w₂.im : ZMod g₂) * (w₂.re : ZMod g₂)⁻¹).val)
    refine Prod.ext hd_eq ?_
    have hg_eq : g₁ = g₂ := by dsimp only [g₁, g₂]; rw [hd_eq]
    have : NeZero g₁ := ⟨by omega⟩
    have hu1 : IsUnit (w₁.re : ZMod g₁) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime]
      have h1 : Int.gcd (g₁ : ℤ) w₁.re = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop_g1_re1
      exact Int.isCoprime_iff_gcd_eq_one.mpr h1
    have hu2 : IsUnit (w₂.re : ZMod g₁) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime]
      have hcop : Nat.Coprime g₁ w₂.re.natAbs := hg_eq ▸ hcop_g2_re2
      have h1 : Int.gcd (g₁ : ℤ) w₂.re = 1 := by
        rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop
      exact Int.isCoprime_iff_gcd_eq_one.mpr h1
    have hdet_g1 : ((w₁.im : ZMod g₁) * (w₂.re : ZMod g₁) - (w₁.re : ZMod g₁) * (w₂.im : ZMod g₁)) = 0 := by
      have hg1_dvd : (g₁ : ℤ) ∣ detIm w₁ w₂ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr ⟨d₁, by rw [mul_comm]; exact hgg1⟩) hdvd
      have h0 : ((detIm w₁ w₂ : ℤ) : ZMod g₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg1_dvd
      unfold detIm at h0; push_cast at h0; exact h0
    have hslope : (w₁.im : ZMod g₁) * (w₁.re : ZMod g₁)⁻¹ = (w₂.im : ZMod g₁) * (w₂.re : ZMod g₁)⁻¹ := by
      rcases hu1 with ⟨u1, hu1⟩
      rcases hu2 with ⟨u2, hu2⟩
      rw [← hu1, ← hu2] at hdet_g1 ⊢
      have hmul : (w₁.im : ZMod g₁) * (u2 : ZMod g₁) = (u1 : ZMod g₁) * (w₂.im : ZMod g₁) := sub_eq_zero.mp hdet_g1
      have hinv1 : ((u1 : ZMod g₁))⁻¹ = (u1⁻¹ : (ZMod g₁)ˣ) := ZMod.inv_coe_unit u1
      have hinv2 : ((u2 : ZMod g₁))⁻¹ = (u2⁻¹ : (ZMod g₁)ˣ) := ZMod.inv_coe_unit u2
      rw [hinv1, hinv2]
      calc (w₁.im : ZMod g₁) * (u1⁻¹ : (ZMod g₁)ˣ)
          = (w₁.im : ZMod g₁) * (u2 : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) * (u1⁻¹ : (ZMod g₁)ˣ) := by
              rw [mul_assoc (w₁.im : ZMod g₁), Units.mul_inv, mul_one]
        _ = (u1 : ZMod g₁) * (w₂.im : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) * (u1⁻¹ : (ZMod g₁)ˣ) := by rw [hmul]
        _ = (w₂.im : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) * ((u1 : ZMod g₁) * (u1⁻¹ : (ZMod g₁)ˣ)) := by ring
        _ = (w₂.im : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) := by rw [Units.mul_inv, mul_one]
    exact (congrArg ZMod.val hslope).trans (zmod_slope_val_congr hg_eq w₂.im w₂.re)
  · intro heq
    unfold projLineKey at heq
    dsimp only at heq
    have hd_eq : d₁ = d₂ := congrArg Prod.fst heq
    have hg_eq : g₁ = g₂ := by dsimp only [g₁, g₂]; rw [hd_eq]
    have hval_eq : ((w₁.im : ZMod g₁) * (w₁.re : ZMod g₁)⁻¹).val =
        ((w₂.im : ZMod g₁) * (w₂.re : ZMod g₁)⁻¹).val := by
      have h2 : ((w₁.im : ZMod g₁) * (w₁.re : ZMod g₁)⁻¹).val =
          ((w₂.im : ZMod g₂) * (w₂.re : ZMod g₂)⁻¹).val := congrArg Prod.snd heq
      exact h2.trans (zmod_slope_val_congr hg_eq.symm w₂.im w₂.re)
    have : NeZero g₁ := ⟨by omega⟩
    have hslope : (w₁.im : ZMod g₁) * (w₁.re : ZMod g₁)⁻¹ = (w₂.im : ZMod g₁) * (w₂.re : ZMod g₁)⁻¹ :=
      ZMod.val_injective g₁ hval_eq
    have hu1 : IsUnit (w₁.re : ZMod g₁) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime]
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop_g1_re1)
    have hu2 : IsUnit (w₂.re : ZMod g₁) := by
      rw [ZMod.isUnit_intCast_iff_isCoprime]
      have hcop : Nat.Coprime g₁ w₂.re.natAbs := hg_eq ▸ hcop_g2_re2
      exact Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop)
    have hdvd_g1 : (g₁ : ℤ) ∣ detIm w₁ w₂ := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      unfold detIm; push_cast
      rcases hu1 with ⟨u1, hu1⟩; rcases hu2 with ⟨u2, hu2⟩
      rw [← hu1, ← hu2] at hslope ⊢
      have hinv1 : ((u1 : ZMod g₁))⁻¹ = (u1⁻¹ : (ZMod g₁)ˣ) := ZMod.inv_coe_unit u1
      have hinv2 : ((u2 : ZMod g₁))⁻¹ = (u2⁻¹ : (ZMod g₁)ˣ) := ZMod.inv_coe_unit u2
      rw [hinv1, hinv2] at hslope
      have hmul := congrArg (fun x : ZMod g₁ => x * (u1 : ZMod g₁) * (u2 : ZMod g₁)) hslope
      have hL : (w₁.im : ZMod g₁) * (u1⁻¹ : (ZMod g₁)ˣ) * (u1 : ZMod g₁) * (u2 : ZMod g₁) =
          (w₁.im : ZMod g₁) * (u2 : ZMod g₁) := by
        rw [mul_assoc (w₁.im : ZMod g₁), Units.inv_mul, mul_one]
      have hR : (w₂.im : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) * (u1 : ZMod g₁) * (u2 : ZMod g₁) =
          (u1 : ZMod g₁) * (w₂.im : ZMod g₁) := by
        calc (w₂.im : ZMod g₁) * (u2⁻¹ : (ZMod g₁)ˣ) * (u1 : ZMod g₁) * (u2 : ZMod g₁)
            = (u1 : ZMod g₁) * (w₂.im : ZMod g₁) * ((u2⁻¹ : (ZMod g₁)ˣ) * (u2 : ZMod g₁)) := by ring
          _ = (u1 : ZMod g₁) * (w₂.im : ZMod g₁) := by rw [Units.inv_mul, mul_one]
      rw [hL, hR] at hmul
      exact sub_eq_zero.mpr hmul
    have hdvd_d1 : (d₁ : ℤ) ∣ detIm w₁ w₂ := by
      unfold detIm
      have h1 : (d₁ : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
      have h2 : (d₁ : ℤ) ∣ w₂.re := Int.natCast_dvd.mpr (hd_eq ▸ Nat.gcd_dvd_right _ _)
      exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)
    have hnat_d1 : d₁ ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd.mp hdvd_d1
    have hnat_g1 : g₁ ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd.mp hdvd_g1
    exact Int.natCast_dvd.mpr (hgg1 ▸ hcop_d1_g1.mul_dvd_of_dvd_of_dvd hnat_d1 hnat_g1)

/-! ## Section 2: 1D Arithmetic-Progression Pólya-Vinogradov and Square-Part Counting -/

/-- Coprime-part decomposition of `m ≥ 1` with respect to `q₀ ≥ 1`:
`coprimePart m q₀` is the product of all prime powers `p^(v_p m)` with `¬ p ∣ q₀`. -/
def coprimePart (m q₀ : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ q₀), p ^ m.factorization p

/-- Shared-prime-part of `m ≥ 1` with respect to `q₀ ≥ 1`:
`sharedPart m q₀` is the product of all prime powers `p^(v_p m)` with `p ∣ q₀`. -/
def sharedPart (m q₀ : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => p ∣ q₀), p ^ m.factorization p

lemma coprimePart_mul_sharedPart {m q₀ : ℕ} (hm : 1 ≤ m) :
    coprimePart m q₀ * sharedPart m q₀ = m := by
  unfold coprimePart sharedPart
  rw [← Finset.prod_union (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2))]
  have hunion : m.primeFactors.filter (fun p => ¬ p ∣ q₀) ∪ m.primeFactors.filter (fun p => p ∣ q₀) =
      m.primeFactors := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hunion]
  have h := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
  simpa [Finsupp.prod, Nat.support_factorization] using h

lemma coprimePart_coprime {m q₀ : ℕ} : Nat.Coprime (coprimePart m q₀) q₀ := by
  unfold coprimePart
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hpr := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hndvd := (Finset.mem_filter.mp hp).2
  exact (hpr.coprime_iff_not_dvd.mpr hndvd).pow_left _

lemma sharedPart_primeFactors_subset {m q₀ : ℕ} (_hm : 1 ≤ m) (hq₀ : 1 ≤ q₀) :
    (sharedPart m q₀).primeFactors ⊆ q₀.primeFactors := by
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hpdvd := (Nat.mem_primeFactors.mp hp).2.1
  unfold sharedPart at hpdvd
  have hprod_dvd : ∀ s : Finset ℕ, p ∣ ∏ r ∈ s, r ^ m.factorization r → ∃ r ∈ s, p ∣ r ^ m.factorization r := by
    intro s; induction s using Finset.induction_on with
    | empty => intro h; exact absurd h hpr.not_dvd_one
    | @insert a t hat ih =>
      rw [Finset.prod_insert hat]; intro h
      rcases hpr.dvd_mul.mp h with ha | ht
      · exact ⟨a, Finset.mem_insert_self a t, ha⟩
      · rcases ih ht with ⟨r, hr, hpr'⟩; exact ⟨r, Finset.mem_insert_of_mem hr, hpr'⟩
  rcases hprod_dvd _ hpdvd with ⟨r, hr, hpr_dvd⟩
  have hr_mem := Finset.mem_filter.mp hr
  have hr_pr := (Nat.mem_primeFactors.mp hr_mem.1).1
  have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hpr hr_pr).mp (hpr.dvd_of_dvd_pow hpr_dvd)
  subst hpeqr
  exact Nat.mem_primeFactors.mpr ⟨hpr, hr_mem.2, by omega⟩

/-- **1D Arithmetic-Progression Pólya-Vinogradov Bound**:
for any odd `m ≥ 1`, `q₀ ≥ 1`, `b₀ : ℤ`, `L : ℕ`, if `coprimePart m q₀` is NOT a perfect square,
then `|∑_{j < L} (b₀ + q₀ * j / m)| ≤ τ(m) * √m * (log m + 1)`. -/
theorem abs_sum_jacobi_arithProg_le {m q₀ : ℕ} (hodd : Odd m) (hm : 1 ≤ m) (hq₀ : 1 ≤ q₀)
    (hnsq : ¬ IsSquare (coprimePart m q₀)) (b₀ : ℤ) (L : ℕ) :
    |∑ j ∈ Finset.range L, (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m : ℝ)| ≤
      (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by
  set m₁ := coprimePart m q₀
  set m₂ := sharedPart m q₀
  have hm_eq : m₁ * m₂ = m := coprimePart_mul_sharedPart hm
  have hm1_pos : 1 ≤ m₁ := Nat.pos_of_dvd_of_pos ⟨m₂, hm_eq.symm⟩ hm
  have hm2_pos : 1 ≤ m₂ := Nat.pos_of_dvd_of_pos ⟨m₁, by rw [mul_comm]; exact hm_eq.symm⟩ hm
  have hm1_odd : Odd m₁ := hodd.of_dvd_nat ⟨m₂, hm_eq.symm⟩
  have hm1_ge2 : 2 ≤ m₁ := by
    by_contra hlt
    have hm1_1 : m₁ = 1 := by omega
    exact hnsq ⟨1, by omega⟩
  have hcop : Nat.Coprime q₀ m₁ := coprimePart_coprime.symm
  have hsplit : ∀ j : ℕ,
      (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m : ℝ) =
      (jacobiSym b₀ m₂ : ℝ) * (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₁ : ℝ) := by
    intro j
    rw [← hm_eq, jacobiSym.mul_right' _ (by omega) (by omega)]
    have hconst : jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₂ = jacobiSym b₀ m₂ := by
      have hstep : ∀ (n : ℕ), 1 ≤ n → n.primeFactors ⊆ q₀.primeFactors →
          jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) n = jacobiSym b₀ n := by
        intro n hn hsub
        induction n using Nat.strong_induction_on with
        | ind k ih =>
          by_cases hk1 : k = 1
          · subst hk1; simp
          · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1
            set k' := k / p
            have hkk' : k = p * k' := (Nat.mul_div_cancel' hpk).symm
            have hk'_pos : 1 ≤ k' := Nat.div_pos (Nat.le_of_dvd (by omega) hpk) hp.pos
            have hk'_lt : k' < k := by
              calc k' = 1 * k' := (one_mul _).symm
                _ < p * k' := Nat.mul_lt_mul_of_pos_right hp.one_lt (by omega)
                _ = k := hkk'.symm
            have hp_q0 : p ∣ q₀ := (Nat.mem_primeFactors.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpk, by omega⟩))).2.1
            have hp_mod : (b₀ + (q₀ : ℤ) * (j : ℤ)) % (p : ℤ) = b₀ % (p : ℤ) := by
              rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
              have : b₀ + (q₀ : ℤ) * (j : ℤ) - b₀ = (q₀ : ℤ) * (j : ℤ) := by ring
              rw [this]
              exact Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_q0) _)
            have hjp : jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) p = jacobiSym b₀ p := jacobiSym.mod_left' hp_mod
            have hsub' : k'.primeFactors ⊆ q₀.primeFactors := fun r hr =>
              hsub (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
                dvd_trans (Nat.mem_primeFactors.mp hr).2.1 ⟨p, by rw [mul_comm]; exact hkk'⟩, by omega⟩)
            rw [hkk', jacobiSym.mul_right' _ hp.ne_zero (by omega),
              jacobiSym.mul_right' _ hp.ne_zero (by omega), hjp, ih k' hk'_lt hk'_pos hsub']
      exact hstep m₂ hm2_pos (sharedPart_primeFactors_subset hm hq₀)
    rw [hconst]; push_cast; ring
  simp_rw [hsplit, ← Finset.mul_sum]
  rw [abs_mul]
  have hm2_abs : |(jacobiSym b₀ m₂ : ℝ)| ≤ 1 := by
    have h1 : |jacobiSym b₀ m₂| ≤ 1 := by
      rcases jacobiSym.trichotomy b₀ m₂ with h | h | h <;> simp [h]
    exact_mod_cast h1
  have : NeZero m₁ := ⟨by omega⟩
  have hunit : IsUnit (q₀ : ZMod m₁) := (ZMod.isUnit_iff_coprime q₀ m₁).mpr hcop
  set s : ℕ := ((b₀ : ZMod m₁) * (q₀ : ZMod m₁)⁻¹).val
  have hshift : ∀ j : ℕ,
      jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₁ = jacobiSym (q₀ : ℤ) m₁ * jacobiSym ((s + j : ℕ) : ℤ) m₁ := by
    intro j
    rw [← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    rcases hunit with ⟨u, hu⟩
    rw [← hu]
    have hinv : ((u : ZMod m₁))⁻¹ = (u⁻¹ : (ZMod m₁)ˣ) := ZMod.inv_coe_unit u
    rw [hinv]
    calc (b₀ : ZMod m₁) + (u : ZMod m₁) * (j : ZMod m₁) -
          (u : ZMod m₁) * ((b₀ : ZMod m₁) * (u⁻¹ : (ZMod m₁)ˣ) + (j : ZMod m₁))
        = (b₀ : ZMod m₁) - (b₀ : ZMod m₁) * ((u : ZMod m₁) * (u⁻¹ : (ZMod m₁)ˣ)) := by ring
      _ = (b₀ : ZMod m₁) - (b₀ : ZMod m₁) * 1 := by rw [Units.mul_inv]
      _ = 0 := by ring
  have hpv_bound : |∑ j ∈ Finset.range L, (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₁ : ℝ)| ≤
      (m₁.divisors.card : ℝ) * Real.sqrt (m₁ : ℝ) * (Real.log (m₁ : ℝ) + 1) := by
    set M₀ := s + m₁ - 1
    have hsum_shift : (∑ j ∈ Finset.range L, (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₁ : ℝ)) =
        (jacobiSym (q₀ : ℤ) m₁ : ℝ) * ∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + L), (jacobiSym (n : ℤ) m₁ : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => M₀ + 1 + j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn; exact ⟨n - (M₀ + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        rw [hshift j]; push_cast; congr 2
        apply jacobiSym.mod_left'
        have hM : M₀ + 1 + j = s + j + m₁ := by dsimp only [M₀]; omega
        have hMZ : (M₀ : ℤ) + 1 + (j : ℤ) = ((s : ℤ) + (j : ℤ)) + (m₁ : ℤ) := by exact_mod_cast hM
        rw [hMZ, Int.add_emod_right]
    rw [hsum_shift, abs_mul]
    have hq_abs : |(jacobiSym (q₀ : ℤ) m₁ : ℝ)| ≤ 1 := by
      have h1 : |jacobiSym (q₀ : ℤ) m₁| ≤ 1 := by
        rcases jacobiSym.trichotomy (q₀ : ℤ) m₁ with h | h | h <;> simp [h]
      exact_mod_cast h1
    have hpv := polya_vinogradov_jacobi_Icc hm1_odd hm1_ge2 hnsq M₀ L
    calc |(jacobiSym (q₀ : ℤ) m₁ : ℝ)| * |∑ n ∈ Finset.Icc (M₀ + 1) (M₀ + L), (jacobiSym (n : ℤ) m₁ : ℝ)|
        ≤ 1 * ((m₁.divisors.card : ℝ) * Real.sqrt (m₁ : ℝ) * (Real.log (m₁ : ℝ) + 1)) :=
          mul_le_mul hq_abs hpv (abs_nonneg _) (by norm_num)
      _ = (m₁.divisors.card : ℝ) * Real.sqrt (m₁ : ℝ) * (Real.log (m₁ : ℝ) + 1) := one_mul _
  have hm1_le : m₁ ≤ m := Nat.le_of_dvd hm ⟨m₂, hm_eq.symm⟩
  have hdiv_le : (m₁.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) ⟨m₂, hm_eq.symm⟩)
  have hsqrt_le : Real.sqrt (m₁ : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm1_le)
  have hlog_le : Real.log (m₁ : ℝ) + 1 ≤ Real.log (m : ℝ) + 1 := by
    linarith [Real.log_le_log (by exact_mod_cast hm1_pos) (by exact_mod_cast hm1_le : (m₁ : ℝ) ≤ (m : ℝ))]
  have hlog_nn : 0 ≤ Real.log (m₁ : ℝ) + 1 := by
    linarith [Real.log_nonneg (by exact_mod_cast hm1_pos : (1 : ℝ) ≤ (m₁ : ℝ))]
  calc |(jacobiSym b₀ m₂ : ℝ)| * |∑ j ∈ Finset.range L, (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) m₁ : ℝ)|
      ≤ 1 * ((m₁.divisors.card : ℝ) * Real.sqrt (m₁ : ℝ) * (Real.log (m₁ : ℝ) + 1)) :=
        mul_le_mul hm2_abs hpv_bound (abs_nonneg _) (by norm_num)
    _ = (m₁.divisors.card : ℝ) * Real.sqrt (m₁ : ℝ) * (Real.log (m₁ : ℝ) + 1) := one_mul _
    _ ≤ (m.divisors.card : ℝ) * Real.sqrt (m : ℝ) * (Real.log (m : ℝ) + 1) := by gcongr

/-- Squarefree core of `n : ℕ`: product of all primes dividing `n` with odd valuation. -/
private def sqfCoreLocal (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p

/-- Every `n ≥ 1` factors as `n = sqfCoreLocal n * u ^ 2` with `sqfCoreLocal n ∣ n` and `u ≤ Nat.sqrt n`. -/
private lemma eq_sqfCoreLocal_mul_sq {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : ℕ, u ≤ Nat.sqrt n ∧ n = sqfCoreLocal n * u ^ 2 ∧ sqfCoreLocal n ∣ n := by
  set u := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hmul : sqfCoreLocal n * u ^ 2 = n := by
    unfold sqfCoreLocal
    rw [← Finset.prod_pow]
    have hsplit : n.primeFactors =
        n.primeFactors.filter (fun p => Odd (n.factorization p)) ∪
        n.primeFactors.filter (fun p => ¬ Odd (n.factorization p)) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint (n.primeFactors.filter (fun p => Odd (n.factorization p)))
        (n.primeFactors.filter (fun p => ¬ Odd (n.factorization p))) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hu2 : ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 =
        (∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p ^ (2 * (n.factorization p / 2))) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ Odd (n.factorization p)), p ^ (n.factorization p)) := by
      conv_lhs => rw [hsplit]
      rw [Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, mul_comm]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hev : Even (n.factorization p) := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hp).2
        rw [← pow_mul, show n.factorization p / 2 * 2 = n.factorization p by rcases hev with ⟨k, hk⟩; omega]
    rw [hu2, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hodd_prod : (∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)),
          p * p ^ (2 * (n.factorization p / 2))) =
        ∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p ^ (n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hodd := (Finset.mem_filter.mp hp).2
      rw [← pow_succ', show 2 * (n.factorization p / 2) + 1 = n.factorization p by rcases hodd with ⟨k, hk⟩; omega]
    rw [hodd_prod, ← Finset.prod_union hdisj, ← hsplit]
    have h := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hsqf_pos : 1 ≤ sqfCoreLocal n := by
    unfold sqfCoreLocal; exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
  have hu_le : u ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by
    calc u * u = 1 * u ^ 2 := by ring
      _ ≤ sqfCoreLocal n * u ^ 2 := Nat.mul_le_mul_right _ hsqf_pos
      _ = n := hmul)
  exact ⟨u, hu_le, hmul.symm, ⟨u ^ 2, hmul.symm⟩⟩

/-- **Counting integers whose coprime-to-`q₀` part is a square**:
at most `2 * τ(q₀) * (Nat.sqrt L + 1)` integers `a ∈ [-L, L]` (`a ≠ 0`) have `IsSquare (coprimePart a.natAbs q₀)`. -/
theorem card_square_coprimePart_le {L q₀ : ℕ} (hq₀ : 1 ≤ q₀) :
    ((Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
      (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q₀))).card ≤
      2 * q₀.divisors.card * (Nat.sqrt L + 1) := by
  set S := (Finset.Icc (-(L : ℤ)) (L : ℤ)).filter (fun a => a ≠ 0 ∧ IsSquare (coprimePart a.natAbs q₀))
  set T := (({false, true} : Finset Bool) ×ˢ q₀.divisors) ×ˢ Finset.range (Nat.sqrt L + 1)
  have hcardT : T.card = 2 * q₀.divisors.card * (Nat.sqrt L + 1) := by
    dsimp only [T]
    rw [Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_pair (by decide : false ≠ true)]
  rw [← hcardT]
  let f : ℤ → (Bool × ℕ) × ℕ := fun a =>
    ((decide (0 < a), sqfCoreLocal (sharedPart a.natAbs q₀)), Nat.sqrt (a.natAbs / sqfCoreLocal (sharedPart a.natAbs q₀)))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    rcases Finset.mem_filter.mp ha with ⟨haIcc, hne, hsq1⟩
    have hm_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr hne
    have hm_le : a.natAbs ≤ L := by
      rcases Finset.mem_Icc.mp haIcc with ⟨h1, h2⟩
      have : |a| ≤ (L : ℤ) := abs_le.mpr ⟨h1, h2⟩
      rw [← Int.natCast_natAbs] at this; exact_mod_cast this
    set m₁ := coprimePart a.natAbs q₀
    set m₂ := sharedPart a.natAbs q₀
    have hm_eq : m₁ * m₂ = a.natAbs := coprimePart_mul_sharedPart hm_pos
    have hm2_pos : 1 ≤ m₂ := Nat.pos_of_dvd_of_pos ⟨m₁, by rw [mul_comm]; exact hm_eq.symm⟩ hm_pos
    have hsqf_dvd_q0 : sqfCoreLocal m₂ ∣ q₀ := by
      unfold sqfCoreLocal
      have hsub := sharedPart_primeFactors_subset hm_pos hq₀
      have hprod_dvd : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p ∧ p ∣ q₀) → (∏ p ∈ s, p) ∣ q₀ := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p t hpt ih =>
          rw [Finset.prod_insert hpt]
          have hp_pr := (hs p (Finset.mem_insert_self p t)).1
          have hp_dvd := (hs p (Finset.mem_insert_self p t)).2
          have ht_dvd := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
          have hcop : Nat.Coprime p (∏ r ∈ t, r) :=
            Nat.Coprime.prod_right fun r hr =>
              (Nat.coprime_primes hp_pr (hs r (Finset.mem_insert_of_mem hr)).1).mpr (fun h => hpt (h ▸ hr))
          exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd ht_dvd
      refine hprod_dvd _ fun p hp => ?_
      have hmem := hsub (Finset.mem_filter.mp hp).1
      exact ⟨(Nat.mem_primeFactors.mp hmem).1, (Nat.mem_primeFactors.mp hmem).2.1⟩
    have hdiv_le : a.natAbs / sqfCoreLocal m₂ ≤ L := (Nat.div_le_self _ _).trans hm_le
    have hsqrt_lt : Nat.sqrt (a.natAbs / sqfCoreLocal m₂) < Nat.sqrt L + 1 :=
      Nat.lt_succ_of_le (Nat.sqrt_le_sqrt hdiv_le)
    dsimp only [T, f]
    exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨by cases decide (0 < a) <;> simp,
      Nat.mem_divisors.mpr ⟨hsqf_dvd_q0, by omega⟩⟩, Finset.mem_range.mpr hsqrt_lt⟩
  · intro a ha b hb heq
    rcases Finset.mem_filter.mp ha with ⟨_, hna, hsqa⟩
    rcases Finset.mem_filter.mp hb with ⟨_, hnb, hsqb⟩
    have hrec : ∀ x : ℤ, x ≠ 0 → IsSquare (coprimePart x.natAbs q₀) →
        x.natAbs = sqfCoreLocal (sharedPart x.natAbs q₀) *
          (Nat.sqrt (x.natAbs / sqfCoreLocal (sharedPart x.natAbs q₀))) ^ 2 := by
      intro x hnx hsqx
      have hx_pos : 1 ≤ x.natAbs := Int.natAbs_pos.mpr hnx
      have hmul := coprimePart_mul_sharedPart (m := x.natAbs) (q₀ := q₀) hx_pos
      have hm2_pos : 1 ≤ sharedPart x.natAbs q₀ := Nat.pos_of_dvd_of_pos ⟨_, by rw [mul_comm]; exact hmul.symm⟩ hx_pos
      rcases hsqx with ⟨u₁, hu₁⟩
      obtain ⟨u₂, _, hm2_eq, _⟩ := eq_sqfCoreLocal_mul_sq hm2_pos
      set c := sqfCoreLocal (sharedPart x.natAbs q₀)
      have hsqf_pos : 1 ≤ c := by
        dsimp only [c]; unfold sqfCoreLocal
        exact Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
      have hx_eq : x.natAbs = c * (u₁ * u₂) ^ 2 := by
        calc x.natAbs = coprimePart x.natAbs q₀ * sharedPart x.natAbs q₀ := hmul.symm
          _ = (u₁ * u₁) * (c * u₂ ^ 2) := by rw [hu₁, hm2_eq]
          _ = c * (u₁ * u₂) ^ 2 := by ring
      have hdiv : x.natAbs / c = (u₁ * u₂) ^ 2 := by
        rw [hx_eq, Nat.mul_div_right _ hsqf_pos]
      rw [hdiv, show (u₁ * u₂) ^ 2 = (u₁ * u₂) * (u₁ * u₂) by ring, Nat.sqrt_eq]
      exact hx_eq
    have hsgn : decide (0 < a) = decide (0 < b) := congrArg (fun p => p.1.1) heq
    have hcore : sqfCoreLocal (sharedPart a.natAbs q₀) = sqfCoreLocal (sharedPart b.natAbs q₀) := congrArg (fun p => p.1.2) heq
    have hu : Nat.sqrt (a.natAbs / sqfCoreLocal (sharedPart a.natAbs q₀)) =
        Nat.sqrt (b.natAbs / sqfCoreLocal (sharedPart b.natAbs q₀)) := congrArg Prod.snd heq
    have habs : a.natAbs = b.natAbs := by
      rw [hrec a hna hsqa, hrec b hnb hsqb, hu, hcore]
    rcases Int.natAbs_eq_natAbs_iff.mp habs with h | h
    · exact h
    · exfalso
      have h1 : 0 < a ↔ 0 < b := by simpa using congrArg (· = true) hsgn
      omega

/-! ## Section 3: Axis-Aligned Square Tiling and Boundary Square Count -/

/-- Bottom-left coordinate of grid square `(ix, iy)` of side `L_sq` covering `[-L, L]²`. -/
def gridOrigin (L L_sq ix : ℕ) : ℤ :=
  -(L : ℤ) + (ix : ℤ) * (L_sq : ℤ)

/-- Axis-aligned integer grid square `[x₀, x₀ + L_sq) × [y₀, y₀ + L_sq)` in `GaussianInt`. -/
def gridSquare (L L_sq ix iy : ℕ) : Finset GaussianInt :=
  (Finset.range L_sq ×ˢ Finset.range L_sq).image fun p =>
    ⟨gridOrigin L L_sq ix + (p.1 : ℤ), gridOrigin L L_sq iy + (p.2 : ℤ)⟩

/-- Number of grid steps along one axis to cover `[-L, L]` with squares of side `L_sq ≥ 1`. -/
def gridCount (L L_sq : ℕ) : ℕ :=
  (2 * L) / L_sq + 1

/-- Every `w : GaussianInt` with `|w.re|, |w.im| ≤ L` belongs to a unique grid square `(ix, iy) ∈ [0, gridCount)²`. -/
lemma mem_gridSquare_unique {L L_sq : ℕ} (hLsq : 1 ≤ L_sq) {w : GaussianInt}
    (hre : -(L : ℤ) ≤ w.re ∧ w.re ≤ (L : ℤ)) (him : -(L : ℤ) ≤ w.im ∧ w.im ≤ (L : ℤ)) :
    let ix := (w.re + (L : ℤ)).toNat / L_sq
    let iy := (w.im + (L : ℤ)).toNat / L_sq
    ix < gridCount L L_sq ∧ iy < gridCount L L_sq ∧ w ∈ gridSquare L L_sq ix iy ∧
    ∀ ix' iy' : ℕ, w ∈ gridSquare L L_sq ix' iy' → ix' = ix ∧ iy' = iy := by
  dsimp only
  set ux := (w.re + (L : ℤ)).toNat
  set uy := (w.im + (L : ℤ)).toNat
  have hux_le : ux ≤ 2 * L := by omega
  have huy_le : uy ≤ 2 * L := by omega
  have hux_z : (ux : ℤ) = w.re + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have huy_z : (uy : ℤ) = w.im + (L : ℤ) := Int.toNat_of_nonneg (by omega)
  have hix_lt : ux / L_sq < gridCount L L_sq := by
    unfold gridCount; exact Nat.lt_succ_of_le (Nat.div_le_div_right hux_le)
  have hiy_lt : uy / L_sq < gridCount L L_sq := by
    unfold gridCount; exact Nat.lt_succ_of_le (Nat.div_le_div_right huy_le)
  have hmem : w ∈ gridSquare L L_sq (ux / L_sq) (uy / L_sq) := by
    unfold gridSquare gridOrigin
    refine Finset.mem_image.mpr ⟨(ux % L_sq, uy % L_sq),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt ux hLsq),
        Finset.mem_range.mpr (Nat.mod_lt uy hLsq)⟩, ?_⟩
    have hx : ((ux / L_sq : ℕ) : ℤ) * (L_sq : ℤ) + ((ux % L_sq : ℕ) : ℤ) = (ux : ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod ux L_sq)
    have hy : ((uy / L_sq : ℕ) : ℤ) * (L_sq : ℤ) + ((uy % L_sq : ℕ) : ℤ) = (uy : ℤ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod uy L_sq)
    ext <;> dsimp only <;> linarith
  refine ⟨hix_lt, hiy_lt, hmem, fun ix' iy' hmem' => ?_⟩
  unfold gridSquare gridOrigin at hmem'
  rcases Finset.mem_image.mp hmem' with ⟨⟨px, py⟩, hp, hweq⟩
  rcases Finset.mem_product.mp hp with ⟨hpx, hpy⟩
  have hpx_lt : px < L_sq := Finset.mem_range.mp hpx
  have hpy_lt : py < L_sq := Finset.mem_range.mp hpy
  have hre_eq : -(L : ℤ) + (ix' : ℤ) * (L_sq : ℤ) + (px : ℤ) = w.re := congrArg Zsqrtd.re hweq
  have him_eq : -(L : ℤ) + (iy' : ℤ) * (L_sq : ℤ) + (py : ℤ) = w.im := congrArg Zsqrtd.im hweq
  have hux_eq : ux = ix' * L_sq + px := by omega
  have huy_eq : uy = iy' * L_sq + py := by omega
  have h1 : ux / L_sq = ix' := by
    rw [hux_eq, mul_comm ix' L_sq, Nat.mul_add_div hLsq, Nat.div_eq_of_lt hpx_lt, add_zero]
  have h2 : uy / L_sq = iy' := by
    rw [huy_eq, mul_comm iy' L_sq, Nat.mul_add_div hLsq, Nat.div_eq_of_lt hpy_lt, add_zero]
  exact ⟨h1.symm, h2.symm⟩

/-- Helper: number of grid squares `(ix, iy) ∈ [0, N)²` where a linear functional `a * x + b * y`
takes values both `< C` (or `≤ C`) and `≥ C` (or `> C`) across the square is at most `3 * N`. -/
lemma card_gridSquares_crossing_line {L L_sq : ℕ} (hLsq : 1 ≤ L_sq) (a b C : ℝ)
    (hne : a ≠ 0 ∨ b ≠ 0) :
    let N := gridCount L L_sq
    ((Finset.range N ×ˢ Finset.range N).filter fun p =>
      (∃ w ∈ gridSquare L L_sq p.1 p.2, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
      (∃ w ∈ gridSquare L L_sq p.1 p.2, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card ≤ 3 * N := by
  dsimp only
  set N := gridCount L L_sq
  have hLsq_pos : (0 : ℝ) < (L_sq : ℝ) := by exact_mod_cast hLsq
  have hcoord : ∀ (ix iy : ℕ) (w : GaussianInt), w ∈ gridSquare L L_sq ix iy →
      (-(L : ℝ) + (ix : ℝ) * (L_sq : ℝ) ≤ (w.re : ℝ) ∧ (w.re : ℝ) ≤ -(L : ℝ) + ((ix : ℝ) + 1) * (L_sq : ℝ)) ∧
      (-(L : ℝ) + (iy : ℝ) * (L_sq : ℝ) ≤ (w.im : ℝ) ∧ (w.im : ℝ) ≤ -(L : ℝ) + ((iy : ℝ) + 1) * (L_sq : ℝ)) := by
    intro ix iy w hw
    unfold gridSquare gridOrigin at hw
    rcases Finset.mem_image.mp hw with ⟨⟨px, py⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hpx, hpy⟩
    have hpxR : (0 : ℝ) ≤ (px : ℝ) ∧ (px : ℝ) ≤ (L_sq : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_range.mp hpx).le⟩
    have hpyR : (0 : ℝ) ≤ (py : ℝ) ∧ (py : ℝ) ≤ (L_sq : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_range.mp hpy).le⟩
    dsimp only; push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hfiber_3 : ∀ (t : ℝ), ((Finset.range N).filter fun k : ℕ => |((k : ℝ) - t)| ≤ 1).card ≤ 3 := by
    intro t
    have hsub : (Finset.range N).filter (fun k : ℕ => |((k : ℝ) - t)| ≤ 1) ⊆
        Finset.Icc (Nat.floor (t - 1)) (Nat.floor (t + 1)) := by
      intro k hk
      have hk_abs := (Finset.mem_filter.mp hk).2
      rcases abs_le.mp hk_abs with ⟨h1, h2⟩
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_cases ht1 : 0 ≤ t - 1
        · exact Nat.floor_le_of_le (by linarith)
        · rw [Nat.floor_of_nonpos (by linarith)]; exact Nat.zero_le _
      · have hle : (k : ℝ) < (Nat.floor (t + 1) : ℝ) + 1 :=
          lt_of_le_of_lt (by linarith) (Nat.lt_floor_add_one (t + 1))
        have hlt : k < Nat.floor (t + 1) + 1 := by exact_mod_cast hle
        omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Nat.card_Icc]
    by_cases ht1 : 0 ≤ t - 1
    · have hfl : Nat.floor (t + 1) ≤ Nat.floor (t - 1) + 2 := by
        have h1 : (Nat.floor (t + 1) : ℝ) ≤ t + 1 := Nat.floor_le (by linarith)
        have h2 : t - 1 - 1 < (Nat.floor (t - 1) : ℝ) := Nat.sub_one_lt_floor (t - 1)
        have h3 : (Nat.floor (t + 1) : ℝ) < (Nat.floor (t - 1) : ℝ) + 3 := by linarith
        have h4 : Nat.floor (t + 1) < Nat.floor (t - 1) + 3 := by exact_mod_cast h3
        omega
      omega
    · have h0 : Nat.floor (t - 1) = 0 := Nat.floor_of_nonpos (by linarith)
      have h1 : Nat.floor (t + 1) ≤ 1 := by
        have hlt : t + 1 < 2 := by linarith
        exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by norm_num)).mpr (by push_cast; linarith))
      omega
  by_cases hab : |a| ≤ |b|
  · have hb_pos : 0 < |b| := by
      rcases hne with ha | hb
      · exact lt_of_lt_of_le (abs_pos.mpr ha) hab
      · exact abs_pos.mpr hb
    have hcard_fiber : ∀ ix ∈ Finset.range N,
        ((Finset.range N).filter fun iy =>
          (∃ w ∈ gridSquare L L_sq ix iy, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq ix iy, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card ≤ 3 := by
      intro ix _
      set t : ℝ := (C - a * (-(L : ℝ) + ((ix : ℝ) + 1 / 2) * (L_sq : ℝ)) + b * (L : ℝ)) / (b * (L_sq : ℝ)) - 1 / 2
      refine le_trans (Finset.card_le_card ?_) (hfiber_3 t)
      intro iy hiy
      rcases Finset.mem_filter.mp hiy with ⟨hiy_r, ⟨w₁, hw₁, hle₁⟩, ⟨w₂, hw₂, hge₂⟩⟩
      refine Finset.mem_filter.mpr ⟨hiy_r, ?_⟩
      obtain ⟨hx1, hy1⟩ := hcoord ix iy w₁ hw₁
      obtain ⟨hx2, hy2⟩ := hcoord ix iy w₂ hw₂
      set x₀ := -(L : ℝ) + ((ix : ℝ) + 1 / 2) * (L_sq : ℝ)
      set y₀ := -(L : ℝ) + ((iy : ℝ) + 1 / 2) * (L_sq : ℝ)
      have hdx1 : |(w₁.re : ℝ) - x₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hdy1 : |(w₁.im : ℝ) - y₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hdx2 : |(w₂.re : ℝ) - x₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hdy2 : |(w₂.im : ℝ) - y₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hdiff1 : |(a * (w₁.re : ℝ) + b * (w₁.im : ℝ)) - (a * x₀ + b * y₀)| ≤ |b| * (L_sq : ℝ) := by
        calc |(a * (w₁.re : ℝ) + b * (w₁.im : ℝ)) - (a * x₀ + b * y₀)|
            = |a * ((w₁.re : ℝ) - x₀) + b * ((w₁.im : ℝ) - y₀)| := by ring_nf
          _ ≤ |a * ((w₁.re : ℝ) - x₀)| + |b * ((w₁.im : ℝ) - y₀)| := abs_add_le _ _
          _ = |a| * |(w₁.re : ℝ) - x₀| + |b| * |(w₁.im : ℝ) - y₀| := by rw [abs_mul, abs_mul]
          _ ≤ |b| * ((L_sq : ℝ) / 2) + |b| * ((L_sq : ℝ) / 2) := by gcongr
          _ = |b| * (L_sq : ℝ) := by ring
      have hdiff2 : |(a * (w₂.re : ℝ) + b * (w₂.im : ℝ)) - (a * x₀ + b * y₀)| ≤ |b| * (L_sq : ℝ) := by
        calc |(a * (w₂.re : ℝ) + b * (w₂.im : ℝ)) - (a * x₀ + b * y₀)|
            = |a * ((w₂.re : ℝ) - x₀) + b * ((w₂.im : ℝ) - y₀)| := by ring_nf
          _ ≤ |a * ((w₂.re : ℝ) - x₀)| + |b * ((w₂.im : ℝ) - y₀)| := abs_add_le _ _
          _ = |a| * |(w₂.re : ℝ) - x₀| + |b| * |(w₂.im : ℝ) - y₀| := by rw [abs_mul, abs_mul]
          _ ≤ |b| * ((L_sq : ℝ) / 2) + |b| * ((L_sq : ℝ) / 2) := by gcongr
          _ = |b| * (L_sq : ℝ) := by ring
      have hC_close : |(a * x₀ + b * y₀) - C| ≤ |b| * (L_sq : ℝ) := by
        rcases abs_le.mp hdiff1 with ⟨_, hu1⟩
        rcases abs_le.mp hdiff2 with ⟨hl2, _⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hbne : b ≠ 0 := abs_pos.mp hb_pos
      have hsub_eq : ((iy : ℝ) - t) = ((a * x₀ + b * y₀) - C) / (b * (L_sq : ℝ)) := by
        dsimp only [t, x₀, y₀]; field_simp [hbne, hLsq_pos.ne']; ring
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos hLsq_pos, div_le_one (mul_pos hb_pos hLsq_pos)]
      exact hC_close
    have hsum : ((Finset.range N ×ˢ Finset.range N).filter fun p =>
          (∃ w ∈ gridSquare L L_sq p.1 p.2, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq p.1 p.2, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card =
        ∑ ix ∈ Finset.range N, ((Finset.range N).filter fun iy =>
          (∃ w ∈ gridSquare L L_sq ix iy, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq ix iy, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card := by
      simp_rw [Finset.card_filter, Finset.sum_product]
    rw [hsum]
    calc _ ≤ ∑ _ix ∈ Finset.range N, 3 := Finset.sum_le_sum hcard_fiber
      _ = 3 * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  · have hba : |b| ≤ |a| := le_of_not_ge hab
    have ha_pos : 0 < |a| := by
      rcases hne with ha | hb
      · exact abs_pos.mpr ha
      · exact lt_of_lt_of_le (abs_pos.mpr hb) hba
    have hcard_fiber : ∀ iy ∈ Finset.range N,
        ((Finset.range N).filter fun ix =>
          (∃ w ∈ gridSquare L L_sq ix iy, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq ix iy, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card ≤ 3 := by
      intro iy _
      set t : ℝ := (C - b * (-(L : ℝ) + ((iy : ℝ) + 1 / 2) * (L_sq : ℝ)) + a * (L : ℝ)) / (a * (L_sq : ℝ)) - 1 / 2
      refine le_trans (Finset.card_le_card ?_) (hfiber_3 t)
      intro ix hix
      rcases Finset.mem_filter.mp hix with ⟨hix_r, ⟨w₁, hw₁, hle₁⟩, ⟨w₂, hw₂, hge₂⟩⟩
      refine Finset.mem_filter.mpr ⟨hix_r, ?_⟩
      obtain ⟨hx1, hy1⟩ := hcoord ix iy w₁ hw₁
      obtain ⟨hx2, hy2⟩ := hcoord ix iy w₂ hw₂
      set x₀ := -(L : ℝ) + ((ix : ℝ) + 1 / 2) * (L_sq : ℝ)
      set y₀ := -(L : ℝ) + ((iy : ℝ) + 1 / 2) * (L_sq : ℝ)
      have hdx1 : |(w₁.re : ℝ) - x₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hdy1 : |(w₁.im : ℝ) - y₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hdx2 : |(w₂.re : ℝ) - x₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hdy2 : |(w₂.im : ℝ) - y₀| ≤ (L_sq : ℝ) / 2 := abs_le.mpr ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
      have hdiff1 : |(a * (w₁.re : ℝ) + b * (w₁.im : ℝ)) - (a * x₀ + b * y₀)| ≤ |a| * (L_sq : ℝ) := by
        calc |(a * (w₁.re : ℝ) + b * (w₁.im : ℝ)) - (a * x₀ + b * y₀)|
            = |a * ((w₁.re : ℝ) - x₀) + b * ((w₁.im : ℝ) - y₀)| := by ring_nf
          _ ≤ |a * ((w₁.re : ℝ) - x₀)| + |b * ((w₁.im : ℝ) - y₀)| := abs_add_le _ _
          _ = |a| * |(w₁.re : ℝ) - x₀| + |b| * |(w₁.im : ℝ) - y₀| := by rw [abs_mul, abs_mul]
          _ ≤ |a| * ((L_sq : ℝ) / 2) + |a| * ((L_sq : ℝ) / 2) := by gcongr
          _ = |a| * (L_sq : ℝ) := by ring
      have hdiff2 : |(a * (w₂.re : ℝ) + b * (w₂.im : ℝ)) - (a * x₀ + b * y₀)| ≤ |a| * (L_sq : ℝ) := by
        calc |(a * (w₂.re : ℝ) + b * (w₂.im : ℝ)) - (a * x₀ + b * y₀)|
            = |a * ((w₂.re : ℝ) - x₀) + b * ((w₂.im : ℝ) - y₀)| := by ring_nf
          _ ≤ |a * ((w₂.re : ℝ) - x₀)| + |b * ((w₂.im : ℝ) - y₀)| := abs_add_le _ _
          _ = |a| * |(w₂.re : ℝ) - x₀| + |b| * |(w₂.im : ℝ) - y₀| := by rw [abs_mul, abs_mul]
          _ ≤ |a| * ((L_sq : ℝ) / 2) + |a| * ((L_sq : ℝ) / 2) := by gcongr
          _ = |a| * (L_sq : ℝ) := by ring
      have hC_close : |(a * x₀ + b * y₀) - C| ≤ |a| * (L_sq : ℝ) := by
        rcases abs_le.mp hdiff1 with ⟨_, hu1⟩
        rcases abs_le.mp hdiff2 with ⟨hl2, _⟩
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hane : a ≠ 0 := abs_pos.mp ha_pos
      have hsub_eq : ((ix : ℝ) - t) = ((a * x₀ + b * y₀) - C) / (a * (L_sq : ℝ)) := by
        dsimp only [t, x₀, y₀]; field_simp [hane, hLsq_pos.ne']; ring
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos hLsq_pos, div_le_one (mul_pos ha_pos hLsq_pos)]
      exact hC_close
    have hsum : ((Finset.range N ×ˢ Finset.range N).filter fun p =>
          (∃ w ∈ gridSquare L L_sq p.1 p.2, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq p.1 p.2, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card =
        ∑ iy ∈ Finset.range N, ((Finset.range N).filter fun ix =>
          (∃ w ∈ gridSquare L L_sq ix iy, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
          (∃ w ∈ gridSquare L L_sq ix iy, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))).card := by
      simp_rw [Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    calc _ ≤ ∑ _iy ∈ Finset.range N, 3 := Finset.sum_le_sum hcard_fiber
      _ = 3 * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private lemma real_sqrt_sq_add_sq_lip {x₁ y₁ x₂ y₂ d : ℝ}
    (hx : |x₁ - x₂| ≤ d / 2) (hy : |y₁ - y₂| ≤ d / 2) (hd : 0 ≤ d) :
    |Real.sqrt (x₁ ^ 2 + y₁ ^ 2) - Real.sqrt (x₂ ^ 2 + y₂ ^ 2)| ≤ d := by
  have hstep : ∀ a₁ b₁ a₂ b₂ : ℝ, |a₁ - a₂| ≤ d / 2 → |b₁ - b₂| ≤ d / 2 →
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≤ Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + d := by
    intro a₁ b₁ a₂ b₂ ha hb
    rw [Real.sqrt_le_left (by positivity)]
    have hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 ≤ d ^ 2 := by
      have h1 : (a₁ - a₂) ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq' (abs_le.mp ha).1 (abs_le.mp ha).2
      have h2 : (b₁ - b₂) ^ 2 ≤ (d / 2) ^ 2 := sq_le_sq' (abs_le.mp hb).1 (abs_le.mp hb).2
      nlinarith
    have hcs : ((a₁ - a₂) * a₂ + (b₁ - b₂) * b₂) ≤ d * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
      have hcs2 : ((a₁ - a₂) * a₂ + (b₁ - b₂) * b₂) ^ 2 ≤
          ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg ((a₁ - a₂) * b₂ - (b₁ - b₂) * a₂)]
      have hcs3 : ((a₁ - a₂) * a₂ + (b₁ - b₂) * b₂) ^ 2 ≤ (d * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact hcs2.trans (mul_le_mul_of_nonneg_right hsq (by positivity))
      nlinarith [sq_nonneg (((a₁ - a₂) * a₂ + (b₁ - b₂) * b₂) - d * Real.sqrt (a₂ ^ 2 + b₂ ^ 2)),
        mul_nonneg hd (Real.sqrt_nonneg (a₂ ^ 2 + b₂ ^ 2))]
    rw [add_sq, Real.sq_sqrt (by positivity)]
    have hexp : a₁ ^ 2 + b₁ ^ 2 = (a₂ ^ 2 + b₂ ^ 2) + 2 * ((a₁ - a₂) * a₂ + (b₁ - b₂) * b₂) +
        ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by ring
    nlinarith
  exact abs_le.mpr ⟨by linarith [hstep x₂ y₂ x₁ y₁ (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])],
    by linarith [hstep x₁ y₁ x₂ y₂ hx hy]⟩

private lemma real_circle_span_lt_three {x c y₁ y₂ d : ℝ} (hd : 0 < d)
    (hy1 : |x| ≤ y₁) (hy2 : |x| ≤ y₂)
    (hc1 : |Real.sqrt (x ^ 2 + y₁ ^ 2) - c| ≤ d)
    (hc2 : |Real.sqrt (x ^ 2 + y₂ ^ 2) - c| ≤ d) :
    |y₁ - y₂| < 3 * d := by
  have hdiff : |Real.sqrt (x ^ 2 + y₁ ^ 2) - Real.sqrt (x ^ 2 + y₂ ^ 2)| ≤ 2 * d := by
    rcases abs_le.mp hc1 with ⟨l1, u1⟩; rcases abs_le.mp hc2 with ⟨l2, u2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy1_nn : 0 ≤ y₁ := (abs_nonneg x).trans hy1
  have hy2_nn : 0 ≤ y₂ := (abs_nonneg x).trans hy2
  by_cases h0 : y₁ = y₂
  · subst h0; simp; positivity
  · have hy_sum_pos : 0 < y₁ + y₂ := by
      rcases lt_or_eq_of_le hy1_nn with h | h
      · linarith
      · rcases lt_or_eq_of_le hy2_nn with h2 | h2
        · linarith
        · exact absurd (by linarith) h0
    have hsqrt_le : Real.sqrt (x ^ 2 + y₁ ^ 2) ≤ Real.sqrt 2 * y₁ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      have : x ^ 2 ≤ y₁ ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      nlinarith
    have hsqrt_le2 : Real.sqrt (x ^ 2 + y₂ ^ 2) ≤ Real.sqrt 2 * y₂ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      have : x ^ 2 ≤ y₂ ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      nlinarith
    have hsum_pos : 0 < Real.sqrt (x ^ 2 + y₁ ^ 2) + Real.sqrt (x ^ 2 + y₂ ^ 2) := by
      have hpos : 0 < y₁ ∨ 0 < y₂ := by
        rcases lt_or_eq_of_le hy1_nn with h | h
        · exact Or.inl h
        · rcases lt_or_eq_of_le hy2_nn with h2 | h2
          · exact Or.inr h2
          · exact absurd (by linarith) h0
      rcases hpos with h | h
      · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by nlinarith)) (Real.sqrt_nonneg _)
      · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by nlinarith))
    have hsq_diff : |y₁ ^ 2 - y₂ ^ 2| =
        |Real.sqrt (x ^ 2 + y₁ ^ 2) - Real.sqrt (x ^ 2 + y₂ ^ 2)| *
        (Real.sqrt (x ^ 2 + y₁ ^ 2) + Real.sqrt (x ^ 2 + y₂ ^ 2)) := by
      rw [← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      have h1 := Real.sq_sqrt (show 0 ≤ x ^ 2 + y₁ ^ 2 by positivity)
      have h2 := Real.sq_sqrt (show 0 ≤ x ^ 2 + y₂ ^ 2 by positivity)
      nlinarith
    have hfac : |y₁ - y₂| * (y₁ + y₂) = |y₁ ^ 2 - y₂ ^ 2| := by
      rw [← abs_of_nonneg (add_nonneg hy1_nn hy2_nn), ← abs_mul]; congr 1; ring
    have hsq2_lt : 2 * Real.sqrt 2 < 3 := by
      have : (2 * Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hineq : |y₁ - y₂| * (y₁ + y₂) < 3 * d * (y₁ + y₂) := by
      rw [hfac, hsq_diff]
      calc _ ≤ (2 * d) * (Real.sqrt 2 * y₁ + Real.sqrt 2 * y₂) :=
            mul_le_mul hdiff (by linarith) hsum_pos.le (by positivity)
        _ = (2 * Real.sqrt 2) * d * (y₁ + y₂) := by ring
        _ < 3 * d * (y₁ + y₂) := by nlinarith [mul_pos hd hy_sum_pos]
    exact lt_of_mul_lt_mul_right hineq hy_sum_pos.le

/-- Helper: number of grid squares `(ix, iy) ∈ [0, N)²` crossing the circle `w.norm = R`
is at most `12 * N`. -/
lemma card_gridSquares_crossing_circle {L L_sq : ℕ} (hLsq : 1 ≤ L_sq) (R : ℤ) :
    let N := gridCount L L_sq
    ((Finset.range N ×ˢ Finset.range N).filter fun p =>
      (∃ w ∈ gridSquare L L_sq p.1 p.2, w.norm ≤ R) ∧
      (∃ w ∈ gridSquare L L_sq p.1 p.2, R < w.norm)).card ≤ 12 * N := by
  dsimp only
  set N := gridCount L L_sq
  set S_all := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    (∃ w ∈ gridSquare L L_sq p.1 p.2, w.norm ≤ R) ∧
    (∃ w ∈ gridSquare L L_sq p.1 p.2, R < w.norm)
  let xMid : ℕ → ℝ := fun ix => -(L : ℝ) + ((ix : ℝ) + 1 / 2) * (L_sq : ℝ)
  have hLsq_pos : (0 : ℝ) < (L_sq : ℝ) := by exact_mod_cast hLsq
  have hcoord : ∀ (ix iy : ℕ) (w : GaussianInt), w ∈ gridSquare L L_sq ix iy →
      |(w.re : ℝ) - xMid ix| ≤ (L_sq : ℝ) / 2 ∧ |(w.im : ℝ) - xMid iy| ≤ (L_sq : ℝ) / 2 := by
    intro ix iy w hw
    unfold gridSquare gridOrigin at hw
    rcases Finset.mem_image.mp hw with ⟨⟨px, py⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hpx, hpy⟩
    have hpxR : (0 : ℝ) ≤ (px : ℝ) ∧ (px : ℝ) ≤ (L_sq : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_range.mp hpx).le⟩
    have hpyR : (0 : ℝ) ≤ (py : ℝ) ∧ (py : ℝ) ≤ (L_sq : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_range.mp hpy).le⟩
    dsimp only [xMid]; push_cast
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hmid_close : ∀ p ∈ S_all, |Real.sqrt (xMid p.1 ^ 2 + xMid p.2 ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, ⟨w₁, hw₁, hle₁⟩, ⟨w₂, hw₂, hge₂⟩⟩
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := by
      have h0 : (0 : ℤ) ≤ w₁.norm := by rw [gnorm_eq]; positivity
      exact_mod_cast h0.trans hle₁
    rw [max_eq_right hRnn]
    obtain ⟨hx1, hy1⟩ := hcoord p.1 p.2 w₁ hw₁
    obtain ⟨hx2, hy2⟩ := hcoord p.1 p.2 w₂ hw₂
    have ht1 := real_sqrt_sq_add_sq_lip hx1 hy1 hLsq_pos.le
    have ht2 := real_sqrt_sq_add_sq_lip hx2 hy2 hLsq_pos.le
    have hw1_le : Real.sqrt ((w₁.re : ℝ) ^ 2 + (w₁.im : ℝ) ^ 2) ≤ Real.sqrt (R : ℝ) := by
      apply Real.sqrt_le_sqrt; rw [gnorm_eq] at hle₁; exact_mod_cast hle₁
    have hw2_ge : Real.sqrt (R : ℝ) ≤ Real.sqrt ((w₂.re : ℝ) ^ 2 + (w₂.im : ℝ) ^ 2) := by
      apply Real.sqrt_le_sqrt; rw [gnorm_eq] at hge₂; exact_mod_cast hge₂.le
    rcases abs_le.mp ht1 with ⟨_, hu1⟩
    rcases abs_le.mp ht2 with ⟨hl2, _⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiam3 : ∀ (s : Finset ℕ), (∀ a ∈ s, ∀ b ∈ s, (a : ℤ) - (b : ℤ) < 3) → s.card ≤ 3 := by
    intro s hs
    by_cases hne : s.Nonempty
    · set m := s.min' hne
      have hm_mem : m ∈ s := Finset.min'_mem s hne
      have hsub : s ⊆ Finset.Icc m (m + 2) := by
        intro a ha
        have h1 : m ≤ a := Finset.min'_le s a ha
        have h2 : (a : ℤ) - (m : ℤ) < 3 := hs a ha m hm_mem
        exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  set S_y_pos := S_all.filter fun p => |xMid p.1| ≤ xMid p.2
  set S_y_neg := S_all.filter fun p => |xMid p.1| ≤ -xMid p.2
  set S_x_pos := S_all.filter fun p => |xMid p.2| ≤ xMid p.1
  set S_x_neg := S_all.filter fun p => |xMid p.2| ≤ -xMid p.1
  have hcover : S_all ⊆ S_y_pos ∪ S_y_neg ∪ S_x_pos ∪ S_x_neg := by
    intro p hp
    simp only [Finset.mem_union, S_y_pos, S_y_neg, S_x_pos, S_x_neg, Finset.mem_filter]
    by_cases h : |xMid p.1| ≤ |xMid p.2|
    · rcases le_total 0 (xMid p.2) with h2 | h2
      · rw [abs_of_nonneg h2] at h; exact Or.inl (Or.inl (Or.inl ⟨hp, h⟩))
      · rw [abs_of_nonpos h2] at h; exact Or.inl (Or.inl (Or.inr ⟨hp, h⟩))
    · have h' : |xMid p.2| ≤ |xMid p.1| := le_of_not_ge h
      rcases le_total 0 (xMid p.1) with h1 | h1
      · rw [abs_of_nonneg h1] at h'; exact Or.inl (Or.inr ⟨hp, h'⟩)
      · rw [abs_of_nonpos h1] at h'; exact Or.inr ⟨hp, h'⟩
  have hcard_quad : ∀ (Q : Finset (ℕ × ℕ)), Q ⊆ Finset.range N ×ˢ Finset.range N →
      (∀ ix ∈ Finset.range N, ((Finset.range N).filter fun iy => (ix, iy) ∈ Q).card ≤ 3) →
      Q.card ≤ 3 * N := by
    intro Q hQsub hQfib
    have hfilt : (Finset.range N ×ˢ Finset.range N).filter (fun p => p ∈ Q) = Q := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hQsub h
    have hsum : Q.card = ∑ ix ∈ Finset.range N, ((Finset.range N).filter fun iy => (ix, iy) ∈ Q).card := by
      conv_lhs => rw [← hfilt]
      rw [Finset.card_filter, Finset.sum_product]
      simp_rw [Finset.card_filter]
    rw [hsum]
    calc _ ≤ ∑ _ix ∈ Finset.range N, 3 := Finset.sum_le_sum hQfib
      _ = 3 * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hcard_quad_swap : ∀ (Q : Finset (ℕ × ℕ)), Q ⊆ Finset.range N ×ˢ Finset.range N →
      (∀ iy ∈ Finset.range N, ((Finset.range N).filter fun ix => (ix, iy) ∈ Q).card ≤ 3) →
      Q.card ≤ 3 * N := by
    intro Q hQsub hQfib
    have hfilt : (Finset.range N ×ˢ Finset.range N).filter (fun p => p ∈ Q) = Q := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hQsub h
    have hsum : Q.card = ∑ iy ∈ Finset.range N, ((Finset.range N).filter fun ix => (ix, iy) ∈ Q).card := by
      conv_lhs => rw [← hfilt]
      rw [Finset.card_filter, Finset.sum_product_right]
      simp_rw [Finset.card_filter]
    rw [hsum]
    calc _ ≤ ∑ _iy ∈ Finset.range N, 3 := Finset.sum_le_sum hQfib
      _ = 3 * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have hcard_yp : S_y_pos.card ≤ 3 * N :=
    hcard_quad S_y_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun ix _ =>
      hdiam3 _ fun iy₁ h1 iy₂ h2 => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).2 with ⟨hp1, hy1⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h2).2 with ⟨hp2, hy2⟩
        have hlt := real_circle_span_lt_three hLsq_pos hy1 hy2 (hmid_close _ hp1) (hmid_close _ hp2)
        have hsub : xMid iy₁ - xMid iy₂ = ((iy₁ : ℝ) - (iy₂ : ℝ)) * (L_sq : ℝ) := by dsimp only [xMid]; ring
        rw [hsub, abs_mul, abs_of_pos hLsq_pos] at hlt
        have hltR : |(iy₁ : ℝ) - (iy₂ : ℝ)| < 3 := lt_of_mul_lt_mul_right hlt hLsq_pos.le
        have hltZ : ((iy₁ : ℤ) - (iy₂ : ℤ) : ℝ) < 3 := lt_of_le_of_lt (le_abs_self _) (by simpa using hltR)
        exact_mod_cast hltZ
  have hcard_yn : S_y_neg.card ≤ 3 * N :=
    hcard_quad S_y_neg (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun ix _ =>
      hdiam3 _ fun iy₁ h1 iy₂ h2 => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).2 with ⟨hp1, hy1⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h2).2 with ⟨hp2, hy2⟩
        have hc1 : |Real.sqrt (xMid ix ^ 2 + (-xMid iy₁) ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [neg_sq] using hmid_close _ hp1
        have hc2 : |Real.sqrt (xMid ix ^ 2 + (-xMid iy₂) ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [neg_sq] using hmid_close _ hp2
        have hlt := real_circle_span_lt_three hLsq_pos hy1 hy2 hc1 hc2
        have hsub : -xMid iy₁ - -xMid iy₂ = ((iy₂ : ℝ) - (iy₁ : ℝ)) * (L_sq : ℝ) := by dsimp only [xMid]; ring
        rw [hsub, abs_mul, abs_of_pos hLsq_pos, abs_sub_comm] at hlt
        have hltR : |(iy₁ : ℝ) - (iy₂ : ℝ)| < 3 := lt_of_mul_lt_mul_right hlt hLsq_pos.le
        have hltZ : ((iy₁ : ℤ) - (iy₂ : ℤ) : ℝ) < 3 := lt_of_le_of_lt (le_abs_self _) (by simpa using hltR)
        exact_mod_cast hltZ
  have hcard_xp : S_x_pos.card ≤ 3 * N :=
    hcard_quad_swap S_x_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun iy _ =>
      hdiam3 _ fun ix₁ h1 ix₂ h2 => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).2 with ⟨hp1, hx1⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h2).2 with ⟨hp2, hx2⟩
        have hc1 : |Real.sqrt (xMid iy ^ 2 + xMid ix₁ ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [add_comm] using hmid_close _ hp1
        have hc2 : |Real.sqrt (xMid iy ^ 2 + xMid ix₂ ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [add_comm] using hmid_close _ hp2
        have hlt := real_circle_span_lt_three hLsq_pos hx1 hx2 hc1 hc2
        have hsub : xMid ix₁ - xMid ix₂ = ((ix₁ : ℝ) - (ix₂ : ℝ)) * (L_sq : ℝ) := by dsimp only [xMid]; ring
        rw [hsub, abs_mul, abs_of_pos hLsq_pos] at hlt
        have hltR : |(ix₁ : ℝ) - (ix₂ : ℝ)| < 3 := lt_of_mul_lt_mul_right hlt hLsq_pos.le
        have hltZ : ((ix₁ : ℤ) - (ix₂ : ℤ) : ℝ) < 3 := lt_of_le_of_lt (le_abs_self _) (by simpa using hltR)
        exact_mod_cast hltZ
  have hcard_xn : S_x_neg.card ≤ 3 * N :=
    hcard_quad_swap S_x_neg (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1) fun iy _ =>
      hdiam3 _ fun ix₁ h1 ix₂ h2 => by
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h1).2 with ⟨hp1, hx1⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp h2).2 with ⟨hp2, hx2⟩
        have hc1 : |Real.sqrt (xMid iy ^ 2 + (-xMid ix₁) ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [neg_sq, add_comm] using hmid_close _ hp1
        have hc2 : |Real.sqrt (xMid iy ^ 2 + (-xMid ix₂) ^ 2) - Real.sqrt (max 0 (R : ℝ))| ≤ (L_sq : ℝ) := by
          simpa [neg_sq, add_comm] using hmid_close _ hp2
        have hlt := real_circle_span_lt_three hLsq_pos hx1 hx2 hc1 hc2
        have hsub : -xMid ix₁ - -xMid ix₂ = ((ix₂ : ℝ) - (ix₁ : ℝ)) * (L_sq : ℝ) := by dsimp only [xMid]; ring
        rw [hsub, abs_mul, abs_of_pos hLsq_pos, abs_sub_comm] at hlt
        have hltR : |(ix₁ : ℝ) - (ix₂ : ℝ)| < 3 := lt_of_mul_lt_mul_right hlt hLsq_pos.le
        have hltZ : ((ix₁ : ℤ) - (ix₂ : ℤ) : ℝ) < 3 := lt_of_le_of_lt (le_abs_self _) (by simpa using hltR)
        exact_mod_cast hltZ
  calc S_all.card ≤ (S_y_pos ∪ S_y_neg ∪ S_x_pos ∪ S_x_neg).card := Finset.card_le_card hcover
    _ ≤ S_y_pos.card + S_y_neg.card + S_x_pos.card + S_x_neg.card := by
        have h1 := Finset.card_union_le (S_y_pos ∪ S_y_neg ∪ S_x_pos) S_x_neg
        have h2 := Finset.card_union_le (S_y_pos ∪ S_y_neg) S_x_pos
        have h3 := Finset.card_union_le S_y_pos S_y_neg
        omega
    _ ≤ 12 * N := by omega

/-- A grid square `(ix, iy)` is **interior** for `(X, z₀, H, M, z)` if `boxDensityF X z₀ H w z`,
membership in `M < w.norm ≤ 2 * M`, and the quadrant signs `(0 < w.re, 0 < w.im)` are ALL constant
across `w ∈ gridSquare L L_sq ix iy`. -/
def isInteriorGridSquare (X z₀ H M L L_sq : ℕ) (z : ℝ × ℝ) (ix iy : ℕ) : Prop :=
  ∀ w₁ ∈ gridSquare L L_sq ix iy, ∀ w₂ ∈ gridSquare L L_sq ix iy,
    boxDensityF X z₀ H w₁ z = boxDensityF X z₀ H w₂ z ∧
    ((M : ℤ) < w₁.norm ↔ (M : ℤ) < w₂.norm) ∧
    (w₁.norm ≤ (2 * M : ℤ) ↔ w₂.norm ≤ (2 * M : ℤ)) ∧
    (0 < w₁.re ↔ 0 < w₂.re) ∧
    (0 < w₁.im ↔ 0 < w₂.im)

/-- **Master Boundary Square Count**: for ANY `z ≠ (0, 0)`, the number of non-interior grid squares
in `[0, gridCount L L_sq)²` is at most `(6 * H + 36) * gridCount L L_sq`. -/
theorem card_boundaryGridSquares_le {X z₀ H M L L_sq : ℕ} (hLsq : 1 ≤ L_sq)
    {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ z.2 ≠ 0) :
    let N := gridCount L L_sq
    ((Finset.range N ×ˢ Finset.range N).filter
      (fun p => ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2)).card ≤
      (6 * H + 36) * N := by
  dsimp only
  set N := gridCount L L_sq
  let lineCross : ℝ → ℝ → ℝ → Finset (ℕ × ℕ) := fun a b C =>
    (Finset.range N ×ˢ Finset.range N).filter fun p =>
      (∃ w ∈ gridSquare L L_sq p.1 p.2, a * (w.re : ℝ) + b * (w.im : ℝ) ≤ C) ∧
      (∃ w ∈ gridSquare L L_sq p.1 p.2, C ≤ a * (w.re : ℝ) + b * (w.im : ℝ))
  let circCross : ℤ → Finset (ℕ × ℕ) := fun R =>
    (Finset.range N ×ˢ Finset.range N).filter fun p =>
      (∃ w ∈ gridSquare L L_sq p.1 p.2, w.norm ≤ R) ∧
      (∃ w ∈ gridSquare L L_sq p.1 p.2, R < w.norm)
  set B_re := lineCross z.1 (-z.2) 2 ∪ lineCross z.1 (-z.2) (2 * (boxK X : ℝ))
  set B_imL := (Finset.range H).biUnion fun j => lineCross z.2 z.1 ((subLeft X H j : ℝ) ^ 2)
  set B_imR := (Finset.range H).biUnion fun j => lineCross z.2 z.1 ((subRight X H j : ℝ) ^ 2)
  set B_circ := circCross (M : ℤ) ∪ circCross (2 * M : ℤ)
  set B_axes := lineCross 1 0 0 ∪ lineCross 0 1 0
  have hsub : ((Finset.range N ×ˢ Finset.range N).filter
      (fun p => ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2)) ⊆
      B_re ∪ B_imL ∪ B_imR ∪ B_circ ∪ B_axes := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_box, hnot⟩
    unfold isInteriorGridSquare at hnot
    push Not at hnot
    rcases hnot with ⟨w₁, hw₁, w₂, hw₂, hfail⟩
    simp only [Finset.mem_union]
    by_cases hre_dif : ((2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ)) ≠
        ((2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ))
    · left; left; left; left
      have hre_eq : ∀ w : GaussianInt, z.1 * (w.re : ℝ) + (-z.2) * (w.im : ℝ) = reProdR w z := fun w => by
        unfold reProdR; ring
      by_cases hlow : ((2 : ℝ) ≤ reProdR w₁ z) ≠ ((2 : ℝ) ≤ reProdR w₂ z)
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
        · by_cases h1 : (2 : ℝ) ≤ reProdR w₁ z
          · have h2 : ¬ (2 : ℝ) ≤ reProdR w₂ z := fun hc => hlow (propext ⟨fun _ => hc, fun _ => h1⟩)
            exact ⟨w₂, hw₂, by rw [hre_eq]; linarith⟩
          · exact ⟨w₁, hw₁, by rw [hre_eq]; linarith⟩
        · by_cases h1 : (2 : ℝ) ≤ reProdR w₁ z
          · exact ⟨w₁, hw₁, by rw [hre_eq]; linarith⟩
          · have h2 : (2 : ℝ) ≤ reProdR w₂ z := by
              by_contra hc; exact hlow (propext ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩)
            exact ⟨w₂, hw₂, by rw [hre_eq]; linarith⟩
      · apply Finset.mem_union_right
        have hhi : (reProdR w₁ z ≤ 2 * (boxK X : ℝ)) ≠ (reProdR w₂ z ≤ 2 * (boxK X : ℝ)) := by
          intro heq; apply hre_dif
          have hl : ((2 : ℝ) ≤ reProdR w₁ z) = ((2 : ℝ) ≤ reProdR w₂ z) := not_ne_iff.mp hlow
          rw [hl, heq]
        refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
        · by_cases h1 : reProdR w₁ z ≤ 2 * (boxK X : ℝ)
          · exact ⟨w₁, hw₁, by rw [hre_eq]; linarith⟩
          · have h2 : reProdR w₂ z ≤ 2 * (boxK X : ℝ) := by
              by_contra hc; exact hhi (propext ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩)
            exact ⟨w₂, hw₂, by rw [hre_eq]; linarith⟩
        · by_cases h1 : reProdR w₁ z ≤ 2 * (boxK X : ℝ)
          · have h2 : ¬ reProdR w₂ z ≤ 2 * (boxK X : ℝ) := fun hc => hhi (propext ⟨fun _ => hc, fun _ => h1⟩)
            exact ⟨w₂, hw₂, by rw [hre_eq]; linarith⟩
          · exact ⟨w₁, hw₁, by rw [hre_eq]; linarith⟩
    by_cases him_dif : ∃ j ∈ Finset.range H,
        ((subLeft X H j : ℝ) ^ 2 < imProdR w₁ z ∧ imProdR w₁ z ≤ (subRight X H j : ℝ) ^ 2) ≠
        ((subLeft X H j : ℝ) ^ 2 < imProdR w₂ z ∧ imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2)
    · rcases him_dif with ⟨j, hj, hjd⟩
      have him_eq : ∀ w : GaussianInt, z.2 * (w.re : ℝ) + z.1 * (w.im : ℝ) = imProdR w z := fun w => by
        unfold imProdR; ring
      by_cases hL : ((subLeft X H j : ℝ) ^ 2 < imProdR w₁ z) ≠ ((subLeft X H j : ℝ) ^ 2 < imProdR w₂ z)
      · left; left; left; right
        refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩⟩
        · by_cases h1 : (subLeft X H j : ℝ) ^ 2 < imProdR w₁ z
          · have h2 : ¬ (subLeft X H j : ℝ) ^ 2 < imProdR w₂ z := fun hc => hL (propext ⟨fun _ => hc, fun _ => h1⟩)
            exact ⟨w₂, hw₂, by rw [him_eq]; linarith⟩
          · exact ⟨w₁, hw₁, by rw [him_eq]; linarith⟩
        · by_cases h1 : (subLeft X H j : ℝ) ^ 2 < imProdR w₁ z
          · exact ⟨w₁, hw₁, by rw [him_eq]; linarith⟩
          · have h2 : (subLeft X H j : ℝ) ^ 2 < imProdR w₂ z := by
              by_contra hc; exact hL (propext ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩)
            exact ⟨w₂, hw₂, by rw [him_eq]; linarith⟩
      · left; left; right
        have hR : (imProdR w₁ z ≤ (subRight X H j : ℝ) ^ 2) ≠ (imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2) := by
          intro heq; apply hjd
          have hl := not_ne_iff.mp hL; rw [hl, heq]
        refine Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩⟩
        · by_cases h1 : imProdR w₁ z ≤ (subRight X H j : ℝ) ^ 2
          · exact ⟨w₁, hw₁, by rw [him_eq]; linarith⟩
          · have h2 : imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2 := by
              by_contra hc; exact hR (propext ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩)
            exact ⟨w₂, hw₂, by rw [him_eq]; linarith⟩
        · by_cases h1 : imProdR w₁ z ≤ (subRight X H j : ℝ) ^ 2
          · have h2 : ¬ imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2 := fun hc => hR (propext ⟨fun _ => hc, fun _ => h1⟩)
            exact ⟨w₂, hw₂, by rw [him_eq]; linarith⟩
          · exact ⟨w₁, hw₁, by rw [him_eq]; linarith⟩
    have hdens_eq : boxDensityF X z₀ H w₁ z = boxDensityF X z₀ H w₂ z := by
      have hre_eq : ((2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ)) =
          ((2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ)) := not_ne_iff.mp hre_dif
      push Not at him_dif
      unfold boxDensityF
      by_cases hc : (2 : ℝ) ≤ reProdR w₁ z ∧ reProdR w₁ z ≤ 2 * (boxK X : ℝ)
      · have hc2 : (2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ) := hre_eq ▸ hc
        rw [ite_eq_left hc, ite_eq_left hc2]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjeq := him_dif j hj
        by_cases h1 : (subLeft X H j : ℝ) ^ 2 < imProdR w₁ z ∧ imProdR w₁ z ≤ (subRight X H j : ℝ) ^ 2
        · have h2 : (subLeft X H j : ℝ) ^ 2 < imProdR w₂ z ∧ imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2 := hjeq ▸ h1
          rw [ite_eq_left h1, ite_eq_left h2]
        · have h2 : ¬ ((subLeft X H j : ℝ) ^ 2 < imProdR w₂ z ∧ imProdR w₂ z ≤ (subRight X H j : ℝ) ^ 2) := hjeq ▸ h1
          rw [ite_eq_right h1, ite_eq_right h2]
      · have hc2 : ¬ ((2 : ℝ) ≤ reProdR w₂ z ∧ reProdR w₂ z ≤ 2 * (boxK X : ℝ)) := hre_eq ▸ hc
        rw [ite_eq_right hc, ite_eq_right hc2]
    have hrest := hfail hdens_eq
    by_cases hM1 : ¬ ((M : ℤ) < w₁.norm ↔ (M : ℤ) < w₂.norm)
    · left; right; apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
      · by_cases h1 : (M : ℤ) < w₁.norm
        · have h2 : ¬ (M : ℤ) < w₂.norm := fun hc => hM1 ⟨fun _ => hc, fun _ => h1⟩
          exact ⟨w₂, hw₂, by omega⟩
        · exact ⟨w₁, hw₁, by omega⟩
      · by_cases h1 : (M : ℤ) < w₁.norm
        · exact ⟨w₁, hw₁, h1⟩
        · have h2 : (M : ℤ) < w₂.norm := by by_contra hc; exact hM1 ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩
          exact ⟨w₂, hw₂, h2⟩
    have hM1' : (M : ℤ) < w₁.norm ↔ (M : ℤ) < w₂.norm := not_not.mp hM1
    have hrest2 := hrest hM1'
    by_cases hM2 : ¬ (w₁.norm ≤ (2 * M : ℤ) ↔ w₂.norm ≤ (2 * M : ℤ))
    · left; right; apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
      · by_cases h1 : w₁.norm ≤ (2 * M : ℤ)
        · exact ⟨w₁, hw₁, h1⟩
        · have h2 : w₂.norm ≤ (2 * M : ℤ) := by by_contra hc; exact hM2 ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩
          exact ⟨w₂, hw₂, h2⟩
      · by_cases h1 : w₁.norm ≤ (2 * M : ℤ)
        · have h2 : ¬ w₂.norm ≤ (2 * M : ℤ) := fun hc => hM2 ⟨fun _ => hc, fun _ => h1⟩
          exact ⟨w₂, hw₂, by omega⟩
        · exact ⟨w₁, hw₁, by omega⟩
    have hM2' : w₁.norm ≤ (2 * M : ℤ) ↔ w₂.norm ≤ (2 * M : ℤ) := not_not.mp hM2
    have hrest3 := hrest2 hM2'
    by_cases hre0 : ¬ (0 < w₁.re ↔ 0 < w₂.re)
    · right; apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
      · by_cases h1 : 0 < w₁.re
        · have h2 : ¬ 0 < w₂.re := fun hc => hre0 ⟨fun _ => hc, fun _ => h1⟩
          refine ⟨w₂, hw₂, ?_⟩
          have hle : (w₂.re : ℝ) ≤ 0 := by exact_mod_cast (by omega : w₂.re ≤ 0)
          linarith
        · refine ⟨w₁, hw₁, ?_⟩
          have hle : (w₁.re : ℝ) ≤ 0 := by exact_mod_cast (by omega : w₁.re ≤ 0)
          linarith
      · by_cases h1 : 0 < w₁.re
        · refine ⟨w₁, hw₁, ?_⟩
          have hge : (0 : ℝ) ≤ (w₁.re : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.re)
          linarith
        · have h2 : 0 < w₂.re := by by_contra hc; exact hre0 ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩
          refine ⟨w₂, hw₂, ?_⟩
          have hge : (0 : ℝ) ≤ (w₂.re : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₂.re)
          linarith
    have hre0' : 0 < w₁.re ↔ 0 < w₂.re := not_not.mp hre0
    have him0 : ¬ (0 < w₁.im ↔ 0 < w₂.im) := by
      have h := hrest3 hre0'
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro hiff; have := hiff.mp h1; omega
      · intro hiff; have := hiff.mpr h2; omega
    right; apply Finset.mem_union_right
    refine Finset.mem_filter.mpr ⟨hp_box, ?_, ?_⟩
    · by_cases h1 : 0 < w₁.im
      · have h2 : ¬ 0 < w₂.im := fun hc => him0 ⟨fun _ => hc, fun _ => h1⟩
        refine ⟨w₂, hw₂, ?_⟩
        have hle : (w₂.im : ℝ) ≤ 0 := by exact_mod_cast (by omega : w₂.im ≤ 0)
        linarith
      · refine ⟨w₁, hw₁, ?_⟩
        have hle : (w₁.im : ℝ) ≤ 0 := by exact_mod_cast (by omega : w₁.im ≤ 0)
        linarith
    · by_cases h1 : 0 < w₁.im
      · refine ⟨w₁, hw₁, ?_⟩
        have hge : (0 : ℝ) ≤ (w₁.im : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₁.im)
        linarith
      · have h2 : 0 < w₂.im := by by_contra hc; exact him0 ⟨fun ha => absurd ha h1, fun hb => absurd hb hc⟩
        refine ⟨w₂, hw₂, ?_⟩
        have hge : (0 : ℝ) ≤ (w₂.im : ℝ) := by exact_mod_cast (by omega : 0 ≤ w₂.im)
        linarith
  have hzne1 : z.1 ≠ 0 ∨ -z.2 ≠ 0 := by rcases hz with h | h; exact Or.inl h; exact Or.inr (neg_ne_zero.mpr h)
  have hzne2 : z.2 ≠ 0 ∨ z.1 ≠ 0 := hz.symm
  have hc_re : B_re.card ≤ 6 * N := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (lineCross z.1 (-z.2) 2).card ≤ 3 * N := card_gridSquares_crossing_line (L := L) hLsq z.1 (-z.2) 2 hzne1
    have h2 : (lineCross z.1 (-z.2) (2 * (boxK X : ℝ))).card ≤ 3 * N :=
      card_gridSquares_crossing_line (L := L) hLsq z.1 (-z.2) (2 * (boxK X : ℝ)) hzne1
    omega
  have hc_imL : B_imL.card ≤ 3 * H * N := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.range H, (lineCross z.2 z.1 ((subLeft X H j : ℝ) ^ 2)).card
        ≤ ∑ _j ∈ Finset.range H, 3 * N := Finset.sum_le_sum fun j _ =>
          card_gridSquares_crossing_line (L := L) hLsq z.2 z.1 ((subLeft X H j : ℝ) ^ 2) hzne2
      _ = 3 * H * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hc_imR : B_imR.card ≤ 3 * H * N := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ j ∈ Finset.range H, (lineCross z.2 z.1 ((subRight X H j : ℝ) ^ 2)).card
        ≤ ∑ _j ∈ Finset.range H, 3 * N := Finset.sum_le_sum fun j _ =>
          card_gridSquares_crossing_line (L := L) hLsq z.2 z.1 ((subRight X H j : ℝ) ^ 2) hzne2
      _ = 3 * H * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have hc_circ : B_circ.card ≤ 24 * N := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (circCross (M : ℤ)).card ≤ 12 * N := card_gridSquares_crossing_circle (L := L) hLsq (M : ℤ)
    have h2 : (circCross (2 * M : ℤ)).card ≤ 12 * N := card_gridSquares_crossing_circle (L := L) hLsq (2 * M : ℤ)
    omega
  have hc_axes : B_axes.card ≤ 6 * N := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : (lineCross 1 0 0).card ≤ 3 * N := card_gridSquares_crossing_line (L := L) hLsq 1 0 0 (Or.inl one_ne_zero)
    have h2 : (lineCross 0 1 0).card ≤ 3 * N := card_gridSquares_crossing_line (L := L) hLsq 0 1 0 (Or.inr one_ne_zero)
    omega
  refine (Finset.card_le_card hsub).trans ?_
  have h1 := Finset.card_union_le (B_re ∪ B_imL ∪ B_imR ∪ B_circ) B_axes
  have h2 := Finset.card_union_le (B_re ∪ B_imL ∪ B_imR) B_circ
  have h3 := Finset.card_union_le (B_re ∪ B_imL) B_imR
  have h4 := Finset.card_union_le B_re B_imL
  have hring : 6 * N + 3 * H * N + 3 * H * N + 24 * N + 6 * N = (6 * H + 36) * N := by ring
  omega

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
