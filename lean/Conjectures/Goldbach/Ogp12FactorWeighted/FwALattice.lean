import Conjectures.Goldbach.Ogp12FactorWeighted.FwAFactors
import Conjectures.Goldbach.Ogp12FiWeighted.LatticeSum

/- Adapted from LatticeSum and Incidence in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
open ArithmeticFunction
open GaussianChen (gnorm)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def fwDirections (X α β : ℝ) := by
  classical
  exact (disc X).filter fun w => IsPrimary (lattice.symm w) ∧ IsPrimitive (lattice.symm w) ∧
    fwSmallCut X β < rad w ∧ (rad w : ℝ) < X ^ (1 - α : ℝ)

lemma fwDirection_size {X α β : ℝ} {w : ℤ × ℤ} (hw : w ∈ fwDirections X α β) :
    0 < rad w ∧ rad w ≤ ⌊X⌋₊ := by
  classical
  obtain ⟨hw, _, _, hs, _⟩ := mem_filter.mp hw
  exact ⟨(Nat.zero_le _).trans_lt hs, mem_disc.mp hw⟩

def fwActiveAxis (X : ℝ) (ℓ : ℕ) := ℓ.Prime ∧ X ^ (7 / 16 : ℝ) < (ℓ : ℝ) ∧ ℓ ≤ ⌊X⌋₊

def fwCoefficient (X β : ℝ) (w z : ℤ × ℤ) : ℂ := by
  classical
  let ℓ := (proj w z).toNat
  exact if fwActiveAxis X ℓ then ((Real.log ℓ * beta (fwSmallCut X β) (rad w) : ℝ) : ℂ) else 0

def fwAmplitude (X α : ℝ) (w z : ℤ × ℤ) : ℂ :=
  if Odd (rad z) ∧ fwLargeCut X α < rad z ∧ rad w * rad z ≤ ⌊X⌋₊
  then (moebius (rad z) : ℂ) else 0

lemma fwCoefficient_le {X α β : ℝ} (hx : 1 ≤ X) {w : ℤ × ℤ} (hw : w ∈ fwDirections X α β) (z : ℤ × ℤ) :
    ‖fwCoefficient X β w z‖ ≤ Real.log X ^ 2 := by
  classical
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := fwDirection_size hw
  unfold fwCoefficient
  dsimp only
  split
  next h =>
    obtain ⟨hpr, _, hl⟩ := h
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hpr.pos : 1 ≤ ((proj w z).toNat : ℝ))
    have hbeta := beta_bounds (fwSmallCut X β) (rad w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog hbeta.1), sq]
    exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      ((Nat.cast_le.mpr hl).trans (Nat.floor_le hx')))
      (hbeta.2.trans (Real.log_le_log (Nat.cast_pos.mpr hp)
        ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx')))) hbeta.1 (Real.log_nonneg hx)
  next => rw [norm_zero]; exact sq_nonneg _

lemma fwAmplitude_bound {X α : ℝ} {w z : ℤ × ℤ} (ha : fwAmplitude X α w z ≠ 0) :
    Odd (rad z) ∧ fwLargeCut X α < rad z ∧ rad w * rad z ≤ ⌊X⌋₊ ∧ Squarefree (rad z) := by
  unfold fwAmplitude at ha
  split at ha
  next h =>
    refine ⟨h.1, h.2.1, h.2.2, ?_⟩
    exact of_not_not fun hsf => ha (by simp [moebius_eq_zero_of_not_squarefree hsf])
  next => exact (ha rfl).elim

lemma fwAmplitude_support {X α : ℝ} {w : ℤ × ℤ} (hw : 0 < rad w) :
    Function.support (fwAmplitude X α w) ⊆ (disc X : Set (ℤ × ℤ)) := by
  intro z hz
  exact mem_disc.mpr ((Nat.le_mul_of_pos_left _ hw).trans (fwAmplitude_bound hz).2.2.1)

lemma fwDirection_of_pair {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) : lattice p.2 ∈ fwDirections X α β ∧
    lattice p.1 ∈ disc X ∧ fwActiveAxis X (dot p.1 p.2).toNat := by
  classical
  obtain ⟨hw, _, _, hb, hd, hn, _, hpr, hl⟩ := fwMem_gaussianPairs.mp hp
  obtain ⟨ht, _⟩ := mem_sigma.mp (fwIndex_mem hx hα hp)
  obtain ⟨hr, hprim, _⟩ := mem_filter.mp ht
  have hprod := gauss_primitive hprim
  rw [← fwProduct_agrees hp] at hprod
  have hstar : IsPrimitive (star p.2) := isPrimitive_of_dvd (dvd_mul_left _ _) hprod
  have hprim' : IsPrimitive p.2 := by
    change Int.gcd p.2.re (-p.2.im) = 1 at hstar
    rwa [IsPrimitive, Int.gcd_eq_natAbs, ← Int.natAbs_neg p.2.im, ← Int.gcd_eq_natAbs]
  have hax : (dot p.1 p.2).toNat ≤ ⌊X⌋₊ := by
    rw [← product_re]
    exact (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2
  have hz : gnorm p.1 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_right _ (lt_of_le_of_lt (Nat.zero_le _) hd)).trans hn
  have hw' : gnorm p.2 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_left _ (lt_of_le_of_lt (Nat.zero_le _) hb)).trans hn
  exact ⟨mem_filter.mpr ⟨mem_disc.mpr hw', hw, hprim', hd, fwSmallFactor hx hb hn⟩,
    mem_disc.mpr hz, hpr, hl, hax⟩

lemma fwPair_of_term {X α β : ℝ} {q c : ℕ} {w z : ℤ × ℤ} (hw : w ∈ fwDirections X α β)
    (ht : fwCoefficient X β w z * mask q c w (fwAmplitude X α w) z ≠ 0) :
    (lattice.symm z, lattice.symm w) ∈ fwGaussianPairs X α β q c := by
  classical
  obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨hmod, ha⟩ := mask_ne hmask
  obtain ⟨ho, hb, hn, hsf⟩ := fwAmplitude_bound ha
  obtain ⟨_, hpr, _, hd, _⟩ := mem_filter.mp hw
  have hax : fwActiveAxis X (proj w z).toNat := by
    by_contra h
    exact hcoeff (by simp [fwCoefficient, h])
  rw [mul_comm] at hn hmod
  exact fwMem_gaussianPairs.mpr ⟨hpr, ho, hsf, hb, hd, hn, hmod, hax.1, hax.2.1⟩

lemma fwTerm_eq {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ fwGaussianPairs X α β q c) :
    fwCoefficient X β (lattice p.2) (lattice p.1) *
      mask q c (lattice p.2) (fwAmplitude X α (lattice p.2)) (lattice p.1) =
      ((Real.log (dot p.1 p.2).toNat * ((moebius (gnorm p.1) : ℝ) *
        beta (fwSmallCut X β) (gnorm p.2)) : ℝ) : ℂ) := by
  classical
  obtain ⟨_, ho, _, hb, _, hn, hm, _⟩ := fwMem_gaussianPairs.mp hp
  have hax : fwActiveAxis X (proj (lattice p.2) (lattice p.1)).toNat := (fwDirection_of_pair hx hα hp).2.2
  rw [mul_comm] at hn hm
  simp only [fwCoefficient, hax, ite_true, mask, fwAmplitude, rad, Equiv.symm_apply_apply, hm, ho,
    hb, hn, and_self, Complex.ofReal_mul, Complex.ofReal_intCast]
  change (↑(Real.log (dot p.1 p.2).toNat) * _ : ℂ) * _ = _
  ring

theorem fwBilinear_eq_lines {X α β : ℝ} (hx : 1 ≤ X) (hα : 9 / 16 < α) (q c : ℕ) :
    (fwBilinear X α β q c : ℂ) = ∑ w ∈ fwDirections X α β,
      ∑' z, fwCoefficient X β w z * mask q c w (fwAmplitude X α w) z := by
  classical
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    fwCoefficient X β t.1 t.2 * mask q c t.1 (fwAmplitude X α t.1) t.2
  let idx := fun t : (ℤ × ℤ) × (ℤ × ℤ) => (lattice.symm t.2, lattice.symm t.1)
  let S := fwDirections X α β ×ˢ disc X
  let T := S.filter fun t => idx t ∈ fwGaussianPairs X α β q c
  calc
    _ = ∑ t ∈ T, F t := by
      rw [fwBilinear, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (lattice p.2, lattice p.1)) (fun t _ => idx t)
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun p hp => (fwTerm_eq hx hα hp).symm)
      intro p hp
      obtain ⟨hw, hz, _⟩ := fwDirection_of_pair hx hα hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      exact of_not_not fun h => hnot (mem_filter.mpr ⟨ht, fwPair_of_term (mem_product.mp ht).1 h⟩)
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (fwAmplitude_support (fwDirection_size hw).1
        (mask_ne (mul_ne_zero_iff.mp h).2).2)

theorem fwWindow_count {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22)
    (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ q ∈ unitModuli X θ c, ∑ w ∈ W, ((window (4 * X) q (c q) w).card : ℝ) ≤
      192 * X * (1 + Real.log (4 * X)) ^ 64 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, _⟩ := modulus_range hx hθ (by linarith)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ 4 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => windows_per_modulus (4 * X) q (c q) W)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq
    (by ring)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
