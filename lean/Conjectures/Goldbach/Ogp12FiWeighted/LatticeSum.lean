import Conjectures.Goldbach.Ogp12FiWeighted.Incidence

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset ArithmeticFunction
open GaussianChen (gnorm)
open Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
noncomputable section

def directions (X θ : ℝ) := by
  classical
  exact (disc X).filter fun w => IsPrimary (lattice.symm w) ∧ IsPrimitive (lattice.symm w) ∧
    smallCut X θ < rad w ∧ (rad w : ℝ) < X ^ (3 / 8 : ℝ)

lemma direction_size {X θ : ℝ} {w : ℤ × ℤ} (hw : w ∈ directions X θ) :
    0 < rad w ∧ rad w ≤ ⌊X⌋₊ := by
  classical
  obtain ⟨hw, _, _, hs, _⟩ := mem_filter.mp hw
  exact ⟨(Nat.zero_le _).trans_lt hs, mem_disc.mp hw⟩

def activeAxis (X : ℝ) (ℓ : ℕ) := ℓ.Prime ∧ X ^ (3 / 8 : ℝ) < (ℓ : ℝ) ∧ ℓ ≤ ⌊X⌋₊

def coefficient (X θ : ℝ) (w z : ℤ × ℤ) : ℂ := by
  classical
  let ℓ := (proj w z).toNat
  exact if activeAxis X ℓ then ((Real.log ℓ * beta (smallCut X θ) (rad w) : ℝ) : ℂ) else 0

def amplitude (X : ℝ) (w z : ℤ × ℤ) : ℂ :=
  if Odd (rad z) ∧ largeCut X < rad z ∧ rad w * rad z ≤ ⌊X⌋₊
  then (moebius (rad z) : ℂ) else 0

def mask (q c : ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) (z : ℤ × ℤ) : ℂ :=
  if rad w * rad z % q = c % q then f z else 0

lemma coefficient_le {X θ : ℝ} (hx : 1 ≤ X) {w : ℤ × ℤ} (hw : w ∈ directions X θ) (z : ℤ × ℤ) :
    ‖coefficient X θ w z‖ ≤ Real.log X ^ 2 := by
  classical
  have hx' : 0 ≤ X := by linarith
  obtain ⟨hp, hle⟩ := direction_size hw
  unfold coefficient
  dsimp only
  split
  next h =>
    obtain ⟨hpr, _, hl⟩ := h
    have hlog := Real.log_nonneg (Nat.one_le_cast.mpr hpr.pos : 1 ≤ ((proj w z).toNat : ℝ))
    have hbeta := beta_bounds (smallCut X θ) (rad w)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlog hbeta.1), sq]
    exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hpr.pos)
      ((Nat.cast_le.mpr hl).trans (Nat.floor_le hx')))
      (hbeta.2.trans (Real.log_le_log (Nat.cast_pos.mpr hp)
        ((Nat.cast_le.mpr hle).trans (Nat.floor_le hx')))) hbeta.1 (Real.log_nonneg hx)
  next => rw [norm_zero]; exact sq_nonneg _

lemma amplitude_bound {X : ℝ} {w z : ℤ × ℤ} (ha : amplitude X w z ≠ 0) :
    Odd (rad z) ∧ largeCut X < rad z ∧ rad w * rad z ≤ ⌊X⌋₊ ∧ Squarefree (rad z) := by
  unfold amplitude at ha
  split at ha
  next h =>
    refine ⟨h.1, h.2.1, h.2.2, ?_⟩
    exact of_not_not fun hsf => ha (by simp [moebius_eq_zero_of_not_squarefree hsf])
  next => exact (ha rfl).elim

lemma amplitude_support {X : ℝ} {w : ℤ × ℤ} (hw : 0 < rad w) :
    Function.support (amplitude X w) ⊆ (disc X : Set (ℤ × ℤ)) := by
  intro z hz
  exact mem_disc.mpr ((Nat.le_mul_of_pos_left _ hw).trans (amplitude_bound hz).2.2.1)

lemma mask_ne {q c : ℕ} {w z : ℤ × ℤ} {f : ℤ × ℤ → ℂ} (h : mask q c w f z ≠ 0) :
    rad w * rad z % q = c % q ∧ f z ≠ 0 := by
  unfold mask at h; split at h
  next he => exact ⟨he, h⟩
  next => exact (h rfl).elim

lemma direction_of_pair {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) : lattice p.2 ∈ directions X θ ∧
    lattice p.1 ∈ disc X ∧ activeAxis X (dot p.1 p.2).toNat := by
  classical
  obtain ⟨hw, _, _, hb, hd, hn, _, hpr, hl⟩ := mem_gaussianPairs.mp hp
  obtain ⟨ht, _⟩ := mem_sigma.mp (index_mem hx hp)
  obtain ⟨hr, hprim, _⟩ := mem_filter.mp ht
  have hprod := gauss_primitive hprim
  rw [← product_agrees hp] at hprod
  have hstar : IsPrimitive (star p.2) := isPrimitive_of_dvd (dvd_mul_left _ _) hprod
  have hprim' : IsPrimitive p.2 := by
    change Int.gcd p.2.re (-p.2.im) = 1 at hstar
    rwa [IsPrimitive, Int.gcd_eq_natAbs, ← Int.natAbs_neg p.2.im, ← Int.gcd_eq_natAbs]
  have hax : (dot p.1 p.2).toNat ≤ ⌊X⌋₊ := by
    rw [← product_re]
    exact (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hr).1).1).1).2
  have hz : gnorm p.1 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_right _ (lt_of_le_of_lt (Nat.zero_le _) hd)).trans hn
  have hw' : gnorm p.2 ≤ ⌊X⌋₊ := (Nat.le_mul_of_pos_left _ (lt_of_le_of_lt (Nat.zero_le _) hb)).trans hn
  exact ⟨mem_filter.mpr ⟨mem_disc.mpr hw', hw, hprim', hd, small_factor hx hb hn⟩,
    mem_disc.mpr hz, hpr, hl, hax⟩

lemma pair_of_term {X θ : ℝ} {q c : ℕ} {w z : ℤ × ℤ} (hw : w ∈ directions X θ)
    (ht : coefficient X θ w z * mask q c w (amplitude X w) z ≠ 0) :
    (lattice.symm z, lattice.symm w) ∈ gaussianPairs X θ q c := by
  classical
  obtain ⟨hcoeff, hmask⟩ := mul_ne_zero_iff.mp ht
  obtain ⟨hmod, ha⟩ := mask_ne hmask
  obtain ⟨ho, hb, hn, hsf⟩ := amplitude_bound ha
  obtain ⟨_, hpr, _, hd, _⟩ := mem_filter.mp hw
  have hax : activeAxis X (proj w z).toNat := by
    by_contra h
    exact hcoeff (by simp [coefficient, h])
  rw [mul_comm] at hn hmod
  exact mem_gaussianPairs.mpr ⟨hpr, ho, hsf, hb, hd, hn, hmod, hax.1, hax.2.1⟩

lemma term_eq {X θ : ℝ} (hx : 1 ≤ X) {q c : ℕ} {p : GaussianInt × GaussianInt}
    (hp : p ∈ gaussianPairs X θ q c) :
    coefficient X θ (lattice p.2) (lattice p.1) *
      mask q c (lattice p.2) (amplitude X (lattice p.2)) (lattice p.1) =
      ((Real.log (dot p.1 p.2).toNat * ((moebius (gnorm p.1) : ℝ) *
        beta (smallCut X θ) (gnorm p.2)) : ℝ) : ℂ) := by
  classical
  obtain ⟨_, ho, _, hb, _, hn, hm, _⟩ := mem_gaussianPairs.mp hp
  have hax : activeAxis X (proj (lattice p.2) (lattice p.1)).toNat := (direction_of_pair hx hp).2.2
  rw [mul_comm] at hn hm
  simp only [coefficient, hax, ite_true, mask, amplitude, rad, Equiv.symm_apply_apply, hm, ho,
    hb, hn, and_self, Complex.ofReal_mul, Complex.ofReal_intCast]
  change (↑(Real.log (dot p.1 p.2).toNat) * _ : ℂ) * _ = _
  ring

theorem bilinear_eq_lines {X : ℝ} (hx : 1 ≤ X) (θ : ℝ) (q c : ℕ) :
    (bilinear X θ q c : ℂ) = ∑ w ∈ directions X θ,
      ∑' z, coefficient X θ w z * mask q c w (amplitude X w) z := by
  classical
  let F := fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
    coefficient X θ t.1 t.2 * mask q c t.1 (amplitude X t.1) t.2
  let idx := fun t : (ℤ × ℤ) × (ℤ × ℤ) => (lattice.symm t.2, lattice.symm t.1)
  let S := directions X θ ×ˢ disc X
  let T := S.filter fun t => idx t ∈ gaussianPairs X θ q c
  calc
    _ = ∑ t ∈ T, F t := by
      rw [bilinear, Complex.ofReal_sum]
      refine sum_bij' (fun p _ => (lattice p.2, lattice p.1)) (fun t _ => idx t)
        ?_ (fun t ht => (mem_filter.mp ht).2) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun p hp => (term_eq hx hp).symm)
      intro p hp
      obtain ⟨hw, hz, _⟩ := direction_of_pair hx hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hw, hz⟩, hp⟩
    _ = ∑ t ∈ S, F t := by
      refine sum_subset (filter_subset _ _) fun t ht hnot => ?_
      exact of_not_not fun h => hnot (mem_filter.mpr ⟨ht, pair_of_term (mem_product.mp ht).1 h⟩)
    _ = _ := by
      unfold S; rw [sum_product]
      refine sum_congr rfl fun w hw => Eq.symm (tsum_eq_sum ?_)
      intro z hz
      exact of_not_not fun h => hz (amplitude_support (direction_size hw).1
        (mask_ne (mul_ne_zero_iff.mp h).2).2)

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
