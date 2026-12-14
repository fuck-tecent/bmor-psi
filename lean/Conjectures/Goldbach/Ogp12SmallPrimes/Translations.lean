import Conjectures.Goldbach.Ogp12SmallPrimes.Classes

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset ArithmeticFunction
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (largeCut smallCut beta beta_zero small_factor)
noncomputable section

namespace Form

def size (F : Form) (z : Point) := (F.quad z).toNat

def orthogonal (F : Form) (w : Point) : Point :=
  (-(F.cross * w.1 + F.last * w.2), F.first * w.1 + F.cross * w.2)

def slide (F : Form) (w : Point) (q : ℕ) (k : ℤ) :=
  Equiv.addRight ((k * (q : ℤ)) • F.orthogonal w)

variable {F : Form} {b : ℕ}

lemma Reduced.lagrange (hf : F.Reduced b) (w z : Point) :
    F.pair z w ^ 2 + b * wedge w z ^ 2 = F.quad z * F.quad w := by
  rw [← hf.1]; unfold det pair quad wedge pair; ring

lemma Reduced.nonneg (hf : F.Reduced b) (z : Point) : 0 ≤ F.quad z := by
  have he := hf.lagrange (1, 0) z
  rw [show F.quad (1, 0) = F.first by simp [quad, pair]] at he
  apply nonneg_of_mul_nonneg_left _ hf.2.1
  rw [← he]; positivity

lemma Reduced.cast_size (hf : F.Reduced b) (z : Point) : (F.size z : ℤ) = F.quad z :=
  Int.toNat_of_nonneg (hf.nonneg z)

lemma Reduced.coords (hf : F.Reduced b) (hb : 1 ≤ b) (z : Point) :
    z.1 ^ 2 ≤ 2 * (F.size z : ℤ) ∧ z.2 ^ 2 ≤ 2 * (F.size z : ℤ) := by
  have hb' : (0 : ℤ) < b := Nat.cast_pos.mpr hb
  have hl := hf.coefficients.2
  have hc := hf.2.2.2.trans hl
  have h₁ := hf.lagrange (0, 1) z
  have h₂ := hf.lagrange (1, 0) z
  rw [hf.cast_size]
  rw [show F.quad (0, 1) = F.last by simp [quad, pair], show wedge (0, 1) z = -z.1 by simp [wedge], neg_sq] at h₁
  rw [show F.quad (1, 0) = F.first by simp [quad, pair], show wedge (1, 0) z = z.2 by simp [wedge]] at h₂
  constructor <;> apply le_of_mul_le_mul_left _ hb'
  · nlinarith only [h₁, sq_nonneg (F.pair z (0, 1)), mul_le_mul_of_nonneg_left hl (hf.nonneg z)]
  · nlinarith only [h₂, sq_nonneg (F.pair z (1, 0)), mul_le_mul_of_nonneg_left hc (hf.nonneg z)]

lemma Reduced.product (hf : F.Reduced b) {w z : Point} (hu : 0 < (project F w z).1) :
    value b (project F w z) = F.size z * F.size w := by
  have hpos : 0 ≤ F.pair z w := by simp only [project] at hu; omega
  apply Int.ofNat_inj.mp
  rw [value_eq]
  simp only [project, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hpos,
    Int.natAbs_sq, hf.cast_size, hf.lagrange]

lemma slide_pair (F : Form) (w : Point) (q : ℕ) (k : ℤ) (z : Point) :
    F.pair (F.slide w q k z) w = F.pair z w := by
  simp only [slide, Equiv.coe_addRight, pair, orthogonal, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma Reduced.slide_mod (hf : F.Reduced b) (w : Point) (q : ℕ) (k : ℤ) (z : Point) :
    Nat.ModEq q (F.size (F.slide w q k z)) (F.size z) := by
  rw [← Int.natCast_modEq_iff, hf.cast_size, hf.cast_size, Int.modEq_iff_dvd]
  refine ⟨-(2 * k * F.pair z (F.orthogonal w) + k ^ 2 * q * F.quad (F.orthogonal w)), ?_⟩
  simp only [slide, Equiv.coe_addRight, quad, pair, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma Reduced.slide_ineq (hf : F.Reduced b) (w : Point) (q : ℕ) (k : ℤ) (z : Point) :
    (F.size z : ℤ) ≤ 2 * F.size (F.slide w q k z) + 2 * (k * (q : ℤ)) ^ 2 * b * F.size w := by
  rw [hf.cast_size, hf.cast_size, hf.cast_size]
  have hn := hf.nonneg (z + (2 * (k * (q : ℤ))) • F.orthogonal w)
  rw [← hf.1]
  simp only [slide, Equiv.coe_addRight, orthogonal, det, quad, pair, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hn ⊢
  linear_combination hn

end Form

def usable (b : ℕ) (X θ : ℝ) (d : ℕ) :=
  Odd d ∧ d.Coprime b ∧ smallCut X θ < d ∧ (d : ℝ) < X ^ (3 / 8 : ℝ)

def axisTest (X : ℝ) (u : ℕ) := u.Prime ∧ X ^ (3 / 8 : ℝ) < (u : ℝ)

def annulus (b : ℕ) (X : ℝ) (d n : ℕ) : ℂ :=
  if Odd n ∧ n.Coprime b ∧ largeCut X < n ∧ n * d ≤ ⌊X⌋₊ then (moebius n : ℤ) else 0

def masked (b : ℕ) (F : Form) (X : ℝ) (d q c : ℕ) (z : Point) :=
  if F.size z * d % q = c % q then annulus b X d (F.size z) else 0

def tested (b : ℕ) (F : Form) (X : ℝ) (w : Point) (q c : ℕ) (z : Point) : ℂ := by
  classical
  exact if axisTest X (project F w z).1 then masked b F X (F.size w) q c z else 0

variable {b q c d n : ℕ} {X θ : ℝ} {F : Form} {w z : Point}

lemma masked_ne (hn : masked b F X d q c z ≠ 0) :
    F.size z * d % q = c % q ∧ (Odd (F.size z) ∧ (F.size z).Coprime b ∧
      largeCut X < F.size z ∧ F.size z * d ≤ ⌊X⌋₊) ∧ Squarefree (F.size z) := by
  unfold masked annulus at hn
  split at hn
  next he =>
    split at hn
    next hs => exact ⟨he, hs, by
      by_contra h; exact hn (by simp [moebius_eq_zero_of_not_squarefree h])⟩
    next => contradiction
  next => contradiction

lemma tested_ne (hn : tested b F X w q c z ≠ 0) :
    axisTest X (project F w z).1 ∧ masked b F X (F.size w) q c z ≠ 0 := by
  unfold tested at hn
  split at hn
  next he => exact ⟨he, hn⟩
  next => contradiction

lemma split_coprime {t : ℕ × ℤ} (hp : t.1.Prime) (hs : Squarefree n)
    (hd : 0 < d) (hlt : d < t.1) (he : value b t = n * d) : t.1.Coprime t.2.natAbs := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hv
  have hdvd : t.1 ^ 2 ∣ n * d := by
    rw [← he, value_eq]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) b)
  have hcop := (Nat.coprime_of_lt_prime hd.ne' hlt hp).pow_left 2
  exact Nat.squarefree_iff_prime_squarefree.mp hs t.1 hp (by
    rw [← sq]; exact hcop.dvd_of_dvd_mul_right hdvd)

lemma primitive_product (hb : 1 ≤ b) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    (hf : F.Reduced b) (ht : project F w z ∈ primitive b X q c) :
    axisTest X (project F w z).1 ∧ F.size z * F.size w % q = c % q ∧
    Odd (F.size z) ∧ Odd (F.size w) ∧ (F.size z).Coprime b ∧ (F.size w).Coprime b ∧
    F.size z * F.size w ≤ ⌊X⌋₊ := by
  obtain ⟨ht, _, ho⟩ := mem_filter.mp ht
  obtain ⟨ht, hp, hl⟩ := mem_filter.mp ht
  obtain ⟨hu, hn, hm⟩ := (mem_box hb).mp ht
  have he := hf.product hu
  rw [he, Nat.odd_mul] at ho
  rw [he] at hn hm
  have hcop : (F.size z * F.size w).Coprime b := by
    rw [← he, value_eq, add_comm, Nat.coprime_mul_left_add_left]
    exact (Nat.coprime_of_lt_prime (by omega : b ≠ 0) (Nat.cast_lt.mp (hbx.trans_lt hl)) hp).pow_left 2
  exact ⟨⟨hp, hl⟩, hm, ho.1, ho.2, hcop.of_dvd_left (dvd_mul_right _ _),
    hcop.of_dvd_left (dvd_mul_left _ _), hn⟩

lemma inactive_row (hb : 1 ≤ b) (hx : 1 ≤ X) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    (hf : F.Reduced b) (hw : ¬usable b X θ (F.size w)) (q c : ℕ) :
    latticeRow b F w X θ q c = 0 := by
  unfold latticeRow
  refine (tsum_eq_sum (s := ∅) ?_).trans sum_empty
  intro z _
  split
  next ht =>
    obtain ⟨_, _, _, ho, _, hc, hn⟩ := primitive_product hb hbx hf ht
    unfold latticeWeight
    split
    next hv =>
      have hsmall : F.size w ≤ smallCut X θ := le_of_not_gt fun hh =>
        hw ⟨ho, hc, hh, small_factor hx hv hn⟩
      rw [show (F.quad w).toNat = F.size w from rfl, beta_zero hsmall, mul_zero]
    next => rfl
  next => rfl

theorem row_as_test (hb : 1 ≤ b) (hbx : (b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    (hf : F.Reduced b) (hw : usable b X θ (F.size w)) (q c : ℕ) :
    (latticeRow b F w X θ q c : ℂ) = (beta (smallCut X θ) (F.size w) : ℂ) *
      ∑' z, tested b F X w q c z := by
  classical
  rw [latticeRow, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases ht : project F w z ∈ primitive b X q c
  · obtain ⟨hu, hm, ho, _, hc, _, hn⟩ := primitive_product hb hbx hf ht
    rw [ite_eq_left ht, tested, ite_eq_left hu, masked, ite_eq_left hm, latticeWeight,
      show (F.quad z).toNat = F.size z from rfl, show (F.quad w).toNat = F.size w from rfl]
    by_cases hv : largeCut X < F.size z
    · rw [ite_eq_left hv, annulus, ite_eq_left ⟨ho, hc, hv, hn⟩, Complex.ofReal_mul,
        Complex.ofReal_intCast, mul_comm]
    · rw [ite_eq_right hv, annulus, ite_eq_right (fun h => hv h.2.2.1), Complex.ofReal_zero, mul_zero]
  · have hz : tested b F X w q c z = 0 := by
      by_contra h
      obtain ⟨⟨hp, hl⟩, hm⟩ := tested_ne h
      obtain ⟨he, ⟨ho, _, _, hn⟩, hs⟩ := masked_ne hm
      have hprod := hf.product hp.pos (w := w) (z := z)
      have hpr := split_coprime hp hs ((Nat.zero_le _).trans_lt hw.2.2.1)
        (Nat.cast_lt.mp (hw.2.2.2.trans hl)) hprod
      apply ht
      rw [primitive, mem_filter, mem_filter, mem_box hb, hprod, Nat.odd_mul]
      exact ⟨⟨⟨hp.pos, hn, he⟩, hp, hl⟩, hpr, ho, hw.1⟩
    rw [ite_eq_right ht, Complex.ofReal_zero, hz, mul_zero]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
