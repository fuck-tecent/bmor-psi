import Conjectures.Goldbach.Ogp12SmallPrimes.Grid

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Filter Finset Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section

variable {D : ℕ} [NeZero D]

theorem bounded_reduction (x : 𝓞 (ImagQuad D)) {a : ℕ} (ha : 1 ≤ a) :
    ∃ y : 𝓞 (ImagQuad D), (a : 𝓞 (ImagQuad D)) ∣ y - x ∧ ‖emb y‖ ≤ a * (2 * D : ℝ) := by
  let c := 2 * D
  let p : ℤ := c * (a : ℤ)
  have hd : 1 ≤ D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hc : 0 < c := by unfold c; omega
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨u, v, he⟩ := imagQuad_twoD_mul_int D x
  let z : 𝓞 (ImagQuad D) := ((u / p : ℤ) : 𝓞 (ImagQuad D)) + ((v / p : ℤ) : 𝓞 (ImagQuad D)) * omega D
  let y : 𝓞 (ImagQuad D) := x - a * z
  refine ⟨y, ⟨-z, by unfold y; ring⟩, ?_⟩
  have hred : (c : 𝓞 (ImagQuad D)) * y = ((u % p : ℤ) : 𝓞 (ImagQuad D)) +
      ((v % p : ℤ) : 𝓞 (ImagQuad D)) * omega D := by
    change (c : 𝓞 (ImagQuad D)) * x = _ at he
    unfold y z
    rw [mul_sub, he, Int.emod_def, Int.emod_def]
    push_cast
    unfold p
    push_cast
    ring
  have hnorm := imagQuad_nrm_linear D (u % p) (v % p)
  rw [← hred] at hnorm
  have hu0 := Int.emod_nonneg u hp.ne'
  have hv0 := Int.emod_nonneg v hp.ne'
  have hu := Int.emod_lt_of_pos u hp
  have hv := Int.emod_lt_of_pos v hp
  have hD : 1 ≤ (D : ℤ) := by omega
  have hs : (u % p) ^ 2 + (D : ℤ) * (v % p) ^ 2 ≤ (p * (2 * D)) ^ 2 := by
    calc
      _ ≤ p ^ 2 + (D : ℤ) * p ^ 2 := by gcongr
      _ = (1 + D : ℤ) * p ^ 2 := by ring
      _ ≤ (2 * D : ℤ) ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = _ := by ring
  have hnonneg : 0 ≤ (u % p) ^ 2 + (D : ℤ) * (v % p) ^ 2 := by positivity
  have hh : (nrm ((c : 𝓞 (ImagQuad D)) * y) : ℤ) ≤ (p * (2 * D)) ^ 2 := by
    rw [hnorm, Int.natAbs_of_nonneg hnonneg]; exact hs
  have hh' : (nrm ((c : 𝓞 (ImagQuad D)) * y) : ℝ) ≤ ((c : ℝ) * a * (2 * D)) ^ 2 := by
    unfold p at hh; exact_mod_cast hh
  have hc0 : 0 < (c : ℝ) := Nat.cast_pos.mpr hc
  apply le_of_mul_le_mul_left _ hc0
  rw [← norm_scaled_emb, ← mul_assoc]
  exact le_of_sq_le_sq ((quad_norm_sq _).le.trans hh') (by positivity)

lemma shift_lifts {a m : ℕ} (ha : 1 ≤ a) (hm : m ∣ a - 1) :
    ∃ u : QMod (a : 𝓞 (ImagQuad D)) → 𝓞 (ImagQuad D),
      (∀ r, qModMk (a : 𝓞 (ImagQuad D)) (u r) = r) ∧
      (∀ r, (m : 𝓞 (ImagQuad D)) ∣ u r) ∧ ∀ r, ‖emb (u r)‖ ≤ a * (2 * D * m : ℝ) := by
  obtain ⟨k, hk⟩ := hm
  have hke : a = m * k + 1 := by omega
  have hcast : (a : 𝓞 (ImagQuad D)) = m * (k : 𝓞 (ImagQuad D)) + 1 := by exact_mod_cast hke
  have hrep (r : QMod (a : 𝓞 (ImagQuad D))) : ∃ w : 𝓞 (ImagQuad D),
      qModMk (a : 𝓞 (ImagQuad D)) w = r ∧ (m : 𝓞 (ImagQuad D)) ∣ w ∧
      ‖emb w‖ ≤ a * (2 * D * m : ℝ) := by
    obtain ⟨x, rfl⟩ := qModMk_surjective _ r
    obtain ⟨y, hy, hy'⟩ := bounded_reduction (-(k : 𝓞 (ImagQuad D)) * x) ha
    refine ⟨m * y, qModMk_eq_iff.mpr ?_, dvd_mul_right .., ?_⟩
    · obtain ⟨z, hz⟩ := hy
      refine ⟨m * z - x, ?_⟩
      linear_combination (m : 𝓞 (ImagQuad D)) * hz + x * hcast
    · rw [norm_scaled_emb]
      exact (mul_le_mul_of_nonneg_left hy' (Nat.cast_nonneg _)).trans_eq (by ring)
  choose u h1 h2 h3 using hrep
  exact ⟨u, h1, h2, h3⟩

lemma lattice_period {d J : Ideal (𝓞 (ImagQuad D))} (χ : MulChar (𝓞 (ImagQuad D) ⧸ d) ℂ)
    {x y : 𝓞 (ImagQuad D)} (h : ((J.absNorm * d.absNorm : ℕ) : 𝓞 (ImagQuad D)) ∣ x - y) :
    latticeWeight χ J x = latticeWeight χ J y := by
  have hh : x - y ∈ J * d := (J * d).mem_of_dvd (by rwa [map_mul]) (Ideal.absNorm_mem _)
  have hj : x - y ∈ J := Ideal.mul_le_left hh
  have hd : x - y ∈ d := Ideal.mul_le_right hh
  have he : x ∈ J ↔ y ∈ J := by
    constructor
    · intro hx; simpa using J.sub_mem hx hj
    · intro hy; simpa using J.add_mem hj hy
  simp only [latticeWeight, he, Ideal.Quotient.eq.mpr hd]

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
