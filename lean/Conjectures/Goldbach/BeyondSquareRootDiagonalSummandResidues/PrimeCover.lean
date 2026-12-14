import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowRefine
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.SelbergWeights

/- Majorization of the prime parameter after refinement. The full box lies above R / 2,
   where the row decomposition still makes the integrand nonnegative. -/
namespace GBDiag.Refine

noncomputable section
open Finset GreenTao
open scoped BigOperators

theorem units_size (W : ℕ) : (unitsOf W).card = W.totient := by
  rw [unitsOf, Nat.totient_eq_card_coprime]
  congr 1
  exact Finset.filter_congr (fun _ _ => Nat.coprime_comm)

theorem units_nonempty {W : ℕ} (hW : 0 < W) : (unitsOf W).Nonempty := by
  rw [← card_pos, units_size]
  exact Nat.totient_pos.mpr hW

theorem box_size (T : ℕ) : (boxT T).card = 2*T+1 := by
  rw [boxT, Int.card_Icc]; omega

theorem box_nonempty (T : ℕ) : (boxT T).Nonempty := by
  rw [← card_pos, box_size]
  omega

private def pair (W r : ℕ) : ℕ × ℤ := (r % W, ↑(r / W))

private theorem pair_value (W r : ℕ) :
    (W:ℤ) * (pair W r).2 + (pair W r).1 = r := by
  simp only [pair]
  rw [add_comm, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

private theorem pair_injective (W : ℕ) : Function.Injective (pair W) := by
  intro r s h
  have he := pair_value W r
  rw [h, pair_value] at he
  exact (Nat.cast_injective (R := ℤ) he).symm

private theorem pair_mem {W m : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    {r : ℕ} (hr : r ∈ primeMods m) :
    pair W r ∈ (unitsOf W) ×ˢ (boxT (R m / W)) := by
  obtain ⟨hr, hp⟩ := mem_filter.mp hr
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hr
  apply mem_product.mpr
  constructor
  · refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hW), ?_⟩
    have hc := Nat.coprime_of_lt_prime hW.ne' (show W < r by omega) hp
    change Nat.gcd (r % W) W = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  · rw [boxT, mem_Icc]
    change (↑(R m / W) : ℤ) ≤ ↑(r / W) ∧ (↑(r / W) : ℤ) ≤ 3 * ↑(R m / W)
    have h₁ : R m / W ≤ r / W := Nat.div_le_div_right hlo.le
    have h₂ : r / W ≤ 3*(R m / W) := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hW]
      have hd := Nat.mod_add_div (R m) W
      have hm := Nat.mod_lt (R m) hW
      nlinarith
    exact_mod_cast And.intro h₁ h₂

private theorem box_lower {W m : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    (a : ℕ) {t : ℤ} (ht : t ∈ boxT (R m / W)) :
    (R m : ℤ) ≤ 2 * ((W:ℤ)*t + a) := by
  have hb : R m ≤ 2*(W*(R m / W)) := by
    have hd := Nat.mod_add_div (R m) W
    have hm := Nat.mod_lt (R m) hW
    omega
  have hbi : (R m:ℤ) ≤ 2*((W:ℤ)*↑(R m / W)) := by exact_mod_cast hb
  have hti := mul_le_mul_of_nonneg_left (mem_Icc.mp ht).1 (Int.natCast_nonneg W)
  omega

private theorem cover_sum {W m Z : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    {V : ℤ → ℝ} (hV : ∀ r : ℤ, (R m:ℤ) ≤ 2*r → 0 ≤ V r) :
    (∑ r ∈ primeMods m, V r * nu W Z r) ≤
      ∑ a ∈ unitsOf W, ∑ t ∈ boxT (R m/W), V ((W:ℤ)*t+a) * nu W Z ((W:ℤ)*t+a) := by
  let F := fun j : ℕ × ℤ => V ((W:ℤ)*j.2+j.1) * nu W Z ((W:ℤ)*j.2+j.1)
  have hsub : (primeMods m).image (pair W) ⊆ unitsOf W ×ˢ boxT (R m/W) := by
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    exact pair_mem hW hR hr
  calc
    _ = ∑ j ∈ (primeMods m).image (pair W), F j := by
      rw [sum_image (pair_injective W).injOn]
      simp only [F, pair_value]
    _ ≤ ∑ j ∈ unitsOf W ×ˢ boxT (R m/W), F j := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro j hj _
      exact mul_nonneg (hV _ (box_lower hW hR j.1 (mem_product.mp hj).2))
        (mul_nonneg (selbergG_nonneg W Z) (sq_nonneg _))
    _ = _ := sum_product _ _ _

private theorem cover_cost {W m : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    (hP : (R m:ℝ) ≤ 100 * Real.log (m:ℝ) * ((primeMods m).card:ℝ)) :
    ((unitsOf W).card:ℝ) * ((boxT (R m / W)).card:ℝ) ≤
      300 * (delta W * Real.log (m:ℝ)) * ((primeMods m).card:ℝ) := by
  have hc : (W:ℝ) * ((boxT (R m / W)).card:ℝ) ≤ 3 * (R m:ℝ) := by
    rw [box_size]
    have hb : W * (2 * (R m / W) + 1) ≤ 3 * R m := by
      rw [Nat.mul_add, mul_one, mul_left_comm]
      have := Nat.mul_div_le (R m) W
      omega
    exact_mod_cast hb
  rw [units_size, delta]
  have hw : 0 < (W:ℝ) := by exact_mod_cast hW
  field_simp
  nlinarith only [hc, hP]

private theorem prime_cover {W m Z : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    (hP : (R m:ℝ) ≤ 100 * Real.log (m:ℝ) * ((primeMods m).card:ℝ))
    (hu : ∀ r ∈ primeMods m, delta W * Real.log (m:ℝ) ≤ 10^8 * nu W Z r)
    {V : ℤ → ℝ} (hV : ∀ r : ℤ, (R m:ℤ) ≤ 2*r → 0 ≤ V r) :
    (𝔼 r ∈ primeMods m, V r) ≤
      (3*10^10) * (𝔼 a ∈ unitsOf W, 𝔼 t ∈ boxT (R m/W),
        V ((W:ℤ)*t+a) * nu W Z ((W:ℤ)*t+a)) := by
  have hrp : 0 < (R m:ℝ) := by exact_mod_cast show 0 < R m by omega
  have hp : 0 < ((primeMods m).card:ℝ) := by
    by_contra! hn
    have heq := le_antisymm hn (Nat.cast_nonneg _)
    rw [heq, mul_zero] at hP
    exact hrp.not_ge hP
  have hw : 0 < ((unitsOf W).card:ℝ) := by
    exact_mod_cast card_pos.mpr (units_nonempty hW)
  have ht : 0 < ((boxT (R m / W)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (box_nonempty _)
  have hvp (r : ℕ) (hr : r ∈ primeMods m) : 0 ≤ V r := by
    have hr' := (mem_Ioc.mp (mem_filter.mp hr).1).1
    exact hV r (by omega)
  have hs := sum_nonneg hvp
  have hsum : (delta W * Real.log (m:ℝ)) * (∑ r ∈ primeMods m, V r) ≤
      10^8 * ∑ a ∈ unitsOf W, ∑ t ∈ boxT (R m/W),
        V ((W:ℤ)*t+a) * nu W Z ((W:ℤ)*t+a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (cover_sum hW hR hV) (by norm_num))
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro r hr
    rw [mul_comm (V r), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu r hr) (hvp r hr)
  simp_rw [expect_eq_sum_div_card, ← Finset.sum_div]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right (cover_cost hW hR hP) hs,
    mul_le_mul_of_nonneg_right hsum hp.le]

def full (D M W Z T N : ℕ) (f : ℤ → ℝ) : ℝ :=
  𝔼 d ∈ band D, 𝔼 a ∈ unitsOf W, 𝔼 t ∈ boxT T,
    stepMean N M D d f ((W:ℤ)*t+a) * nu W Z ((W:ℤ)*t+a)

theorem band_nonempty {D : ℕ} (hD : 0 < D) : (band D).Nonempty :=
  ⟨D, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

theorem energy_full {W m Z N M D : ℕ} (hW : 0 < W) (hR : 2*W ≤ R m)
    (hP : (R m:ℝ) ≤ 100 * Real.log (m:ℝ) * ((primeMods m).card:ℝ))
    (hu : ∀ r ∈ primeMods m, delta W * Real.log (m:ℝ) ≤ 10^8 * nu W Z r)
    (hN : 0 < N) (hD : 0 < D) (hM : D ≤ M) (hsize : 2*N ≤ R m * M)
    {f : ℤ → ℝ} (hf : ∀ x, x ∉ seg N → f x = 0) :
    (𝔼 r ∈ primeMods m, energy N M r f) ≤
      (18*(3*10^10)) * full D M W Z (R m / W) N f * N * (M:ℝ)^2 := by
  unfold full
  rw [mul_expect, expect_mul, expect_mul]
  apply le_expect (band_nonempty hD)
  intro d hd
  have hV : ∀ r : ℤ, (R m:ℤ) ≤ 2*r → 0 ≤ stepMean N M D d f r := by
    intro r hr
    have hr' : R m ≤ 2*r.toNat := by omega
    have hpos : 0 < r.toNat := by omega
    have hv : N ≤ r.toNat*M := by
      have hb := hsize.trans (Nat.mul_le_mul_right M hr')
      rw [mul_assoc] at hb
      omega
    simpa only [Int.toNat_of_nonneg (show 0 ≤ r by omega)] using
      step_nonneg hpos hv hD (mem_Ico.mp hd).1 hf
  rw [mul_assoc 18]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (prime_cover hW hR hP hu hV) (by norm_num : (0:ℝ) ≤ 18))
    (Nat.cast_nonneg N)) (sq_nonneg _))
  rw [mul_expect, expect_mul, expect_mul]
  apply expect_le_expect
  intro r hr
  have hr₀ := (mem_Ioc.mp (mem_filter.mp hr).1).1
  have hb := hsize.trans (Nat.mul_le_mul_right M hr₀.le)
  exact energy_le_step hN (by omega) (by omega) hD hM hd hf

end
end GBDiag.Refine
