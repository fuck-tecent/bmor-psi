import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.InvBilinear
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CellCong
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.WaveApprox

/-! Each fixed row bin carries a common pair of column weights. -/

open Finset
namespace Slope.Data
variable {p : Data}

private theorem prime_bounds {A B C D E F G H I J R : ℝ}
    (hp : p.OKBase A B C D E F G H I J R) {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S)
    {P : Prop} (h : R < (s:ℝ) → (s:ℝ) ≤ 2*R → R < (t:ℝ) → (t:ℝ) ≤ 2*R → P) :
    P :=
  h (hp.s_lo s hs) (hp.s_hi s hs) (hp.s_lo t ht) (hp.s_hi t ht)

theorem weight_bound (hp : p.OK) {s t : ℕ} (hs : s ∈ p.S) (ht : t ∈ p.S)
    (j y : ℕ) (h : ℤ) : ‖p.weight j y s t h‖ ≤ 1 / p.X^80 := by
  have hunit (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  rw [weight, norm_mul, smooth, hunit, mul_one, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hp.L_le s)).trans ?_
  exact prime_bounds hp hs ht (wave_unit hp.big hp.D_lo hp.D_hi) h

private theorem coeff_identity (hp : p.OK) {f u y s r : ℕ} (hu : u ∈ p.rows f y s r)
    (h : ℤ) :
    (p.a : ZMod y) * u *
      (((r:ℤ) * p.coeff f u y s h - (s:ℤ) * p.coeff f u y r h : ℤ) : ZMod y) =
      (p.z h s r : ZMod y) := by
  obtain ⟨hu', hv, _⟩ := mem_filter.mp hu
  have hq : (p.a : ZMod y) * u * (p.d u y : ZMod y) = -(p.A : ZMod y) := by
    simpa only [q, val, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_self, mul_zero, zero_mul, zero_sub] using
      congrArg (fun n : ℤ => (n : ZMod y)) (d_mul hp hu' hv.1)
  simp only [coeff, z, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_neg,
    Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_mul, add_zero]
  linear_combination ((h : ZMod y) * ((r : ZMod y) - s)) * hq

private theorem cols_coprime (hp : p.OK) {s r : ℕ} (hs : s ∈ p.S) (hr : r ∈ p.S)
    {y t : ℕ} (ht : t ∈ p.cols y s r) : t.Coprime (p.b*y*s*r) := by
  obtain ⟨htr, ht'⟩ := mem_erase.mp ht
  obtain ⟨hts, ht''⟩ := mem_erase.mp ht'
  obtain ⟨htS, hty⟩ := mem_filter.mp ht''
  have hpt := hp.prime t htS
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨hp.s_b t htS, hpt.coprime_iff_not_dvd.mpr hty⟩,
    (Nat.coprime_primes hpt (hp.prime s hs)).mpr hts⟩,
    (Nat.coprime_primes hpt (hp.prime r hr)).mpr htr⟩

theorem subcross_pow (hp : p.OK) {y s r : ℕ} (hy : y ∈ p.Y) (hs : s ∈ p.S)
    (hr : r ∈ p.S.erase s) (f j : ℕ) (h : ℤ) :
    (p.X^160 * ‖p.subcross f j y s r h‖)^16 ≤
      p.X^260879 * hits 2 p.U y (p.z h s r) * hits 4 p.S (y*s*r) 1 := by
  have hr' := (mem_erase.mp hr).2
  let I := (p.rows f y s r).filter fun u => p.bin u = j
  have hi : I ⊆ p.U := fun _ hu => (mem_filter.mp (mem_filter.mp hu).1).1
  have ht : p.cols y s r ⊆ p.S := fun _ hu =>
    (mem_filter.mp (mem_erase.mp (mem_erase.mp hu).2).2).1
  let W (t : ℕ) := p.weight j y s t h * star (p.weight j y r t h)
  have hw (t : ℕ) (hu : t ∈ p.cols y s r) : ‖W t‖ ≤ 1 / p.X^160 := by
    unfold W
    rw [norm_mul, norm_star]
    refine (mul_le_mul (weight_bound hp hs (ht hu) j y h)
      (weight_bound hp hr' (ht hu) j y h) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [div_mul_div_comm, one_mul, ← pow_add]
  have hsum : p.subcross f j y s r h =
      ∑ u ∈ I, ∑ t ∈ p.cols y s r, (1 : ℂ) * W t *
        (p.phase f u y s t h * star (p.phase f u y r t h)) := by
    refine sum_congr rfl fun u hu => sum_congr rfl fun t _ => ?_
    rw [atom, atom, (mem_filter.mp hu).2, star_mul, one_mul]
    unfold W
    ring
  rw [hsum]
  exact inv_bilinear (a := p.a) hp.big hp.b_pos hp.b_hi (hp.y_pos y hy) (hp.y_hi y hy)
    (hp.prime s hs).pos (hp.s_hi s hs) (hp.prime r hr').pos (hp.s_hi r hr')
    p.U p.S I (p.cols y s r) hp.U_card hp.S_card hi ht
    (fun _ hu => cols_coprime hp hs hr' hu)
    (fun u => p.coeff f u y s h) (fun u => p.coeff f u y r h) (p.z h s r)
    (fun _ hu => coeff_identity hp (mem_filter.mp hu).1 h)
    (fun _ => 1) W (fun _ _ => le_of_eq norm_one) hw

end Slope.Data
