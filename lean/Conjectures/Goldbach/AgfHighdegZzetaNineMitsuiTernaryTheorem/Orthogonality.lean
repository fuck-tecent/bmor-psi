import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Torsion
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Coordinates

/- Orthogonality on the finite grid, including the exact ternary identity. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

theorem sum_tors_add {P : ℕ} {u : Fr K} (hu : u ∈ tors K P)
    {G : Type*} [AddCommMonoid G] (f : Fr K → G) :
    (∑ t ∈ tors K P, f (t + u)) = ∑ t ∈ tors K P, f t := by
  exact Finset.sum_bij' (fun t _ => t + u) (fun t _ => t - u)
    (fun _ ht => add_mem_tors ht hu) (fun _ ht => sub_mem_tors ht hu)
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)

/-- Characters of the grid separate the origin from any other point
whose coordinates have absolute value less than the period. -/
theorem exists_tors_wave_ne_one {P : ℕ} {x : 𝓞 K} (hP : 0 < P)
    (hx : ht x < P) (hx0 : x ≠ 0) :
    ∃ u ∈ tors K P, wave u x ≠ 1 := by
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨i, hi⟩ : ∃ i, coord x i ≠ 0 := by
    by_contra! h
    exact hx0 (coord_ext (fun j => (h j).trans (coord_zero j).symm))
  let u : Fr K := ZMod.toAddCircle.comp ((Int.castAddHom (ZMod P)).comp
    ((RingOfIntegers.basis K).coord i).toAddMonoidHom)
  have hu (y : 𝓞 K) : u y = ZMod.toAddCircle (coord y i : ZMod P) := rfl
  refine ⟨u, (mem_tors hP).mpr ?_, ?_⟩
  · ext y
    rw [AddMonoidHom.nsmul_apply, hu, ← map_nsmul, nsmul_eq_mul]
    simp
  · rw [Ne, wave_eq_one_iff, hu, ZMod.toAddCircle_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd
    have hlt : |coord x i| < (P : ℤ) := by
      exact_mod_cast (abs_coord_le_ht x i).trans_lt hx
    apply hi
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    rw [Int.natAbs_natCast, ← Int.ofNat_lt, Int.natCast_natAbs]
    exact hlt

theorem sum_wave_tors {P : ℕ} {x : 𝓞 K} (hP : 0 < P) (hx : ht x < P) :
    (∑ t ∈ tors K P, wave t x) = if x = 0 then (P : ℂ) ^ deg K else 0 := by
  by_cases h : x = 0
  · simp [h, wave_zero, card_tors K hP]
  obtain ⟨u, hu, hne⟩ := exists_tors_wave_ne_one hP hx h
  rw [ite_eq_right h]
  have he := sum_tors_add hu (fun t => wave t x)
  simp only [wave_add_left, ← Finset.sum_mul] at he
  apply (mul_eq_zero.mp (show (∑ t ∈ tors K P, wave t x) * (wave u x - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right
  exact sub_ne_zero.mpr hne

theorem sum_norm_sq_wave {P : ℕ} (hP : 0 < P) (S : Finset (𝓞 K)) (f : 𝓞 K → ℂ)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ht (x - y) < P) :
    (∑ t ∈ tors K P, ‖∑ x ∈ S, f x * wave t x‖ ^ 2) =
      (P : ℝ) ^ deg K * ∑ x ∈ S, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm]
  have hxy (y : 𝓞 K) (hy : y ∈ S) :
      (∑ t ∈ tors K P, f x * wave t x * (starRingEnd ℂ) (f y * wave t y)) =
        f x * (starRingEnd ℂ) (f y) * (if x = y then (P : ℂ) ^ deg K else 0) := by
    rw [← sub_eq_zero (a := x) (b := y), ← sum_wave_tors hP (hs x hx y hy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, wave_sub, Complex.star_def]
    ring
  rw [Finset.sum_eq_single_of_mem x hx]
  · rw [hxy x hx, ite_eq_left rfl, mul_comm]
  · intro y hy hne
    rw [hxy y hy, ite_eq_right (Ne.symm hne), mul_zero]

theorem expSum_parseval {P X : ℕ} (hP : 2 * X < P) (f : 𝓞 K → ℝ) (c : ℤ) :
    (∑ t ∈ tors K P, ‖expSum f c X t‖ ^ 2) =
      (P : ℝ) ^ deg K * ∑ x ∈ box K c X, (f x * bump c X x) ^ 2 := by
  have hs (x : 𝓞 K) (hx : x ∈ box K c X) (y : 𝓞 K) (hy : y ∈ box K c X) :
      ht (x - y) < P := by
    have hp : 2 * (X : ℝ) < P := by exact_mod_cast hP
    have h := ht_sub_le (x - center K c X) (y - center K c X)
    rw [sub_sub_sub_cancel_right] at h
    linarith only [h, mem_box.mp hx, mem_box.mp hy, hp]
  simpa only [expSum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    sum_norm_sq_wave (by omega : 0 < P) (box K c X) (fun x => ((f x * bump c X x : ℝ) : ℂ)) hs

/-- The sum of three weights after eliminating the last variable by the
additive relation. A weight on the third set must vanish off it. -/
theorem sum_tors_triple {P : ℕ} (hP : 0 < P) (S D : Finset (𝓞 K)) (f g : 𝓞 K → ℂ)
    (z : 𝓞 K) (hg : ∀ w ∉ D, g w = 0)
    (hs : ∀ x ∈ S, ∀ y ∈ S, ∀ w ∈ D, ht (x + y + w - z) < P) :
    (∑ t ∈ tors K P, (∑ x ∈ S, f x * wave t x) ^ 2 *
      (∑ w ∈ D, g w * wave t w) * wave t (-z)) =
      (P : ℂ) ^ deg K * ∑ x ∈ S, ∑ y ∈ S, f x * f y * g (z - (x + y)) := by
  have hterm (t : Fr K) :
      (∑ x ∈ S, f x * wave t x) ^ 2 * (∑ w ∈ D, g w * wave t w) * wave t (-z) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ w ∈ D, f x * f y * g w * wave t (x + y + w - z) := by
    rw [sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun w _ => ?_
    simp only [sub_eq_add_neg, wave_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ w ∈ D, if w = z - (x + y) then (P : ℂ) ^ deg K * (f x * f y * g w) else 0 := by
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [← Finset.mul_sum, sum_wave_tors hP (hs x hx y hy w hw)]
      have h : x + y + w - z = 0 ↔ w = z - (x + y) := by
        rw [sub_eq_zero, eq_sub_iff_add_eq, add_comm w]
      rw [h]
      split <;> ring
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hn
        rw [hg _ hn, mul_zero, mul_zero]

theorem center_cancel (K : Type) [Field K] [NumberField K] (c : ℤ) (X : ℕ) :
    center K c X + center K c X + center K (-2 * c) X = 0 := by
  unfold center
  push_cast
  ring

theorem box_triple_ht {c : ℤ} {X : ℕ} {x y w : 𝓞 K}
    (hx : x ∈ box K c X) (hy : y ∈ box K c X) (hw : w ∈ box K (-2 * c) X) :
    ht (x + y + w) ≤ 3 * X := by
  let a := center K c X
  let b := center K (-2 * c) X
  have he : x + y + w = (x - a) + (y - a) + (w - b) := by
    have hab : a + a + b = 0 := center_cancel K c X
    linear_combination hab
  rw [he]
  exact (ht_add_le _ _).trans ((add_le_add
    ((ht_add_le _ _).trans (add_le_add (mem_box.mp hx) (mem_box.mp hy)))
      (mem_box.mp hw)).trans (by linarith))

theorem expSum_triple {P X : ℕ} (hX : 0 < X) (hP : 10 * X ≤ P)
    (f : 𝓞 K → ℝ) (c : ℤ) (z : 𝓞 K) (hz : ht z ≤ X) :
    (∑ t ∈ tors K P, (expSum f c X t) ^ 2 * expSum f (-2 * c) X t * wave t (-z)) =
      (((P : ℝ) ^ deg K * ∑ x ∈ box K c X, ∑ y ∈ box K c X,
      (f x * bump c X x) * (f y * bump c X y) *
        (f (z - (x + y)) * bump (-2 * c) X (z - (x + y))) : ℝ) : ℂ) := by
  refine (sum_tors_triple (by omega : 0 < P) (box K c X) (box K (-2 * c) X)
    (fun x => ((f x * bump c X x : ℝ) : ℂ))
    (fun x => ((f x * bump (-2 * c) X x : ℝ) : ℂ)) z ?_ ?_).trans ?_
  · intro w hw
    rw [bump_eq_zero_of_notMem_box hX hw]
    simp
  · intro x hx y hy w hw
    have hp : 10 * (X : ℝ) ≤ P := by exact_mod_cast hP
    have hpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    exact (ht_sub_le _ _).trans_lt (by linarith only [box_triple_ht hx hy hw, hz, hp, hpos])
  · simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]

end CMGoldNine
end
