import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.Dynamics.PeriodicPts.Defs

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchOrbit.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
For a periodic orbit of length d in characteristic p, sum the phases once
around the orbit. At time d*n the trace is n times this sum. If the sum is
zero the Euler factor is (1-T^d)/(1-T^d)^p. Otherwise the Euler factor is
(1-T^d)/(1-T^(p*d)). We work with integral power series throughout.
-/

noncomputable section
open scoped Classical
open Function

namespace Dwork.Birch.Orbit

variable {K : Type*} [Field K]

def contribution (p : ℕ) (t : K) : ℤ := (if t = 0 then (p : ℤ) else 0) - 1

private def piece (p d : ℕ) (t : K) : PowerSeries ℤ :=
  oneSubXPow d * if t = 0 then invOneSubXPow d ^ p else invOneSubXPow (p * d)

private def counts (p d : ℕ) (t : K) : PowerSeries ℤ :=
  PowerSeries.mk (fun m => if m = 0 then 0 else (d : ℤ) *
    if d ∣ m then contribution p ((↑(m / d) : K) * t) else 0)

private lemma constant_piece (p d : ℕ) (t : K) (hd : 0 < d) :
    PowerSeries.constantCoeff (piece p d t) = 1 := by
  rw [piece, map_mul, constantCoeff_oneSubXPow hd]
  split <;> simp

private theorem piece_derivative (p d : ℕ) [Fact p.Prime] [CharP K p] (t : K) (hd : 0 < d) :
    PowerSeries.X * PowerSeries.derivative (piece p d t) =
      counts p d t * piece p d t := by
  unfold piece
  by_cases ht : t = 0
  · rw [ite_eq_left ht, X_mul_derivative_mul_eq (X_mul_derivative_oneSubXPow hd)
      (X_mul_derivative_pow_eq (X_mul_derivative_invOneSubXPow hd) p)]
    congr 1
    ext m
    simp only [counts, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, contribution,
      ht, mul_zero, ↓reduceIte]
    by_cases hm : m = 0
    · simp [hm]
    simp only [hm, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
    split <;> ring
  · rw [ite_eq_right ht, X_mul_derivative_mul_eq (X_mul_derivative_oneSubXPow hd)
      (X_mul_derivative_invOneSubXPow (Nat.mul_pos (Fact.out : p.Prime).pos hd))]
    congr 1
    ext m
    simp only [counts, map_add, PowerSeries.coeff_mk]
    by_cases hm : m = 0
    · simp [hm]
    by_cases h : d ∣ m
    · obtain ⟨n, rfl⟩ := h
      have hdiv : p * d ∣ d * n ↔ p ∣ n := by
        rw [mul_comm p, Nat.mul_dvd_mul_iff_left hd]
      simp only [hm, ne_eq, not_false_eq_true, true_and, dvd_mul_right, hdiv, ↓reduceIte,
        contribution, Nat.mul_div_cancel_left _ hd, mul_eq_zero, ht, or_false,
        CharP.cast_eq_zero_iff K p, Nat.cast_mul]
      split <;> ring
    · have h' : ¬ p * d ∣ m := fun h' => h ((Nat.dvd_mul_left d p).trans h')
      simp [h, h', hm]

variable {X : Type*}

private def cycle (σ : X → X) (x : X) : Finset X :=
  (Finset.range (minimalPeriod σ x)).image (fun i => σ^[i] x)

private theorem cycle_inj (σ : X → X) (x : X) :
    Set.InjOn (fun i => σ^[i] x) (↑(Finset.range (minimalPeriod σ x))) := by
  intro m hm n hn h
  exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.mp hm) (Finset.mem_range.mp hn) h

private theorem cycle_card (σ : X → X) (x : X) :
    (cycle σ x).card = minimalPeriod σ x := by
  rw [cycle, Finset.card_image_of_injOn (cycle_inj σ x), Finset.card_range]

private theorem cycle_self {σ : X → X} {x : X} (hx : x ∈ periodicPts σ) :
    x ∈ cycle σ x :=
  Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts hx), rfl⟩

private theorem cycle_iter {σ : X → X} {x : X} (hx : x ∈ periodicPts σ) (n : ℕ) :
    cycle σ (σ^[n] x) = cycle σ x := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨(j + n) % minimalPeriod σ x, Finset.mem_range.mpr
      (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx)),
      iterate_mod_minimalPeriod_eq.trans (iterate_add_apply σ j n x)⟩
  · rw [cycle_card, cycle_card, minimalPeriod_apply_iterate hx]

private theorem sum_repeats (σ : X → X) (g : X → K) (x : X) (n : ℕ) :
    (∑ i ∈ Finset.range (minimalPeriod σ x * n), g (σ^[i] x)) =
      (n : K) * ∑ y ∈ cycle σ x, g y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    congr 1
    rw [cycle, Finset.sum_image (cycle_inj σ x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm, iterate_add_apply, ((isPeriodicPt_minimalPeriod σ x).mul_const n).eq]

def weight (p : ℕ) (σ : X → X) (g : X → K) (m : ℕ) (x : X) : ℤ :=
  if σ^[m] x = x then contribution p (∑ i ∈ Finset.range m, g (σ^[i] x)) else 0

private theorem weight_cycle (p : ℕ) (σ : X → X) (g : X → K) (m : ℕ) (x : X)
    (hx : x ∈ periodicPts σ) :
    weight p σ g m x = if (cycle σ x).card ∣ m then
        contribution p ((↑(m / (cycle σ x).card) : K) * ∑ y ∈ cycle σ x, g y)
      else 0 := by
  have hiff : σ^[m] x = x ↔ minimalPeriod σ x ∣ m := isPeriodicPt_iff_minimalPeriod_dvd
  simp only [weight, cycle_card, hiff]
  split
  · rename_i h
    obtain ⟨n, rfl⟩ := h
    rw [sum_repeats, Nat.mul_div_cancel_left _ (minimalPeriod_pos_of_mem_periodicPts hx)]
  · rfl


private theorem fiber_eq {A : Finset X} {σ : X → X}
    (hp : ∀ x ∈ A, x ∈ periodicPts σ)
    (hi : ∀ x ∈ A, ∀ n, σ^[n] x ∈ A) {O : Finset X} (ho : O ∈ A.image (cycle σ)) :
    (A.filter fun x => cycle σ x = O) = O := by
  ext x
  constructor
  · intro hx
    obtain ⟨h, rfl⟩ := Finset.mem_filter.mp hx
    exact cycle_self (hp x h)
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨hi y hy i, cycle_iter (hp y hy) i⟩

/-- Logarithmic derivative on a finite, invariant union of periodic orbits. -/
theorem euler (p : ℕ) [Fact p.Prime] [CharP K p] (σ : X → X) (g : X → K) (A : Finset X)
    (hp : ∀ x ∈ A, x ∈ periodicPts σ)
    (hi : ∀ x ∈ A, ∀ n, σ^[n] x ∈ A) :
    ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      PowerSeries.X * PowerSeries.derivative G =
        PowerSeries.mk (fun m => if m = 0 then 0 else ∑ x ∈ A, weight p σ g m x) * G := by
  let I := A.image (cycle σ)
  let F (O : Finset X) := piece p O.card (∑ x ∈ O, g x)
  let L (O : Finset X) := counts p O.card (∑ x ∈ O, g x)
  have hpos : ∀ O ∈ I, 0 < O.card := by
    intro O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    rw [cycle_card]
    exact minimalPeriod_pos_of_mem_periodicPts (hp x hx)
  refine ⟨∏ O ∈ I, F O, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun O hO => constant_piece p O.card _ (hpos O hO)
  rw [X_mul_derivative_prod_eq I F L (fun O hO => piece_derivative p O.card _ (hpos O hO))]
  congr 1
  ext m
  rw [map_sum, PowerSeries.coeff_mk]
  by_cases hm : m = 0
  · simp [L, counts, hm]
  rw [ite_eq_right hm, ← Finset.sum_fiberwise_of_maps_to
      (s := A) (t := I) (g := cycle σ) (fun x hx => Finset.mem_image_of_mem _ hx)]
  refine Finset.sum_congr rfl fun O hO => ?_
  have hc (x : X) (hx : x ∈ A.filter fun y => cycle σ y = O) :
      weight p σ g m x =
      if O.card ∣ m then contribution p ((↑(m / O.card) : K) * ∑ y ∈ O, g y) else 0 := by
    obtain ⟨h, he⟩ := Finset.mem_filter.mp hx
    rw [weight_cycle p σ g m x (hp x h), he]
  rw [Finset.sum_congr rfl hc, fiber_eq hp hi hO, Finset.sum_const, nsmul_eq_mul]
  simp only [L, counts, PowerSeries.coeff_mk, ite_eq_right hm]

end Dwork.Birch.Orbit
