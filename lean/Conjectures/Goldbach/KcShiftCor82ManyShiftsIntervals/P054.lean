import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P032
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Step3.
Source SHA256 bfd472c445cee063cd0ba157e8492a293e9826c6eea52f0f02de3fc6f66b6de1; Git blob 968d0b9504c8e17718e671519b3159a760aa305e.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Step 3 of Proposition I.8.3 at a fixed shift: one modulus (H1)

(A) `residue_of_dvd`: for `a` and `N` coprime to `m`, the condition `m ∣ a q + N` fixes the
residue class of `q` modulo `m`, and this class is coprime to `m`.

(B) `step3_progression`: Abel summation of a monotone weight `0 ≤ w ≤ B` over the primes
of one reduced residue class, compared with all primes divided by `φ(m)`.  The running sums
are controlled by the maximal progression errors `E(Y; m)` and `E(Y; 1)` of ChenCore.
-/

namespace KcShiftP71.TypeI

open Finset

/-- (A) The residue class of `q` forced by `m ∣ a q + N`. -/
theorem residue_of_dvd (a m : ℕ) (N : ℤ) (hm : 1 ≤ m) (ha : Nat.Coprime a m)
    (hN : Int.gcd N m = 1) :
    ∃ c : ℕ, c < m ∧ Nat.Coprime c m ∧
      ∀ q : ℕ, ((m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N ↔ Nat.mod q m = c) := by
  have : NeZero m := ⟨by omega⟩
  let ua : (ZMod m)ˣ := ZMod.unitOfCoprime a ha
  have hNabs : Nat.Coprime N.natAbs m := by
    have h := hN
    unfold Int.gcd at h
    simpa using h
  let un : (ZMod m)ˣ := ZMod.unitOfCoprime N.natAbs hNabs
  have hNcast : ((N : ℤ) : ZMod m) = (un : ZMod m) ∨ ((N : ℤ) : ZMod m) = -(un : ZMod m) := by
    rcases Int.natAbs_eq N with h | h
    · left
      rw [h]
      simp [un]
    · right
      rw [h]
      simp [un]
  obtain ⟨v, hv⟩ : ∃ v : (ZMod m)ˣ, (v : ZMod m) = -((N : ℤ) : ZMod m) * ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) := by
    rcases hNcast with h | h
    · exact ⟨-un * ua⁻¹, by rw [h]; push_cast; ring⟩
    · exact ⟨un * ua⁻¹, by rw [h]; push_cast; ring⟩
  refine ⟨(v : ZMod m).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime v, fun q => ?_⟩
  have hua : (ua : ZMod m) = (a : ZMod m) := by simp [ua]
  have key : (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N ↔ (q : ZMod m) = (v : ZMod m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hv]
    constructor
    · intro h
      have h2 : (a : ZMod m) * (q : ZMod m) = -((N : ℤ) : ZMod m) := eq_neg_of_add_eq_zero_left h
      calc (q : ZMod m) = ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) * ((a : ZMod m) * (q : ZMod m)) := by
            rw [← hua, ← mul_assoc, Units.inv_mul, one_mul]
        _ = -((N : ℤ) : ZMod m) * ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) := by rw [h2]; ring
    · intro h
      rw [h, ← hua]
      have : (ua : ZMod m) * ((ua⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv ua
      linear_combination (-((N : ℤ) : ZMod m)) * this
  rw [key]
  constructor
  · intro h
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast] at h2
    exact h2
  · intro h
    have h2 : (q : ZMod m) = (((v : ZMod m).val : ℕ) : ZMod m) := by
      rw [ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt (ZMod.val_lt (v : ZMod m))]
      exact h
    rw [h2, ZMod.natCast_zmod_val]

/-- Counting primes in a class as a sum of indicators. -/
theorem primeAPCount_eq_sum (t m c : ℕ) :
    (ChenCore.primeAPCount (t : ℝ) m c : ℝ) =
      ∑ n ∈ Ioc 0 t, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) := by
  unfold ChenCore.primeAPCount
  rw [Nat.floor_natCast, Finset.sum_boole]
  rfl

/-- The modulus `1`: all primes. -/
theorem primeAPCount_one_eq_sum (t : ℕ) :
    (ChenCore.primeAPCount (t : ℝ) 1 0 : ℝ) =
      ∑ n ∈ Ioc 0 t, (if n.Prime then (1 : ℝ) else 0) := by
  rw [primeAPCount_eq_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : Nat.mod n 1 = 0 := Nat.mod_one n
  simp only [h, and_true]

theorem sum_Ioc_sub (f : ℕ → ℝ) {lo t : ℕ} (h : lo ≤ t) :
    ∑ n ∈ Ioc lo t, f n = ∑ n ∈ Ioc 0 t, f n - ∑ n ∈ Ioc 0 lo, f n := by
  rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le lo) h]
  ring

/-- (B) Abel summation over one reduced residue class. -/
theorem step3_progression (Y : ℝ) (hY : 0 ≤ Y) (m : ℕ) (hm : 1 ≤ m) (c : ℕ) (hc : c < m)
    (hcop : Nat.Coprime c m)
    (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ Y) (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n) (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1)) :
    |∑ q ∈ Finset.Ioc lo hi, (if q.Prime ∧ Nat.mod q m = c then w q else 0) -
       (1 / (m.totient : ℝ)) * ∑ q ∈ Finset.Ioc lo hi, (if q.Prime then w q else 0)| ≤
     4 * B * (ChenCore.maxPrimeAPError Y m + ChenCore.maxPrimeAPError Y 1 / (m.totient : ℝ)) := by
  set φ : ℝ := (m.totient : ℝ) with hφ
  have hφpos : 0 < φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (by omega)
  let cf : ℕ → ℝ := fun n =>
    (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - (1 / φ) * (if n.Prime then (1 : ℝ) else 0)
  have hsum : ∑ q ∈ Finset.Ioc lo hi, (if q.Prime ∧ Nat.mod q m = c then w q else 0) -
      (1 / φ) * ∑ q ∈ Finset.Ioc lo hi, (if q.Prime then w q else 0) =
      ∑ n ∈ Ioc lo hi, cf n * w n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [cf]
    split_ifs <;> ring
  rw [hsum]
  set Em := ChenCore.maxPrimeAPError Y m
  set E1 := ChenCore.maxPrimeAPError Y 1
  have hcop1 : Nat.Coprime 0 1 := by norm_num
  have htot1 : ((Nat.totient 1 : ℕ) : ℝ) = 1 := by simp
  -- endpoint errors
  have hA : ∀ t : ℕ, t ≤ hi →
      |∑ n ∈ Ioc 0 t, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - ChenCore.li2 t / φ| ≤ Em := by
    intro t ht
    rw [← primeAPCount_eq_sum]
    exact PrimeBV.abs_primeAPCount_sub_li2_le_max (Nat.cast_nonneg t)
      (le_trans (by exact_mod_cast ht) hhi) hc hcop
  have hB1 : ∀ t : ℕ, t ≤ hi →
      |∑ n ∈ Ioc 0 t, (if n.Prime then (1 : ℝ) else 0) - ChenCore.li2 t| ≤ E1 := by
    intro t ht
    rw [← primeAPCount_one_eq_sum]
    have h := PrimeBV.abs_primeAPCount_sub_li2_le_max (X := Y) (x := (t : ℝ)) (Nat.cast_nonneg t)
      (le_trans (by exact_mod_cast ht) hhi) (q := 1) (c := 0) (by norm_num) hcop1
    rwa [htot1, div_one] at h
  have hD : ∀ t, lo ≤ t → t ≤ hi → |∑ n ∈ Ioc lo t, cf n| ≤ 2 * (Em + E1 / φ) := by
    intro t hlt hth
    have hsplit : ∑ n ∈ Ioc lo t, cf n =
        ((∑ n ∈ Ioc 0 t, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - ChenCore.li2 t / φ) -
          (∑ n ∈ Ioc 0 lo, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - ChenCore.li2 lo / φ)) -
        (1 / φ) * ((∑ n ∈ Ioc 0 t, (if n.Prime then (1 : ℝ) else 0) - ChenCore.li2 t) -
          (∑ n ∈ Ioc 0 lo, (if n.Prime then (1 : ℝ) else 0) - ChenCore.li2 lo)) := by
      rw [sum_Ioc_sub cf hlt]
      simp only [cf, Finset.sum_sub_distrib, ← Finset.mul_sum]
      field_simp
      ring
    rw [hsplit]
    have h1 := hA t hth
    have h2 := hA lo (le_trans hlt hth)
    have h3 := hB1 t hth
    have h4 := hB1 lo (le_trans hlt hth)
    have hinv : 0 < 1 / φ := by positivity
    set a1 := ∑ n ∈ Ioc 0 t, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - ChenCore.li2 t / φ
    set a2 := ∑ n ∈ Ioc 0 lo, (if n.Prime ∧ Nat.mod n m = c then (1 : ℝ) else 0) - ChenCore.li2 lo / φ
    set b1 := ∑ n ∈ Ioc 0 t, (if n.Prime then (1 : ℝ) else 0) - ChenCore.li2 t
    set b2 := ∑ n ∈ Ioc 0 lo, (if n.Prime then (1 : ℝ) else 0) - ChenCore.li2 lo
    have hb : |(1 / φ) * (b1 - b2)| ≤ (1 / φ) * (2 * E1) := by
      rw [abs_mul, abs_of_pos hinv]
      apply mul_le_mul_of_nonneg_left _ hinv.le
      calc |b1 - b2| ≤ |b1| + |b2| := abs_sub _ _
        _ ≤ 2 * E1 := by linarith
    have hE1 : (1 / φ) * (2 * E1) = 2 * (E1 / φ) := by field_simp
    calc |a1 - a2 - 1 / φ * (b1 - b2)| ≤ |a1| + |a2| + |(1 / φ) * (b1 - b2)| := by
          have := abs_sub (a1 - a2) (1 / φ * (b1 - b2))
          have := abs_sub a1 a2
          linarith
      _ ≤ 2 * (Em + E1 / φ) := by linarith
  have hres := abel_bound cf w lo hi hlh B (2 * (Em + E1 / φ)) hB hw0 hwB hmono hD
  calc |∑ n ∈ Ioc lo hi, cf n * w n| ≤ 2 * B * (2 * (Em + E1 / φ)) := hres
    _ = 4 * B * (Em + E1 / φ) := by ring

end KcShiftP71.TypeI

end SourcePart001

