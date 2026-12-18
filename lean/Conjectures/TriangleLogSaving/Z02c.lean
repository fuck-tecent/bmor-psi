import Conjectures.TriangleLogSaving.Z02c.PrimeGap186Data.CapData12
import Conjectures.TriangleLogSaving.Z02c.PrimeGap186Data.CapData13
import Conjectures.TriangleLogSaving.Z02c.PrimeGap186Data.CapData14
import Mathlib

open MeasureTheory

namespace TriangleZ

theorem split_integral (N H : ℝ) (K : ℕ) (f g : ℝ → ℝ)
    (hN : 4 ≤ N) (hH : 1 ≤ H) (hHN : H ≤ N / 4) (hK : N / 2 ^ K < 2 * H)
    (hg : ∀ x, 0 ≤ g x)
    (hi : ∀ r : ℕ, r < K →
      IntervalIntegrable g volume (N / 2 ^ r) (2 * (N / 2 ^ r)))
    (hf : IntervalIntegrable f volume (4 * H) (2 * N))
    (hfg : ∀ x, 0 ≤ x → f x ≤ 2 * g x + 2) :
    (∫ x in (4 * H)..(2 * N), f x) ≤
      2 * (∑ r ∈ (Finset.range K).filter (fun r : ℕ => 2 * H ≤ N / 2 ^ r),
        ∫ x in (N / 2 ^ r)..(2 * (N / 2 ^ r)), g x) + 4 * N := by
  let X : ℕ → ℝ := fun r => N / 2 ^ r
  let D (r : ℕ) := ∫ x in X r..(2 * X r), g x
  have split : ∀ r : ℕ, r ≤ K →
      IntervalIntegrable g volume (2 * X r) (2 * N) ∧
      (∫ x in (2 * X r)..(2 * N), g x) = ∑ i ∈ Finset.range r, D i := by
    intro r hr
    induction r with
    | zero => simp [X]
    | succ r ihr =>
      obtain ⟨hpre, he⟩ := ihr (by omega)
      have hcur := hi r hr
      have hs : 2 * X (r + 1) = X r := by
        dsimp [X]
        rw [pow_succ]
        ring
      rw [hs]
      refine ⟨hcur.trans hpre, ?_⟩
      rw [Finset.sum_range_succ, ← he, add_comm]
      exact (intervalIntegral.integral_add_adjacent_intervals hcur hpre).symm
  have hex : ∃ r, X r < 2 * H := ⟨K, hK⟩
  let m := Nat.find hex
  have hm : m ≤ K := Nat.find_min' hex hK
  have hmH : 2 * X m ≤ 4 * H := by
    have : X m < 2 * H := Nat.find_spec hex
    linarith
  have hHN' : 4 * H ≤ 2 * N := by linarith
  obtain ⟨hint, heq⟩ := split m hm
  have hint' : IntervalIntegrable g volume (4 * H) (2 * N) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le hHN', Set.uIcc_of_le (hmH.trans hHN')]
    exact Set.Icc_subset_Icc_left hmH
  have hsmall : (∫ x in (4 * H)..(2 * N), g x) ≤
      ∑ i ∈ (Finset.range K).filter (fun i => 2 * H ≤ X i), D i := by
    refine (intervalIntegral.integral_mono_interval hmH hHN' le_rfl
      (Filter.Eventually.of_forall hg) hint).trans ?_
    rw [heq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i h
      have hi' : i < m := Finset.mem_range.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hi' hm),
        le_of_not_gt (Nat.find_min hex hi')⟩
    · intro i _ _
      have hx : 0 ≤ X i := by unfold X; positivity
      exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => hg x)
  have hc : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume (4 * H) (2 * N) :=
    intervalIntegrable_const
  have hbound := intervalIntegral.integral_mono_on hHN' hf ((hint'.const_mul 2).add hc)
    (fun x hx => hfg x (by linarith [hx.1]))
  rw [intervalIntegral.integral_add (hint'.const_mul 2) hc,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hbound
  refine hbound.trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left hsmall (by norm_num)) (by linarith)

end TriangleZ

namespace TriangleZ

open Finset

theorem point {z : ℕ → ℝ} {H x v : ℝ} (hx : 0 ≤ x) (hH : 0 ≤ H)
    (hv : 0 ≤ v ∧ v ≤ 1) :
    let E : ℝ → ℝ := fun t => if t < 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, z n
    let psi : ℝ → ℝ := fun t => if t < 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (z n + 1)
    (v * (E (x + H) - E x)) ^ 2 ≤ 2 * (psi (x + H) - psi x - H) ^ 2 + 2 := by
  dsimp only
  have h (y : ℝ) (hy : 0 ≤ y) :
      (if y < 0 then (0 : ℝ) else ∑ n ∈ Icc 1 ⌊y⌋₊, (z n + 1)) =
      (if y < 0 then (0 : ℝ) else ∑ n ∈ Icc 1 ⌊y⌋₊, z n) + (⌊y⌋₊ : ℝ) := by
    rw [ite_eq_right (not_lt.mpr hy), ite_eq_right (not_lt.mpr hy), sum_add_distrib]
    simp
  rw [h (x + H) (add_nonneg hx hH), h x hx]
  let a : ℝ := (if x + H < 0 then 0 else ∑ n ∈ Icc 1 ⌊x + H⌋₊, z n) -
    (if x < 0 then 0 else ∑ n ∈ Icc 1 ⌊x⌋₊, z n)
  let b : ℝ := (⌊x + H⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) - H
  have hb : |b| ≤ 1 := by
    apply abs_le.mpr
    dsimp only [b]
    constructor
    · linarith [Nat.lt_floor_add_one (x + H), Nat.floor_le hx]
    · linarith [Nat.lt_floor_add_one x, Nat.floor_le (add_nonneg hx hH)]
  have hb2 : b^2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hfinal : (v * a)^2 ≤ 2 * (a + b)^2 + 2 := by
    calc
      _ ≤ a^2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg a)
          (by simpa using pow_le_pow_left₀ hv.1 hv.2 2)
      _ ≤ _ := by nlinarith only [hb2, sq_nonneg (a + 2*b)]
  convert hfinal using 1
  dsimp only [a, b]
  ring

end TriangleZ

theorem Conjectures.TriangleLogSaving.Z02c : (∀ (N H : ℝ) (z : ℕ → ℝ) (v : ℝ → ℝ) (K : ℕ),
  4 ≤ N → 1 ≤ H → H ≤ N / 4 →
  (N : ℝ) / (2 : ℝ) ^ K < 2 * H →
  (∀ x : ℝ, 0 ≤ v x ∧ v x ≤ 1) →
  let E : ℝ → ℝ := fun t => if t < 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, z n
  let psi : ℝ → ℝ := fun t => if t < 0 then 0 else ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (z n + 1)
  let J : ℝ → ℝ := fun X => ∫ x in X..(2 * X), (psi (x + H) - psi x - H) ^ 2
  (∀ r : ℕ, r < K →
    IntervalIntegrable (fun x : ℝ => (E (x + H) - E x) ^ 2)
      MeasureTheory.volume (N / (2 : ℝ) ^ r) (2 * (N / (2 : ℝ) ^ r)) ∧
    IntervalIntegrable (fun x : ℝ => (psi (x + H) - psi x - H) ^ 2)
      MeasureTheory.volume (N / (2 : ℝ) ^ r) (2 * (N / (2 : ℝ) ^ r))) →
  IntervalIntegrable (fun x : ℝ => (v x * (E (x + H) - E x)) ^ 2)
    MeasureTheory.volume (4 * H) (2 * N) →
  (∫ x in (4 * H)..(2 * N), (v x * (E (x + H) - E x)) ^ 2)
    ≤ 2 * (∑ r ∈ (Finset.range K).filter (fun r : ℕ => 2 * H ≤ N / (2 : ℝ) ^ r),
            J (N / (2 : ℝ) ^ r)) + 4 * N) := by
  intro N H z v K hN hH hHN hK hv E psi J hi hf
  exact TriangleZ.split_integral N H K
    (fun x => (v x * (E (x + H) - E x)) ^ 2)
    (fun x => (psi (x + H) - psi x - H) ^ 2) hN hH hHN hK
    (fun x => sq_nonneg _) (fun r hr => (hi r hr).2) hf
    (fun x hx => TriangleZ.point (z := z) (H := H) hx (by linarith) (hv x))
