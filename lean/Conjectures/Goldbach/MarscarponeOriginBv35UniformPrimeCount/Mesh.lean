import Conjectures.Goldbach.MarscarponeOriginBv35UniformPrimeCount.Powers

namespace OriginBV
open Finset Real
noncomputable section

def node (X H j : ℕ) := min (2 * X) (X + j * H)

lemma node_bounds (X H j : ℕ) : X ≤ node X H j ∧ node X H j ≤ 2 * X := by
  unfold node
  omega

lemma bracket {X H N : ℕ} (hH : 0 < (H : ℝ)) (hN : (X : ℝ) ≤ N * (H : ℝ))
    {t : ℝ} (h1 : X ≤ t) (h2 : t ≤ 2 * X) :
    ∃ j ∈ range (N + 2), j + 1 ∈ range (N + 2) ∧
      node X H j ≤ t ∧ t ≤ node X H (j + 1) ∧
      t - node X H j ≤ H ∧ (node X H (j + 1) : ℝ) - t ≤ H := by
  let j := ⌊(t - X) / H⌋₊
  have hlow : (j : ℝ) ≤ (t - X) / H := Nat.floor_le (div_nonneg (by linarith) hH.le)
  have hhigh : (t - X) / H < j + (1 : ℝ) := Nat.lt_floor_add_one _
  have hj : j ≤ N := Nat.cast_le (α := ℝ) |>.mp
    (hlow.trans ((div_le_iff₀ hH).mpr (by linarith)))
  rw [le_div_iff₀ hH] at hlow
  rw [div_lt_iff₀ hH] at hhigh
  refine ⟨j, mem_range.mpr (by omega), mem_range.mpr (by omega), ?_⟩
  simp only [node, Nat.cast_min, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [min_eq_right (show (X : ℝ) + j * (H : ℝ) ≤ 2 * X by linarith)]
  refine ⟨by linarith, le_min h2 (by linarith), by linarith, ?_⟩
  exact sub_le_iff_le_add.mpr ((min_le_right _ _).trans (by linarith))

lemma psi_mono (q a : ℕ) : Monotone (psi q a) := by
  intro x y hxy
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Icc_subset_Icc_right (Nat.floor_mono hxy)))
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

lemma interpolate {X H N q a : ℕ} {B : ℝ} (hH : 0 < (H : ℝ)) (hN : (X : ℝ) ≤ N * (H : ℝ))
    (hb : ∀ j ∈ range (N + 2),
      |psi q a (node X H j) - (node X H j : ℝ) / q.totient| ≤ B)
    {t : ℝ} (h1 : X ≤ t) (h2 : t ≤ 2 * X) :
    |psi q a t - t / q.totient| ≤ B + H * (1 / (q.totient : ℝ)) := by
  obtain ⟨j, hj, hj', hl, hu, hl', hu'⟩ := bracket hH hN h1 h2
  have hp : 0 ≤ (q.totient : ℝ) := by positivity
  rw [mul_one_div, abs_le]
  have lb := div_le_div_of_nonneg_right hl' hp
  have ub := div_le_div_of_nonneg_right hu' hp
  rw [sub_div] at lb ub
  constructor
  · linarith [(abs_le.mp (hb j hj)).1, psi_mono q a hl]
  · linarith [(abs_le.mp (hb (j+1) hj')).2, psi_mono q a hu]

def Point (X : ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ q ∈ Icc 1 (cutoff X), ∀ a : ℕ, Nat.Coprime a q →
    |psi q a X - (X : ℝ) / (q.totient : ℝ)| ≤ B q

lemma point_nonneg {X : ℕ} {B : ℕ → ℝ} (h : Point X B) {q : ℕ} (hq : q ∈ Icc 1 (cutoff X)) :
    0 ≤ B q := (abs_nonneg _).trans (h q hq 1 (Nat.coprime_one_left _))

lemma cutoff_mono : Monotone cutoff := by
  intro X Y hXY
  exact Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hXY) (by norm_num))

lemma sum_nodes {X H N : ℕ} (B : ℕ → ℕ → ℝ)
    (hb : ∀ j, Point (node X H j) (B j))
    (q : ℕ) (hq : q ∈ Icc 1 (cutoff X)) (a : ℕ) (ha : Nat.Coprime a q)
    (j : ℕ) (hj : j ∈ range (N + 2)) :
    |psi q a (node X H j) - (node X H j : ℝ) / q.totient| ≤
      ∑ i ∈ range (N + 2), B i q := by
  have h (i : ℕ) : q ∈ Icc 1 (cutoff (node X H i)) :=
    Icc_subset_Icc_right (cutoff_mono (node_bounds X H i).1) hq
  exact (hb j q (h j) a ha).trans
    (single_le_sum (f := fun i => B i q) (fun i _ => point_nonneg (hb i) (h i)) hj)

end
end OriginBV
