import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.Admissible

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def slot (t : ℝ) : ℕ := ⌊t * resolution⌋₊

theorem slot_bounds {t : ℝ} (ht : 0≤t) :
    height (slot t) ≤ t ∧ t < height (slot t+1) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr res_pos
  rw [height,height,div_le_iff₀ hp,lt_div_iff₀ hp,Nat.cast_add_one]
  exact ⟨Nat.floor_le (mul_nonneg ht hp.le),Nat.lt_floor_add_one _⟩

theorem slot_error {t : ℝ} (ht : 0≤t) : t ≤ height (slot t) + 1/1000000 := by
  have hh := (slot_bounds ht).2
  rw [height,Nat.cast_add_one,add_div] at hh
  unfold height
  have he : (1:ℝ)/resolution ≤ 1/1000000 := by norm_num [resolution,stepCount]
  linarith

variable {w t : Fin m → ℝ}

def packed (t : Fin m → ℝ) (o : Fin m) (i : Fin m) :=
  slot (t i) + if i=o then whole * stepCount - ∑ j, slot (t j) else 0

theorem packed_le (t : Fin m → ℝ) (o i : Fin m) : slot (t i) ≤ packed t o i := Nat.le_add_right ..

theorem packed_sum (hs : sized w univ) (ht : ∀ i, 0 ≤ t i)
    (hw : ∀ i, t i ≤ w i) (o : Fin m) :
    ∑ i, packed t o i = whole*stepCount := by
  have h : ∑ j, slot (t j) ≤ whole*stepCount := by
    rw [← height_iff, ← height_sum (fun j => slot (t j)) univ,height_num]
    have hh : mass (fun j => height (slot (t j))) univ ≤ mass w univ :=
      sum_le_sum fun j _ => (slot_bounds (ht j)).1.trans (hw j)
    norm_num [whole]
    linarith [hs.2]
  simp only [packed,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  omega

theorem packed_monotone (hm : Monotone t) {o : Fin m} (ho : ∀ i, i≤o) :
    Monotone (packed t o) := by
  intro i j hij
  by_cases hi : i=o
  · rw [le_antisymm hij (hi ▸ ho j : j ≤ i)]
  unfold packed
  rw [if_neg hi,add_zero]
  apply le_trans _ (Nat.le_add_right ..)
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (hm hij) (Nat.cast_nonneg resolution))

structure Fit (x : Fin m → ℕ) (o : Fin m) (t : Fin m → ℝ) : Prop where
  minimum : ∀ i, narrow*stepCount ≤ x i
  cell : ∀ i, i ≠ o → height (x i) ≤ t i ∧ t i < height (x i+1)
  last : 999/1000 * height (x o) ≤ t o

theorem pack_fit {o : Fin m} (ho : ∀ i, i≤o) (hm : m ≤ 22)
    (hs : sized w univ) (ha : ¬accessible w univ) (hr : ∀ i, tiny ≤ w i)
    (ht : ∀ i, 0 ≤ t i) (htw : ∀ i, t i ≤ w i) (he : ∀ i, w i ≤ t i + 1/1000000)
    (hmono : Monotone t) :
    Fit (packed t o) o t ∧
    state (initial m) 1 0 (packed t o) (contribution (packed t o) (weightLoss w)) := by
  let x := packed t o
  have hsum := packed_sum hs ht htw o
  have hlow (i : Fin m) : w i ≤ height (x i)+1/500000 := by
    have h := height_iff.mpr (packed_le t o i)
    change w i ≤ height (packed t o i) + 1/500000
    linarith [slot_error (ht i),he i]
  have hmin (i : Fin m) : narrow*stepCount ≤ x i := by
    rw [← height_iff,height_num]
    have hh := hr i
    unfold tiny at hh
    norm_num [narrow]
    linarith [hlow i]
  have hpos (i : Fin m) : 0<x i := lt_of_lt_of_le (by decide) (hmin i)
  refine ⟨⟨hmin,?_,?_⟩,hsum,hpos,stage_initial (Nat.zero_lt_of_lt o.isLt) hsum
    (packed_monotone hmono ho) hmin,legal hm hs ha hlow hpos⟩
  · intro i hi
    simpa [packed,hi] using slot_bounds (ht i)
  · have h₁ := length_error hm hlow (univ \ {o})
    rw [← height_sum] at h₁
    have h₂ := mass_sdiff w (subset_univ {o})
    have h₃ := mass_sdiff (fun i => height (x i)) (subset_univ {o})
    have hv : mass (fun i => height (x i)) univ = 220001/10000 := total_height hsum
    rw [show mass w {o} = w o from sum_singleton ..] at h₂
    rw [show mass (fun i => height (x i)) {o} = height (x o) from sum_singleton ..] at h₃
    have ht' := hr o
    unfold tiny at ht'
    change 999/1000*height (x o) ≤ t o
    linarith only [ht',h₁,h₂,h₃,hv,hs.1,he o]

end
end RadicalSieve.Mesh
