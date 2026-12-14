import Conjectures.Goldbach.Ogp12ErdosDistinct.GridSamples

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

lemma grid_point {m : ℕ} {j : ℕ × ℕ} (hj : j ∈ grid m) :
    point m j ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  have h {n : ℕ} (hn : n ∈ range m) : (n : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := by
    have hnm := mem_range.mp hn
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    exact ⟨by positivity, (div_le_one hm).mpr (Nat.cast_le.mpr hnm.le)⟩
  exact ⟨h (mem_product.mp hj).1, h (mem_product.mp hj).2⟩

def majorSites (m : ℕ) (V D : ℝ) := (grid m).filter fun i => point m i ∈ diskCover V D

def majorLine (m : ℕ) (D : ℝ) (u a : ℕ) := (range m).filter fun i : ℕ => (i : ℝ) / m ∈ diskInterval D u a

lemma majorLine_card {m : ℕ} {D : ℝ} (hm : 0 < m) (hd : 0 < D) (hmd : 1 ≤ D * m) (u a : ℕ) :
    ((majorLine m D u a).card : ℝ) ≤ 3 * D * m := by
  let S := majorLine m D u a
  have hm' : (0 : ℝ) < m := by positivity
  have h : ((S.image (fun n : ℕ => (n : ℤ))).card : ℝ) ≤ 2 * D * m + 1 := by
    apply image_span _ _ (by positivity)
    intro i hi j hj
    have hei := (mem_filter.mp hi).2
    have hej := (mem_filter.mp hj).2
    simp only [diskInterval, Set.mem_Icc] at hei hej
    rw [Int.cast_natCast, Int.cast_natCast, ← div_le_iff₀ hm', ← abs_of_pos hm', ← abs_div, sub_div, abs_le]
    constructor <;> linarith
  rw [card_image_of_injective _ Nat.cast_injective] at h
  change (S.card : ℝ) ≤ _; linarith

lemma majorSites_card {m : ℕ} {V D : ℝ} (hm : 0 < m) (hv : 1 ≤ V) (hd : 0 < D)
    (hmd : 1 ≤ D * m) : ((majorSites m V D).card : ℝ) ≤ 36 * V ^ 3 * D ^ 2 * m ^ 2 := by
  let A := fun i : ℕ × ℕ × ℕ => majorLine m D i.1 i.2.1 ×ˢ majorLine m D i.1 i.2.2
  have hs : majorSites m V D ⊆ (diskIndices V).biUnion A := by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_filter.mp hj
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.mp hj'
    exact mem_biUnion.mpr ⟨i, hi, mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hj).1, h.1⟩,
      mem_filter.mpr ⟨(mem_product.mp hj).2, h.2⟩⟩⟩
  have hv' : 0 ≤ V := by linarith
  have hcard : ((diskIndices V).card : ℝ) ≤ 4 * V ^ 3 := by
    simp only [diskIndices, card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    rw [show 4 * V ^ 3 = V * (2 * V * (2 * V)) by ring]
    have hl := Nat.floor_le hv'
    gcongr <;> linarith
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ diskIndices V, 3 * D * m * (3 * D * m) := by
      refine sum_le_sum fun i _ => ?_
      rw [show A i = _ ×ˢ _ from rfl, card_product, Nat.cast_mul]
      exact mul_le_mul (majorLine_card hm hd hmd _ _) (majorLine_card hm hd hmd _ _)
        (by positivity) (by positivity)
    _ ≤ 4 * V ^ 3 * (3 * D * m * (3 * D * m)) := by rw [sum_const, nsmul_eq_mul]; gcongr
    _ = _ := by ring

lemma grid_exists (Q : Finset ℕ) (hq : ∀ q ∈ Q, 0 < q) (Y : ℝ) {D : ℝ} (hd : 0 < D) :
    ∃ m : ℕ, 2 * ⌊Y⌋₊ < m ∧ 1 ≤ D * m ∧ ∀ q ∈ Q, q ∣ m := by
  let L := 2 * ⌊Y⌋₊ + ⌈1 / D⌉₊ + 1
  let M := ∏ q ∈ Q, q
  have hm : 0 < M := prod_pos hq
  have hL := Nat.le_mul_of_pos_right L hm
  refine ⟨L * M, (by unfold L at *; omega), ?_, fun q h => dvd_mul_of_dvd_right (dvd_prod_of_mem _ h) _⟩
  rw [mul_comm, ← div_le_iff₀ hd]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr ((by unfold L; omega : ⌈1 / D⌉₊ ≤ L).trans hL))

theorem sampled_major {m : ℕ} {V D U : ℝ} (hm : 0 < m) (hv : 1 ≤ V) (hd : 0 < D)
    (hmd : 1 ≤ D * m) {f : ℤ × ℤ → ℂ} (hs : diskSaving V D U f) :
    ∑ j ∈ majorSites m V D, ‖sample f (point m j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * (36 * V ^ 3 * D ^ 2 * U ^ 2) := by
  calc
    _ ≤ ∑ _j ∈ majorSites m V D, U ^ 2 := sum_le_sum fun _ hj =>
      pow_le_pow_left₀ (norm_nonneg _) (diskCover_bound hs (mem_filter.mp hj).2) 2
    _ ≤ 36 * V ^ 3 * D ^ 2 * m ^ 2 * U ^ 2 := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (majorSites_card hm hv hd hmd) (sq_nonneg _)
    _ = _ := by ring

lemma band_support_disc {Y : ℝ} (oddOnly : Bool) (lower : ℕ) {upper : ℕ} (hy : (upper : ℝ) ≤ Y) :
    Function.support (mobiusBand oddOnly lower upper) ⊆ disc Y := by
  intro z hz
  rw [Function.mem_support, mobiusBand] at hz
  split at hz
  next h => exact mem_disc.mpr (h.2.2.trans (Nat.le_floor hy))
  next => exact (hz rfl).elim

theorem band_energy (oddOnly : Bool) (lower upper : ℕ) :
    (∑' z, ‖mobiusBand oddOnly lower upper z‖ ^ 2) ≤ 60 * (upper : ℝ) := by
  let S := (GaussianChen.gBallPos upper).map lattice.toEmbedding
  have hs (z : ℤ × ℤ) (hz : z ∉ S) : ‖mobiusBand oddOnly lower upper z‖ ^ 2 = 0 := by
    have h : mobiusBand oddOnly lower upper z = 0 := by
      unfold mobiusBand; split
      next hh =>
        have hp := (Nat.zero_le _).trans_lt hh.2.1
        exact (hz (mem_map.mpr ⟨lattice.symm z, GaussianChen.mem_gBallPos.mpr
          ⟨(GaussianChen.gnorm_pos_iff _).mp hp, hh.2.2⟩, lattice.apply_symm_apply _⟩)).elim
      next => rfl
    simp [h]
  rw [tsum_eq_sum hs]
  calc
    _ ≤ ∑ _z ∈ S, (1 : ℝ) := sum_le_sum fun _ _ => pow_le_one₀ (norm_nonneg _) (band_bound _ _ _ _)
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one, show S = _ from rfl, card_map]; exact disk_card_bound _

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
