import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part003
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part014

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

open scoped BigOperators

export PrimeUniformity (interval card_interval residueSlice card_residueSlice_le)

noncomputable def twoResidueCover {p : ℕ} (U : Finset ℤ) (start₁ len₁ start₂ len₂ : ℤ)
    (r₁ r₂ : ℤ → ZMod p) : Finset (ℤ × ℤ × ℤ) :=
  U.biUnion fun u =>
    ({u} : Finset ℤ).product
      ((residueSlice start₁ len₁ (r₁ u)).product (residueSlice start₂ len₂ (r₂ u)))

theorem mem_twoResidueCover {p : ℕ} {U : Finset ℤ} {start₁ len₁ start₂ len₂ : ℤ}
    {r₁ r₂ : ℤ → ZMod p} {u v w : ℤ} (hu : u ∈ U)
    (hv : v ∈ interval start₁ len₁) (hw : w ∈ interval start₂ len₂)
    (hv' : (v : ZMod p) = r₁ u) (hw' : (w : ZMod p) = r₂ u) :
    (u, v, w) ∈ twoResidueCover U start₁ len₁ start₂ len₂ r₁ r₂ := by
  classical
  exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_product.mpr ⟨Finset.mem_singleton_self u,
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hv, hv'⟩, Finset.mem_filter.mpr ⟨hw, hw'⟩⟩⟩⟩

theorem card_twoResidueCover_le {p : ℕ} (hp : 0 < p) (U : Finset ℤ)
    (start₁ len₁ start₂ len₂ : ℤ) (h₁ : 0 ≤ len₁) (h₂ : 0 ≤ len₂)
    (r₁ r₂ : ℤ → ZMod p) :
    ((twoResidueCover U start₁ len₁ start₂ len₂ r₁ r₂).card : ℝ) ≤
      (U.card : ℝ) * ((len₁ : ℝ) / p + 1) * ((len₂ : ℝ) / p + 1) := by
  classical
  let f := fun u : ℤ => ({u} : Finset ℤ).product
    ((residueSlice start₁ len₁ (r₁ u)).product (residueSlice start₂ len₂ (r₂ u)))
  have h : ((U.biUnion f).card : ℝ) ≤ ∑ u ∈ U, ((f u).card : ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (Finset.card_biUnion_le : (U.biUnion f).card ≤ ∑ u ∈ U, (f u).card)
  calc
    _ ≤ ∑ u ∈ U, ((f u).card : ℝ) := h
    _ ≤ ∑ _u ∈ U, ((len₁ : ℝ) / p + 1) * ((len₂ : ℝ) / p + 1) := by
      apply Finset.sum_le_sum
      intro u _
      simp only [f, Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton,
        one_mul, Nat.cast_mul]
      exact mul_le_mul (card_residueSlice_le start₁ len₁ hp h₁ (r₁ u))
        (card_residueSlice_le start₂ len₂ hp h₂ (r₂ u)) (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]

theorem sum_inverse_squares_tail_le (M : ℕ) (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ p ∈ s, M < p) :
    (∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  let N := ∑ p ∈ s, p
  let g := fun n : ℕ => -(1 : ℝ) / ((n : ℝ) + (M : ℝ))
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hterm (p : ℕ) (hp : M < p) :
      (1 : ℝ) / (p : ℝ) ^ 2 ≤ g (p - (M + 1) + 1) - g (p - (M + 1)) := by
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hM.trans hp)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 :=
      sub_pos.mpr (by exact_mod_cast (show 1 < p by omega))
    have hcast : ((p - (M + 1) : ℕ) : ℝ) = (p : ℝ) - ((M + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    simp only [g, Nat.cast_add, Nat.cast_one, hcast]
    have h1 : (p : ℝ) - ((M : ℝ) + 1) + (M : ℝ) = (p : ℝ) - 1 := by ring
    have h2 : (p : ℝ) - ((M : ℝ) + 1) + 1 + (M : ℝ) = (p : ℝ) := by ring
    rw [h1, h2]
    have hid : -(1 : ℝ) / (p : ℝ) - (-(1 : ℝ) / ((p : ℝ) - 1)) =
        1 / (((p : ℝ) - 1) * (p : ℝ)) := by
      field_simp [hp0.ne', hp1.ne'] <;> ring
    rw [hid]
    exact one_div_le_one_div_of_le (mul_pos hp1 hp0) (by nlinarith only [hp0])
  have hsub : s.image (fun p => p - (M + 1)) ⊆ Finset.range (N - M) := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hpN : p ≤ N := Finset.single_le_sum (fun q _ => Nat.zero_le q) hp
    have hpM := hs p hp
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun p : ℕ => p - (M + 1)) (s : Set ℕ) := by
    intro p hp q hq he
    change p - (M + 1) = q - (M + 1) at he
    have h₁ := hs p hp
    have h₂ := hs q hq
    omega
  calc
    _ ≤ ∑ p ∈ s, (g (p - (M + 1) + 1) - g (p - (M + 1))) :=
      Finset.sum_le_sum fun p hp => hterm p (hs p hp)
    _ = ∑ j ∈ s.image (fun p => p - (M + 1)), (g (j + 1) - g j) := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑ j ∈ Finset.range (N - M), (g (j + 1) - g j) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j _ _
      have hj : (0 : ℝ) < (j : ℝ) + (M : ℝ) := add_pos_of_nonneg_of_pos (by positivity) hMp
      have hmono : (1 : ℝ) / ((j : ℝ) + 1 + (M : ℝ)) ≤ 1 / ((j : ℝ) + (M : ℝ)) :=
        one_div_le_one_div_of_le hj (by linarith)
      simp only [g, Nat.cast_add, Nat.cast_one, neg_div]
      linarith
    _ = g (N - M) - g 0 := Finset.sum_range_sub _ _
    _ ≤ _ := by
      have hg0 : g 0 = -(1 : ℝ) / (M : ℝ) := by simp [g]
      have hgN : g (N - M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      rw [hg0]
      calc
        _ ≤ 0 - (-(1 : ℝ) / (M : ℝ)) := sub_le_sub hgN le_rfl
        _ = _ := by ring

end Jsp000881

end

section
namespace Jsp000881

def rectangleFirstStart (T : ℤ) : ℤ := -(2 * T / 7620)

private def firstStop (T : ℤ) : ℤ := (-T) / 7620 + 1

def rectangleSecondStart : ℤ := -7

private def secondStop (T : ℤ) : ℤ := (T - 12145800000) / 1574800000 + 1

def rectangleFirstLength (T : ℤ) : ℤ := firstStop T - rectangleFirstStart T

def rectangleSecondLength (T : ℤ) : ℤ := secondStop T - rectangleSecondStart

theorem latticeRectangle_eq_intervals {T : ℤ} (hT : 0 ≤ T) :
    latticeRectangle T =
      (interval (rectangleFirstStart T) (rectangleFirstLength T)).product
      (interval rectangleSecondStart (rectangleSecondLength T)) := by
  ext nm
  rw [mem_latticeRectangle hT, Finset.product_eq_sprod, Finset.mem_product, interval, interval,
    Finset.mem_Ico, Finset.mem_Ico]
  rw [show rectangleFirstStart T + rectangleFirstLength T = firstStop T by
    unfold rectangleFirstLength; ring,
    show rectangleSecondStart + rectangleSecondLength T = secondStop T by
    unfold rectangleSecondLength; ring]
  unfold InRectangle
  have h₁ : rectangleFirstStart T ≤ nm.1 ↔ -(15 * (508 * nm.1)) ≤ 2 * T := by
    unfold rectangleFirstStart
    rw [Int.neg_le_iff]
    exact (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 7620)).trans (by omega)
  have h₂ : nm.1 < firstStop T ↔ T ≤ -(15 * (508 * nm.1)) := by
    unfold firstStop
    rw [← Int.le_iff_lt_add_one, Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 7620)]
    omega
  have h₃ : rectangleSecondStart ≤ nm.2 ↔ 0 ≤ 31 * (3918 + 508 * nm.2) := by unfold rectangleSecondStart; omega
  have h₄ : nm.2 < secondStop T ↔ 100000 * (31 * (3918 + 508 * nm.2)) ≤ T := by
    unfold secondStop
    rw [← Int.le_iff_lt_add_one, Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 1574800000)]
    omega
  rw [h₁, h₂, h₃, h₄]
  tauto

theorem rectangle_length_bounds {T : ℤ} (hT : 10000000000 ≤ T) :
    (T : ℝ) / 15240 ≤ (rectangleFirstLength T : ℝ) ∧
      (rectangleFirstLength T : ℝ) ≤ (T : ℝ) ∧
      (T : ℝ) / 3149600000 ≤ (rectangleSecondLength T : ℝ) ∧
      (rectangleSecondLength T : ℝ) ≤ (T : ℝ) := by
  have hp : (0 : ℤ) < 7620 := by decide
  have hq : (0 : ℤ) < 1574800000 := by decide
  have hlower₁ : -T < firstStop T * 7620 := Int.lt_ediv_add_one_mul_self (-T) hp
  have hupper₁ := Int.ediv_mul_le (-T) hp.ne'
  have hlower₂ := Int.lt_ediv_add_one_mul_self (2 * T) hp
  have hupper₂ := Int.ediv_mul_le (2 * T) hp.ne'
  have hlower₃ : T - 12145800000 < secondStop T * 1574800000 :=
    Int.lt_ediv_add_one_mul_self (T - 12145800000) hq
  have hupper₃ := Int.ediv_mul_le (T - 12145800000) hq.ne'
  have hlo₁ : T ≤ rectangleFirstLength T * 15240 := by
    unfold rectangleFirstLength firstStop rectangleFirstStart at *
    omega
  have hhi₁ : rectangleFirstLength T ≤ T := by
    unfold rectangleFirstLength firstStop rectangleFirstStart at *
    omega
  have hlo₂ : T ≤ rectangleSecondLength T * 3149600000 := by
    unfold rectangleSecondLength rectangleSecondStart secondStop at *
    omega
  have hhi₂ : rectangleSecondLength T ≤ T := by
    unfold rectangleSecondLength rectangleSecondStart secondStop at *
    omega
  exact ⟨(div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hlo₁), by exact_mod_cast hhi₁,
    (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hlo₂), by exact_mod_cast hhi₂⟩

theorem card_latticeRectangle_bounds {T : ℤ} (hT : 10000000000 ≤ T) :
    (T : ℝ) ^ 2 / (15240 * 3149600000) ≤ ((latticeRectangle T).card : ℝ) ∧
      ((latticeRectangle T).card : ℝ) ≤ (T : ℝ) ^ 2 := by
  obtain ⟨hl₁, hu₁, hl₂, hu₂⟩ := rectangle_length_bounds hT
  have hT' : (0 : ℝ) ≤ T := by exact_mod_cast (show 0 ≤ T by omega)
  have h₁ : 0 ≤ rectangleFirstLength T := by
    exact_mod_cast ((div_nonneg hT' (by norm_num)).trans hl₁)
  have h₂ : 0 ≤ rectangleSecondLength T := by
    exact_mod_cast ((div_nonneg hT' (by norm_num)).trans hl₂)
  rw [latticeRectangle_eq_intervals (by omega), Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul,
    card_interval _ _ h₁, card_interval _ _ h₂]
  constructor
  · have he : (T : ℝ) ^ 2 / (15240 * 3149600000) = ((T : ℝ) / 15240) * ((T : ℝ) / 3149600000) := by
      ring
    rw [he]
    exact mul_le_mul hl₁ hl₂ (by positivity) (by exact_mod_cast h₁)
  · rw [pow_two]
    exact mul_le_mul hu₁ hu₂ (by exact_mod_cast h₂) hT'

end Jsp000881

end
