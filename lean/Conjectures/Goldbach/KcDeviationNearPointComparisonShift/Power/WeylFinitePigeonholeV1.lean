import Mathlib

open Finset
open scoped Classical

namespace KcNpcShift

theorem exists_real_large_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (F : Finset β) (f : α → β)
    (hF : F.Nonempty) (hmap : ∀ x ∈ S, f x ∈ F) :
    ∃ b ∈ F, (S.card : ℝ) / (F.card : ℝ) ≤
      ((S.filter (fun x => f x = b)).card : ℝ) := by
  have hcard : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr hF
  have hb : F.card • ((S.card : ℝ) / (F.card : ℝ)) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul]
    have hid : (F.card : ℝ) * ((S.card : ℝ) / (F.card : ℝ)) = (S.card : ℝ) := by
      field_simp [ne_of_gt hcard]
    exact hid.le
  exact Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hF hb

theorem exists_bounded_nat_fiber (S : Finset ℕ) (f : ℕ → ℕ) (Q : ℝ)
    (hQ : 0 < Q) (hS : S.Nonempty)
    (hf : ∀ h ∈ S, 1 ≤ f h ∧ (f h : ℝ) ≤ Q) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      (S.card : ℝ) / Q ≤ ((S.filter (fun h => f h = q)).card : ℝ) := by
  let F := Icc 1 (Nat.floor Q)
  have hmap : ∀ h ∈ S, f h ∈ F := by
    intro h hh
    exact Finset.mem_Icc.mpr ⟨(hf h hh).1, Nat.le_floor (hf h hh).2⟩
  have hF : F.Nonempty := by
    obtain ⟨h, hh⟩ := hS
    exact ⟨f h, hmap h hh⟩
  obtain ⟨q, hq, hcard⟩ := exists_real_large_fiber S F f hF hmap
  have hFc : (F.card : ℝ) ≤ Q := by
    have hc : F.card = Nat.floor Q := by simp [F, Nat.card_Icc]
    rw [hc]
    exact Nat.floor_le hQ.le
  have hFc0 : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr hF
  refine ⟨q, (Finset.mem_Icc.mp hq).1, ?_, ?_⟩
  · have hqR : (q : ℝ) ≤ (Nat.floor Q : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hq).2
    exact hqR.trans (Nat.floor_le hQ.le)
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hFc0 hFc).trans hcard

theorem far_pair_of_card (S : Finset ℕ) (R : ℝ)
    (hR : 2 ≤ R) (hcard : R ≤ (S.card : ℝ)) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ R / 2 ≤ (b : ℝ) - (a : ℝ) := by
  have hS2 : 2 ≤ S.card := by exact_mod_cast hR.trans hcard
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hS
  let b := S.max' hS
  have ha : a ∈ S := Finset.min'_mem S hS
  have hb : b ∈ S := Finset.max'_mem S hS
  have hab : a ≤ b := Finset.min'_le S b hb
  have hsub : S ⊆ Icc a b := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hc : S.card ≤ b + 1 - a := by
    simpa only [Nat.card_Icc] using Finset.card_le_card hsub
  have hc' : S.card + a ≤ b + 1 := by omega
  have hcR : (S.card : ℝ) + (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hc'
  have hab' : a < b := by
    have hreal : (a : ℝ) < (b : ℝ) := by linarith
    exact_mod_cast hreal
  refine ⟨a, ha, b, hb, hab', ?_⟩
  linarith

theorem close_pair_of_card (S : Finset ℕ) (N : ℕ) (L : ℝ)
    (hL : 0 < L) (hNL : 4 ≤ (N : ℝ) / L)
    (hS : S ⊆ Icc 1 N) (hcard : (N : ℝ) / L ≤ (S.card : ℝ)) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (b : ℝ) - (a : ℝ) ≤ 2 * L := by
  let f : ℕ → ℕ := fun h => Nat.floor ((h : ℝ) / (2 * L))
  let F := Finset.range (Nat.floor ((N : ℝ) / (2 * L)) + 1)
  have h2L : 0 < 2 * L := by positivity
  have hmap : Set.MapsTo f S F := by
    intro h hh
    apply Finset.mem_range.mpr
    have hhN : (h : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp (hS hh)).2
    have hm := Nat.floor_mono (div_le_div_of_nonneg_right hhN h2L.le)
    exact Nat.lt_succ_of_le hm
  have hFc : (F.card : ℝ) ≤ (N : ℝ) / (2 * L) + 1 := by
    simp only [F, Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hf : ((Nat.floor ((N : ℝ) / (2 * L)) : ℕ) : ℝ) ≤
        (N : ℝ) / (2 * L) := Nat.floor_le (by positivity)
    simpa only [add_comm] using add_le_add_right hf 1
  have hid : (N : ℝ) / (2 * L) = ((N : ℝ) / L) / 2 := by
    field_simp [ne_of_gt hL]
  have hltR : (F.card : ℝ) < (S.card : ℝ) := by
    rw [hid] at hFc
    linarith
  have hlt : F.card < S.card := by exact_mod_cast hltR
  obtain ⟨x, hx, y, hy, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have close (a b : ℕ) (he : f a = f b) : (b : ℝ) - (a : ℝ) ≤ 2 * L := by
    have ha := Nat.floor_le (show 0 ≤ (a : ℝ) / (2 * L) by positivity)
    have hb := Nat.lt_floor_add_one ((b : ℝ) / (2 * L))
    change (f a : ℝ) ≤ (a : ℝ) / (2 * L) at ha
    change (b : ℝ) / (2 * L) < (f b : ℝ) + 1 at hb
    rw [he] at ha
    have ha' := (le_div_iff₀ h2L).mp ha
    have hb' := (div_lt_iff₀ h2L).mp hb
    nlinarith
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact ⟨x, hx, y, hy, hxy, close x y heq⟩
  · exact ⟨y, hy, x, hx, hyx, close y x heq.symm⟩

end KcNpcShift
