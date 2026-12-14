import Conjectures.Goldbach.Ogp12ErdosDistinct.Partition

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter
open scoped Classical
noncomputable section

variable {X θ G F L : ℝ} {c : ℕ → ℕ}

theorem clean_saving (e : Ambient X θ G F L) (hθ : θ < 1 / 8) (c : ℕ → ℕ) :
    ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ q ∈ cleanQ X θ G c, ∀ w ∈ cleanW X θ G, Kernel X q w (p q w)) ∧
      ∑ q ∈ cleanQ X θ G c, ∑ w ∈ cleanW X θ G, netCost X G q (c q) w (p q w) ≤
        (bins X G).card * ((bins X G).card * (2 * X / L)) := by
  let Q := cleanQ X θ G c
  let W := cleanW X θ G
  let α := bin G
  let β := fun w => bin G (rad w)
  let H := bins X G
  let M := fun i => Q.filter fun q => α q = i
  let N := fun j => W.filter fun w => β w = j
  have hx := e.size
  have hq (q : ℕ) (hq : q ∈ Q) : α q ∈ H := by
    obtain ⟨hp, h⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1
    exact bin_mem hp ((Nat.cast_le.mpr h).trans ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one _))))
  have hw (w : ℤ × ℤ) (hw : w ∈ W) : β w ∈ H := by
    obtain ⟨hp, h⟩ := direction_size (mem_filter.mp hw).1
    exact bin_mem hp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
  have block (i j : ℕ) := narrow_packet e hθ (show M i ⊆ Q from filter_subset _ _)
    (show N j ⊆ W from filter_subset _ _)
    (fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
    (fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  choose p hp he using block
  refine ⟨fun q w => p (α q) (β w), fun q h w hw' => hp _ _ q (mem_filter.mpr ⟨h, rfl⟩)
    w (mem_filter.mpr ⟨hw', rfl⟩), ?_⟩
  rw [← sum_fiberwise_of_maps_to hq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm, ← sum_fiberwise_of_maps_to hw, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (he i j)
  refine sum_congr rfl fun q hq' => sum_congr rfl fun w hw' => ?_
  dsimp only
  rw [show α q = i from (mem_filter.mp hq').2, show β w = j from (mem_filter.mp hw').2]

lemma extend_sum {ι : Type*} {S T : Finset ι} (h : T ⊆ S) {f : ι → ℝ} (hf : ∀ i ∈ S, i ∉ T → f i ≤ 0) :
    ∑ i ∈ S, f i ≤ ∑ i ∈ T, f i := by
  rw [← sum_sdiff h]
  apply add_le_of_nonpos_left
  exact sum_nonpos fun i hi => hf i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

theorem all_saving (e : Ambient X θ G F L) (hx : G ^ 8 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) : ∃ p : ℕ → ℤ × ℤ → ℤ → ℂ,
      (∀ q ∈ unitModuli X θ c, ∀ w ∈ directions X θ, Kernel X q w (p q w)) ∧
      ∑ q ∈ unitModuli X θ c, ∑ w ∈ directions X θ, energy X q (c q) w (p q w) ≤
      (bins X G).card * ((bins X G).card * (2 * X / L)) + 2 * (144 * X * (1 + Real.log X) ^ 256 / G) := by
  let Q := unitModuli X θ c
  let W := directions X θ
  let M := cleanQ X θ G c
  let N := cleanW X θ G
  have hx₀ : 0 ≤ X := zero_le_one.trans e.size
  obtain ⟨p, hp, he⟩ := clean_saving e hθ' c
  let P := fun (q : ℕ) (w : ℤ × ℤ) => if q ∈ M ∧ w ∈ N then p q w else idle
  let cost := fun q w => netCost X G q (c q) w (P q w)
  have hb (q : ℕ) (hq : q ∈ Q) (w : ℤ × ℤ) (hw : w ∈ W) (hn : ¬(q ∈ M ∧ w ∈ N)) : cost q w ≤ 0 := by
    unfold cost netCost P; rw [ite_eq_right hn, sub_nonpos]
    apply idle_cost hx₀ (mem_Icc.mp (mem_filter.mp hq).1).1 (c q) (direction_size hw).1
    by_contra! h
    exact hn ⟨mem_filter.mpr ⟨hq, h.1⟩, mem_filter.mpr ⟨hw, h.2⟩⟩
  have ht : ∑ q ∈ Q, ∑ w ∈ W, cost q w ≤ ∑ q ∈ M, ∑ w ∈ N, netCost X G q (c q) w (p q w) := by
    refine le_trans (extend_sum (show M ⊆ Q from filter_subset _ _)
      (fun q hq hn => sum_nonpos fun w hw => hb q hq w hw (fun h => hn h.1))) ?_
    refine sum_le_sum fun q hq => ?_
    refine (extend_sum (show N ⊆ W from filter_subset _ _) (f := cost q)
      (fun w hw hn => hb q (mem_filter.mp hq).1 w hw (fun h => hn h.2))).trans_eq ?_
    exact sum_congr rfl fun w hw => by simp only [cost, P, ite_eq_left (And.intro hq hw)]
  refine ⟨P, fun q _ w _ => ?_, ?_⟩
  · unfold P; split
    next h => exact hp q h.1 w h.2
    next => exact (idle_kernel hx₀ q w).1
  · refine le_trans ?_ (add_le_add (ht.trans he) (mul_le_mul_of_nonneg_left
      (dropped_total (by linarith [e.fine] : 1 ≤ G) hx hθ hθ' c W) (by norm_num : (0 : ℝ) ≤ 2)))
    simp only [cost, netCost, sum_sub_distrib, ← mul_sum, sub_add_cancel, Q, W, le_refl]

set_option maxRecDepth 4096 in
lemma energy_budget {j : ℕ} (hx : 0 < X) (hl : 2 ≤ Real.log X) (hg : G = Real.log X ^ (j + 300))
    (hd : 296 * (1 + Real.log X) ^ 256 ≤ Real.log X ^ 300) :
    (bins X G).card * ((bins X G).card * (2 * X / G ^ 24)) + 2 * (144 * X * (1 + Real.log X) ^ 256 / G) ≤
      X / Real.log X ^ j := by
  have hl' : 1 ≤ Real.log X := by linarith
  have hG : Real.log X ≤ G := hg ▸ le_self_pow₀ hl' (by omega)
  have hG' := hl'.trans hG
  have h₁ : 0 ≤ Real.log X := by linarith
  have hcard := bins_size hG' h₁ hG
  have hp := one_le_pow₀ (le_add_of_nonneg_right h₁ : 1 ≤ 1 + Real.log X) (n := 256)
  calc
    _ ≤ 2 * G ^ 9 * (2 * G ^ 9 * (2 * X / G ^ 24)) + 2 * (144 * X * (1 + Real.log X) ^ 256 / G) := by gcongr
    _ ≤ 8 * X / G + 2 * (144 * X * (1 + Real.log X) ^ 256 / G) := by
      apply add_le_add_left
      field_simp; linarith only [one_le_pow₀ hG' (n := 5)]
    _ = (8 + 288 * (1 + Real.log X) ^ 256) * X / G := by ring
    _ ≤ Real.log X ^ 300 * X / G := by
      have hh : 8 + 288 * (1 + Real.log X) ^ 256 ≤ Real.log X ^ 300 := by linarith only [hp, hd]
      gcongr
    _ = _ := by
      rw [hg, pow_add]
      have : 0 < Real.log X := by linarith only [hl]
      field_simp

theorem energy_saving {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : EnergySaving θ := by
  intro j
  filter_upwards [ambient hθ' (by omega : 300 ≤ j + 300), log_large 2,
    log_dominate 1 296 (by decide : 256 < 300), logarithmic_power zero_lt_one 1 ((j + 300) * 8)]
    with X e hl hd hx
  rw [one_mul, pow_mul, Real.rpow_one] at hx
  intro c
  obtain ⟨p, hp, he⟩ := all_saving e hx hθ hθ' c
  exact ⟨p, hp, he.trans (energy_budget (zero_lt_one.trans_le e.size) hl rfl hd)⟩

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
