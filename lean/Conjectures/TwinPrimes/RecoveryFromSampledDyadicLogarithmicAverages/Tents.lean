import Conjectures.TwinPrimes.RecoveryFromSampledDyadicLogarithmicAverages.Basics

namespace DyadicRec
open Finset Filter
noncomputable section
open scoped Classical Topology

def dt_tri (X H i : ℕ) : ℕ := min (i-X) (X+2*H-i)

def dt_fill (X H l j i : ℕ) : ℕ :=
  min (dt_tri X H i) (if i ≤ j then l+1 else l)

def dt_z (X H l j i : ℕ) : ℤ :=
  (dt_tri (X+2*H) H i : ℤ) - (dt_fill X H l j i : ℤ)

theorem dt_zero {X H i : ℕ} (hi : i ≤ X ∨ X+2*H ≤ i) :
    dt_tri X H i = 0 := by
  unfold dt_tri
  omega

theorem dt_size (X H i : ℕ) : dt_tri X H i ≤ H := by
  unfold dt_tri
  omega

theorem dt_slope (X H i : ℕ) :
    dt_tri X H (i+1) ≤ dt_tri X H i + 1 ∧ dt_tri X H i ≤ dt_tri X H (i+1) + 1 := by
  unfold dt_tri
  omega

theorem dt_fzero {X H i : ℕ} (l j : ℕ) (hi : i ≤ X ∨ X+2*H ≤ i) :
    dt_fill X H l j i = 0 := by
  simp [dt_fill, dt_zero hi]

theorem dt_fsize (X H l j i : ℕ) : dt_fill X H l j i ≤ H :=
  le_trans (min_le_left _ _) (dt_size _ _ _)

theorem dt_fslope (X H l j i : ℕ) :
    dt_fill X H l j (i+1) ≤ dt_fill X H l j i + 1 ∧
    dt_fill X H l j i ≤ dt_fill X H l j (i+1) + 1 := by
  have h := dt_slope X H i
  unfold dt_fill
  split_ifs <;> omega

theorem dt_supp (X H l j i : ℕ) (hi : i ≤ X ∨ X+4*H ≤ i) : dt_z X H l j i = 0 := by
  unfold dt_z
  rw [dt_zero (by omega), dt_fzero l j (by omega)]
  simp

theorem dt_lip (X H l j i : ℕ) : |dt_z X H l j (i+1) - dt_z X H l j i| ≤ 1 := by
  rw [abs_le]
  unfold dt_z
  by_cases hi : i < X+2*H
  · have hf := dt_fslope X H l j i
    rw [dt_zero (X := X+2*H) (H := H) (i := i+1) (by omega),
        dt_zero (X := X+2*H) (H := H) (i := i) (by omega)]
    omega
  · have hf := dt_slope (X+2*H) H i
    rw [dt_fzero (X := X) (H := H) (i := i+1) l j (by omega),
        dt_fzero (X := X) (H := H) (i := i) l j (by omega)]
    omega

theorem dt_peak (X H l j : ℕ) : dt_z X H l j (X+3*H) = (H:ℤ) := by
  unfold dt_z
  rw [dt_fzero (X := X) (H := H) (i := X+3*H) l j (by omega)]
  unfold dt_tri
  omega

theorem dt_small {N H X : ℕ} (hN : 1 ≤ N) (hx : N ≤ X) (l j n : ℕ) :
    |area (dt_z X H l j) n| ≤ 4*(H:ℝ)^2/N := by
  let T := Finset.Ioc X (X+4*H)
  have ht : ((Finset.Icc 1 n).filter (fun i => i ∈ T)).card ≤ 4*H := by
    have hs : ((Finset.Icc 1 n).filter (fun i => i ∈ T)) ⊆ T :=
      fun _ hi => (mem_filter.mp hi).2
    simpa [T, Nat.card_Ioc] using card_le_card hs
  unfold area
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 n, if i ∈ T then (H:ℝ)/N else 0 := by
      apply sum_le_sum
      intro i _
      split_ifs with hi
      · have hm : N ≤ i := hx.trans (mem_Ioc.mp hi).1.le
        have hz : |(dt_z X H l j i:ℝ)| ≤ H := by
          have h : |dt_z X H l j i| ≤ (H:ℤ) := by
            have h₁ := dt_size (X+2*H) H i
            have h₂ := dt_fsize X H l j i
            rw [abs_le]
            unfold dt_z
            omega
          exact_mod_cast h
        rw [abs_div, abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
        exact div_le_div₀ (by positivity) hz (by exact_mod_cast (show 0 < N by omega))
          (by exact_mod_cast hm)
      · have hr : i ≤ X ∨ X+4*H ≤ i := by
          simp only [T, mem_Ioc] at hi
          omega
        simp [dt_supp X H l j i hr]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((4*H:ℕ):ℝ)*((H:ℝ)/N) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)
        _ = _ := by push_cast; ring

theorem dt_first (X H : ℕ) : 0 ≤ area (dt_z X H 0 0) (X+4*H) := by
  apply sum_nonneg
  intro i hi
  have h : ¬i ≤ 0 := by have h := (mem_Icc.mp hi).1; omega
  simp only [dt_z, dt_fill, ite_eq_right h, Nat.min_zero, Nat.cast_zero, sub_zero]
  positivity

theorem dt_last (X H : ℕ) : area (dt_z X H H 0) (X+4*H) ≤ 0 := by
  have hf (i : ℕ) : dt_fill X H H 0 i = dt_tri X H i := by
    unfold dt_fill
    have h := dt_size X H i
    split_ifs <;> omega
  have hs : Finset.Ioc (X+2*H) (X+4*H) ⊆ Finset.Icc 1 (X+4*H) := by
    intro i hi
    simp only [mem_Ioc, mem_Icc] at hi ⊢
    omega
  unfold area
  simp only [dt_z, hf, Int.cast_sub, Int.cast_natCast, sub_div, sum_sub_distrib]
  apply sub_nonpos.mpr
  calc
    _ = ∑ i ∈ Finset.Ioc (X+2*H) (X+4*H), (dt_tri (X+2*H) H i : ℝ)/i := by
      symm
      apply sum_subset hs
      intro i hi hnot
      simp only [mem_Icc, mem_Ioc] at hi hnot
      rw [dt_zero (by omega)]
      simp
    _ ≤ ∑ i ∈ Finset.Ioc (X+2*H) (X+4*H), (dt_tri X H (i-2*H) : ℝ)/((i-2*H:ℕ):ℝ) := by
      apply sum_le_sum
      intro i hi
      have h := (mem_Ioc.mp hi).1
      have heq : dt_tri (X+2*H) H i = dt_tri X H (i-2*H) := by
        unfold dt_tri
        omega
      rw [heq]
      exact div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast (show 0 < i-2*H by omega)) (by exact_mod_cast Nat.sub_le i (2*H))
    _ = ∑ i ∈ Finset.Ioc X (X+2*H), (dt_tri X H i : ℝ)/i := by
      refine sum_bij' (fun i _ => i-2*H) (fun i _ => i+2*H) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ioc] at hi ⊢; omega
      · intro i hi; simp only [mem_Ioc] at hi ⊢; omega
      · intro i hi; simp only [mem_Ioc] at hi; omega
      · intro i _; omega
      · intro i _; rfl
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi; simp only [mem_Ioc, mem_Icc] at hi ⊢; omega
      · intro i _ _; positivity

theorem dt_next (X H l : ℕ) : dt_z X H l (X+4*H) = dt_z X H (l+1) 0 := by
  funext i
  have h : dt_fill X H l (X+4*H) i = dt_fill X H (l+1) 0 i := by
    unfold dt_fill dt_tri
    split_ifs <;> omega
  rw [dt_z, dt_z, h]

theorem dt_step {N H X : ℕ} (hN : 1 ≤ N) (hx : N ≤ X) (l j : ℕ) (hj : j < X+4*H) :
    area (dt_z X H l j) (X+4*H) - area (dt_z X H l (j+1)) (X+4*H) ≤ 1/(N:ℝ) := by
  unfold area
  rw [← sum_sub_distrib, sum_eq_single_of_mem (j+1) (mem_Icc.mpr ⟨by omega, by omega⟩)]
  · by_cases hi : j+1 ≤ X
    · rw [dt_supp _ _ _ _ _ (Or.inl hi), dt_supp _ _ _ _ _ (Or.inl hi)]
      simp
    · rw [← sub_div]
      have h : dt_z X H l j (j+1) - dt_z X H l (j+1) (j+1) ≤ 1 := by
        unfold dt_z dt_fill
        split_ifs <;> omega
      exact div_le_div₀ (by norm_num) (by exact_mod_cast h)
        (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast (show N ≤ j+1 by omega))
  · intro i _ hi
    have h : dt_fill X H l j i = dt_fill X H l (j+1) i := by
      unfold dt_fill
      split_ifs <;> omega
    simp [dt_z, h]

theorem dt_cross (g : ℕ → ℝ) (hg : 0 ≤ g 0) (n : ℕ) (hn : 0 < n) (he : g n ≤ 0) :
    ∃ j, j < n ∧ 0 ≤ g j ∧ g (j+1) ≤ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_or_gt 0 (g n) with h|h
    · exact ⟨n, Nat.lt_succ_self _, h, he⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero (by
        intro hn0
        rw [hn0] at h
        exact h.not_ge hg)
      obtain ⟨j,hj,h0,h1⟩ := ih hn' h.le
      exact ⟨j, by omega, h0, h1⟩

theorem tent_exists {N H X : ℕ} (hN : 1 ≤ N) (hH : 1 ≤ H) (hx : N ≤ X) :
    ∃ z : ℕ → ℤ, Tent N H X z := by
  obtain ⟨l, _, h0, h1⟩ := dt_cross
    (fun l => area (dt_z X H l 0) (X+4*H)) (dt_first X H) H hH (dt_last X H)
  have hend : area (dt_z X H l (X+4*H)) (X+4*H) ≤ 0 := by
    rw [dt_next]
    exact h1
  obtain ⟨j, hj, ha, hb⟩ := dt_cross
    (fun j => area (dt_z X H l j) (X+4*H)) h0 (X+4*H) (by omega) hend
  refine ⟨dt_z X H l j, dt_supp X H l j, dt_lip X H l j, dt_peak X H l j,
    dt_small hN hx l j, ?_⟩
  rw [abs_of_nonneg ha]
  exact ((le_sub_self_iff _).mpr hb).trans (dt_step hN hx l j hj)

end
end DyadicRec
