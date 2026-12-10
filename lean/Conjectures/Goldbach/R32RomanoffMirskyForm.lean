import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog

theorem Conjectures.Goldbach.R32RomanoffMirskyForm : (by
    classical
    exact ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n : ℝ) ≤ (((Finset.Icc 0 n).filter (fun m : ℕ =>
        ∃ p k q l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ m = p ^ k + q ^ l)).card : ℝ)) := by
  classical
  let reps (m : ℕ) := (Finset.range (m+1)).filter (fun p => p.Prime ∧ (m-p).Prime)
  let bad (n : ℕ) := (Finset.range (n+1)).filter (fun m => 4 ≤ m ∧ Even m ∧ (reps m).card = 0)
  let good (n : ℕ) := (Finset.Icc 0 n).filter (fun m : ℕ =>
    ∃ p k q l : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ k ∧ 1 ≤ l ∧ m = p^k+q^l)
  have hlim : Filter.Tendsto (fun n : ℕ => ((bad n).card : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    Conjectures.Goldbach.EstermannAlmostAllPolylog.2
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 (1/8) (by norm_num))
  refine ⟨1/4,by norm_num,max 16 N,?_⟩
  intro n hn
  have hn16 : 16 ≤ n := le_trans (le_max_left ..) hn
  have hbad := hN n (le_trans (le_max_right ..) hn)
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hbad' := (div_lt_iff₀ hnpos).mp hbad
  let ev := (Finset.Icc 2 (n/2)).image (fun x : ℕ => 2*x)
  have hsub : ev ⊆ bad n ∪ good n := by
    intro m hm
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hx2,hxn⟩ := Finset.mem_Icc.mp hx
    by_cases he : reps (2*x) = ∅
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,⟨x,by omega⟩,by simp [he]⟩
    · apply Finset.mem_union_right
      obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr he
      obtain ⟨hr,hp,hq⟩ := Finset.mem_filter.mp hp
      have := Finset.mem_range.mp hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
        p,1,2*x-p,1,hp,hq,le_rfl,le_rfl,by simp; omega⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hev : ev.card = n/2 + 1 - 2 := by
    rw [show ev = _ from rfl, Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega),Nat.card_Icc]
  have hc : n ≤ 2*((bad n).card + (good n).card)+3 := by omega
  change (1/4:ℝ) * n ≤ (good n).card
  have hc' : (n:ℝ) ≤ 2*((bad n).card + ((good n).card:ℝ))+3 := by exact_mod_cast hc
  have hn' : 16 ≤ (n:ℝ) := by exact_mod_cast hn16
  linarith
