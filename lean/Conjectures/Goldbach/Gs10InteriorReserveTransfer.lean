import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.Gs10InteriorReserveTransfer : (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := P.filter (fun p => 2*p<n ∧ n-p ∈ P)
      let B := fun i : ℕ => D.filter (fun p => (D.filter (fun q => q<p)).card % 2=i)
      ∀ u : ℕ → ℕ, (∀ p ∈ D, u p<n ∧ p*u p % n=1) →
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ i < 2, k ≤ ((F^[k+k/4]) (B i)).card →
        ∀ D₀ : Finset ℕ, D₀.card ≤ k/4 →
          k-k/4 ≤ ((F^[k]) (B i \ D₀)).card) := by
  classical
  intro n hn ev k P D B u hu H F i hi hk E he
  have sub (S : Finset ℕ) : F S ⊆ S := Finset.filter_subset _ _
  have mono (S T : Finset ℕ) (h : S ⊆ T) : F S ⊆ F T := by
    intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨h hx, fun a b hab => ?_⟩
    obtain ⟨y, hy, lt⟩ := hp a b hab
    exact ⟨y, h hy, lt⟩
  have step (S : Finset ℕ) (h : S ∩ E ⊆ F S) : F S \ E ⊆ F (S \ E) := by
    intro x hx
    obtain ⟨hx, ex⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨sub S hx, ex⟩, fun a b hab => ?_⟩
    obtain ⟨y, hy, hm⟩ := Finset.exists_max_image S (H a b) ⟨x, sub S hx⟩
    have out (z) (hz : z ∈ F S) : H a b z < H a b y := by
      obtain ⟨w, hw, lt⟩ := (Finset.mem_filter.mp hz).2 a b hab
      exact lt.trans_le (hm w hw)
    exact ⟨y, Finset.mem_sdiff.mpr ⟨hy, fun ey =>
      (lt_irrefl _) (out y (h (Finset.mem_inter.mpr ⟨hy, ey⟩)))⟩, out x hx⟩
  have aux (t : ℕ) : ∀ (S T : Finset ℕ) (j : ℕ), S \ E ⊆ T →
      j + (S ∩ E).card ≤ t → F^[t] S \ E ⊆ F^[j] T := by
    induction t with
    | zero =>
      intro S T j h hj
      have : j = 0 := by omega
      subst j
      exact h
    | succ t ih =>
      intro S T j h hj
      rw [Function.iterate_succ_apply]
      have hs : F S ∩ E ⊆ S ∩ E := Finset.inter_subset_inter (sub S) (Finset.Subset.refl _)
      have hd : F S \ E ⊆ T := Finset.Subset.trans (Finset.sdiff_subset_sdiff (sub S) (Finset.Subset.refl _)) h
      by_cases stable : S ∩ E ⊆ F S
      · cases j with
        | zero =>
          have down (r : ℕ) : F^[r] (F S) ⊆ F S := by
            induction r with
            | zero => exact Finset.Subset.refl _
            | succ r hr =>
              rw [Function.iterate_succ_apply']
              exact Finset.Subset.trans (sub _) hr
          exact Finset.Subset.trans (Finset.sdiff_subset_sdiff (down t) (Finset.Subset.refl _)) hd
        | succ j =>
          rw [Function.iterate_succ_apply]
          exact ih (F S) (F T) j (Finset.Subset.trans (step S stable) (mono (S \ E) T h))
            (by have := Finset.card_le_card hs; omega)
      · have lt := Finset.card_lt_card (show F S ∩ E ⊂ S ∩ E from
          ⟨hs, fun rev => stable (Finset.Subset.trans rev Finset.inter_subset_left)⟩)
        exact ih (F S) T j hd (by omega)
  have bound := aux (k+k/4) (B i) (B i \ E) k (Finset.Subset.refl _)
    (Nat.add_le_add_left (le_trans (Finset.card_le_card Finset.inter_subset_right) he) _)
  exact le_trans (Nat.sub_le_sub_right hk _ |>.trans (Nat.sub_le_sub_left he _)) (le_trans (Finset.le_card_sdiff E _) (Finset.card_le_card bound))
