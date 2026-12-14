import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC106

namespace SquareGrid
open Finset

lemma best_mono {w : E → ℝ} {b : Bases} (hb : Best w b) (f : ℝ → ℝ) (hf : Monotone f) :
    Best (f ∘ w) b := by
  intro t
  obtain ⟨σ,hσ⟩ := dominates hb t
  rw [← Equiv.sum_comp σ]
  exact sum_le_sum fun i _ => hf (hσ i)

lemma total_trim {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 < t) (h : ∀ i, 0 < w i → t ≤ w i) :
    ∑ i, w i = (∑ i, max (w i - t) 0) + (supp w).card * t := by
  rw [supp_card, Nat.cast_sum, Finset.sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases p : 0 < w i
  · simp [p, max_eq_left (sub_nonneg.mpr (h i p))]
  · have e := (hw i).antisymm' (not_lt.mp p)
    simp [e, ht.le]

lemma weighted_rank_aux (n : ℕ) {w : E → ℝ} {b : Bases} (hw : ∀ i, 0 ≤ w i)
    (hb : Best w b) (hcard : (supp w).card ≤ 14) (hn : (supp w).card < n) (e : E) :
    7 * ∑ i, w i + 9 * w e ≤ 16 * ∑ i, w (b.val i) := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    by_cases h : (supp w).Nonempty
    · obtain ⟨i,hi,lo⟩ := exists_min_image (supp w) w h
      let t := w i
      have ht : 0 < t := (mem_filter.mp hi).2
      have hl (j) (p : 0 < w j) : t ≤ w j := lo j (mem_filter.mpr ⟨mem_univ j,p⟩)
      let u := (fun x : ℝ => max (x-t) 0) ∘ w
      have hu : Best u b := best_mono hb _ (fun a c ac =>
        max_le_max (sub_le_sub ac (le_refl t)) le_rfl)
      have sub : supp u ⊂ supp w := by
        have subset : supp u ⊆ supp w := by
          intro j hj
          have hj' : 0 < max (w j - t) 0 := (mem_filter.mp hj).2
          have := (lt_max_iff.mp hj').resolve_right (lt_irrefl _)
          exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
        refine (ssubset_iff_of_subset subset).mpr ⟨i,hi,?_⟩
        simp [supp,u,t]
      have hlt := card_lt_card sub
      have small := ih (w:=u) (fun j => le_max_right _ _) hu (by omega) (by omega)
      have step : (7:ℝ) * (supp w).card + 9 ≤ 16 * (supp (w ∘ b.val)).card := by
        exact_mod_cast rank_gap hb h hcard
      have add : w e ≤ u e + t := sub_le_iff_le_add.mp (le_max_left _ _)
      have eq := total_trim hw ht hl
      have eq' := total_trim (w := w ∘ b.val) (fun j => hw _) ht (fun j => hl _)
      change ∑ i, w i = ∑ i, u i + (supp w).card * t at eq
      change ∑ i, w (b.val i) = ∑ i, u (b.val i) + (supp (w ∘ b.val)).card * t at eq'
      linarith only [eq,eq',add,small,mul_le_mul_of_nonneg_right step ht.le]
    · have z (j) : w j = 0 := le_antisymm (not_lt.mp fun p =>
        h ⟨j,mem_filter.mpr ⟨mem_univ j,p⟩⟩) (hw _)
      simp [z]

lemma weighted_rank {w : E → ℝ} {b : Bases} (hw : ∀ i, 0 ≤ w i) (hb : Best w b)
    {δ : ℝ} (hd : 0 ≤ δ) (x y : E) (hxy : x ≠ y) (hx : w x ≤ δ) (hy : w y ≤ δ) (e : E) :
    7 * ∑ i, w i + 9 * w e ≤ 16 * ∑ i, w (b.val i) + 121 * δ := by
  let u := (fun t : ℝ => max (t-δ) 0) ∘ w
  have hu : Best u b := best_mono hb _ (fun a c ac =>
    max_le_max (sub_le_sub ac (le_refl δ)) le_rfl)
  have sub : supp u ⊆ (univ.erase x).erase y := by
    intro i hi
    have h : 0 < max (w i - δ) 0 := (mem_filter.mp hi).2
    have lt := sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
    exact mem_erase.mpr ⟨fun e => lt.not_ge (e.symm ▸ hy), mem_erase.mpr
      ⟨fun e => lt.not_ge (e.symm ▸ hx),mem_univ _⟩⟩
  have card : (supp u).card ≤ 14 := by
    have q := card_le_card sub
    have cy := card_erase_add_one (mem_erase.mpr ⟨hxy.symm,mem_univ y⟩ :
      y ∈ univ.erase x)
    have cx := card_erase_add_one (mem_univ x)
    have ce : (univ : Finset E).card = 16 := by decide
    omega
  have rank := weighted_rank_aux 15 (w:=u) (fun _ => le_max_right _ _) hu card (by omega) e
  have loss (i) : w i ≤ u i + δ := sub_le_iff_le_add.mp (le_max_left _ _)
  have tot := sum_le_sum (s:=univ) (fun i _ => loss i)
  rw [sum_add_distrib,sum_const,card_univ,show Fintype.card E = 16 by decide,nsmul_eq_mul] at tot
  norm_num at tot
  have le : ∑ i, u (b.val i) ≤ ∑ i, w (b.val i) :=
    sum_le_sum fun i _ => max_le (sub_le_self _ hd) (hw _)
  linarith only [loss e,tot,le,rank]

end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.
