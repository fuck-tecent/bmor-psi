import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC105

namespace SquareGrid
open Finset

noncomputable def supp {ι : Type} [Fintype ι] (w : ι → ℝ) : Finset ι :=
  univ.filter (fun i => 0 < w i)

lemma supp_card {ι : Type} [Fintype ι] (w : ι → ℝ) :
    (supp w).card = ∑ i, if 0 < w i then (1:ℕ) else 0 := by
  rw [Finset.sum_boole];rfl

lemma step_star (w : E → ℝ) (hp : (supp w).Nonempty) :
    ∃ (c : I) (f : I → J) (m n : ℕ),
      1 ≤ m ∧ m ≤ 4 ∧ 1 ≤ n ∧ n ≤ 4 ∧
      (supp w).card ≤ m*n ∧ m+n ≤ (supp (w ∘ star c f)).card + 1 := by
  classical
  let Q (i : I) := supp (fun j => w (i,j))
  let rows := univ.filter (fun i => (Q i).Nonempty)
  obtain ⟨⟨i,j⟩,h⟩ := hp
  have ir : i ∈ rows := by
    refine mem_filter.mpr ⟨mem_univ _, j, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact (mem_filter.mp h).2
  obtain ⟨c,hc,mx⟩ := exists_max_image rows (fun i => (Q i).card) ⟨i,ir⟩
  have qe : (Q c).Nonempty := (mem_filter.mp hc).2
  have ex (i : I) : ∃ j, i ∈ rows → 0 < w (i,j) := by
    by_cases hi : i ∈ rows
    · obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      exact ⟨j, fun _ => (mem_filter.mp hj).2⟩
    · exact ⟨none, fun e => (hi e).elim⟩
  choose f hf using ex
  refine ⟨c,f,rows.card,(Q c).card,card_pos.mpr ⟨i,ir⟩,
    (card_le_univ rows).trans (by decide),card_pos.mpr qe,
    (card_le_univ _).trans (by decide),?_,?_⟩
  · have sm : (supp w).card = ∑ i ∈ rows, (Q i).card := by
      rw [supp_card, Fintype.sum_prod_type]
      simp only [Q, supp_card]
      symm
      apply sum_subset (subset_univ _)
      intro a _ ha
      apply sum_eq_zero
      intro b _
      exact ite_eq_right fun p => ha (mem_filter.mpr ⟨mem_univ _,b,
        mem_filter.mpr ⟨mem_univ _, p⟩⟩)
    rw [sm, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum mx
  · let H (i : I) : ℕ := if 0 < w (star c f (.inl i)) then 1 else 0
    let L (j : Fin 3) : ℕ := if 0 < w (c,some j) then 1 else 0
    have eh : (supp (w ∘ star c f)).card = (∑ i, H i) + ∑ j, L j := by
      rw [supp_card,Fintype.sum_sum_type]
      rfl
    have ec : (Q c).card = H c + ∑ j, L j := by
      simp only [Q,supp_card,Fintype.sum_option,H,L,star,ite_true]
    have lb : (rows.erase c).card ≤ ∑ i ∈ univ.erase c, H i := by
      calc
        _ = ∑ i ∈ rows.erase c, H i := by
          rw [show (rows.erase c).card = ∑ _i ∈ rows.erase c, (1:ℕ) by simp]
          apply Finset.sum_congr rfl
          intro a ha
          obtain ⟨ne, mem⟩ := mem_erase.mp ha
          simp [H,star,ne,hf a mem]
        _ ≤ _ := sum_le_sum_of_subset (erase_subset_erase c (subset_univ _))
    rw [eh,ec, ← add_sum_erase _ H (mem_univ c)]
    have ht := card_erase_add_one hc
    omega

lemma rank_gap {w : E → ℝ} {b : Bases} (hb : Best w b)
    (hp : (supp w).Nonempty) (hcard : (supp w).card ≤ 14) :
    7 * (supp w).card + 9 ≤ 16 * (supp (w ∘ b.val)).card := by
  obtain ⟨c,f,m,n,hm,hm',hn,hn',mul,low⟩ := step_star w hp
  obtain ⟨σ,hσ⟩ := dominates hb ⟨star c f,star_unit c f⟩
  have le : (supp (w ∘ star c f)).card ≤ (supp (w ∘ b.val)).card := by
    rw [supp_card,supp_card,← Equiv.sum_comp σ]
    refine sum_le_sum fun i _ => ?_
    split_ifs with hi hi' hi'
    · exact le_rfl
    · exact (hi' (hi.trans_le (hσ i))).elim
    all_goals exact Nat.zero_le _
  interval_cases m <;> interval_cases n <;> omega
end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.
