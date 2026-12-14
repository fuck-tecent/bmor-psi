import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

namespace Slim

open Finset

private theorem deleted_le (P Q : Finset (ℕ × ℕ)) (U : Finset ℕ)
    (f : ℕ × ℕ → ℕ) (hf : Set.InjOn f (P : Set (ℕ × ℕ))) (hQ : Q ⊆ P) :
    (Q.filter fun z => f z ∉ U).card ≤ (P.image f \ U).card := by
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨hz,hfzu⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨mem_image_of_mem f (hQ hz),hfzu⟩
  · exact hf.mono (fun _ hz => hQ (mem_filter.mp hz).1)

theorem prune (P : Finset (ℕ × ℕ)) (U V : Finset ℕ)
    (hf : Set.InjOn Prod.fst (P : Set (ℕ × ℕ))) (hg : Set.InjOn Prod.snd (P : Set (ℕ × ℕ))) :
    ∃ Q : Finset (ℕ × ℕ), Q ⊆ P ∧ (∀ z ∈ Q, z.1 ∈ U ∧ z.2 ∈ V) ∧
      P.card ≤ Q.card + (P.image Prod.fst \ U).card + (P.image Prod.snd \ V).card := by
  let R := P.filter fun z => z.1 ∈ U
  let Q := R.filter fun z => z.2 ∈ V
  have hR : R ⊆ P := filter_subset _ _
  have hQ : Q ⊆ R := filter_subset _ _
  refine ⟨Q,hQ.trans hR,fun z hz => ⟨(mem_filter.mp (hQ hz)).2,(mem_filter.mp hz).2⟩,?_⟩
  have hfst := deleted_le P P U Prod.fst hf subset_rfl
  have hsnd := deleted_le P R V Prod.snd hg hR
  have e₁ : R.card + (P.filter fun z => z.1 ∉ U).card = P.card :=
    card_filter_add_card_filter_not (fun z : ℕ × ℕ => z.1 ∈ U)
  have e₂ : Q.card + (R.filter fun z => z.2 ∉ V).card = R.card :=
    card_filter_add_card_filter_not (fun z : ℕ × ℕ => z.2 ∈ V)
  omega

theorem left_bound (N c α C E : ℝ) (H Z : ℕ) (P : Finset (ℕ × ℕ))
    (hp : Matching N c α H P) (hN : 3 ≤ N) (hc : 0 < c) (hH : 5 ≤ H)
    (hC : 1 ≤ C) (hE : 0 ≤ E) : DivBound (P.image Prod.fst) (C * (c*N)) E Z := by
  intro r hr _
  have hN0 : 0 < N := by linarith
  have hH5 : (5 : ℝ) ≤ H := by exact_mod_cast hH
  have hS : ((P.image Prod.fst).filter fun u => r ∣ u) ⊆
      (range ⌊c*N⌋₊.succ).filter (fun u => u ≠ 0 ∧ r ∣ u) := by
    intro u hu
    obtain ⟨hu,hd⟩ := mem_filter.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    obtain ⟨_,hzle,_,hzsm,_⟩ := hp.mem z hz
    have hz' : (z.1 : ℝ) ≤ c*N :=
      hzle.trans (div_le_self (by positivity) (by linarith))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hz')),
      Nat.ne_zero_of_mem_smoothNumbers hzsm, hd⟩
  have hh := card_le_card hS
  rw [Nat.card_multiples'] at hh
  apply le_add_of_le_of_nonneg _ hE
  rw [le_div_iff₀ (by exact_mod_cast hr : (0:ℝ) < r)]
  have hmul := (Nat.mul_le_mul_right r hh).trans (Nat.div_mul_le_self _ _)
  exact le_trans (by exact_mod_cast hmul)
    ((Nat.floor_le (by positivity : 0 ≤ c*N)).trans
      (le_mul_of_one_le_left (by positivity) hC))

end Slim
