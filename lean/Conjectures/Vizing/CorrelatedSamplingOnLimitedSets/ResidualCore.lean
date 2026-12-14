import Conjectures.Vizing.PackingPairingCompletion

open Finset

namespace LimitedRows

theorem residual_of_partition {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph W) (NH : W → Finset W)
    (hNH : ∀ x h, x ∈ NH h ↔ x = h ∨ H.Adj x h)
    {k l v : ℕ} (hl : IsLeast {m : ℕ | ∃ B : Finset W, B.card = m ∧
      ∀ x ∈ (univ : Finset W), ∃ h ∈ B, h = x ∨ H.Adj h x} l)
    (hv : IsGreatest {m : ℕ | ∃ B : Finset W, B.card = m ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint (NH a) (NH b)} v)
    (P Z I : Finset V) (X : V → Finset W) (T : V → Finset W)
    (hsize : k ≤ P.card + I.card)
    (hrows : (∑ i ∈ I, (X i).card) ≤ ∑ g ∈ Z, (T g).card)
    (hmiss : (∑ i ∈ I, (univ \ (X i).biUnion NH).card) ≤ ∑ g ∈ univ \ P, (T g).card) :
    (2 * (l : ℝ) - v) * ((k : ℝ) - P.card) ≤
      2 * (∑ g ∈ Z, ((T g).card : ℝ)) + ∑ g ∈ univ \ P, ((T g).card : ℝ) := by
  classical
  obtain ⟨C,hC,hcov⟩ := hl.1
  obtain ⟨Q,hQ,hpack⟩ := hv.1
  have hpick (a : W) : ∃ c : W, a ∈ Q → c ∈ C ∧ c ∈ NH a := by
    by_cases ha : a ∈ Q
    · obtain ⟨c,hc,hn⟩ := hcov a (mem_univ a)
      exact ⟨c,fun _ => ⟨hc,(hNH _ _).mpr hn⟩⟩
    · exact ⟨a,fun h => (ha h).elim⟩
  let f : W → W := fun a => (hpick a).choose
  have hf : ∀ a ∈ Q, f a ∈ C ∧ f a ∈ NH a := fun a ha => (hpick a).choose_spec ha
  have hvl : v ≤ l := by
    rw [← hQ, ← hC]
    apply card_le_card_of_injOn f (fun a ha => (hf a ha).1)
    intro a ha b hb he
    by_contra hne
    exact disjoint_left.mp (hpack a ha b hb hne) (hf a ha).2 (he ▸ (hf b hb).2)
  have hpack' : IsGreatest {m : ℕ | ∃ B : Finset W, B ⊆ univ ∧ B.card = m ∧
      ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ ∃ x, (x = a ∨ H.Adj x a) ∧ (x = b ∨ H.Adj x b)} v := by
    have he : {m : ℕ | ∃ B : Finset W, B ⊆ univ ∧ B.card = m ∧
        ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ ∃ x, (x = a ∨ H.Adj x a) ∧ (x = b ∨ H.Adj x b)} =
        {m : ℕ | ∃ B : Finset W, B.card = m ∧
          ∀ a ∈ B, ∀ b ∈ B, a ≠ b → Disjoint (NH a) (NH b)} := by
      ext m
      constructor
      · rintro ⟨B,_,hm,hB⟩
        refine ⟨B,hm,fun a ha b hb hne => disjoint_left.mpr ?_⟩
        exact fun x hx hy => hB a ha b hb hne ⟨x,(hNH _ _).mp hx,(hNH _ _).mp hy⟩
      · rintro ⟨B,hm,hB⟩
        refine ⟨B,subset_univ _,hm,fun a ha b hb hne => ?_⟩
        rintro ⟨x,hx,hy⟩
        exact disjoint_left.mp (hB a ha b hb hne) ((hNH _ _).mpr hx) ((hNH _ _).mpr hy)
    rw [he]
    exact hv
  have hblock (i : V) : (2:ℝ)*l-v ≤ 2*((X i).card:ℝ) + (univ \ (X i).biUnion NH).card := by
    have hn := (Conjectures.Vizing.PackingPairingCompletion W H).2 (X i)
      (univ \ (X i).biUnion NH) l v hl hpack' (by
        intro x
        by_cases hx : x ∈ (X i).biUnion NH
        · obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp hx
          exact Or.inl ⟨b,hb,((hNH _ _).mp hxb).imp Eq.symm SimpleGraph.Adj.symm⟩
        · exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,hx⟩))
    have hr : (2 : ℝ)*l ≤ 2*((X i).card:ℝ) + (univ \ (X i).biUnion NH).card + v := by
      exact_mod_cast hn
    linarith
  have hnonneg : (0:ℝ) ≤ (2:ℝ)*l-v := by
    have h : (v:ℝ) ≤ l := by exact_mod_cast hvl
    have hp : (0:ℝ) ≤ l := Nat.cast_nonneg _
    linarith
  have hreal : (k:ℝ) ≤ (P.card:ℝ) + I.card := by exact_mod_cast hsize
  have hrows' : (∑ i ∈ I, ((X i).card:ℝ)) ≤ ∑ g ∈ Z, ((T g).card:ℝ) := by exact_mod_cast hrows
  have hmiss' : (∑ i ∈ I, ((univ \ (X i).biUnion NH).card:ℝ)) ≤ ∑ g ∈ univ \ P,
      ((T g).card:ℝ) := by exact_mod_cast hmiss
  calc
    _ ≤ (2*(l:ℝ)-v) * I.card := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hreal) hnonneg
    _ = ∑ i ∈ I, ((2:ℝ)*l-v) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ I, (2*((X i).card:ℝ) + (univ \ (X i).biUnion NH).card) :=
      sum_le_sum (fun i _ => hblock i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hrows' (by norm_num)) hmiss'

end LimitedRows
