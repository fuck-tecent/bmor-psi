import Conjectures.LonelyRunner.ElevenOpenFaceReduction.ForestGrow

open Finset
namespace EFace
open Forest

theorem forest : (by
  classical
  exact ∀ (h : ℕ) (a : Fin 11 → ℕ), 0 < h →
    let sparse : Prop := ∃ color : Fin 11 → Fin 3, Function.Surjective color ∧
      ∀ i j : Fin 11, color i ≠ color j → ∀ p q : ℤ,
        0 < p.natAbs → p.natAbs ≤ 378 → 0 < q.natAbs → q.natAbs ≤ 378 →
        ¬ ((h : ℤ) ∣ p * (a i : ℤ) + q * (a j : ℤ))
    ¬ sparse →
    ∃ (col : Fin 11 → Fin 2) (B : ℕ) (s : Fin 11 → ℤ) (r : Fin 2 → ℕ),
      let cap := 378 ^ (11 - (Finset.univ.image col).card)
      0 < B ∧ B ≤ cap ∧ Nat.gcd B h ≤ cap ∧ cap ≤ 378 ^ 10 ∧
      (∀ t, (∀ i, col i ≠ t) → r t = 0) ∧
      (∀ i, 0 < (s i).natAbs ∧ (s i).natAbs ≤ cap ∧
        (h : ℤ) ∣ (B : ℤ) * a i - s i * r (col i))) := by
  classical
  intro h a _ sparse hn
  let c₀ : I → Fin 2 := fun _ => 0
  let r₀ : Fin 2 → ℕ := fun t => if t = 0 then a 0 else 0
  have h0 : Rep h a c₀ r₀ 1 {0} := by
    refine ⟨1, fun _ => 1, by decide, by simp, ?_⟩
    simp [c₀,r₀]
  obtain ⟨T,ht,hrep,hcl⟩ := Forest.maximal h0 (by simp) (fun _ _ _ => rfl)
  have ht0 : (0 : I) ∈ T := ht (mem_singleton_self _)
  by_cases hall : T = univ
  · subst T
    obtain ⟨B,s,hB,uB,hs⟩ := Forest.positive hrep
    have him : (univ.image c₀).card = 1 := by
      apply card_eq_one.mpr
      refine ⟨0,?_⟩
      ext t
      simp only [mem_image, mem_univ, true_and, mem_singleton, c₀]
      exact ⟨fun ⟨_, he⟩ => he.symm, fun he => ⟨0, he.symm⟩⟩
    have hcard : (univ : Finset I).card = 11 := by simp [I]
    rw [hcard] at uB hs
    refine ⟨c₀,B,s,r₀,?_⟩
    dsimp only
    rw [him]
    refine ⟨hB,uB,(Nat.gcd_le_left h hB).trans uB, le_rfl, ?_,fun i => hs i (mem_univ _)⟩
    intro t hmiss
    exact ite_eq_right (Ne.symm (hmiss 0))
  have hex : ∃ i, i ∉ T := by
    by_contra! hbad
    exact hall (eq_univ_of_forall hbad)
  obtain ⟨j,hj⟩ := hex
  let col : I → Fin 2 := fun i => if i ∈ T then 0 else 1
  let r : Fin 2 → ℕ := fun t => if t = 0 then a 0 else a j
  have hcol : ∀ i k, Edge h a i k → col i = col k := by
    intro i k e
    have hi : i ∈ T ↔ k ∈ T := ⟨hcl i k e,hcl k i e.symm⟩
    simp only [col, hi]
  have htcard : 1 ≤ T.card := card_pos.mpr ⟨0,ht0⟩
  have hseed : Rep h a col r 2 (insert j T) := by
    obtain ⟨B,s,hB,uB,hs⟩ := hrep
    refine ⟨B,fun i => if i = j then B else s i, hB, ?_⟩
    rw [card_insert_of_notMem hj, show T.card + 1 - 2 = T.card - 1 by omega]
    refine ⟨uB,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [r,col,hj] using And.intro hB uB
    · have hij : i ≠ j := fun e => hj (e ▸ hi)
      simpa [hij,r,col,hi,c₀,r₀] using hs i hi
  obtain ⟨S,hsub,hsrep,hsc⟩ := Forest.maximal hseed
    (by rw [card_insert_of_notMem hj]; omega) hcol
  have hTS : T ⊆ S := (subset_insert j T).trans hsub
  have hjS : j ∈ S := hsub (mem_insert_self ..)
  have hfull : S = univ := by
    apply eq_univ_of_forall
    intro k
    by_contra hk
    have hkT : k ∉ T := fun he => hk (hTS he)
    let f : I → Fin 3 := fun i => if i ∈ T then 0 else if i ∈ S then 1 else 2
    apply hn
    refine ⟨f,?_,?_⟩
    · intro t
      fin_cases t
      · exact ⟨0,by simp [f,ht0]⟩
      · exact ⟨j,by simp [f,hj,hjS]⟩
      · exact ⟨k,by simp [f,hkT,hk]⟩
    · intro i l hd p q hp up hq uq he
      have e : Edge h a i l := ⟨p,q,hp,up,hq,uq,he⟩
      have ht' : i ∈ T ↔ l ∈ T := ⟨hcl i l e,hcl l i e.symm⟩
      have hs' : i ∈ S ↔ l ∈ S := ⟨hsc i l e,hsc l i e.symm⟩
      exact hd (by simp only [f,ht',hs'])
  subst S
  have surj : Function.Surjective col := by
    intro t
    fin_cases t
    · exact ⟨0,by simp [col,ht0]⟩
    · exact ⟨j,by simp [col,hj]⟩
  have him : univ.image col = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨i,hi⟩ := surj t
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  obtain ⟨B,s,hB,uB,hs⟩ := Forest.positive hsrep
  have hcard : (univ : Finset I).card = 11 := by simp [I]
  rw [hcard] at uB hs
  refine ⟨col,B,s,r,?_⟩
  dsimp only
  rw [him,card_univ,Fintype.card_fin]
  refine ⟨hB,uB,(Nat.gcd_le_left h hB).trans uB, by decide, ?_,fun i => hs i (mem_univ _)⟩
  intro t hmiss
  obtain ⟨i,hi⟩ := surj t
  exact (hmiss i hi).elim

end EFace
