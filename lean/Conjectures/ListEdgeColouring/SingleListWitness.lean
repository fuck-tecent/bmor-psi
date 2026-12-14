import Mathlib

theorem Conjectures.ListEdgeColouring.SingleListWitness : (by
  classical
  exact ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    let SetE : Type := Finset E
    let Lists : Type := E → Finset ℕ
    let Color : Type := E → ℕ
    let Adj : E → E → Prop := fun e f => e ≠ f ∧ ∃ v, v ∈ ends e ∧ v ∈ ends f
    let Proper : SetE → Color → Prop := fun S c => ∀ e ∈ S, ∀ f ∈ S, Adj e f → c e ≠ c f
    let Fits : SetE → Lists → Color → Prop := fun S L c => Proper S c ∧ ∀ e ∈ S, c e ∈ L e
    let Sol : SetE → Lists → Prop := fun S L => ∃ c, Fits S L c
    let Plain : SetE → ℕ → Prop := fun S k => ∃ c, Proper S c ∧ (S.image c).card ≤ k
    let Exact : SetE → ℕ → Lists → Prop := fun S k L => ∀ e ∈ S, (L e).card = k
    let Bad : SetE → ℕ → Lists → Prop := fun S k L => Plain S k ∧ Exact S k L ∧ ¬ Sol S L
    let Supp : SetE → Lists → ℕ → SetE := fun S L a => S.filter (fun e => a ∈ L e)
    let Energy : SetE → Lists → ℕ := fun S L => ∑ e ∈ S, ∑ a ∈ L e, (Supp S L a).card
    let First : SetE → ℕ → Prop := fun S k => ∀ (T : SetE) j M, j < k ∨ (j = k ∧ T.card < S.card) → ¬ Bad T j M
    let Best : SetE → ℕ → Lists → Prop := fun S k L => ∀ M, Bad S k M → Energy S M ≤ Energy S L
    let Core : SetE → ℕ → Lists → Prop := fun S k L => Bad S k L ∧ First S k ∧ Best S k L
    let Link : SetE → E → SetE := fun S e => S.filter (Adj e)
    let Near : SetE → Lists → E → Color → Prop := fun S L e c => e ∈ S ∧ Fits (S.erase e) L c
    let Block : SetE → Color → E → ℕ → SetE := fun S c e a => (Link S e).filter (fun f => c f = a)
    let PulseTest : SetE → Lists → Prop := fun S L => ∀ e ∈ S, ∀ b ∈ L e, ∀ a : ℕ, a ∉ L e → (Supp S L b).card ≤ (Supp S L a).card → ∃ c, Near S L e c ∧ Block S c e a = ∅
    (∀ S k L, Core S k L → PulseTest S L)) := by
  classical
  intro V E _ ends SetE Lists Color Adj Proper Fits Sol Plain Exact Bad Supp Energy First Best Core Link Near Block PulseTest
    S k L hcore e he b hb a ha hle
  have hba : b ≠ a := fun h => ha (h ▸ hb)
  let M : Lists := fun f => if f = e then insert a ((L e).erase b) else L f
  have hM : Exact S k M := by
    intro f hf
    by_cases hfe : f = e
    · subst f
      have ha' : a ∉ (L e).erase b := fun h => ha (Finset.mem_of_mem_erase h)
      simp only [M, ite_eq_left rfl, Finset.card_insert_of_notMem ha']
      rw [Finset.card_erase_add_one hb]
      exact hcore.1.2.1 e he
    · simpa only [M, ite_eq_right hfe] using hcore.1.2.1 f hf
  let P := insert a (insert b (S.biUnion L ∪ S.biUnion M))
  have haP : a ∈ P := Finset.mem_insert_self _ _
  have hbP : b ∈ P.erase a := by simp [P, hba]
  have energy (T : Lists) (hT : ∀ f ∈ S, T f ⊆ P) :
      Energy S T = (Supp S T a).card ^ 2 + ((Supp S T b).card ^ 2 +
        ∑ t ∈ (P.erase a).erase b, (Supp S T t).card ^ 2) := by
    rw [Finset.add_sum_erase _ (fun t => (Supp S T t).card ^ 2) hbP, Finset.add_sum_erase _ (fun t => (Supp S T t).card ^ 2) haP]
    calc
      _ = ∑ f ∈ S, ∑ t ∈ P, if t ∈ T f then (Supp S T t).card else 0 := by
        refine Finset.sum_congr rfl ?_
        intro f hf
        rw [← Finset.sum_filter]
        have eq : P.filter (fun t => t ∈ T f) = T f := by
          ext t
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h =>
            Finset.mem_filter.mpr ⟨hT f hf h, h⟩⟩
        rw [eq]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro t _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  have haeq : Supp S M a = insert e (Supp S L a) := by
    ext f
    by_cases hfe : f = e
    · subst f; simp [Supp, SetE, M, he]
    · simp [Supp, SetE, M, hfe]
  have hbeq : Supp S M b = (Supp S L b).erase e := by
    ext f
    by_cases hfe : f = e
    · subst f; simp [Supp, M, hba]
    · simp [Supp, SetE, M, hfe]
  have same : (∑ t ∈ (P.erase a).erase b, (Supp S L t).card ^ 2) =
      ∑ t ∈ (P.erase a).erase b, (Supp S M t).card ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro t ht
    obtain ⟨htb, ht⟩ := Finset.mem_erase.mp ht
    have hta := (Finset.mem_erase.mp ht).1
    have eq : Supp S L t = Supp S M t := by
      ext f
      by_cases hfe : f = e
      · subst f; simp [Supp, M, hta, htb]
      · simp [Supp, SetE, M, hfe]
    rw [eq]
  have inc : Energy S L < Energy S M := by
    have hL : ∀ f ∈ S, L f ⊆ P := by
      intro f hf t ht
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨f, hf, ht⟩)))
    have hN : ∀ f ∈ S, M f ⊆ P := by
      intro f hf t ht
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨f, hf, ht⟩)))
    have ha0 : e ∉ Supp S L a := fun h => ha (Finset.mem_filter.mp h).2
    have hb0 : e ∈ Supp S L b := Finset.mem_filter.mpr ⟨he, hb⟩
    rw [energy L hL, energy M hN, same, haeq, hbeq,
      Finset.card_insert_of_notMem ha0]
    have hb1 := Finset.card_erase_add_one hb0
    rw [← hb1] at hle ⊢
    nlinarith
  have sol : Sol S M := by
    by_contra hn
    exact (not_le.mpr inc) (hcore.2.2 M ⟨hcore.1.1, hM, hn⟩)
  obtain ⟨c, pc, fits⟩ := sol
  have rest : ∀ f ∈ S.erase e, c f ∈ L f := by
    intro f hf
    obtain ⟨hfe, hf⟩ := Finset.mem_erase.mp hf
    simpa only [M, ite_eq_right hfe] using fits f hf
  have forced : c e = a := by
    by_contra h
    apply hcore.1.2.2
    refine ⟨c, pc, ?_⟩
    intro f hf
    by_cases hfe : f = e
    · subst f
      have hf' := fits e he
      simp only [M, ite_eq_left rfl, Finset.mem_insert, h, false_or] at hf'
      exact Finset.mem_of_mem_erase hf'
    · exact rest f (Finset.mem_erase.mpr ⟨hfe, hf⟩)
  refine ⟨c, ⟨he, ?_, rest⟩, ?_⟩
  · exact fun f hf g hg => pc f (Finset.mem_of_mem_erase hf) g (Finset.mem_of_mem_erase hg)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hf', hfa⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfs, hadj⟩ := Finset.mem_filter.mp hf'
    exact pc e he f hfs hadj (forced.trans hfa.symm)
