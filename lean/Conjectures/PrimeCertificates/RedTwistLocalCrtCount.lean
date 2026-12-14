import Mathlib

theorem Conjectures.PrimeCertificates.RedTwistLocalCrtCount : (by
  classical
  exact
    ∀ p : ℕ, ∀ S : Finset ℕ, (∀ l ∈ S, Nat.Prime l ∧ Odd l) →
    let D := ∏ l ∈ S, l
    ((Finset.range D).filter fun q => ∀ l ∈ S, q % l ≠ 0 ∧ q % l ≠ (p+1) % l).card =
      ∏ l ∈ S, (if l ∣ p+1 then l-1 else l-2)) := by
  classical
  intro p S hS D
  have pos (l) (hl : l ∈ S) := (hS l hl).1.pos
  have pp : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun l : ℕ => l)) :=
    fun _ ha _ hb h => (Nat.coprime_primes (hS _ ha).1 (hS _ hb).1).mpr h
  let f : Fin D → (l : S) → Fin l.val :=
    fun q l => ⟨q.val % l.val, Nat.mod_lt _ (pos _ l.property)⟩
  have sur (x : (l : S) → Fin l.val) : ∃ q, f q = x := by
    let a (l : ℕ) := if h : l ∈ S then (x ⟨l,h⟩).val else 0
    let z := Nat.chineseRemainderOfFinset a (fun l => l) S (fun i hi => (pos i hi).ne') pp
    refine ⟨⟨z.val,Nat.chineseRemainderOfFinset_lt_prod _ _ _ _⟩,?_⟩
    funext l
    apply Fin.ext
    change z.val % l.val = (x l).val
    rw [show z.val % l.val = a l.val % l.val from z.property l.val l.property]
    simp [a,l.property,Nat.mod_eq_of_lt (x l).isLt]
  have inj : Function.Injective f := by
    refine ((Fintype.bijective_iff_surjective_and_card f).mpr ?_).1
    refine ⟨sur, ?_⟩
    rw [Fintype.card_fin,Fintype.card_pi]
    simp only [Fintype.card_fin]
    exact Finset.prod_subtype S (fun _ => Iff.rfl) _
  let L (l : ℕ) := Finset.range l \ {0,(p+1) % l}
  let G := (Finset.range D).filter fun q => ∀ l ∈ S, q % l ≠ 0 ∧ q % l ≠ (p+1) % l
  let lift : G → Fin D := fun q => ⟨q.val,Finset.mem_range.mp (Finset.mem_filter.mp q.property).1⟩
  let g : G → (l : S) → ↥(L l.val) := fun q l =>
    ⟨(f (lift q) l).val, Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (f (lift q) l).isLt,
      by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using
        (Finset.mem_filter.mp q.property).2 _ l.property⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · intro q r h
      exact Subtype.ext (congrArg Fin.val (inj (show f (lift q) = f (lift r) from
        funext fun l => Fin.ext (congrArg Subtype.val (congrFun h l)))))
    · intro y
      obtain ⟨q,hq⟩ := sur (fun l => ⟨(y l).val,Finset.mem_range.mp
        (Finset.mem_sdiff.mp (y l).property).1⟩)
      have he (l : S) : q.val % l.val = (y l).val := congrArg Fin.val (congrFun hq l)
      have hmem : q.val ∈ G := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr q.isLt,?_⟩
        intro l hl
        rw [show q.val % l = _ from he ⟨l,hl⟩]
        simpa only [Finset.mem_insert, Finset.mem_singleton,not_or] using
          (Finset.mem_sdiff.mp (y ⟨l,hl⟩).property).2
      exact ⟨⟨_,hmem⟩,funext fun l => Subtype.ext (he l)⟩
  calc
    G.card = Fintype.card ((l : S) → ↥(L l.val)) :=
      (Fintype.card_coe G).symm.trans (Fintype.card_congr (Equiv.ofBijective g bij))
    _ = ∏ l ∈ S, (L l).card := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      exact (Finset.prod_subtype S (fun _ => Iff.rfl) (fun i => (L i).card)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro l hl
      have hs : ({0,(p+1) % l} : Finset ℕ) ⊆ Finset.range l := by
        simp [Finset.insert_subset_iff, pos l hl,Nat.mod_lt _ (pos l hl)]
      unfold L
      rw [Finset.card_sdiff_of_subset hs,Finset.card_range]
      by_cases h : l ∣ p+1
      · simp [h,Nat.mod_eq_zero_of_dvd h]
      · rw [ite_eq_right h,Finset.card_pair (Ne.symm (mt Nat.dvd_iff_mod_eq_zero.mpr h))]
