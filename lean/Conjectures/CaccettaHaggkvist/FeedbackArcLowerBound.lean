import Mathlib


private def DWalk {V : Type*} (B : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  ∃ f : ℕ → V, f 0=u ∧ f m=v ∧ ∀ i < m, B (f i) (f (i+1))

private theorem acyclicWellFounded {V : Type*} [Finite V] (B : V → V → Prop)
    (h : ∀ v m, 0 < m → ¬ DWalk B m v v) : WellFounded (fun x y => B y x) := by
  classical
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  refine ⟨?_⟩
  rintro ⟨f,hf⟩
  have hbad (i j : ℕ) (hlt : i < j) (heq : f i=f j) : False := by
    apply h (f i) (j-i) (by omega)
    refine ⟨(fun n => f (i+n)),by simp,?_,?_⟩
    · have hij : i+(j-i)=j := by omega
      change f (i+(j-i))=f i
      rw [hij]
      exact heq.symm
    · intro n hn
      exact hf (i+n)
  obtain ⟨i,j,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hbad i j hlt heq
  · exact hbad j i hgt heq.symm

theorem Conjectures.CaccettaHaggkvist.FeedbackArcLowerBound : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i  <  m, A (f i) (f (i + 1))
    let Arcs : Rel → Finset (V × V) := fun A => Finset.univ.filter (fun p : V × V => A p.1 p.2)
    let Acyclic : Rel → Prop := fun B => ∀ v m, 0  <  m → ¬ Walk B m v v
    let FeedbackSet : Rel → Finset (V × V) → Prop := fun A F => F ⊆ Arcs A ∧ Acyclic (fun u v => A u v ∧ (u, v) ∉ F)
    let Prem : Rel → ℕ → Prop := fun A r => 0  <  r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r  ≤  (Out A i).card
    (∀ A r F, Prem A r → FeedbackSet A F → r * (r + 1)  ≤  2 * F.card)) := by
  classical
  intro V instV neV
  dsimp only
  intro A r F ⟨hr,hloop,hdeg⟩ ⟨hFsub,hacyc⟩
  let B := fun u v : V => A u v ∧ (u,v) ∉ F
  have hwf : WellFounded (fun x y => B y x) := acyclicWellFounded B hacyc
  letI : WellFounded (fun x y => B y x) := hwf
  letI : LinearOrder V := WellFounded.wellOrderExtension (fun x y => B y x)
  let e : V ≃o Fin (Fintype.card V) := (monoEquivOfFin V rfl).symm
  have horder (v w : V) (hB : B v w) : e w < e v := by
    apply e.strictMono
    change (WellFounded.wellOrderExtension (fun x y => B y x)).lt w v
    exact Prod.Lex.left _ _ (WellFounded.rank_lt_of_rel hB)
  let Q := fun v : V => F.filter (fun p => p.1=v)
  have hpoint (v : V) : r  ≤  (e v).val+(Q v).card := by
    let O : Finset V := Finset.univ.filter (A v)
    let L : Finset V := Finset.univ.filter (fun w => e w < e v)
    let D : Finset V := Finset.univ.filter (fun w => (v,w) ∈ F)
    have hL : L.card  ≤  (e v).val := by
      have hsub : L.image e ⊆ Finset.Iio (e v) := by
        intro j hj
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hw).2
      calc
        L.card = (L.image e).card := (Finset.card_image_of_injOn e.injective.injOn).symm
        _  ≤  (Finset.Iio (e v)).card := Finset.card_le_card hsub
        _ = _ := Fin.card_Iio (e v)
    have hD : D.card  ≤  (Q v).card := by
      have hi : Function.Injective (fun w : V => (v,w)) := by
        intro x y h
        exact (Prod.mk.inj h).2
      have hsub : D.image (fun w => (v,w)) ⊆ Q v := by
        intro p hp
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2,rfl⟩
      calc
        D.card = (D.image (fun w => (v,w))).card := (Finset.card_image_of_injOn hi.injOn).symm
        _  ≤  _ := Finset.card_le_card hsub
    have hsub : O ⊆ L ∪ D := by
      intro w hw
      have hAw := (Finset.mem_filter.mp hw).2
      by_cases hF : (v,w) ∈ F
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hF⟩))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,horder v w ⟨hAw,hF⟩⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le L D)
    have hrv : r  ≤  O.card := hdeg v
    omega
  have hrN : r < Fintype.card V := by
    let v : V := Classical.choice neV
    have hsub : Finset.univ.filter (A v) ⊆ (Finset.univ : Finset V).erase v := by
      intro w hw
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro heq
      subst w
      exact hloop v (Finset.mem_filter.mp hw).2
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ] at hc
    have hn : 0 < Fintype.card V := Fintype.card_pos
    have hrv := hdeg v
    omega
  let vi : Fin r → V := fun i => e.symm ⟨i.val,lt_trans i.isLt hrN⟩
  have hvi : Function.Injective vi := by
    intro i j h
    apply Fin.ext
    have hh := congrArg (fun v : V => (e v).val) h
    simpa only [vi,OrderIso.apply_symm_apply] using hh
  have hpi (i : Fin r) : r  ≤  i.val+(Q (vi i)).card := by
    simpa only [vi,OrderIso.apply_symm_apply] using hpoint (vi i)
  have hsumF : (∑ v : V, (Q v).card)=F.card := by
    simpa only [Q,Finset.mem_univ,Finset.filter_true] using
      Finset.sum_card_fiberwise_eq_card_filter F (Finset.univ : Finset V) Prod.fst
  have hselected : (∑ i : Fin r, (Q (vi i)).card)  ≤  F.card := by
    calc
      _ = ∑ v ∈ Finset.univ.image vi, (Q v).card := (Finset.sum_image hvi.injOn).symm
      _  ≤  ∑ v : V, (Q v).card := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = F.card := hsumF
  have hsum := Finset.sum_le_sum (fun (i : Fin r) (_ : i ∈ Finset.univ) => hpi i)
  have hc : (∑ _i : Fin r, r)=r*r := by simp
  rw [hc,Finset.sum_add_distrib] at hsum
  have hid : (∑ i : Fin r, i.val)*2=r*(r-1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) r]
    exact Finset.sum_range_id_mul_two r
  have hpred : r-1+1=r := by omega
  nlinarith
