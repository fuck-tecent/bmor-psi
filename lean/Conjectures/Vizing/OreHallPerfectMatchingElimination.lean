import Mathlib
import Conjectures.Vizing.FractionalCliqueCoverCapacity

theorem Conjectures.Vizing.OreHallPerfectMatchingElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (g : ℕ),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    minD G Finset.univ g → (∀ v : V, ∃ u : V, G.Adj v u) →
    2 * g ≤ Fintype.card V ∧
    (Fintype.card V = 2 * g →
      (∃ M : Fin g → Finset V,
        (∀ i, (M i).card = 2 ∧ ∀ x ∈ M i, ∀ y ∈ M i, x ≠ y → G.Adj x y) ∧
        ∀ x : V, ∃! i, x ∈ M i) ∧
      ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
        minD H Finset.univ h → cov (G.boxProd H) D Finset.univ → g * h ≤ D.card)) := by
  classical
  intro V _ _ G g cov minD hg hno
  obtain ⟨S,hSc,hS⟩ := hg.1
  let T : Finset V := Finset.univ \ S
  have each : ∀ v ∈ S, ∃ u ∈ T, G.Adj v u := by
    intro v hv
    by_contra hn
    have hs (u : V) (had : G.Adj v u) : u ∈ S := by
      by_contra hu
      exact hn ⟨u,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hu⟩,had⟩
    have hcov : cov G (S.erase v) Finset.univ := by
      intro r _
      by_cases hr : r = v
      · subst r
        obtain ⟨u,hu⟩ := hno v
        exact ⟨u,Finset.mem_erase.mpr ⟨G.ne_of_adj hu.symm,hs u hu⟩,Or.inr hu.symm⟩
      · by_cases hrS : r ∈ S
        · exact ⟨r,Finset.mem_erase.mpr ⟨hr,hrS⟩,Or.inl rfl⟩
        · obtain ⟨u,hu,had⟩ := hS r (Finset.mem_univ _)
          have huv : u ≠ v := by
            intro he
            subst u
            rcases had with he | he
            · exact hr he.symm
            · exact hrS (hs r he)
          exact ⟨u,Finset.mem_erase.mpr ⟨huv,hu⟩,had⟩
    have hlow := hg.2 ⟨S.erase v,rfl,hcov⟩
    rw [Finset.card_erase_of_mem hv,hSc] at hlow
    have hpos := Finset.card_pos.mpr ⟨v,hv⟩
    omega
  let t : S → Finset V := fun v => T.filter (G.Adj v.val)
  have hall : ∀ U : Finset S, U.card ≤ (U.biUnion t).card := by
    intro U
    let A : Finset V := U.image Subtype.val
    let B : Finset V := U.biUnion t
    have hAS : A ⊆ S := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact i.property
    have hAc : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hcov : cov G ((S \ A) ∪ B) Finset.univ := by
      intro r _
      by_cases hrA : r ∈ A
      · obtain ⟨i,hi,hir⟩ := Finset.mem_image.mp hrA
        obtain ⟨u,hu,had⟩ := each i.val i.property
        refine ⟨u,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨i,hi,Finset.mem_filter.mpr ⟨hu,had⟩⟩),?_⟩
        exact Or.inr (hir ▸ had.symm)
      · by_cases hrS : r ∈ S
        · exact ⟨r,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hrS,hrA⟩),Or.inl rfl⟩
        · obtain ⟨u,hu,had⟩ := hS r (Finset.mem_univ _)
          by_cases huA : u ∈ A
          · obtain ⟨i,hi,hiu⟩ := Finset.mem_image.mp huA
            have had' : G.Adj i.val r := by
              rcases had with he | he
              · exact (hrS (he ▸ hu)).elim
              · exact hiu ▸ he
            have hrB : r ∈ B := Finset.mem_biUnion.mpr ⟨i,hi,
              Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hrS⟩,had'⟩⟩
            exact ⟨r,Finset.mem_union_right _ hrB,Or.inl rfl⟩
          · exact ⟨u,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,huA⟩),had⟩
    have hlow := hg.2 ⟨(S \ A) ∪ B,rfl,hcov⟩
    have hup := Finset.card_union_le (S \ A) B
    rw [Finset.card_sdiff_of_subset hAS,hSc,hAc] at hup
    have hAle := Finset.card_le_card hAS
    rw [hAc,hSc] at hAle
    change U.card ≤ B.card
    omega
  obtain ⟨f,hf,hft⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have fT (i : S) : f i ∈ T := (Finset.mem_filter.mp (hft i)).1
  have fadj (i : S) : G.Adj i.val (f i) := (Finset.mem_filter.mp (hft i)).2
  let F : Finset V := Finset.univ.image f
  have hFT : F ⊆ T := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact fT i
  have hFc : F.card = g := by
    simp only [F,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_coe,hSc]
  have hle : g ≤ T.card := by
    rw [← hFc]
    exact Finset.card_le_card hFT
  have hST : T.card+g = Fintype.card V := by
    simpa only [T,hSc,Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  refine ⟨by omega,?_⟩
  intro horder
  have hTc : T.card = g := by omega
  have hFeq : F = T := Finset.eq_of_subset_of_card_le hFT (by omega)
  let e : S ≃ Fin g := S.equivFinOfCardEq hSc
  let M : Fin g → Finset V := fun i => {(e.symm i).val, f (e.symm i)}
  have ne (i : S) : i.val ≠ f i := by
    intro he
    exact (Finset.mem_sdiff.mp (fT i)).2 (he ▸ i.property)
  have hM (i : Fin g) : (M i).card = 2 ∧
      ∀ x ∈ M i, ∀ y ∈ M i, x ≠ y → G.Adj x y := by
    refine ⟨by simp [M,ne],?_⟩
    intro x hx y hy hxy
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (hxy rfl).elim
    · exact fadj (e.symm i)
    · exact (fadj (e.symm i)).symm
    · exact (hxy rfl).elim
  have uniq (x : V) (i j : Fin g) (hi : x ∈ M i) (hj : x ∈ M j) : i = j := by
    simp only [M,Finset.mem_insert,Finset.mem_singleton] at hi hj
    apply e.symm.injective
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact Subtype.ext (hi.symm.trans hj)
    · exact False.elim ((Finset.mem_sdiff.mp (fT (e.symm j))).2
        (hj ▸ hi.symm ▸ (e.symm i).property))
    · exact False.elim ((Finset.mem_sdiff.mp (fT (e.symm i))).2
        (hi ▸ hj.symm ▸ (e.symm j).property))
    · exact hf (hi.symm.trans hj)
  have hcover (x : V) : ∃! i, x ∈ M i := by
    have hex : ∃ a : S, x ∈ ({a.val,f a} : Finset V) := by
      by_cases hx : x ∈ S
      · exact ⟨⟨x,hx⟩,Finset.mem_insert_self _ _⟩
      · have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hx⟩
        rw [← hFeq] at hxT
        obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp hxT
        exact ⟨a,Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hax.symm)⟩
    obtain ⟨a,ha⟩ := hex
    refine ⟨e a,by simpa only [M,e.symm_apply_apply] using ha,?_⟩
    intro i hi
    exact uniq x i (e a) hi (by simpa only [M,e.symm_apply_apply] using ha)
  refine ⟨⟨M,hM,hcover⟩,?_⟩
  intro W _ H h D hh hd
  have hExact (x : V) : (Finset.univ.filter (fun i => x ∈ M i)).card = 1 := by
    obtain ⟨i,hi,hu⟩ := hcover x
    have he : Finset.univ.filter (fun j => x ∈ M j) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨hu j,fun hj => hj ▸ hi⟩
    rw [he,Finset.card_singleton]
  have hc := Conjectures.Vizing.FractionalCliqueCoverCapacity V G g 1 g M
    (by simpa only [minD,cov,Finset.mem_univ,forall_true_left] using hg) (by omega)
    (fun i => ⟨Finset.card_pos.mp (by rw [(hM i).1]; omega),(hM i).2⟩) hExact
  have hb := hc.2.2.2.2 W H h D
    (by simpa only [minD,cov,Finset.mem_univ,forall_true_left] using hh)
    (fun v => hd v (Finset.mem_univ _))
  simpa only [Nat.one_mul,Nat.sub_self,Nat.zero_add,Nat.one_mul] using hb

