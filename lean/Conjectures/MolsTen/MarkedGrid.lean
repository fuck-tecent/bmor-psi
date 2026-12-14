import Mathlib

theorem Conjectures.MolsTen.MarkedGrid : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let First : Net → Base := fun P i => P i.castSucc
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ P s, Five P → Maximal P s → ∃ Q, Five Q ∧ Maximal Q s ∧ (∀ x, Q 0 x = x.1 ∧ Q 1 x = x.2) ∧ Points (First Q) (Box s) s)) := by
  classical
  dsimp only
  rintro P s hP ⟨hs,hs',⟨e,U,hU,he⟩,hmax⟩
  let c : Fin 3 ↪ Fin 5 := ⟨fun i => i.castSucc.castSucc,
    (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)⟩
  let m := (Equiv.ofInjective c c.injective).symm.trans (Equiv.ofInjective e e.injective)
  let σ := Equiv.extendSubtype m
  have hσ (i : Fin 3) : σ (c i) = e i := by
    rw [show σ = Equiv.extendSubtype m from rfl,
      Equiv.extendSubtype_apply_of_mem m _ (Set.mem_range_self i)]
    change ((Equiv.ofInjective e e.injective)
      ((Equiv.ofInjective c c.injective).symm (Equiv.ofInjective c c.injective i))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  let L := Finset.Iio (⟨s,hs'⟩ : Fin 10)
  have hL : L.card = s := Fin.card_Iio _
  have perm (i : Fin 5) : ∃ ρ : Equiv.Perm (Fin 10),
      (U.image (P (σ i))).card = s → ∀ x ∈ U, ρ (P (σ i) x) ∈ L := by
    by_cases h : (U.image (P (σ i))).card = s
    · let f : (U.image (P (σ i))) ≃ L := Fintype.equivOfCardEq (by
        rw [Fintype.card_coe, Fintype.card_coe, h, hL])
      refine ⟨Equiv.extendSubtype f, fun _ x hx => ?_⟩
      rw [Equiv.extendSubtype_apply_of_mem f _ (Finset.mem_image_of_mem _ hx)]
      exact Subtype.property _
    · exact ⟨1,fun h' => (h h').elim⟩
  choose ρ hρ using perm
  let R := fun (i : Fin 5) x => ρ i (P (σ i) x)
  have hr (i j : Fin 5) (hne : i ≠ j) :
      Function.Bijective (fun x => (R i x, R j x)) :=
    ((ρ i).prodCongr (ρ j)).bijective.comp (hP _ _ (σ.injective.ne hne))
  let b := Equiv.ofBijective _ (hr 0 1 (by decide))
  let Q := fun (i : Fin 5) x => R i (b.symm x)
  have cols (T : Finset (Fin 10 × Fin 10)) (i : Fin 5) :
      (T.image (Q i)).card = ((T.image b.symm).image (P (σ i))).card := by
    rw [← Finset.card_image_of_injective ((T.image b.symm).image (P (σ i))) (ρ i).injective]
    simp only [Finset.image_image]
    rfl
  let B := Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < s ∧ x.2.val < s)
  have bb : B = L ×ˢ L := by
    ext x
    simp only [B,L,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_Iio]
    rfl
  have bc : B.card = s*s := by rw [bb,Finset.card_product,hL]
  have good (i : Fin 3) (x) (hx : x ∈ U) : R (c i) x ∈ L :=
    hρ (c i) (by rw [hσ];exact he i) x hx
  have forward : U.image b = B := by
    apply Finset.eq_of_subset_of_card_le
    · rw [bb]
      rintro y hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_product.mpr ⟨good 0 x hx,good 1 x hx⟩
    · rw [Finset.card_image_of_injective _ b.injective,hU,bc]
  have back : B.image b.symm = U := by
    rw [← forward,Finset.image_image]
    simp
  have mark (i : Fin 3) : (B.image (Q (c i))).card = s := by
    rw [cols, back, hσ, he]
  refine ⟨Q,fun i j hij => (hr i j hij).comp b.symm.bijective,
    ⟨hs,hs',⟨c,B,bc,mark⟩,?_⟩,?_,bc,mark⟩
  · rintro f T t ht ht' ⟨hc,hi⟩
    apply hmax (f.trans σ.toEmbedding) (T.image b.symm) t ht ht'
    refine ⟨by rw [Finset.card_image_of_injective _ b.symm.injective,hc], fun i => ?_⟩
    exact (cols T (f i)).symm.trans (hi i)
  · intro x
    exact ⟨congrArg Prod.fst (b.apply_symm_apply x),congrArg Prod.snd (b.apply_symm_apply x)⟩
