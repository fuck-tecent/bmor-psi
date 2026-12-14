import Mathlib
/- Adapted from verified MOLS-ten source files in https://github.com/CGandGameEngineLearner/goldbach-proofs (Apache-2.0). Imports consolidated; helper proofs inlined. -/

-- Upstream: lean/Conjectures/MolsTen/GridNetEquivalence.lean
noncomputable section
namespace T315
open Finset
abbrev Letter := Fin 10
abbrev Grid := Letter × Letter
abbrev Square := Letter → Letter → Letter
def joint (f g : Grid → Letter) : Prop := Function.Bijective (fun x => (f x, g x))
def draw (L : Fin 3 → Square) : Fin 5 → Grid → Letter :=
  Fin.cases Prod.fst (Fin.cases Prod.snd (fun i x => L i x.1 x.2))

lemma symm {f g : Grid → Letter} (h : joint f g) : joint g f :=
  (Equiv.prodComm Letter Letter).bijective.comp h

lemma row (A : Square) (h : ∀ r, Function.Bijective (A r)) :
    joint Prod.fst (fun x => A x.1 x.2) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  obtain ⟨rfl,hc⟩ := Prod.mk.inj he
  exact Prod.ext rfl ((h r).1 hc)

lemma col (A : Square) (h : ∀ c, Function.Bijective (fun r => A r c)) :
    joint Prod.snd (fun x => A x.1 x.2) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨r,c⟩ ⟨s,d⟩ he
  obtain ⟨rfl,hr⟩ := Prod.mk.inj he
  exact Prod.ext ((h c).1 hr) rfl

lemma recover (P : Fin 5 → Grid → Letter) (h : ∀ i j, i ≠ j → joint (P i) (P j)) :
    ∃ L : Fin 3 → Square, (∀ i, (∀ r, Function.Bijective (L i r)) ∧
      (∀ c, Function.Bijective (fun r => L i r c))) ∧
      ∀ i j, i ≠ j → joint (fun x => L i x.1 x.2) (fun x => L j x.1 x.2) := by
  let E : Grid ≃ Grid := Equiv.ofBijective (fun x => (P 0 x, P 1 x)) (h 0 1 (by decide))
  let F := fun i : Fin 5 => P i ∘ E.symm
  have hF (i j : Fin 5) (hij : i ≠ j) : joint (F i) (F j) :=
    Function.Bijective.comp (h i j hij) E.symm.bijective
  have a (z : Grid) : F 0 z = z.1 := congrArg Prod.fst (E.apply_symm_apply z)
  have b (z : Grid) : F 1 z = z.2 := congrArg Prod.snd (E.apply_symm_apply z)
  refine ⟨fun i r c => F i.succ.succ (r,c), ?_, ?_⟩
  · intro i
    constructor
    · intro r
      apply Finite.injective_iff_bijective.mp
      intro c d hc
      have he := (hF 0 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.snd (@he (r,c) (r,d)
        (Prod.ext ((a (r,c)).trans (a (r,d)).symm) hc))
    · intro c
      apply Finite.injective_iff_bijective.mp
      intro r s hr
      have he := (hF 1 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.fst (@he (r,c) (s,c)
        (Prod.ext ((b (r,c)).trans (b (s,c)).symm) hr))
  · intro i j hij
    exact hF _ _ (by simpa using hij : i.succ.succ ≠ j.succ.succ)

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  exact (Triple ↔ ∃ P, Five P)
) := by
  classical
  constructor
  · rintro ⟨L,hl,ho⟩
    refine ⟨draw L, ?_⟩
    intro i j
    change i ≠ j → joint (draw L i) (draw L j)
    have ab : joint Prod.fst Prod.snd := Function.bijective_id
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun hn => (hn rfl).elim
    · rename_i j
      cases j using Fin.cases
      · exact fun _ => ab
      · exact fun _ => row _ (hl _).1
    · rename_i i
      cases i using Fin.cases
      · exact fun _ => symm ab
      · exact fun _ => symm (row _ (hl _).1)
    · rename_i i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun hn => (hn rfl).elim
      · exact fun _ => col _ (hl _).2
      · exact fun _ => symm (col _ (hl _).2)
      · rename_i i j
        exact fun hn => ho i j (fun he => hn (by rw [he]))
  · rintro ⟨P,h⟩
    exact recover P h

end T315
end

theorem Conjectures.MolsTen.GridNetEquivalence : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  exact (Triple ↔ ∃ P, Five P)
) := by
  classical
  exact T315.bound

-- Upstream: lean/Conjectures/MolsTen/LargestProjection.lean
set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.LargestProjection : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ P, Five P → ∃ s, Maximal P s)) := by
  dsimp only
  intro P _
  let grid := Fin 10 × Fin 10
  let A := fun s : ℕ => ∃ (e : Fin 3 ↪ Fin 5) (U : Finset grid),
    U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  classical
  let S := (Finset.range 10).filter fun s => 1 ≤ s ∧ A s
  have h : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), le_rfl,
      Fin.castLEEmb (by decide), {((0 : Fin 10), (0 : Fin 10))}, ?_, ?_⟩
    · simp
    · intro i
      simp
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image S id ⟨1, h⟩
  obtain ⟨hs₁, hs₂, ha⟩ := Finset.mem_filter.mp hs
  exact ⟨s, hs₂, Finset.mem_range.mp hs₁, ha,
    fun e U t ht hu he => hm t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu, ht, e, U, he⟩)⟩

-- Upstream: lean/Conjectures/MolsTen/MarkedGrid.lean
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

-- Upstream: lean/Conjectures/MolsTen/StabilizedReduction.lean
noncomputable section
namespace T328
open Finset
abbrev L := Fin 10
abbrev X := L × L
lemma preserve (U : Finset X) (p : X → L) (r c : Equiv.Perm L)
    (hr : ∀ a, r a = p (0,a)) (hc : ∀ a, c a = p (a,0))
    (hU : ∀ x ∈ U, (x.1,0) ∈ U ∧ (0,x.1) ∈ U)
    (hS : ∀ x ∈ U, ∀ a ∈ U.image Prod.fst, (a,x.2) ∈ U)
    (hcU : (U.image Prod.fst).card = (U.image p).card) :
    U.image (Equiv.prodCongr (r.trans c.symm) (Equiv.refl L)) = U := by
  have him : (U.image Prod.fst).image c = U.image p := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨(x.1,0),(hU x hx).1,(hc x.1).symm⟩
    · rw [card_image_of_injective _ c.injective,hcU]
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm : r x.1 ∈ (U.image Prod.fst).image c := by
      rw [him,hr]
      exact mem_image_of_mem p (hU x hx).2
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    change (c.symm (r x.1),x.2) ∈ U
    rw [← he,c.symm_apply_apply]
    exact hS x hx a ha
  · rw [card_image_of_injective _ (Equiv.prodCongr _ _).injective]

lemma bound : (
by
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
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  exact (∀ P s, Five P → Maximal P s → (∀ x, P 0 x = x.1 ∧ P 1 x = x.2) → Points (First P) (Box s) s → ∃ Q, Five Q ∧ Maximal Q s ∧ Normal (First Q) s)
) := by
  classical
  intro Grid Line Letter Net Base Joint Five First Points Box Mark Maximal Normal P s hp hm hxy hu
  have hr (i : Fin 5) (hi : i ≠ 0) : Function.Bijective (fun a : L => P i (0,a)) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    have h0 : P 0 (0,a) = P 0 (0,b) := (hxy (0,a)).1.trans (hxy (0,b)).1.symm
    exact congrArg Prod.snd ((hp i 0 hi).1 (show (P i (0,a), P 0 (0,a)) = (P i (0,b), P 0 (0,b)) from Prod.ext he h0))
  have hc : Function.Bijective (fun a : L => P 2 (a,0)) := by
    apply Finite.injective_iff_bijective.mp
    intro a b he
    have h1 : P 1 (a,0) = P 1 (b,0) := (hxy (a,0)).2.trans (hxy (b,0)).2.symm
    exact congrArg Prod.fst ((hp 2 1 (by decide)).1 (show (P 2 (a,0), P 1 (a,0)) = (P 2 (b,0), P 1 (b,0)) from Prod.ext he h1))
  let r := Equiv.ofBijective _ (hr 2 (by decide))
  let u := Equiv.ofBijective _ (hr 3 (by decide))
  let c := Equiv.ofBijective _ hc
  let v := r.trans c.symm
  have vz : v 0 = 0 := c.symm_apply_apply 0
  let d := Equiv.prodCongr v (Equiv.refl L)
  let f : Fin 5 → Equiv.Perm L := ![v.symm,Equiv.refl L,r.symm,u.symm,Equiv.refl L]
  let Q : Net := fun j x => f j (P j (d x))
  obtain ⟨hs,hs',⟨e,U,hU,hcU⟩,hmax⟩ := hm
  have fixed : (Box s).image d = Box s := by
    apply preserve (Box s) (P 2) r c (fun _ => rfl) (fun _ => rfl)
    · intro x hx
      obtain ⟨a,b⟩ := (mem_filter.mp hx).2
      exact ⟨mem_filter.mpr ⟨mem_univ _,a,hs⟩,mem_filter.mpr ⟨mem_univ _,hs,a⟩⟩
    · intro x hx a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hy).2).1,((mem_filter.mp hx).2).2⟩
    · have h0 : P 0 = Prod.fst := funext (fun x => (hxy x).1)
      rw [← h0]
      exact (hu.2 0).trans (hu.2 2).symm
  have card (W : Finset X) (j : Fin 5) :
      (W.image (Q j)).card = ((W.image d).image (P j)).card := by
    refine Eq.trans ?_ (card_image_of_injective ((W.image d).image (P j)) (f j).injective)
    simp only [image_image, Function.comp_def, Q]
    rfl
  refine ⟨Q, ?_, ⟨hs,hs',?_,?_⟩, ?_, ?_, hu.1, ?_⟩
  · intro i j hij
    exact (Equiv.prodCongr (f i) (f j)).bijective.comp (Function.Bijective.comp (hp i j hij) d.bijective)
  · refine ⟨e,U.image d.symm,?_,?_⟩
    · rw [card_image_of_injective _ d.symm.injective,hU]
    · intro i
      have he : (U.image d.symm).image d = U := by
        rw [image_image]
        simp [Function.comp_def]
      rw [card, he]
      exact hcU i
  · intro g W t ha hb hw
    apply hmax g (W.image d) t ha hb
    refine ⟨?_, fun i => (card W (g i)).symm.trans (hw.2 i)⟩
    rw [card_image_of_injective _ d.injective, hw.1]
  · intro x
    change v.symm (P 0 (d x)) = x.1 ∧ P 1 (d x) = x.2
    rw [(hxy (d x)).1,(hxy (d x)).2]
    exact ⟨v.symm_apply_apply _,rfl⟩
  · intro a
    change r.symm (P 2 (v 0,a)) = a ∧ r.symm (c (v a)) = a ∧ u.symm (P 3 (v 0,a)) = a
    rw [vz]
    refine ⟨r.symm_apply_apply a,?_,u.symm_apply_apply a⟩
    change r.symm (c (c.symm (r a))) = a
    rw [c.apply_symm_apply,r.symm_apply_apply]
  · intro i
    change ((Box s).image (Q i.castSucc.castSucc)).card = s
    rw [card,fixed]
    exact hu.2 i

end T328
end

theorem Conjectures.MolsTen.StabilizedReduction : (
by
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
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  exact (∀ P s, Five P → Maximal P s → (∀ x, P 0 x = x.1 ∧ P 1 x = x.2) → Points (First P) (Box s) s → ∃ Q, Five Q ∧ Maximal Q s ∧ Normal (First Q) s)
) := by
  classical
  exact T328.bound

-- Upstream: lean/Conjectures/MolsTen/ProjectionWindow.lean
noncomputable section
namespace T333
open Finset
-- Generalized from my HalfOrderObstruction fibre count, Sputnikl957.
lemma full {X Y : Type} [DecidableEq X] [DecidableEq Y] (U : Finset X)
    (f g : X → Y) (hj : Function.Injective (fun x => (f x,g x)))
    (h : U.card = (U.image f).card * (U.image g).card)
    (x : X) (hf : f x ∈ U.image f) (hg : g x ∈ U.image g) : x ∈ U := by
  have eh : U.image (fun x => (f x,g x)) = U.image f ×ˢ U.image g := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hy,mem_image_of_mem _ hy⟩
    · rw [card_product,card_image_of_injective _ hj,h]
  have hy : (f x,g x) ∈ U.image (fun x => (f x,g x)) := by
    rw [eh]
    exact mem_product.mpr ⟨hf,hg⟩
  obtain ⟨y,hy,e⟩ := mem_image.mp hy
  exact hj e ▸ hy

lemma hit {X Y : Type} [DecidableEq X] [DecidableEq Y] (f g : X → Y)
    (a : Y) (h : Function.Bijective (fun x => (f x,g x))) (S : Finset Y)
    (B : Finset X) (hb : ∀ x, x ∈ B ↔ g x = a ∧ f x ∈ S) :
    B.card = S.card := by
  have hi : Set.InjOn f B := by
    intro x hx y hy he
    exact h.1 (Prod.ext he (((hb x).mp hx).1.trans ((hb y).mp hy).1.symm))
  have hI : B.image f = S := by
    ext b
    constructor
    · intro hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact ((hb x).mp hx).2
    · intro hq
      obtain ⟨x,hx⟩ := h.2 (b,a)
      have he : f x = b := congrArg Prod.fst hx
      exact mem_image.mpr ⟨x,(hb _).mpr ⟨congrArg Prod.snd hx,he.symm ▸ hq⟩,he⟩
  exact (card_image_iff.mpr hi).symm.trans (congrArg card hI)

lemma count {X : Type} [DecidableEq X] (A : Fin 3 → Finset X) (S T : Finset X)
    (s : ℕ) (hs : ∀ i, (A i).card = s) (ht : T.card = 10) (sub : ∀ i, A i ⊆ T)
    (meet : ∀ i j, i ≠ j → A i ∩ A j ⊆ S) : (3*s - 9) / 2 ≤ S.card := by
  have hu := card_union_add_card_inter (A 0) (A 1)
  have hv := card_union_add_card_inter (A 0 ∪ A 1) (A 2)
  have hu' := card_le_card (meet 0 1 (by decide))
  have hv' : ((A 0 ∪ A 1) ∩ A 2).card ≤ S.card := by
    apply card_le_card
    intro x hx
    obtain ⟨h,h2⟩ := mem_inter.mp hx
    rcases mem_union.mp h with h|h
    · exact meet 0 2 (by decide) (mem_inter.mpr ⟨h,h2⟩)
    · exact meet 1 2 (by decide) (mem_inter.mpr ⟨h,h2⟩)
  have hb := card_le_card (union_subset (union_subset (sub 0) (sub 1)) (sub 2))
  rw [hs,hs] at hu
  rw [hs] at hv
  omega

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ P s, Five P → Maximal P s → 1 ≤ s ∧ s ≤ 4)
) := by
  classical
  intro Grid Line Letter Net Joint Five Mark Maximal P s hp hm
  obtain ⟨hs,lt,⟨e,U,sz,im⟩,_⟩ := hm
  refine ⟨hs,?_⟩
  have out : ∃ j, ∀ i, e i ≠ j := by
    by_contra! h
    have hle := Fintype.card_le_of_surjective e (show Function.Surjective e from h)
    simp only [Fintype.card_fin] at hle
    omega
  obtain ⟨j,hj⟩ := out
  let f := fun i : Fin 3 => P (e i)
  let g := P j
  have joint (i : Fin 3) : Function.Bijective (fun x => (f i x,g x)) :=
    hp (e i) j (hj i)
  have h (a : Fin 10) : (3*s - 9) / 2 ≤ (U.filter (fun x => g x = a)).card := by
    let T : Finset Grid := univ.filter (fun x => g x = a)
    let A := fun i : Fin 3 => T.filter fun x => f i x ∈ U.image (f i)
    have mem (x : Grid) : x ∈ T ↔ g x = a :=
      ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    apply count A _ T s
    · intro i
      refine (hit (f i) g a (joint i) (U.image (f i)) (A i) ?_).trans (im i)
      intro x
      exact mem_filter.trans (and_congr (mem x) Iff.rfl)
    · refine (hit (f 0) g a (joint 0) univ T ?_).trans (card_univ.trans (Fintype.card_fin 10))
      intro x
      rw [mem, and_iff_left (mem_univ _)]
    · intro i
      exact filter_subset _ _
    · intro i j ne x hx
      obtain ⟨hi,hj⟩ := mem_inter.mp hx
      have eq : U.card = (U.image (f i)).card * (U.image (f j)).card :=
        sz.trans (congrArg₂ Nat.mul (im i).symm (im j).symm)
      exact mem_filter.mpr ⟨full U (f i) (f j)
        (hp _ _ (e.injective.ne ne)).1 eq x (mem_filter.mp hi).2 (mem_filter.mp hj).2,
        (mem x).mp (mem_filter.mp hi).1⟩
  have low : (∑ _a : Fin 10, ((3*s - 9) / 2 : ℕ)) ≤ ∑ a : Fin 10, (U.filter (fun x => g x = a)).card :=
    sum_le_sum (fun a _ => h a)
  rw [sum_card_fiberwise_eq_card_filter] at low
  have up := low.trans ((card_le_card (filter_subset _ U)).trans sz.le)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  by_contra! gt
  interval_cases s <;> norm_num at up

end T333
end

theorem Conjectures.MolsTen.ProjectionWindow : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  exact (∀ P s, Five P → Maximal P s → 1 ≤ s ∧ s ≤ 4)
) := by
  classical
  exact T333.bound

-- Upstream: lean/Conjectures/MolsTen/MateToResolution.lean
noncomputable section
namespace T325
open Finset
lemma fibre {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f g : X → Y) (h : Function.Bijective (fun x => (f x, g x))) (a : Y)
    (W : Finset X) (hw : ∀ x, x ∈ W ↔ g x = a) :
    W.card = Fintype.card Y ∧ (W.image f).card = Fintype.card Y := by
  have hs : W.image f = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨x,hx⟩ := h.2 (b,a)
    exact mem_image.mpr ⟨x, (hw x).mpr (congrArg Prod.snd hx), congrArg Prod.fst hx⟩
  have hj : Set.InjOn f W := by
    intro x hx y hy he
    exact h.1 (Prod.ext he (((hw x).mp hx).trans ((hw y).mp hy).symm))
  have hk : (W.image f).card = Fintype.card Y := by rw [hs, card_univ]
  exact ⟨(card_image_iff.mpr hj).symm.trans hk, hk⟩

lemma active {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (B : Y → Finset X) (mem : ∀ x a, x ∈ B a ↔ f x = a)
    (inj : Function.Injective B) (U : Finset X) :
    ((univ.image B).filter (fun T => ¬ Disjoint T U)).card = (U.image f).card := by
  classical
  have he : (univ.image B).filter (fun T => ¬ Disjoint T U) = (U.image f).image B := by
    ext T
    constructor
    · intro ht
      obtain ⟨ha,hb⟩ := mem_filter.mp ht
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      obtain ⟨x,hx,hU⟩ := not_disjoint_iff.mp hb
      exact mem_image_of_mem B (mem_image.mpr ⟨x,hU,(mem x a).mp hx⟩)
    · intro ht
      obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        not_disjoint_iff.mpr ⟨x,(mem x _).mpr rfl,hx⟩⟩
  rw [he, card_image_of_injective _ inj]

lemma three (i j : Fin 4) (h : i ≠ j) : Function.Injective ![i.castSucc, j.castSucc, (4 : Fin 5)] := by
  have hi : i.castSucc ≠ (4 : Fin 5) := by fin_cases i <;> decide
  have hj : j.castSucc ≠ (4 : Fin 5) := by fin_cases j <;> decide
  have hij := (Fin.castSucc_injective 4).ne h
  intro a b he
  fin_cases a <;> fin_cases b
  · rfl
  · exact (hij he).elim
  · exact (hi he).elim
  · exact (hij he.symm).elim
  · rfl
  · exact (hj he).elim
  · exact (hi he.symm).elim
  · exact (hj he.symm).elim
  · rfl

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let First : Net → Base := fun P i => P i.castSucc
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  exact (∀ P s, Five P → Maximal P s → let E := Finset.univ.image (Fib (P 4))
        Four (First P) ∧ Cover (First P) E ∧ Clean (First P) s ∧ Tight (First P) E s)
) := by
  classical
  intro Grid Line Pool Letter Net Base Joint Five Four First Fib Hit Trans Pair Packing Cover
    Mark Maximal Clean Tight P s h hm E
  have mem (x : Grid) (a : Letter) : x ∈ Fib (P 4) a ↔ P 4 x = a :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have inj : Function.Injective (Fib (P 4)) := by
    intro a b hab
    obtain ⟨x,hx⟩ := (h 4 0 (by decide)).2 (a,0)
    have ha : P 4 x = a := congrArg Prod.fst hx
    have hh := (mem x a).mpr ha
    rw [hab] at hh
    exact ha.symm.trans ((mem x b).mp hh)
  have maximal := hm.2.2.2
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i j hij
    exact h _ _ ((Fin.castSucc_injective 4).ne hij)
  · intro T ht U hu hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    obtain ⟨b,_,rfl⟩ := mem_image.mp hu
    apply disjoint_left.mpr
    intro x ha hb
    exact hn (congrArg (Fib (P 4)) (((mem x a).mp ha).symm.trans ((mem x b).mp hb)))
  · intro T ht i
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have hi := h i.castSucc 4 (by fin_cases i <;> decide)
    have result := fibre (P i.castSucc) (P 4) hi a (Fib (P 4) a) (fun x => mem x a)
    have cy : Fintype.card Letter = 10 := Fintype.card_fin 10
    exact ⟨result.1.trans cy, result.2.trans cy⟩
  · unfold E
    rw [card_image_of_injective _ inj, card_univ]
    exact Fintype.card_fin 10
  · intro e U t hst ht hc hi
    exact (not_le.mpr hst) (maximal (e.trans Fin.castSuccEmb) U t
      (hm.1.trans hst.le) ht ⟨hc,hi⟩)
  · intro i j hij U t hst ht hc hi hj he
    have he4 : (U.image (P 4)).card = t :=
      (active (P 4) (Fib (P 4)) mem inj U).symm.trans he
    let e : Fin 3 ↪ Fin 5 := ⟨_, three i j hij⟩
    apply not_le.mpr hst
    apply maximal e U t (hm.1.trans hst.le) ht
    refine ⟨hc, ?_⟩
    intro k
    fin_cases k
    · exact hi
    · exact hj
    · exact he4

end T325
end

theorem Conjectures.MolsTen.MateToResolution : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let First : Net → Base := fun P i => P i.castSucc
  let Fib : (Grid → Letter) → Letter → Line := fun f a => Finset.univ.filter (fun x => f x = a)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  exact (∀ P s, Five P → Maximal P s → let E := Finset.univ.image (Fib (P 4))
        Four (First P) ∧ Cover (First P) E ∧ Clean (First P) s ∧ Tight (First P) E s)
) := by
  classical
  exact T325.bound

-- Upstream: lean/Conjectures/MolsTen/TwoColourWitness.lean
noncomputable section
namespace T329
open Finset
-- The coordinate recovery is from my GridNetEquivalence proof, Sputnikl957.
-- The index split follows BoundReassembly, littlett0704, with a new block labelling.
abbrev Letter := Fin 10
abbrev Grid := Letter × Letter
abbrev Square := Letter → Letter → Letter
def joint (f g : Grid → Letter) : Prop := Function.Bijective (fun x => (f x, g x))
lemma symm {f g : Grid → Letter} (h : joint f g) : joint g f :=
  (Equiv.prodComm Letter Letter).bijective.comp h

lemma recover (P : Fin 5 → Grid → Letter) (h : ∀ i j, i ≠ j → joint (P i) (P j)) :
    ∃ L : Fin 3 → Square, (∀ i, (∀ r, Function.Bijective (L i r)) ∧
      (∀ c, Function.Bijective (fun r => L i r c))) ∧
      ∀ i j, i ≠ j → joint (fun x => L i x.1 x.2) (fun x => L j x.1 x.2) := by
  let E : Grid ≃ Grid := Equiv.ofBijective (fun x => (P 0 x, P 1 x)) (h 0 1 (by decide))
  let F := fun i : Fin 5 => P i ∘ E.symm
  have hF (i j : Fin 5) (hij : i ≠ j) : joint (F i) (F j) :=
    Function.Bijective.comp (h i j hij) E.symm.bijective
  have a (z : Grid) : F 0 z = z.1 := congrArg Prod.fst (E.apply_symm_apply z)
  have b (z : Grid) : F 1 z = z.2 := congrArg Prod.snd (E.apply_symm_apply z)
  refine ⟨fun i r c => F i.succ.succ (r,c), ?_, ?_⟩
  · intro i
    constructor
    · intro r
      apply Finite.injective_iff_bijective.mp
      intro c d hc
      have he := (hF 0 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.snd (@he (r,c) (r,d)
        (Prod.ext ((a (r,c)).trans (a (r,d)).symm) hc))
    · intro c
      apply Finite.injective_iff_bijective.mp
      intro r s hr
      have he := (hF 1 i.succ.succ (by fin_cases i <;> decide)).1
      exact congrArg Prod.fst (@he (r,c) (s,c)
        (Prod.ext ((b (r,c)).trans (b (s,c)).symm) hr))
  · intro i j hij
    exact hF _ _ (by simpa using hij : i.succ.succ ≠ j.succ.succ)

lemma label {X : Type} [DecidableEq X] (C : Finset (Finset X))
    (hb : C.card ≤ 10) (hc : ∀ x, ∃ T ∈ C, x ∈ T)
    (hd : ∀ T ∈ C, ∀ S ∈ C, ∀ x ∈ T, x ∈ S → T = S) :
    ∃ g : X → Letter, (∀ x y, g x = g y → ∃ T ∈ C, x ∈ T ∧ y ∈ T) ∧
      ∀ U, (C.filter (fun T => ¬ Disjoint T U)).card = (U.image g).card := by
  classical
  obtain ⟨e⟩ : Nonempty (↥C ↪ Fin 10) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe,Fintype.card_fin]; exact hb)
  have h (x : X) : ∃ T : ↥C, x ∈ T.val := by
    obtain ⟨T,ht,hx⟩ := hc x
    exact ⟨⟨T,ht⟩,hx⟩
  choose B hB using h
  refine ⟨e ∘ B,?_,?_⟩
  · intro x y he
    refine ⟨(B x).val,(B x).property,hB x,?_⟩
    rw [show B x = B y from e.injective he]
    exact hB y
  · intro U
    have eq : C.filter (fun T => ¬ Disjoint T U) = (U.image B).image Subtype.val := by
      ext T
      constructor
      · intro ht
        obtain ⟨ht,hv⟩ := mem_filter.mp ht
        obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp hv
        exact mem_image.mpr ⟨B x,mem_image_of_mem B hy,hd _ (B x).property T ht x (hB x) hx⟩
      · intro ht
        obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨(B x).property,not_disjoint_iff.mpr ⟨x,hB x,hx⟩⟩
    rw [eq,card_image_of_injective _ Subtype.val_injective,← image_image,
      card_image_of_injective _ e.injective]

lemma fill {X : Type} [Fintype X] [DecidableEq X] (E : Finset (Finset X))
    (he : E.card = 8) (hp : ∀ S ∈ E, ∀ T ∈ E, S ≠ T → Disjoint S T)
    (R W : Finset X) (hr : ∀ x, x ∈ R ↔ ¬ ∃ T ∈ E, x ∈ T) (hw : W ⊆ R) :
    let C := insert W (insert (R \ W) E)
    C.card ≤ 10 ∧ (∀ x, ∃ T ∈ C, x ∈ T) ∧
      ∀ T ∈ C, ∀ S ∈ C, ∀ x ∈ T, x ∈ S → T = S := by
  intro C
  refine ⟨?_,?_,?_⟩
  · have h := card_insert_le (R \ W) E
    exact (card_insert_le W _).trans (by omega)
  · intro x
    by_cases h : x ∈ R
    · by_cases w : x ∈ W
      · exact ⟨W,mem_insert_self _ _,w⟩
      exact ⟨R \ W,mem_insert_of_mem (mem_insert_self _ _),mem_sdiff.mpr ⟨h,w⟩⟩
    · have ht := not_not.mp (mt (hr x).mpr h)
      obtain ⟨T,ht,hx⟩ := ht
      exact ⟨T,mem_insert_of_mem (mem_insert_of_mem ht),hx⟩
  · intro T ht S hs x hx hy
    have out (h : x ∈ R) (A : Finset X) (ha : A ∈ C) (hx : x ∈ A) :
        A = if x ∈ W then W else R \ W := by
      rcases mem_insert.mp ha with rfl | ha
      · exact (ite_eq_left hx).symm
      rcases mem_insert.mp ha with rfl | ha
      · exact (ite_eq_right (mem_sdiff.mp hx).2).symm
      exact ((hr x).mp h ⟨A,ha,hx⟩).elim
    by_cases h : x ∈ R
    · exact (out h T ht hx).trans (out h S hs hy).symm
    have inside (A : Finset X) (ha : A ∈ C) (hz : x ∈ A) : A ∈ E := by
      rcases mem_insert.mp ha with rfl | ha
      · exact (h (hw hz)).elim
      rcases mem_insert.mp ha with rfl | ha
      · exact (h (mem_sdiff.mp hz).1).elim
      exact ha
    exact Classical.byContradiction fun ne => disjoint_left.mp (hp T (inside T ht hx) S (inside S hs hy) ne) hx hy

lemma bound : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  exact (∀ F E W s, 1 ≤ s → s < 10 → Pass F E W s → Triple ∧ ∃ P, Five P ∧ Maximal P s)
) := by
  classical
  intro Grid Line Pool Letter Net Base Square Latin Ortho Triple Joint Five Four Hit Trans Pair
    Packing Rest Cols Filled Points Box Mark Maximal Clean Tight Normal Pass F E W s hs ht pass
  obtain ⟨hf,hn,clean,pack,he,cols,tight⟩ := pass
  have hr (x : Grid) : x ∈ Rest E ↔ ¬ ∃ T ∈ E, x ∈ T := by
    constructor
    · rintro hx ⟨T,hT,h⟩
      exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨T,hT,h⟩)
    · intro h
      exact mem_sdiff.mpr ⟨mem_univ _,fun hx => h (mem_biUnion.mp hx)⟩
  obtain ⟨hc,hh,hd⟩ := fill E he pack.1 (Rest E) W hr cols.1
  obtain ⟨g,hg,ha⟩ := label (Filled E W) hc hh hd
  have last (i : Fin 4) : joint (F i) g := by
    apply Finite.injective_iff_bijective.mp
    intro x y eq
    obtain ⟨hi,hxy⟩ := Prod.mk.inj eq
    obtain ⟨T,hT,hx,hy⟩ := hg x y hxy
    by_contra ne
    rcases mem_insert.mp hT with rfl | hT
    · exact ((cols.2 x (cols.1 hx) y (cols.1 hy) ne ⟨i,hi⟩).mp hx) hy
    rcases mem_insert.mp hT with rfl | hT
    · obtain ⟨a,b⟩ := mem_sdiff.mp hx
      obtain ⟨c,d⟩ := mem_sdiff.mp hy
      exact b ((cols.2 x a y c ne ⟨i,hi⟩).mpr d)
    have hin : Set.InjOn (F i) T := card_image_iff.mp
      ((pack.2 T hT i).2.trans (pack.2 T hT i).1.symm)
    exact ne (hin hx hy hi)
  let P : Net := Fin.lastCases g F
  have old (i : Fin 4) : P i.castSucc = F i := Fin.lastCases_castSucc i
  have new : P (Fin.last 4) = g := Fin.lastCases_last
  have hp : Five P := by
    intro i j ne
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · exact (ne rfl).elim
    · rename_i j
      rw [new,old]
      exact symm (last j)
    · rename_i i
      rw [old,new]
      exact last i
    · rename_i i j
      rw [old,old]
      exact hf i j (fun e => ne (congrArg Fin.castSucc e))
  let c : Fin 3 ↪ Fin 5 := ⟨fun i => i.castSucc.castSucc,
    (Fin.castSucc_injective 4).comp (Fin.castSucc_injective 3)⟩
  refine ⟨recover P hp,P,hp,hs,ht,⟨c,Box s,hn.2.2.1,?_⟩,?_⟩
  · intro i
    change ((Box s).image (P i.castSucc.castSucc)).card = s
    rw [old]
    exact hn.2.2.2 i
  intro e U t _ ht' mark
  obtain ⟨size,images⟩ := mark
  by_contra! gt
  by_cases hit : ∃ i, e i = Fin.last 4
  · obtain ⟨i,hi⟩ := hit
    have av : ∀ a : Fin 3, ∃ j k : Fin 3, j ≠ a ∧ k ≠ a ∧ j ≠ k := by decide
    obtain ⟨j,k,hj,hk,ne⟩ := av i
    let a := (e j).castPred (by rw [← hi]; exact e.injective.ne hj)
    let b := (e k).castPred (by rw [← hi]; exact e.injective.ne hk)
    have aj : a.castSucc = e j := Fin.castSucc_castPred _ _
    have bk : b.castSucc = e k := Fin.castSucc_castPred _ _
    have ab : a ≠ b := fun h => ne (e.injective (aj.symm.trans ((congrArg Fin.castSucc h).trans bk)))
    apply tight a b ab U t gt ht' size
      (by rw [← old,aj,images]) (by rw [← old,bk,images])
    have hi' := images i
    rw [hi,new] at hi'
    exact (ha U).trans hi'
  · let w := fun i => (e i).castPred (fun h => hit ⟨i,h⟩)
    have hw (i) : (w i).castSucc = e i := Fin.castSucc_castPred _ _
    have wi : Function.Injective w := by
      intro i j hij
      exact e.injective ((hw i).symm.trans ((congrArg Fin.castSucc hij).trans (hw j)))
    apply clean ⟨w,wi⟩ U t gt ht' size
    intro i
    change (U.image (F (w i))).card = t
    rw [← old,hw,images]

end T329
end

theorem Conjectures.MolsTen.TwoColourWitness : (
by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Net : Type := Fin 5 → Grid → Letter
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Five : Net → Prop := fun P => ∀ i j, i ≠ j → Joint (P i) (P j)
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Mark : Net → (Fin 3 ↪ Fin 5) → Line → ℕ → Prop := fun P e U s => U.card = s*s ∧ ∀ i, (U.image (P (e i))).card = s
  let Maximal : Net → ℕ → Prop := fun P s => 1 ≤ s ∧ s < 10 ∧ (∃ e U, Mark P e U s) ∧ ∀ e U t, 1 ≤ t → t < 10 → Mark P e U t → t ≤ s
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  exact (∀ F E W s, 1 ≤ s → s < 10 → Pass F E W s → Triple ∧ ∃ P, Five P ∧ Maximal P s)
) := by
  classical
  exact T329.bound

-- Upstream: lean/Conjectures/MolsTen/FourReserve.lean
private theorem molsRemovePair
    (F : Fin 4 → (Fin 10 × Fin 10) → Fin 10)
    (C : Finset (Finset (Fin 10 × Fin 10)))
    (hN : C.card = 10)
    (hPair : ∀ T ∈ C, ∀ V ∈ C, T ≠ V → Disjoint T V)
    (hHit : ∀ T ∈ C, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10)
    (P Q : Finset (Fin 10 × Fin 10)) (hP : P ∈ C) (hQ : Q ∈ C) (hpq : P ≠ Q) :
    let E := (C.erase P).erase Q
    let R := Finset.univ \ E.biUnion id
    E.card = 8 ∧
    (∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) ∧
    (∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) ∧
    R = P ∪ Q ∧
    (P ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ P) ↔ (y ∉ P))) ∧
    R \ P = Q ∧
    insert P (insert (R \ P) E) = C := by
  classical
  let E := (C.erase P).erase Q
  let R := Finset.univ \ E.biUnion id
  change E.card = 8 ∧ _ ∧ _ ∧ R = P ∪ Q ∧ _ ∧ R \ P = Q ∧ insert P (insert (R \ P) E) = C
  have hnQ : Q ∈ C.erase P := Finset.mem_erase.mpr ⟨Ne.symm hpq, hQ⟩
  have hEc : E.card = 8 := by
    dsimp [E]
    rw [Finset.card_erase_of_mem hnQ, Finset.card_erase_of_mem hP, hN]
  have hsub : E ⊆ C := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hd : (↑C : Set (Finset (Fin 10 × Fin 10))).PairwiseDisjoint id := by
    intro T hT V hV hne
    exact hPair T hT V hV hne
  have hfull : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hd]
    have hs : (∑ T ∈ C, (id T).card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T hT => (hHit T hT 0).1)
    rw [hs]
    simp [hN]
  have hPQ : Disjoint P Q := hPair P hP Q hQ hpq
  have hR : R = P ∪ Q := by
    ext x
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, id_eq]
    constructor
    · intro hn
      have hx : x ∈ C.biUnion id := by rw [hfull]; simp
      obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx
      by_cases hTP : T = P
      · exact Or.inl (hTP ▸ hxT)
      by_cases hTQ : T = Q
      · exact Or.inr (hTQ ▸ hxT)
      exact False.elim (hn ⟨T, Finset.mem_erase.mpr ⟨hTQ, Finset.mem_erase.mpr ⟨hTP,hT⟩⟩, hxT⟩)
    · rintro (hx | hx) ⟨T, hT, hxT⟩
      · have hne : T ≠ P := (Finset.mem_erase.mp (Finset.mem_erase.mp hT).2).1
        exact Finset.disjoint_left.mp (hPair T (hsub hT) P hP hne) hxT hx
      · have hne : T ≠ Q := (Finset.mem_erase.mp hT).1
        exact Finset.disjoint_left.mp (hPair T (hsub hT) Q hQ hne) hxT hx
  have hinj (T : Finset (Fin 10 × Fin 10)) (hT : T ∈ C) (i : Fin 4) :
      Set.InjOn (F i) (↑T : Set (Fin 10 × Fin 10)) :=
    Finset.card_image_iff.mp ((hHit T hT i).2.trans (hHit T hT i).1.symm)
  have hcol : P ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) →
      ((x ∈ P) ↔ (y ∉ P)) := by
    constructor
    · rw [hR]
      exact Finset.subset_union_left
    · intro x hx y hy hne hxy
      obtain ⟨i, he⟩ := hxy
      rw [hR] at hx hy
      by_cases hxP : x ∈ P
      · exact ⟨fun _ hyP => hne (hinj P hP i hxP hyP he), fun _ => hxP⟩
      · have hxQ := (Finset.mem_union.mp hx).resolve_left hxP
        refine ⟨fun hx' => False.elim (hxP hx'), ?_⟩
        intro hyP
        have hyQ := (Finset.mem_union.mp hy).resolve_left hyP
        exact False.elim (hne (hinj Q hQ i hxQ hyQ he))
  have hRQ : R \ P = Q := by
    rw [hR]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · exact fun h => h.1.resolve_left h.2
    · intro hx
      exact ⟨Or.inr hx, fun hxP => Finset.disjoint_left.mp hPQ hxP hx⟩
  have hfill : insert P (insert (R \ P) E) = C := by
    rw [hRQ]
    ext T
    simp only [Finset.mem_insert, E, Finset.mem_erase]
    constructor
    · rintro (rfl | rfl | hT)
      · exact hP
      · exact hQ
      · exact hT.2.2
    · intro hT
      by_cases hTP : T = P
      · exact Or.inl hTP
      by_cases hTQ : T = Q
      · exact Or.inr (Or.inl hTQ)
      · exact Or.inr (Or.inr ⟨hTQ,hTP,hT⟩)
  exact ⟨hEc, fun T hT V hV hne => hPair T (hsub hT) V (hsub hV) hne,
    fun T hT => hHit T (hsub hT), hR, hcol, hRQ, hfill⟩

private theorem molsFourProfile : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  exact (∀ F U E, Four F → Points F U 4 → E.card = 10 → Pair E → Rest E = ∅ → (∀ T ∈ E, ∀ i : Fin 3, Hit (F i.castSucc) T) → Amount E U 1 + Amount E U 2 + Amount E U 3 + Amount E U 4 = 10 ∧ Amount E U 2 + 2*Amount E U 3 + 3*Amount E U 4 = 6)) := by
  classical
  dsimp only
  intro F U E hF hU hE hPair hRest hHit
  let Grid := Fin 10 × Fin 10
  let A (i : Fin 3) := U.image (F i.castSucc)
  have hA (i : Fin 3) : (A i).card = 4 := hU.2 i
  have hUcard : U.card = 16 := hU.1
  have hIn (i j : Fin 3) (hij : i ≠ j) (x : Grid)
      (hi : F i.castSucc x ∈ A i) (hj : F j.castSucc x ∈ A j) : x ∈ U := by
    have hne : i.castSucc ≠ j.castSucc := by
      intro he
      apply hij
      exact Fin.ext (congrArg (fun t : Fin 4 => t.val) he)
    have hinj := (hF _ _ hne).1
    have hprod : U.image (fun z => (F i.castSucc z, F j.castSucc z)) = A i ×ˢ A j := by
      apply Finset.eq_of_subset_of_card_le
      · intro p hp
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
      · rw [Finset.card_product, hA i, hA j, Finset.card_image_of_injective _ hinj, hUcard]
    have hx : (F i.castSucc x, F j.castSucc x) ∈ U.image (fun z => (F i.castSucc z, F j.castSucc z)) := by
      rw [hprod]
      exact Finset.mem_product.mpr ⟨hi, hj⟩
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hx
    have eq : z = x := hinj he
    exact eq ▸ hz
  let k (T : Finset Grid) := (T ∩ U).card
  have bounds (T : Finset Grid) (hT : T ∈ E) : 1 ≤ k T ∧ k T ≤ 4 := by
    have hcard : T.card = 10 := (hHit T hT 0).1
    have hsur (i : Fin 3) : T.image (F i.castSucc) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      simp [(hHit T hT i).2]
    have hf (i : Fin 3) : Set.InjOn (F i.castSucc) (↑T : Set Grid) :=
      Finset.card_image_iff.mp ((hHit T hT i).2.trans hcard.symm)
    let S (i : Fin 3) := T.filter (fun x => F i.castSucc x ∈ A i)
    have hSsub (i : Fin 3) : S i ⊆ T := Finset.filter_subset _ _
    have hScard (i : Fin 3) : (S i).card = 4 := by
      have he : (S i).image (F i.castSucc) = A i := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp hx).2
        · intro hy
          have hy' : y ∈ T.image (F i.castSucc) := by rw [hsur i]; simp
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, hy⟩)
      have hc : ((S i).image (F i.castSucc)).card = (S i).card :=
        Finset.card_image_iff.mpr ((hf i).mono (hSsub i))
      exact hc.symm.trans ((congrArg Finset.card he).trans (hA i))
    constructor
    · by_contra! hn
      have hzero : (T ∩ U).card = 0 := by
        change (T ∩ U).card < 1 at hn
        omega
      have hd : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint S := by
        intro i _ j _ hij
        apply Finset.disjoint_left.mpr
        intro x hx hy
        have hxT : x ∈ T := hSsub i hx
        have hxU : x ∈ U := hIn i j hij x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
        have hp := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxU⟩⟩
        omega
      have hsub : (Finset.univ : Finset (Fin 3)).biUnion S ⊆ T := by
        intro x hx
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact hSsub i hi
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hd, hcard] at hc
      simp [hScard] at hc
    · have hsub : T ∩ U ⊆ S 0 := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hx).1,
          Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2⟩
      exact (Finset.card_le_card hsub).trans (le_of_eq (hScard 0))
  have hall (x : Grid) : x ∈ E.biUnion id := by
    by_contra hx
    have hb : x ∈ Finset.univ \ E.biUnion id := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
    rw [hRest] at hb
    exact Finset.notMem_empty _ hb
  have hc : E.biUnion (fun T => T ∩ U) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, _, hT⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hT).2
    · intro hx
      obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp (hall x)
      exact Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_inter.mpr ⟨hxT, hx⟩⟩
  have hd : (↑E : Set (Finset Grid)).PairwiseDisjoint (fun T => T ∩ U) := by
    intro T hT V hV hn
    exact (hPair T hT V hV hn).mono Finset.inter_subset_left Finset.inter_subset_left
  have hk : (∑ T ∈ E, k T) = 16 := by
    change (∑ T ∈ E, (T ∩ U).card) = 16
    rw [← Finset.card_biUnion hd, hc, hUcard]
  let a (n : ℕ) := (E.filter (fun T => k T = n)).card
  have ha (n : ℕ) : a n = ∑ T ∈ E, if k T = n then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp [a]
    congr 1
  have hsum : a 1 + a 2 + a 3 + a 4 = 10 := by
    simp only [ha, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _T ∈ E, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨h₁, h₂⟩ := bounds T hT
        interval_cases k T <;> simp
      _ = 10 := by simpa using hE
  have hweight : a 1 + 2 * a 2 + 3 * a 3 + 4 * a 4 = 16 := by
    simp only [ha, Finset.mul_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ T ∈ E, k T := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨h₁, h₂⟩ := bounds T hT
        interval_cases k T <;> simp
      _ = 16 := hk
  change a 1 + a 2 + a 3 + a 4 = 10 ∧ a 2 + 2 * a 3 + 3 * a 4 = 6
  exact ⟨hsum, by omega⟩

theorem Conjectures.MolsTen.FourReserve : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let SideFour : Base → Pool → Line → Prop := fun F E W => Pass F E W 4 ∧ (W ∩ Box 4).card = 1 ∧ ((Rest E \ W) ∩ Box 4).card = 1 ∧ 2 ≤ Amount E (Box 4) 1
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 4 → ∃ E W, SideFour F E W ∧ Filled E W = C)) := by
  classical
  dsimp only
  intro F C hAnchor
  rcases hAnchor with ⟨hF,hNorm,hClean,⟨⟨hPair,hHit⟩,hCcard⟩,hTight⟩
  let B := (Finset.univ : Finset (Fin 10 × Fin 10)).filter
    (fun x => x.1.val < 4 ∧ x.2.val < 4)
  have hB : B.card = 4*4 ∧ ∀ i : Fin 3, (B.image (F i.castSucc)).card = 4 := hNorm.2.2
  have hd : (↑C : Set (Finset (Fin 10 × Fin 10))).PairwiseDisjoint id := by
    intro T hT V hV hne
    exact hPair T hT V hV hne
  have hfull : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hd]
    have hs : (∑ T ∈ C, (id T).card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T hT => (hHit T hT 0).1)
    rw [hs]
    simp [hCcard]
  have hEmpty : (Finset.univ \ C.biUnion id) = ∅ := by rw [hfull, Finset.sdiff_self]
  have hprofile := molsFourProfile F B C hF hB hCcard hPair hEmpty (fun T hT i => hHit T hT i.castSucc)
  let a (n : ℕ) := (C.filter (fun T => (T ∩ B).card = n)).card
  change a 1 + a 2 + a 3 + a 4 = 10 ∧ a 2 + 2 * a 3 + 3 * a 4 = 6 at hprofile
  have ha : 4 ≤ a 1 := by
    obtain ⟨ha,hb⟩ := hprofile
    omega
  let S := C.filter (fun T => (T ∩ B).card = 1)
  have hs : 1 < S.card := by
    change 1 < a 1
    omega
  obtain ⟨P,hPS,Q,hQS,hpq⟩ := Finset.one_lt_card.mp hs
  obtain ⟨hP,hP1⟩ := Finset.mem_filter.mp hPS
  obtain ⟨hQ,hQ1⟩ := Finset.mem_filter.mp hQS
  let E := (C.erase P).erase Q
  let R := Finset.univ \ E.biUnion id
  have hh := molsRemovePair F C hCcard hPair hHit P Q hP hQ hpq
  change E.card = 8 ∧ _ ∧ _ ∧ R = P ∪ Q ∧ _ ∧ R \ P = Q ∧ insert P (insert (R \ P) E) = C at hh
  obtain ⟨hEc,hPairE,hHitE,_,hcol,hRQ,hfill⟩ := hh
  have hSF : E.filter (fun T => (T ∩ B).card = 1) = (S.erase P).erase Q := by
    ext T
    simp only [E,S,Finset.mem_filter,Finset.mem_erase]
    tauto
  have hQ' : Q ∈ S.erase P := Finset.mem_erase.mpr ⟨Ne.symm hpq,hQS⟩
  have hsE : 2 ≤ (E.filter (fun T => (T ∩ B).card = 1)).card := by
    rw [hSF,Finset.card_erase_of_mem hQ',Finset.card_erase_of_mem hPS]
    change 2 ≤ a 1 - 1 - 1
    omega
  refine ⟨E,P,⟨⟨hF,hNorm,hClean,⟨hPairE,hHitE⟩,hEc,hcol,?_⟩,hP1,?_,hsE⟩,hfill⟩
  · rw [hfill]
    exact hTight
  · rw [hRQ]
    exact hQ1

-- Upstream: lean/Conjectures/MolsTen/ThreeReserve.lean
theorem Conjectures.MolsTen.ThreeReserve : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let SideThree : Base → Pool → Line → Prop := fun F E W => Pass F E W 3 ∧ Disjoint W (Box 3) ∧ (W ∩ Far F (Box 3)).card = 1 ∧ 1 ≤ (Rest E ∩ Box 3).card ∧ (Rest E ∩ Box 3).card ≤ 3
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 3 → ∃ E W, SideThree F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box InBox Far Clean Tight Normal Pass SideThree Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, InBox, Far, Clean, Tight, Normal, Pass, SideThree, Anchor]
  intro F C ⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  generalize (Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < 3 ∧ x.2.val < 3)) = B at hBcard hBimg ⊢
  have hcap_le3 : ∀ T ∈ C, (T ∩ B).card ≤ 3 := by
    intro T hTC
    obtain ⟨hTc, hTimg⟩ := hTransC T hTC 0
    have hinjT : Set.InjOn (F 0) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    have hinjTB : Set.InjOn (F 0) ((T ∩ B : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      hinjT.mono (Finset.coe_subset.mpr Finset.inter_subset_left)
    rw [← Finset.card_image_of_injOn hinjTB]
    exact (Finset.card_le_card (Finset.image_subset_image (Finset.inter_subset_right : T ∩ B ⊆ B))).trans (hBimg 0).le
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hB_eq : B = C.biUnion (fun T => T ∩ B) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hxB
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      exact ⟨T, hTC, hxT, hxB⟩
    · rintro ⟨_, _, _, hxB⟩
      exact hxB
  have hB_sum : B.card = ∑ T ∈ C, (T ∩ B).card := by
    conv_lhs => rw [hB_eq]
    refine Finset.card_biUnion (fun T hT V' hV' hTV' => ?_)
    exact (hPairC T hT V' hV' hTV').mono Finset.inter_subset_left Finset.inter_subset_left
  have hex_U : ∃ U ∈ C, Disjoint U B := by
    by_contra hnone
    have hge1 : ∀ T ∈ C, 1 ≤ (T ∩ B).card := by
      intro T hTC
      have hnot : ¬ Disjoint T B := fun h => hnone ⟨T, hTC, h⟩
      obtain ⟨x, hxT, hxB⟩ := Finset.not_disjoint_iff.mp hnot
      exact Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxB⟩⟩
    have hsum_ge : 10 ≤ ∑ T ∈ C, (T ∩ B).card := by
      calc 10 = ∑ _T ∈ C, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hCcard]
      _ ≤ ∑ T ∈ C, (T ∩ B).card := Finset.sum_le_sum hge1
    rw [← hB_sum, hBcard] at hsum_ge
    omega
  obtain ⟨U, hUC, hUdisj⟩ := hex_U
  obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  obtain ⟨V, hVC, hb0V⟩ := Finset.mem_biUnion.mp (hbi_univ ▸ Finset.mem_univ b0)
  have hVnot : ¬ Disjoint V B := Finset.not_disjoint_iff.mpr ⟨b0, hb0V, hb0B⟩
  have hVU : V ≠ U := fun h => hVnot (h ▸ hUdisj)
  have hB_sat : ∀ (i j : Fin 3), i ≠ j → ∀ x : Fin 10 × Fin 10,
      F i.castSucc x ∈ B.image (F i.castSucc) →
      F j.castSucc x ∈ B.image (F j.castSucc) → x ∈ B := by
    intro i j hij x hxi hxj
    let Pij := B.image (fun y => (F i.castSucc y, F j.castSucc y))
    let Si := B.image (F i.castSucc)
    let Sj := B.image (F j.castSucc)
    have hij' : i.castSucc ≠ j.castSucc := (Fin.castSucc_injective 3).ne hij
    have hPsub : Pij ⊆ Si ×ˢ Sj := by
      intro p hp
      obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hyB, Finset.mem_image_of_mem _ hyB⟩
    have hPcard : (Si ×ˢ Sj).card ≤ Pij.card := by
      rw [Finset.card_product, Finset.card_image_of_injective _ (hFour _ _ hij').1,
        hBimg i, hBimg j, hBcard]
    have hPeq : Pij = Si ×ˢ Sj := Finset.eq_of_subset_of_card_le hPsub hPcard
    have hmem : (F i.castSucc x, F j.castSucc x) ∈ Pij := by
      rw [hPeq]
      exact Finset.mem_product.mpr ⟨hxi, hxj⟩
    obtain ⟨y, hyB, hyeq⟩ := Finset.mem_image.mp hmem
    have hyx : y = x := (hFour _ _ hij').1 hyeq
    exact hyx ▸ hyB
  let Ui : Fin 3 → Finset (Fin 10 × Fin 10) := fun i =>
    U.filter (fun x => F i.castSucc x ∈ B.image (F i.castSucc))
  have hUi_card : ∀ i : Fin 3, (Ui i).card = 3 := by
    intro i
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i.castSucc
    have hinj : Set.InjOn (F i.castSucc) ((Ui i : Finset (Fin 10 × Fin 10)) : Set (Fin 10 × Fin 10)) :=
      (Finset.card_image_iff.mp (hUimg.trans hUc.symm)).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    have himg : (Ui i).image (F i.castSucc) = B.image (F i.castSucc) := by
      ext a
      simp only [Ui, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨x, ⟨_, hxa⟩, rfl⟩
        exact hxa
      · intro ha
        have hUuniv : U.image (F i.castSucc) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hUimg)
        obtain ⟨x, hxU, hfx⟩ := Finset.mem_image.mp (hUuniv ▸ Finset.mem_univ a)
        exact ⟨x, ⟨hxU, hfx ▸ ha⟩, hfx⟩
    rw [← Finset.card_image_of_injOn hinj, himg, hBimg i]
  have hUi_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3)) Ui := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hxU, hxiB⟩ := Finset.mem_filter.mp hxi
    obtain ⟨_, hxjB⟩ := Finset.mem_filter.mp hxj
    have hxB : x ∈ B := hB_sat i j hij x hxiB hxjB
    exact Finset.disjoint_left.mp hUdisj hxU hxB
  have hU_union_card : (Finset.univ.biUnion Ui).card = 9 := by
    rw [Finset.card_biUnion (fun i hi j hj hij => hUi_disj hi hj hij)]
    have hsum : ∑ i : Fin 3, (Ui i).card = ∑ _i : Fin 3, 3 :=
      Finset.sum_congr rfl (fun i _ => hUi_card i)
    rw [hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hU_union_sub : Finset.univ.biUnion Ui ⊆ U := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxi).1
  have hUFar_card : (U ∩ Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ F i.castSucc x ∈ B.image (F i.castSucc))).card = 1 := by
    have heq : U ∩ Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ F i.castSucc x ∈ B.image (F i.castSucc)) =
        U \ Finset.univ.biUnion Ui := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_biUnion, Ui]
      constructor
      · rintro ⟨hxU, hnot⟩
        exact ⟨hxU, fun ⟨i, _, hi⟩ => hnot i hi⟩
      · rintro ⟨hxU, hnot⟩
        exact ⟨hxU, fun i hi => hnot ⟨i, hxU, hi⟩⟩
    rw [heq, Finset.card_sdiff_of_subset hU_union_sub, (hTransC U hUC 0).1, hU_union_card]
  let E := (C.erase U).erase V
  have hVCer : V ∈ C.erase U := Finset.mem_erase.mpr ⟨hVU, hVC⟩
  have hEcard : E.card = 8 := by
    rw [show E = (C.erase U).erase V from rfl, Finset.card_erase_of_mem hVCer,
      Finset.card_erase_of_mem hUC, hCcard]
  have hEC : E ⊆ C := (Finset.erase_subset V (C.erase U)).trans (Finset.erase_subset U C)
  have hPackE : (∀ T ∈ E, ∀ U' ∈ E, T ≠ U' → Disjoint T U') ∧
      ∀ T ∈ E, ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT U' hU' hTU' => hPairC T (hEC hT) U' (hEC hU') hTU', fun T hT => hTransC T (hEC hT)⟩
  have hRest_eq : Finset.univ \ E.biUnion id = U ∪ V := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      Finset.mem_union]
    constructor
    · intro hx_not
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      by_cases hTU : T = U
      · exact Or.inl (hTU ▸ hxT)
      · by_cases hTV : T = V
        · exact Or.inr (hTV ▸ hxT)
        · exact False.elim (hx_not ⟨T, Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, hxT⟩)
    · rintro (hxU | hxV) ⟨T, hTE, hxT⟩
      · have hTU : T ≠ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hTE).2).1 h
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxU⟩ (hPairC T (hEC hTE) U hUC hTU)
      · have hTV : T ≠ V := (Finset.mem_erase.mp hTE).1
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxV⟩ (hPairC T (hEC hTE) V hVC hTV)
  have hRest_diff : (Finset.univ \ E.biUnion id) \ U = V := by
    rw [hRest_eq]
    have hdisj : Disjoint U V := hPairC U hUC V hVC hVU.symm
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxV, hnotU⟩
      · exact absurd hxU hnotU
      · exact hxV
    · intro hxV
      exact ⟨Or.inr hxV, Finset.disjoint_right.mp hdisj hxV⟩
  have hFilled_eq : insert U (insert ((Finset.univ \ E.biUnion id) \ U) E) = C := by
    rw [hRest_diff]
    dsimp only [E]
    rw [Finset.insert_erase hVCer, Finset.insert_erase hUC]
  have hCols : U ⊆ Finset.univ \ E.biUnion id ∧
      ∀ x ∈ Finset.univ \ E.biUnion id, ∀ y ∈ Finset.univ \ E.biUnion id,
        x ≠ y → (∃ i, F i x = F i y) → (x ∈ U ↔ y ∉ U) := by
    refine ⟨hRest_eq ▸ Finset.subset_union_left, ?_⟩
    intro x hxR y hyR hxy ⟨i, hfi⟩
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i
    obtain ⟨hVc, hVimg⟩ := hTransC V hVC i
    have hinjU : Set.InjOn (F i) (U : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hUimg.trans hUc.symm)
    have hinjV : Set.InjOn (F i) (V : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hVimg.trans hVc.symm)
    rw [hRest_eq, Finset.mem_union] at hxR hyR
    constructor
    · intro hxU hyU
      exact hxy (hinjU hxU hyU hfi)
    · intro hyU
      by_contra hxU
      exact hxy (hinjV (hxR.resolve_left hxU) (hyR.resolve_left hyU) hfi)
  have hRest_B : (Finset.univ \ E.biUnion id) ∩ B = V ∩ B := by
    rw [hRest_eq, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hUdisj,
      Finset.empty_union]
  have hVB_ge1 : 1 ≤ (Finset.univ \ E.biUnion id ∩ B).card := by
    rw [hRest_B]
    exact Finset.card_pos.mpr ⟨b0, Finset.mem_inter.mpr ⟨hb0V, hb0B⟩⟩
  have hVB_le3 : (Finset.univ \ E.biUnion id ∩ B).card ≤ 3 := by
    rw [hRest_B]
    exact hcap_le3 V hVC
  refine ⟨E, U, ⟨⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, hPackE, hEcard, hCols, ?_⟩,
    hUdisj, hUFar_card, hVB_ge1, hVB_le3⟩, hFilled_eq⟩
  rw [hFilled_eq]
  exact hTight

-- Upstream: lean/Conjectures/MolsTen/RainbowReserve.lean
theorem Conjectures.MolsTen.RainbowReserve : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let SideTwo : Base → Pool → Line → Prop := fun F E W => Pass F E W 2 ∧ Disjoint (Rest E) (Box 2) ∧ Amount E (Box 2) 1 = 4 ∧ ((Box 2).image (F 3)).card = 4
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 2 → ∃ E W, SideTwo F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box Clean Tight Normal Amount Pass SideTwo Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, Clean, Tight, Normal, Amount, Pass, SideTwo, Anchor]
  intro F C ⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  generalize (Finset.univ.filter (fun x : Fin 10 × Fin 10 => x.1.val < 2 ∧ x.2.val < 2)) = B at hBcard hBimg ⊢
  have hintercalate : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∃ i : Fin 3, F i.castSucc x = F i.castSucc y := by
    intro x hxB y hyB hxy
    by_contra hnone
    have hnone' : ∀ i : Fin 3, F i.castSucc x ≠ F i.castSucc y := fun i h => hnone ⟨i, h⟩
    have hne0 : F 0 x ≠ F 0 y := hnone' 0
    have hne1 : F 1 x ≠ F 1 y := hnone' 1
    have hne2 : F 2 x ≠ F 2 y := hnone' 2
    let S0 := B.image (F 0)
    let S1 := B.image (F 1)
    have hS0_sub : {F 0 x, F 0 y} ⊆ S0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS0_eq : S0 = {F 0 x, F 0 y} :=
      (Finset.eq_of_subset_of_card_le hS0_sub
        (by rw [Finset.card_pair hne0]; exact (hBimg 0).le)).symm
    have hS1_sub : {F 1 x, F 1 y} ⊆ S1 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have hS1_eq : S1 = {F 1 x, F 1 y} :=
      (Finset.eq_of_subset_of_card_le hS1_sub
        (by rw [Finset.card_pair hne1]; exact (hBimg 1).le)).symm
    let P01 := B.image (fun z => (F 0 z, F 1 z))
    have hP_sub : P01 ⊆ S0 ×ˢ S1 := by
      intro p hp
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hzB, Finset.mem_image_of_mem _ hzB⟩
    have hP_card : (S0 ×ˢ S1).card ≤ P01.card := by
      rw [Finset.card_product, hS0_eq, hS1_eq, Finset.card_pair hne0, Finset.card_pair hne1,
        Finset.card_image_of_injective _ (hFour 0 1 (by decide)).1, hBcard]
    have hP_eq : P01 = S0 ×ˢ S1 := Finset.eq_of_subset_of_card_le hP_sub hP_card
    have hmem_prod : (F 0 x, F 1 y) ∈ P01 := by
      rw [hP_eq, hS0_eq, hS1_eq]
      exact Finset.mem_product.mpr ⟨by simp, by simp⟩
    obtain ⟨z, hzB, hzeq⟩ := Finset.mem_image.mp hmem_prod
    have hz0 : F 0 z = F 0 x := (Prod.mk.inj hzeq).1
    have hz1 : F 1 z = F 1 y := (Prod.mk.inj hzeq).2
    have hzx : z ≠ x := fun h => hne1 (by rw [← hz1, h])
    have hzy : z ≠ y := fun h => hne0 (by rw [← hz0, h])
    have hne2_zx : F 2 z ≠ F 2 x := fun h =>
      hzx ((hFour 0 2 (by decide)).1 (Prod.ext hz0 h))
    have hne2_zy : F 2 z ≠ F 2 y := fun h =>
      hzy ((hFour 1 2 (by decide)).1 (Prod.ext hz1 h))
    have h3_sub : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)) ⊆ B.image (F 2) := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem _ (by assumption)
    have h3_card : ({F 2 x, F 2 y, F 2 z} : Finset (Fin 10)).card = 3 := by
      have hnot_x : F 2 x ∉ ({F 2 y, F 2 z} : Finset (Fin 10)) := by
        simp [hne2, hne2_zx.symm]
      rw [Finset.card_insert_of_notMem hnot_x, Finset.card_pair hne2_zy.symm]
    have hle := (Finset.card_le_card h3_sub).trans (hBimg 2).le
    omega
  have hB3_card : (B.image (F 3)).card = 4 := by
    have hinj3 : Set.InjOn (F 3) (B : Set (Fin 10 × Fin 10)) := by
      intro x hx y hy hf3
      by_contra hxy
      obtain ⟨i, hfi⟩ := hintercalate x hx y hy hxy
      have hi3 : i.castSucc ≠ 3 := (Fin.castSucc_lt_last i).ne
      exact hxy ((hFour i.castSucc 3 hi3).1 (Prod.ext hfi hf3))
    rw [Finset.card_image_of_injOn hinj3, hBcard]
  have hcap_le1 : ∀ T ∈ C, (T ∩ B).card ≤ 1 := by
    intro T hTC
    by_contra hgt
    have hge : 2 ≤ (T ∩ B).card := by omega
    obtain ⟨x, hxTB⟩ := Finset.card_pos.mp (by omega : 0 < (T ∩ B).card)
    have her_pos : 0 < ((T ∩ B).erase x).card := by
      rw [Finset.card_erase_of_mem hxTB]
      omega
    obtain ⟨y, hyer⟩ := Finset.card_pos.mp her_pos
    have hyx : y ≠ x := (Finset.mem_erase.mp hyer).1
    have hyTB : y ∈ T ∩ B := (Finset.mem_erase.mp hyer).2
    obtain ⟨hxT, hxB⟩ := Finset.mem_inter.mp hxTB
    obtain ⟨hyT, hyB⟩ := Finset.mem_inter.mp hyTB
    obtain ⟨i, hfi⟩ := hintercalate x hxB y hyB hyx.symm
    obtain ⟨hTc, hTimg⟩ := hTransC T hTC i.castSucc
    have hinj : Set.InjOn (F i.castSucc) (T : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hTimg.trans hTc.symm)
    exact hyx.symm (hinj hxT hyT hfi)
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hB_eq : B = C.biUnion (fun T => T ∩ B) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hxB
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      exact ⟨T, hTC, hxT, hxB⟩
    · rintro ⟨_, _, _, hxB⟩
      exact hxB
  have hB_sum : B.card = ∑ T ∈ C, (T ∩ B).card := by
    conv_lhs => rw [hB_eq]
    refine Finset.card_biUnion (fun T hT V' hV' hTV' => ?_)
    exact (hPairC T hT V' hV' hTV').mono Finset.inter_subset_left Finset.inter_subset_left
  let HitC := C.filter (fun T => ¬ Disjoint T B)
  let MissC := C.filter (fun T => Disjoint T B)
  have hHit_one : ∀ T ∈ HitC, (T ∩ B).card = 1 := by
    intro T hT
    obtain ⟨hTC, hnot⟩ := Finset.mem_filter.mp hT
    obtain ⟨x, hxT, hxB⟩ := Finset.not_disjoint_iff.mp hnot
    have hpos : 0 < (T ∩ B).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxT, hxB⟩⟩
    have hle := hcap_le1 T hTC
    omega
  have hHit_card : HitC.card = 4 := by
    have hsum_filt : B.card = ∑ T ∈ HitC, (T ∩ B).card := by
      rw [hB_sum]
      symm
      refine Finset.sum_filter_of_ne ?_
      intro T _ hne hdisj
      exact hne (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty])
    have hsum_one : ∑ T ∈ HitC, (T ∩ B).card = ∑ _T ∈ HitC, 1 :=
      Finset.sum_congr rfl (fun T hT => hHit_one T hT)
    rw [hsum_filt, hsum_one, Finset.sum_const, smul_eq_mul, mul_one] at hBcard
    omega
  have hMiss_card : MissC.card = 6 := by
    have hmiss_eq : MissC = C \ HitC := by
      ext T
      simp only [MissC, HitC, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hmiss_eq, Finset.card_sdiff_of_subset (Finset.filter_subset _ C), hCcard, hHit_card]
  obtain ⟨U, hUMiss⟩ := Finset.card_pos.mp (by omega : 0 < MissC.card)
  have hUC : U ∈ C := (Finset.mem_filter.mp hUMiss).1
  have hUdisj : Disjoint U B := (Finset.mem_filter.mp hUMiss).2
  have hMer_card : (MissC.erase U).card = 5 := by
    rw [Finset.card_erase_of_mem hUMiss, hMiss_card]
  obtain ⟨V, hVMer⟩ := Finset.card_pos.mp (by omega : 0 < (MissC.erase U).card)
  have hVU : V ≠ U := (Finset.mem_erase.mp hVMer).1
  have hVMiss : V ∈ MissC := (Finset.mem_erase.mp hVMer).2
  have hVC : V ∈ C := (Finset.mem_filter.mp hVMiss).1
  have hVdisj : Disjoint V B := (Finset.mem_filter.mp hVMiss).2
  let E := (C.erase U).erase V
  have hVCer : V ∈ C.erase U := Finset.mem_erase.mpr ⟨hVU, hVC⟩
  have hEcard : E.card = 8 := by
    rw [show E = (C.erase U).erase V from rfl, Finset.card_erase_of_mem hVCer,
      Finset.card_erase_of_mem hUC, hCcard]
  have hEC : E ⊆ C := (Finset.erase_subset V (C.erase U)).trans (Finset.erase_subset U C)
  have hPackE : (∀ T ∈ E, ∀ U' ∈ E, T ≠ U' → Disjoint T U') ∧
      ∀ T ∈ E, ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT U' hU' hTU' => hPairC T (hEC hT) U' (hEC hU') hTU', fun T hT => hTransC T (hEC hT)⟩
  have hRest_eq : Finset.univ \ E.biUnion id = U ∪ V := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      Finset.mem_union]
    constructor
    · intro hx_not
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      by_cases hTU : T = U
      · exact Or.inl (hTU ▸ hxT)
      · by_cases hTV : T = V
        · exact Or.inr (hTV ▸ hxT)
        · exact False.elim (hx_not ⟨T, Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, hxT⟩)
    · rintro (hxU | hxV) ⟨T, hTE, hxT⟩
      · have hTU : T ≠ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hTE).2).1 h
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxU⟩ (hPairC T (hEC hTE) U hUC hTU)
      · have hTV : T ≠ V := (Finset.mem_erase.mp hTE).1
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxV⟩ (hPairC T (hEC hTE) V hVC hTV)
  have hRest_diff : (Finset.univ \ E.biUnion id) \ U = V := by
    rw [hRest_eq]
    have hdisj : Disjoint U V := hPairC U hUC V hVC hVU.symm
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxV, hnotU⟩
      · exact absurd hxU hnotU
      · exact hxV
    · intro hxV
      exact ⟨Or.inr hxV, Finset.disjoint_right.mp hdisj hxV⟩
  have hFilled_eq : insert U (insert ((Finset.univ \ E.biUnion id) \ U) E) = C := by
    rw [hRest_diff]
    dsimp only [E]
    rw [Finset.insert_erase hVCer, Finset.insert_erase hUC]
  have hCols : U ⊆ Finset.univ \ E.biUnion id ∧
      ∀ x ∈ Finset.univ \ E.biUnion id, ∀ y ∈ Finset.univ \ E.biUnion id,
        x ≠ y → (∃ i, F i x = F i y) → (x ∈ U ↔ y ∉ U) := by
    refine ⟨hRest_eq ▸ Finset.subset_union_left, ?_⟩
    intro x hxR y hyR hxy ⟨i, hfi⟩
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i
    obtain ⟨hVc, hVimg⟩ := hTransC V hVC i
    have hinjU : Set.InjOn (F i) (U : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hUimg.trans hUc.symm)
    have hinjV : Set.InjOn (F i) (V : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hVimg.trans hVc.symm)
    rw [hRest_eq, Finset.mem_union] at hxR hyR
    constructor
    · intro hxU hyU
      exact hxy (hinjU hxU hyU hfi)
    · intro hyU
      by_contra hxU
      exact hxy (hinjV (hxR.resolve_left hxU) (hyR.resolve_left hyU) hfi)
  have hDisj_Rest_B : Disjoint (Finset.univ \ E.biUnion id) B := by
    rw [hRest_eq]
    exact Finset.disjoint_union_left.mpr ⟨hUdisj, hVdisj⟩
  have hAmount : (E.filter (fun T => (T ∩ B).card = 1)).card = 4 := by
    have heq : E.filter (fun T => (T ∩ B).card = 1) = HitC := by
      ext T
      simp only [Finset.mem_filter, HitC]
      constructor
      · rintro ⟨hTE, hcard1⟩
        refine ⟨hEC hTE, ?_⟩
        intro hdisj
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hcard1
        omega
      · rintro ⟨hTC, hnot⟩
        have hTU : T ≠ U := fun h => hnot (h ▸ hUdisj)
        have hTV : T ≠ V := fun h => hnot (h ▸ hVdisj)
        refine ⟨Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, ?_⟩
        exact hHit_one T (Finset.mem_filter.mpr ⟨hTC, hnot⟩)
    rw [heq, hHit_card]
  refine ⟨E, U, ⟨⟨hFour, ⟨hN0, hN2, hBcard, hBimg⟩, hClean, hPackE, hEcard, hCols, ?_⟩,
    hDisj_Rest_B, hAmount, hB3_card⟩, hFilled_eq⟩
  rw [hFilled_eq]
  exact hTight

-- Upstream: lean/Conjectures/MolsTen/FreeReserve.lean
theorem Conjectures.MolsTen.FreeReserve : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let NoSwap : Base → Line → Prop := fun F R => ∀ i j, i ≠ j → ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, (Finset.card {x,y,z,w} = 4) → F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x
  let Free : Base → Pool → Line → Prop := fun F E W => Pass F E W 1 ∧ NoSwap F (Rest E) ∧ ∀ T ∈ E, ∀ V ∈ E, T ≠ V → NoSwap F (T ∪ V)
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (∀ F C, Anchor F C 1 → ∃ E W, Free F E W ∧ Filled E W = C)) := by
  classical
  intro Grid Line Pool Letter Base Joint Four Hit Trans Pair Packing Rest Cover Cols Filled
    Points Box Clean Tight Normal Pass NoSwap Free Anchor
  dsimp only [Grid, Line, Pool, Letter, Base, Joint, Four, Hit, Trans, Pair, Packing, Rest, Cover,
    Cols, Filled, Points, Box, Clean, Tight, Normal, Pass, NoSwap, Free, Anchor]
  intro F C ⟨hFour, hNormal, hClean, ⟨⟨hPairC, hTransC⟩, hCcard⟩, hTight⟩
  obtain ⟨U, hUC⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have hCer_card : (C.erase U).card = 9 := by
    rw [Finset.card_erase_of_mem hUC, hCcard]
  obtain ⟨V, hVCer⟩ := Finset.card_pos.mp (by omega : 0 < (C.erase U).card)
  have hVU : V ≠ U := (Finset.mem_erase.mp hVCer).1
  have hVC : V ∈ C := (Finset.mem_erase.mp hVCer).2
  let E := (C.erase U).erase V
  have hEcard : E.card = 8 := by
    rw [show E = (C.erase U).erase V from rfl, Finset.card_erase_of_mem hVCer, hCer_card]
  have hEC : E ⊆ C := (Finset.erase_subset V (C.erase U)).trans (Finset.erase_subset U C)
  have hPackE : (∀ T ∈ E, ∀ U' ∈ E, T ≠ U' → Disjoint T U') ∧
      ∀ T ∈ E, ∀ i, T.card = 10 ∧ (T.image (F i)).card = 10 :=
    ⟨fun T hT U' hU' hTU' => hPairC T (hEC hT) U' (hEC hU') hTU', fun T hT => hTransC T (hEC hT)⟩
  have hbi_card : (C.biUnion id).card = 100 := by
    rw [show C.biUnion id = C.biUnion (fun T => T) from rfl,
      Finset.card_biUnion (fun T hT V' hV' hTV' => hPairC T hT V' hV' hTV')]
    have hsum : ∑ T ∈ C, T.card = ∑ _T ∈ C, 10 :=
      Finset.sum_congr rfl (fun T hT => (hTransC T hT 0).1)
    rw [hsum, Finset.sum_const, smul_eq_mul, hCcard]
  have hbi_univ : C.biUnion id = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hbi_card)
  have hRest_eq : Finset.univ \ E.biUnion id = U ∪ V := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, id_eq,
      Finset.mem_union]
    constructor
    · intro hx_not
      have hx_bi : x ∈ C.biUnion id := hbi_univ ▸ Finset.mem_univ x
      obtain ⟨T, hTC, hxT⟩ := Finset.mem_biUnion.mp hx_bi
      by_cases hTU : T = U
      · exact Or.inl (hTU ▸ hxT)
      · by_cases hTV : T = V
        · exact Or.inr (hTV ▸ hxT)
        · exact False.elim (hx_not ⟨T, Finset.mem_erase.mpr ⟨hTV, Finset.mem_erase.mpr ⟨hTU, hTC⟩⟩, hxT⟩)
    · rintro (hxU | hxV) ⟨T, hTE, hxT⟩
      · have hTU : T ≠ U := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hTE).2).1 h
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxU⟩ (hPairC T (hEC hTE) U hUC hTU)
      · have hTV : T ≠ V := (Finset.mem_erase.mp hTE).1
        exact Finset.not_disjoint_iff.mpr ⟨x, hxT, hxV⟩ (hPairC T (hEC hTE) V hVC hTV)
  have hRest_diff : (Finset.univ \ E.biUnion id) \ U = V := by
    rw [hRest_eq]
    have hdisj : Disjoint U V := hPairC U hUC V hVC hVU.symm
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hxU | hxV, hnotU⟩
      · exact absurd hxU hnotU
      · exact hxV
    · intro hxV
      exact ⟨Or.inr hxV, Finset.disjoint_right.mp hdisj hxV⟩
  have hFilled_eq : insert U (insert ((Finset.univ \ E.biUnion id) \ U) E) = C := by
    rw [hRest_diff]
    dsimp only [E]
    rw [Finset.insert_erase hVCer, Finset.insert_erase hUC]
  have hCols : U ⊆ Finset.univ \ E.biUnion id ∧
      ∀ x ∈ Finset.univ \ E.biUnion id, ∀ y ∈ Finset.univ \ E.biUnion id,
        x ≠ y → (∃ i, F i x = F i y) → (x ∈ U ↔ y ∉ U) := by
    refine ⟨hRest_eq ▸ Finset.subset_union_left, ?_⟩
    intro x hxR y hyR hxy ⟨i, hfi⟩
    obtain ⟨hUc, hUimg⟩ := hTransC U hUC i
    obtain ⟨hVc, hVimg⟩ := hTransC V hVC i
    have hinjU : Set.InjOn (F i) (U : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hUimg.trans hUc.symm)
    have hinjV : Set.InjOn (F i) (V : Set (Fin 10 × Fin 10)) :=
      Finset.card_image_iff.mp (hVimg.trans hVc.symm)
    rw [hRest_eq, Finset.mem_union] at hxR hyR
    constructor
    · intro hxU hyU
      exact hxy (hinjU hxU hyU hfi)
    · intro hyU
      by_contra hxU
      exact hxy (hinjV (hxR.resolve_left hxU) (hyR.resolve_left hyU) hfi)
  have hNoSwap : ∀ A ∈ C, ∀ B ∈ C, A ≠ B →
      ∀ i j, i ≠ j → ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B,
        ({x, y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 →
        F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x := by
    intro A hAC B hBC hAB i j hij x hx y hy z hz w hw hcard hxy hyz hzw hwx
    have le3 : ∀ u v t : Fin 10 × Fin 10, ({u, v, t} : Finset (Fin 10 × Fin 10)).card ≤ 3 := by
      intro u v t
      exact (Finset.card_insert_le u {v, t}).trans
        (Nat.succ_le_succ ((Finset.card_insert_le v {t}).trans (by simp)))
    have hxy_ne : x ≠ y := by
      intro h
      have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        have : (insert y ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
          simpa [h] using hcard
        rwa [Finset.insert_eq_self.mpr (by simp)] at this
      have := le3 y z w
      omega
    have hxz_ne : x ≠ z := by
      intro h
      have h1 : ({y, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        have : (insert z ({y, z, w} : Finset (Fin 10 × Fin 10))).card = 4 := by
          simpa [h] using hcard
        rwa [Finset.insert_eq_self.mpr (by simp)] at this
      have := le3 y z w
      omega
    have hyz_ne : y ≠ z := by
      intro h
      have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
        rw [h]; ext a; simp
      have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
      have := le3 x z w
      omega
    have hyw_ne : y ≠ w := by
      intro h
      have heq : ({x, y, z, w} : Finset (Fin 10 × Fin 10)) = {x, z, w} := by
        rw [h]; ext a; simp [or_comm]
      have h1 : ({x, z, w} : Finset (Fin 10 × Fin 10)).card = 4 := heq ▸ hcard
      have := le3 x z w
      omega
    have hzw_ne : z ≠ w := by
      intro h
      have h1 : ({x, y, w} : Finset (Fin 10 × Fin 10)).card = 4 := by
        simpa [h] using hcard
      have := le3 x y w
      omega
    have inj_on_trans : ∀ S ∈ C, ∀ k : Fin 4,
        Set.InjOn (F k) (S : Set (Fin 10 × Fin 10)) := by
      intro S hS k
      obtain ⟨hS_card, hS_img⟩ := hTransC S hS k
      exact Finset.card_image_iff.mp (hS_img.trans hS_card.symm)
    have diff_class : ∀ a b : Fin 10 × Fin 10, a ≠ b →
        (∃ k : Fin 4, F k a = F k b) → ∀ S ∈ C, a ∈ S → b ∉ S := by
      intro a b hab ⟨k, hfk⟩ S hS ha hb
      exact hab (inj_on_trans S hS k ha hb hfk)
    have hmem : ((x ∈ A ∧ y ∈ B ∧ z ∈ A ∧ w ∈ B) ∨
        (x ∈ B ∧ y ∈ A ∧ z ∈ B ∧ w ∈ A)) := by
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have hyA : y ∉ A := diff_class x y hxy_ne ⟨i, hxy⟩ A hAC hxA
        have hyB : y ∈ B := (Finset.mem_union.mp hy).resolve_left hyA
        have hzB : z ∉ B := diff_class y z hyz_ne ⟨j, hyz⟩ B hBC hyB
        have hzA : z ∈ A := (Finset.mem_union.mp hz).resolve_right hzB
        have hwA : w ∉ A := diff_class z w hzw_ne ⟨i, hzw⟩ A hAC hzA
        have hwB : w ∈ B := (Finset.mem_union.mp hw).resolve_left hwA
        exact Or.inl ⟨hxA, hyB, hzA, hwB⟩
      · have hyB : y ∉ B := diff_class x y hxy_ne ⟨i, hxy⟩ B hBC hxB
        have hyA : y ∈ A := (Finset.mem_union.mp hy).resolve_right hyB
        have hzA : z ∉ A := diff_class y z hyz_ne ⟨j, hyz⟩ A hAC hyA
        have hzB : z ∈ B := (Finset.mem_union.mp hz).resolve_left hzA
        have hwB : w ∉ B := diff_class z w hzw_ne ⟨i, hzw⟩ B hBC hzB
        have hwA : w ∈ A := (Finset.mem_union.mp hw).resolve_right hwB
        exact Or.inr ⟨hxB, hyA, hzB, hwA⟩
    have hFix_ne : F i x ≠ F i z := by
      intro hEq
      rcases hmem with ⟨hxA, _, hzA, _⟩ | ⟨hxB, _, hzB, _⟩
      · exact hxz_ne (inj_on_trans A hAC i hxA hzA hEq)
      · exact hxz_ne (inj_on_trans B hBC i hxB hzB hEq)
    have hFjy_ne : F j y ≠ F j w := by
      intro hEq
      rcases hmem with ⟨_, hyB, _, hwB⟩ | ⟨_, hyA, _, hwA⟩
      · exact hyw_ne (inj_on_trans B hBC j hyB hwB hEq)
      · exact hyw_ne (inj_on_trans A hAC j hyA hwA hEq)
    let U' : Finset (Fin 10 × Fin 10) := {x, y, z, w}
    have hUcard : U'.card = 2 * 2 := by simpa using hcard
    have hFi : (U'.image (F i)).card = 2 := by
      have himg : U'.image (F i) = {F i x, F i z} := by
        ext a
        simp only [U', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inl hxy.symm
          · exact Or.inr rfl
          · exact Or.inr hzw.symm
        · rintro (rfl | rfl)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨z, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      rw [himg, Finset.card_pair hFix_ne]
    have hFj : (U'.image (F j)).card = 2 := by
      have hFxy_j : F j x ≠ F j y := by
        rw [← hwx]
        exact hFjy_ne.symm
      have himg : U'.image (F j) = {F j x, F j y} := by
        ext a
        simp only [U', Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨u, hu, rfl⟩
          rcases hu with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr hyz.symm
          · exact Or.inl hwx
        · rintro (rfl | rfl)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
      rw [himg, Finset.card_pair hFxy_j]
    have hfilter : (C.filter (fun S => ¬ Disjoint S U')).card = 2 := by
      have hfilt : C.filter (fun S => ¬ Disjoint S U') = {A, B} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hSC, hnot⟩
          obtain ⟨u, huS, huU⟩ := Finset.not_disjoint_iff.mp hnot
          have huAB : u ∈ A ∪ B := by
            simp only [U', Finset.mem_insert, Finset.mem_singleton] at huU
            rcases huU with rfl | rfl | rfl | rfl <;> assumption
          rcases Finset.mem_union.mp huAB with huA | huB
          · left
            by_contra hSA
            exact Finset.not_disjoint_iff.mpr ⟨u, huS, huA⟩ (hPairC S hSC A hAC hSA)
          · right
            by_contra hSB
            exact Finset.not_disjoint_iff.mpr ⟨u, huS, huB⟩ (hPairC S hSC B hBC hSB)
        · rintro (rfl | rfl)
          · refine ⟨hAC, Finset.not_disjoint_iff.mpr ?_⟩
            rcases hmem with ⟨hxA, _, _, _⟩ | ⟨_, hyA, _, _⟩
            · exact ⟨x, hxA, by simp [U']⟩
            · exact ⟨y, hyA, by simp [U']⟩
          · refine ⟨hBC, Finset.not_disjoint_iff.mpr ?_⟩
            rcases hmem with ⟨_, hyB, _, _⟩ | ⟨hxB, _, _, _⟩
            · exact ⟨y, hyB, by simp [U']⟩
            · exact ⟨x, hxB, by simp [U']⟩
      rw [hfilt, Finset.card_pair hAB]
    exact hTight i j hij U' 2 (by norm_num) (by norm_num) hUcard hFi hFj hfilter
  refine ⟨E, U, ⟨⟨hFour, hNormal, hClean, hPackE, hEcard, hCols, ?_⟩, ?_, ?_⟩, hFilled_eq⟩
  · rw [hFilled_eq]
    exact hTight
  · rw [hRest_eq]
    exact hNoSwap U hUC V hVC hVU.symm
  · intro T hTE V' hV'E hTV'
    exact hNoSwap T (hEC hTE) V' (hEC hV'E) hTV'

private theorem pulseMaximalAnchor : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Anchor : Base → Pool → ℕ → Prop := fun F C s => Four F ∧ Normal F s ∧ Clean F s ∧ Cover F C ∧ Tight F C s
  exact (Triple → ∃ F C s, 1 ≤ s ∧ s ≤ 4 ∧ Anchor F C s)) := by
  classical
  dsimp only
  intro h
  have hg := Conjectures.MolsTen.GridNetEquivalence
  dsimp only at hg
  obtain ⟨P, hP⟩ := hg.mp h
  obtain ⟨s, hs⟩ := Conjectures.MolsTen.LargestProjection P hP
  obtain ⟨Q, hQ, hmQ, hrow, hbox⟩ := Conjectures.MolsTen.MarkedGrid P s hP hs
  obtain ⟨R, hR, hmR, hNorm⟩ := Conjectures.MolsTen.StabilizedReduction Q s hQ hmQ hrow hbox
  obtain ⟨hs₁, hs₄⟩ := Conjectures.MolsTen.ProjectionWindow R s hR hmR
  obtain ⟨hF, hC, hClean, hTight⟩ := Conjectures.MolsTen.MateToResolution R s hR hmR
  exact ⟨fun (i : Fin 4) => R i.castSucc, Finset.univ.image
    (fun a => Finset.univ.filter (fun x => R 4 x = a)), s, hs₁, hs₄, hF, hNorm, hClean, hC, hTight⟩

theorem Conjectures.MolsTen.DecisionEquivalence : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Square : Type := Letter → Letter → Letter
  let Latin : Square → Prop := fun A => (∀ r, Function.Bijective (A r)) ∧ (∀ c, Function.Bijective (fun r => A r c))
  let Ortho : Square → Square → Prop := fun A B => Function.Bijective (fun x : Grid => (A x.1 x.2, B x.1 x.2))
  let Triple : Prop := ∃ L : Fin 3 → Square, (∀ i, Latin (L i)) ∧ ∀ i j, i ≠ j → Ortho (L i) (L j)
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Filled : Pool → Line → Pool := fun E W => insert W (insert (Rest E \ W) E)
  let Points : Base → Line → ℕ → Prop := fun F U s => U.card = s*s ∧ ∀ i : Fin 3, (U.image (F i.castSucc)).card = s
  let Box : ℕ → Line := fun s => Finset.univ.filter (fun x : Grid => x.1.val < s ∧ x.2.val < s)
  let InBox : Base → Line → Fin 3 → Grid → Prop := fun F U i x => F i.castSucc x ∈ U.image (F i.castSucc)
  let Far : Base → Line → Line := fun F U => Finset.univ.filter (fun x => ∀ i : Fin 3, ¬ InBox F U i x)
  let Clean : Base → ℕ → Prop := fun F s => ∀ (e : Fin 3 ↪ Fin 4) (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (∀ i, (U.image (F (e i))).card = t) → False
  let Tight : Base → Pool → ℕ → Prop := fun F E s => ∀ i j : Fin 4, i ≠ j → ∀ (U : Line) (t : ℕ), s < t → t < 10 → U.card = t*t → (U.image (F i)).card = t → (U.image (F j)).card = t → (E.filter (fun T => ¬ Disjoint T U)).card ≠ t
  let Normal : Base → ℕ → Prop := fun F s => (∀ x, F 0 x = x.1 ∧ F 1 x = x.2) ∧ (∀ a, F 2 (0,a) = a ∧ F 2 (a,0) = a ∧ F 3 (0,a) = a) ∧ Points F (Box s) s
  let Amount : Pool → Line → ℕ → ℕ := fun C U n => (C.filter (fun T => (T ∩ U).card = n)).card
  let Pass : Base → Pool → Line → ℕ → Prop := fun F E W s => Four F ∧ Normal F s ∧ Clean F s ∧ Packing F E ∧ E.card = 8 ∧ Cols F (Rest E) W ∧ Tight F (Filled E W) s
  let NoSwap : Base → Line → Prop := fun F R => ∀ i j, i ≠ j → ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R, (Finset.card {x,y,z,w} = 4) → F i x = F i y → F j y = F j z → F i z = F i w → F j w ≠ F j x
  let SideFour : Base → Pool → Line → Prop := fun F E W => Pass F E W 4 ∧ (W ∩ Box 4).card = 1 ∧ ((Rest E \ W) ∩ Box 4).card = 1 ∧ 2 ≤ Amount E (Box 4) 1
  let SideThree : Base → Pool → Line → Prop := fun F E W => Pass F E W 3 ∧ Disjoint W (Box 3) ∧ (W ∩ Far F (Box 3)).card = 1 ∧ 1 ≤ (Rest E ∩ Box 3).card ∧ (Rest E ∩ Box 3).card ≤ 3
  let SideTwo : Base → Pool → Line → Prop := fun F E W => Pass F E W 2 ∧ Disjoint (Rest E) (Box 2) ∧ Amount E (Box 2) 1 = 4 ∧ ((Box 2).image (F 3)).card = 4
  let Free : Base → Pool → Line → Prop := fun F E W => Pass F E W 1 ∧ NoSwap F (Rest E) ∧ ∀ T ∈ E, ∀ V ∈ E, T ≠ V → NoSwap F (T ∪ V)
  exact (Triple ↔ (∃ F E W, SideFour F E W) ∨ (∃ F E W, SideThree F E W) ∨ (∃ F E W, SideTwo F E W) ∨ (∃ F E W, Free F E W))) := by
  classical
  dsimp only
  constructor
  · intro h
    obtain ⟨F, C, s, hs₁, hs₄, ha⟩ := pulseMaximalAnchor h
    interval_cases s
    · obtain ⟨E, W, hw, _⟩ := Conjectures.MolsTen.FreeReserve F C ha
      exact Or.inr (Or.inr (Or.inr ⟨F, E, W, hw⟩))
    · obtain ⟨E, W, hw, _⟩ := Conjectures.MolsTen.RainbowReserve F C ha
      exact Or.inr (Or.inr (Or.inl ⟨F, E, W, hw⟩))
    · obtain ⟨E, W, hw, _⟩ := Conjectures.MolsTen.ThreeReserve F C ha
      exact Or.inr (Or.inl ⟨F, E, W, hw⟩)
    · obtain ⟨E, W, hw, _⟩ := Conjectures.MolsTen.FourReserve F C ha
      exact Or.inl ⟨F, E, W, hw⟩
  · rintro (⟨F,E,W,h⟩ | ⟨F,E,W,h⟩ | ⟨F,E,W,h⟩ | ⟨F,E,W,h⟩)
    · exact (Conjectures.MolsTen.TwoColourWitness F E W 4 (by decide) (by decide) h.1).1
    · exact (Conjectures.MolsTen.TwoColourWitness F E W 3 (by decide) (by decide) h.1).1
    · exact (Conjectures.MolsTen.TwoColourWitness F E W 2 (by decide) (by decide) h.1).1
    · exact (Conjectures.MolsTen.TwoColourWitness F E W 1 (by decide) (by decide) h.1).1


-- SPDX-License-Identifier: Apache-2.0
-- Complete Apache-2.0 license copy, UTF-8 text in gzip hexadecimal.
-- 1f8b0800000000000203dd5adb921bb7117dd75720ac4a65b76a44d9ced5f6d35abb8a99c85cd5ee2a8acbe507700643221a
-- 0e686066b9ccd7e774e33a2457562a6f51a96c911c341a7d397dba31573b596f9478ab6bd53bf5423cffe71fca3a6d7af1d5
-- fc8b4afc4df6a3b407f1d5175ffce1d9459b61d87df3ead57ebf9f4bde666eecfa55e7b772af5ed0c2879bbb1feec5d5f25a
-- bcbe5d5e2f1e16b7cb7bf1e6f64ebcbfbfa9c4ddcdbbbbdbebf7afe9eb8a9fba5edc3fdc2dbe7b4fdfb0802fe7e25ab5bad7
-- 039473f317419b5938d14cb88dec3ab155b217034e3a28bb7542f68da84ddff855a235568c4e55c2aa9d35cd58d3d7551045
-- cf36da0d56af46fa5e48271ada5235627510f7aaf642be847c6bc6f5467c2d4c8b0f1acf997adcaa7e38d6cbd813c56ab33b
-- 58bdde0cc2ec7b650554c2423d1c841c878db1fadfbc5f90736ec5b09183c0a66b2bb1b05ff343c10e85026a2d3b71c3a24f
-- 94187b3a206baf84ac594ad40266c0b3418cc1034141ad9cdf1a061dace92a21ad8a1f3a56baa2d3d0b763df60596db65bd3
-- 0749e141b1d7c3c6cbf11bcec51b63598fdd6877061193ad9a1c1e7d340b52667c14272ef4a55f6af6ca56709f85974809dd
-- fb7f576230a296703a3d17a4f89fd802566c652fd78a9c47fbbab1de04c52ab1df283e3ebccffb4a965d5a66af299a20e542
-- 4313768fdbe81d496a750b6bee94ad49f4c51fbff8ed256f67601e6ff828681cdc00ab930fe026ab5c9408912bd5c308b586
-- 2b27d20b3db3cb7f34e34c5c602dfdcbce2e4bafe32fd9e4513723c9b2a28c8f20403d415bed4811e8bdd5ce71c0739cf924
-- 60b79c84da3d76ab918248afed71a4edac6a95b558cebfb66cf18fb4c5d6341a47939c55d1c1baafbb914d812414bd1944a7
-- b79a76871f9d69873d8597e30de19406d68fb9c7828218ff4015f3bfd5ebd1f2ef704ba70af8b85dfd0ba170aabaec0ffe3b
-- b863ec383f5a6bb6f8b1dec81e5ac7044154f48e9e9431a0f89b2e7c6c8514de3c2cae9a1e30c8383a26d266a729a10c2b17
-- 8eb94624e00cf87a72e012bd70d2478fde8ee4f8dcddaa464b311c76e5b13f18fbf10414f6f89235661ca248cb29a0fb788c
-- 9400de74e1585bd900481ea5eee4aa8bf95fe05245684a0158cb104a32e142443798010f2778f396c2c39acd2a87816a0b5b
-- 286a1b445ce000ea496e77d8190b01ed0873bf909ebcdaed14767e423275667f99ad70adac7e84151f952083b8d97104d01e
-- e76d104e1f24791b44c557d291f37a4ec586f6a0e847f478aca2add85d940bfb8dae370518c059036a0032d3aa47cdaea428
-- 8669429e08050b1b1b3f41447073994d41185539e510296c7d89cd4cc74981657aad7bec72eaf3533c8e38d54ed2bf12c7e6
-- 0bd6a3680ebe63f1a16a58b5953ae5a7da49cb914276e1636c9555dd0179d07f64c3ad102d1427bddcaacbe8740d20b2adac
-- b94854458d4c463d518aaca34c9bbdfe9aa03cd4f8b31e3fce8194b2c57ec98021e1622d4d7a90b0894f38869bc044a224e3
-- 6dc3abf0fb73ca5745520c84fa065b7711b6ddb8027604f088bc83a38b3567f5422af0468ce327b4227a99cbdd27ab454954
-- 0895797b8af79582315b98e279f2f279d55eccd299664196aff70996b1487548406b00c6157961253b8ea3bda5753d938fb1
-- 0fd6179405a5d1553614d969703959d8feaefa64294ad855ee81bf592720a2ee6871074a096945c94a54c81ddca0b6ae8470
-- d4dc515109a9b9468627bcfba9f279b692b85669f4aa8091491414d626bb81e3d6a3e32acf3b6e192f038dfcc088974b937a
-- 8a46989e35c6238ee276ba1ecde890bc5b693f12f4d9cc8e22e5524eaf7bc67e8422f9880d7b361209ac664bd85b8a3257e7
-- b3d3143ee2d7e9d831037f95f29406247cdc1e6d2a365066a5104fa08c8a911c4a97fbe42474ea9711f1d3d1b6b581bd7db9
-- 26c25ba49f07a2afe6e2af44ab68dbd7e9f8915989fbd117d710ab679b9922cd4a5456a892a23090200881cecce29817801c
-- e29460783b35c03231fc007d5db3d7c4357ad3bf64cf3b9c983ebe04ebb16b6a9ccc4176c3e1656b153e6910bb475313909f
-- 54f3d0ffd186b1dbc20ae4d88ee2f804e9329cefc615d6c28a08d45d2711e8e91be8ec4bade36f02b128fbb692e6272c66b2
-- 7cb2e39972ced8e21df4fbc241ef2481eeff81772eb04ced064a30b41c43a44850d0f986e852ecfc590bef81ae43d8463e2a
-- 66795121eea34ddb12cf4311501de0d7ff178862ece01d93702010e5c00a1966e2c9c804de477157b9db75d46e9a1e4e672b
-- 137605d5ea4e6ad8db3f5b1c0e566421a575136ef6c85ee7a4d59c9dad05fac48e46e958fbcac4bf709768834daf424504fc
-- 81912456cfcb8e17c403f90e37545ba8ef49de54b9b0c59e5c116bdd5c2c5af27fea851c908a623a3965d06baf825c4bfa99
-- 412e34ee17b960256e6d8d732fd960748cda8cc49ffc67785e8a4eeedda8073a6aa7d6be08c06251f9cc098e50f15300c735
-- c12bee42ab9de5d4d9398778ace88f2d335588f1546c1a899132c56634644a6c34728e8592175995af0e94a2e4bd182bd245
-- c2d6e0cb187cc9ba90467d62e3a1e00f7371a7cac9d09cb7deca4346b66314020eeac86d2678f40996c72e21da88cd46801c
-- c711311afcdfa48a3c6d9b7d097f06c9aadc0ab14172686d95f25e6e4d879ec8d7f7885ddfbc487dd5a53fe988485b93bea4
-- 9eef37e0568d23126895d4377587f4e7e4a092ebc37127f12d97d1b8e7aad8d30f6e3295a63e8afa773fd4b11442681f744f
-- 71e2bb47576c4f1097429a6452ebbe6663282f67ba735dec6cd58004ab226f2e5a78ee0ea0d1f1e18a8dd38639202acab05c
-- 1dab10dd15c162a38837550599e0101d72ba85b3f911c4197d8e2175cadc3c7a4619ac5c6398d0a2cad031c99c3ee3ec900b
-- 5764f0c7079d1aadb924d04afe0f8d1fb97ab6bc7d58bcbe9921f99e06b637a55dd8832877b14f995d05049cc99413cbb2bf
-- 0a51b1f594f0a16cb8c7cc41a7ce9a954049d29cb71013408d91c11f848f507d8e5d0b31e72d7cd6ae1c6c90d129e9a89d2a
-- a7f46149ce5610236cfa4d5453461db3adb3852651e53ea9c3b725984f82acccebe9004ae836e30c95cc75ae80a7f28dad4e
-- ad2c23d72ba65ca1373863a5f628539840a003f4ce8240dbbca4431e926f7a9acfa1612662a1249ad0878defc208bf4ecd5c
-- f89bc9836fa5d3900f3d446e5e89a14cd509b9c5887598cce653d9904d43ffb6d4ef9411594889aa070b7d4e2654defa0e8e
-- 28cfc4fd148d379a46f5cdb88db475123111587cff17dd798c696ce038c48019ce26134fabd033791e60c7e3f8f38679eede
-- e2ac897257c1b49587f59e001c0dbe0a579090708e52651ac96962ad13967b86c1e7d1de992b232fa6b82b32ed196daa9c36
-- 2d378b87675a91723a975289e5d1d6c5342f2b70725b35a9c28975d32c99a934c5d1642c933a95a34e60e2903f72b3136e02
-- 7caf9a59a09b8bf73daaa863a7a9276c546b6a7f5962714192e61b876316590cb38a31d6b3a3abccf469c7e3418ea77aab72
-- fafcdfb4668166b19a45c078119eba36f1f6d1af5f9a8116a5db1bae2f2be39b324adb35b7775446583537a21c38d5287f11
-- 446950b8246ce4d9851f90c28aa9255aa3a7e3c03f840ce18e4c3da9ba807806de6410abd6d2fa7ba5e3de23dc05fc095018
-- 098823582c7874631839074fb98b1b21327cb850f3f4255e63c82dcdcd12a3a1a997b28f34d30f1fa1538861ff700cdaa871
-- 95a74ea14db5ea975187db232ae80e3ea192ce2e45e1375bba9e266d6065f08e1a070cae484d074d6a4fe6b3319ba2df4235
-- 385302bca5fe3c17d7da71eb4497b6adf800fe09bb1c521224555707dfc072e74d2d568601f622372f790a56658785dc7759
-- d50bd2958606c72d6af9348d2f27cebda4b916207f76752f16f733f1ddd5fde23e1af7c3e2e1fbdbf70fe2c3d5ddddd5f261
-- 71732f6eefca6bf9db37e26af9a3f8fb62790dbaa3fd0df0134d475d3e89665c698a3169ce209e93ca88530734b96c2a6e88
-- ec29c4c2980f8b87b73715acbe7cb958beb95b2cff7af3c3cdf2a1123fdcdcbdfe1e5a5e7db778bb78f89143e8cde2617973
-- ef5f1fb80a32de5dddc161efdf5edd8977efefdedddedff86aeb6f0b3bba5980fe3b6caaf9d6816f667c57380d1778ce9a9d
-- d544cff9c02da28b1ee1f8cb885bcc4bfdb4d13970223a6e846bed18d99da9756a933da8877b569ec69617ada7cdac8fbdbf
-- ccf1399a9416bdd572a53bbe3c5f50e515a03ffdc07a7819f8aae361277444a75d8c5ae24d160268284706bd5a771aecab56
-- 9755baedae26a3dc34f9f9d578bff0448166fa9d5e31a163e5d6348f48f71671cb81de40707c3b7e3e3f3c7a4eca070d65a2
-- cb3acd1b878900bb566ee57a3ac3a7d5f19580fc7280db29ba5b2f6e9f915020b6fe2a81088c9fe9d2855c101a119a666ed0
-- 9bc6d5d6df9953154fb59a6e8d8f1b5db6e6983066f4dfe83e38b3c0d5726270f1c93bf1a8151dbb333e60d7c6347bdd95b3
-- c38f28ca66b7933425244e3092e2add4dd687d35925d3bf699dc70113cf32608dd0250f096f6f01b2b87c0a13824827e3c88
-- 0b32d2305d368f9a2f49dbf0fa0632201821bedc10c4fb0cf87a2eae6aaa09648588bcb4f3552ed445527cd810759fa6ebf1
-- 65e127afdb220bad37c6f829284f3a2797ed3c73056f6b15e309a08e35947dadfc21767e0c1ad0efc071a7b63dbd5a920762
-- deac5dd45d985517a650cc5b5e11ec10f3f5572d380fe54be8afb49b5cf7a0c1f8deeca913f2ad643218dbb3109ccfc76fb4
-- f45d711b923877b816e1216ef89a8034c328ebcb4c27dfa26444cf93a2220cc24c987a26dd7a7ca684f7f9ceb669936d1ad5
-- a25df12bc08c9b33a37369b78c44915c272be6741eadcdb76561720c4c46574ecdaa1fa256a773e3d521908d7ca0035920db
-- 3491f97d118d056d4cbaf800be595e535d3df71a1cff7ef5ee1d1e59fcf31b72214f0b80a887f0fa42f9ea1efdc6aaecd35d
-- 12bd5ef7990baaf01ac5749a1069b541d658b4e1439c6a54b9936fb5ea1a27502090ec1ef457744ba91099b39f7e9ee52685
-- 2613a1da1d623031aa86aeafe8a4e7e2e2daf4bf4bef0b14391a85ffe65270b7ce6daa03bd402480e2273d42775094ede26e
-- 9672c51d80e74fe922949b7aaf0070020b3b471754fee930278d28cecffab841941163f56d17d3cc5d2cc6f16a75a5f22b2b
-- 7c431a3571b47006e578704d183ca35a31bdf90c2fbf909a083c9deee383e5e2bd6b1acfe42187b4f5866eac7d30e4cbc49f
-- 0ef8f3b3f889f5869e47b7ac3ff3e321489aa2679a864f55be102a2ee881f4cee5e5b72422f6230404be7c85f179a4f1ba0f
-- 6d2843638aa844718aaedfac785a262723bb18c87288e1fe6baf9cbe05775fdedfbc84cabce47318fa73dc23bc73f6a29c52
-- 4eec15d5a357188a079e63e0ff23fd8ec49bcd76afd4448518e44c6b1033385abf1e1170a004280bfdf19b7d615a92f9ba3b
-- 3dd7fcc57f006d9f79c43c2c0000
