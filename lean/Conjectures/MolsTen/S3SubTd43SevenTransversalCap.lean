import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

theorem Conjectures.MolsTen.S3SubTd43SevenTransversalCap : (by
  classical
  let Label : Type := Fin 10
  let Grid : Type := Label × Label
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Base : Type := Fin 4 → Grid → Label
  let Net : Type := Fin 5 → Grid → Label
  let Joint : (Grid → Label) → (Grid → Label) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j : Fin 4, i ≠ j → Joint (F i) (F j)
  let Five : Net → Prop := fun P => ∀ i j : Fin 5, i ≠ j → Joint (P i) (P j)
  let Hit : (Grid → Label) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i : Fin 4, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let SubTD43 : Base → Line → Prop := fun F U => U.card = 9 ∧ ∀ i : Fin 4, (U.image (F i)).card = 3
  let Far4 : Base → Line → Line := fun F U =>
    Finset.univ.filter (fun x : Grid => ∀ i : Fin 4, F i x ∉ U.image (F i))
  exact ((∀ (F : Base) (U : Line), Four F → SubTD43 F U →
      (Far4 F U).card = 7 ∧
      (∀ T : Line, Trans F T →
        3 * (T ∩ U).card = (T ∩ Far4 F U).card + 2 ∧ 1 ≤ (T ∩ Far4 F U).card) ∧
      (∀ E : Pool, Packing F E → E.card ≤ 7)) ∧
    (∀ (P : Net) (e : Fin 4 ↪ Fin 5) (U : Line), Five P → ¬ SubTD43 (fun i => P (e i)) U))) := by
  classical
  dsimp only
  have hPart1 :
      ∀ (F : Fin 4 → (Fin 10 × Fin 10) → Fin 10) (U : Finset (Fin 10 × Fin 10)),
        (∀ i j : Fin 4, i ≠ j → Function.Bijective (fun x => (F i x, F j x))) →
        (U.card = 9 ∧ ∀ i : Fin 4, (U.image (F i)).card = 3) →
        (Finset.univ.filter (fun x : Fin 10 × Fin 10 => ∀ i : Fin 4, F i x ∉ U.image (F i))).card = 7 ∧
        (∀ T : Finset (Fin 10 × Fin 10), (∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) →
          3 * (T ∩ U).card = (T ∩ Finset.univ.filter (fun x : Fin 10 × Fin 10 =>
            ∀ i : Fin 4, F i x ∉ U.image (F i))).card + 2 ∧
          1 ≤ (T ∩ Finset.univ.filter (fun x : Fin 10 × Fin 10 =>
            ∀ i : Fin 4, F i x ∉ U.image (F i))).card) ∧
        (∀ E : Finset (Finset (Fin 10 × Fin 10)),
          ((∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) ∧
           ∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) →
          E.card ≤ 7) := by
    intro F U hFour hSub
    let Far := Finset.univ.filter (fun x : Fin 10 × Fin 10 => ∀ i : Fin 4, F i x ∉ U.image (F i))
    have hSat : ∀ (x : Fin 10 × Fin 10) (i j : Fin 4), i ≠ j →
        F i x ∈ U.image (F i) → F j x ∈ U.image (F j) → x ∈ U := by
      intro x i j hne hi hj
      let g : (Fin 10 × Fin 10) → Fin 10 × Fin 10 := fun y => (F i y, F j y)
      have hinj : Set.InjOn g (U : Set (Fin 10 × Fin 10)) :=
        fun a _ b _ h => (hFour i j hne).1 h
      have himg : U.image g = (U.image (F i)) ×ˢ (U.image (F j)) := by
        apply Finset.eq_of_subset_of_card_le
        · intro p hp
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
        · rw [Finset.card_image_of_injOn hinj, Finset.card_product, hSub.2 i, hSub.2 j, hSub.1]
      have hmem : g x ∈ U.image g := by
        rw [himg]
        exact Finset.mem_product.mpr ⟨hi, hj⟩
      obtain ⟨u, hu, hgu⟩ := Finset.mem_image.mp hmem
      have hux : u = x := (hFour i j hne).1 hgu
      exact hux ▸ hu
    have hPoint (x : Fin 10 × Fin 10) :
        (if x ∈ Far then 1 else 0) +
          ∑ i : Fin 4, (if F i x ∈ U.image (F i) then 1 else 0) =
        1 + 3 * (if x ∈ U then 1 else 0 : ℕ) := by
      by_cases hxU : x ∈ U
      · have hnotFar : x ∉ Far := by
          intro hF
          exact (Finset.mem_filter.mp hF).2 0 (Finset.mem_image_of_mem _ hxU)
        have hsum : (∑ i : Fin 4, (if F i x ∈ U.image (F i) then (1 : ℕ) else 0)) = 4 := by
          have hall (i : Fin 4) : F i x ∈ U.image (F i) := Finset.mem_image_of_mem _ hxU
          simp [hall]
        simp only [hnotFar, hxU, ↓reduceIte, hsum]
      · by_cases hF : x ∈ Far
        · have hnone (i : Fin 4) : F i x ∉ U.image (F i) := (Finset.mem_filter.mp hF).2 i
          simp [hxU, hF, hnone]
        · have hex : ∃ i : Fin 4, F i x ∈ U.image (F i) := by
            by_contra hall
            exact hF (Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun i hi => hall ⟨i, hi⟩⟩)
          obtain ⟨i₀, hi₀⟩ := hex
          have huniq (j : Fin 4) : F j x ∈ U.image (F j) ↔ j = i₀ := by
            constructor
            · intro hj
              by_contra hne
              exact hxU (hSat x j i₀ hne hj hi₀)
            · rintro rfl
              exact hi₀
          have hsum : (∑ i : Fin 4, (if F i x ∈ U.image (F i) then (1 : ℕ) else 0)) = 1 := by
            simp [huniq]
          simp only [hF, hxU, ↓reduceIte, hsum]
    have hSumOver (S : Finset (Fin 10 × Fin 10)) :
        (S ∩ Far).card + ∑ i : Fin 4, (S.filter (fun x => F i x ∈ U.image (F i))).card =
        S.card + 3 * (S ∩ U).card := by
      have h1 := Finset.sum_congr (s₁ := S) rfl (fun x _ => hPoint x)
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have hFar : (∑ x ∈ S, if x ∈ Far then (1 : ℕ) else 0) = (S ∩ Far).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
      have hU : (∑ x ∈ S, if x ∈ U then (1 : ℕ) else 0) = (S ∩ U).card := by
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
      have hAx (i : Fin 4) :
          (∑ x ∈ S, if F i x ∈ U.image (F i) then (1 : ℕ) else 0) =
          (S.filter (fun x => F i x ∈ U.image (F i))).card := by
        rw [Finset.sum_boole, Nat.cast_id]
      simp only [hFar, hU, hAx, Finset.sum_const, Nat.nsmul_eq_mul, mul_one] at h1
      exact h1
    have hFarCard : Far.card = 7 := by
      have h := hSumOver Finset.univ
      have hAxAll (i : Fin 4) :
          (Finset.univ.filter (fun x : Fin 10 × Fin 10 => F i x ∈ U.image (F i))).card = 30 := by
        let j : Fin 4 := if i = 0 then 1 else 0
        have hne : i ≠ j := by
          dsimp only [j]
          split_ifs with hi
          · subst hi; decide
          · exact hi
        have hbij :
            (Finset.univ.filter (fun x : Fin 10 × Fin 10 => F i x ∈ U.image (F i))).card =
            ((U.image (F i)) ×ˢ (Finset.univ : Finset (Fin 10))).card := by
          refine Finset.card_bij (fun x _ => (F i x, F j x)) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩
          · intro x _ y _ hxy
            exact (hFour i j hne).1 hxy
          · intro p hp
            obtain ⟨x, hx⟩ := (hFour i j hne).2 p
            have hx1 : F i x = p.1 := congrArg Prod.fst hx
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1 ▸ (Finset.mem_product.mp hp).1⟩, hx⟩
        rw [hbij, Finset.card_product, hSub.2 i, Finset.card_univ, Fintype.card_fin]
      simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        hSub.1, hAxAll, Finset.sum_const, Nat.nsmul_eq_mul] at h
      omega
    have hTrans : ∀ T : Finset (Fin 10 × Fin 10),
        (∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) →
        3 * (T ∩ U).card = (T ∩ Far).card + 2 ∧ 1 ≤ (T ∩ Far).card := by
      intro T hT
      have h := hSumOver T
      have hTcard : T.card = 10 := (hT 0).1
      have hTAx (i : Fin 4) : (T.filter (fun x => F i x ∈ U.image (F i))).card = 3 := by
        have himg : T.image (F i) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [(hT i).2, Finset.card_univ, Fintype.card_fin]
        have hinj : Set.InjOn (F i) (T : Set (Fin 10 × Fin 10)) :=
          Finset.card_image_iff.mp ((hT i).2.trans (hT i).1.symm)
        have hbij : (T.filter (fun x => F i x ∈ U.image (F i))).card = (U.image (F i)).card := by
          refine Finset.card_bij (fun x _ => F i x) ?_ ?_ ?_
          · intro x hx
            exact (Finset.mem_filter.mp hx).2
          · intro x hx y hy hxy
            exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
          · intro v hv
            have hv' : v ∈ T.image (F i) := himg.symm ▸ Finset.mem_univ v
            obtain ⟨x, hxT, hxv⟩ := Finset.mem_image.mp hv'
            exact ⟨x, Finset.mem_filter.mpr ⟨hxT, hxv ▸ hv⟩, hxv⟩
        rw [hbij, hSub.2 i]
      simp only [hTcard, hTAx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
      omega
    have hPack : ∀ E : Finset (Finset (Fin 10 × Fin 10)),
        ((∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) ∧
         ∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (F i)).card = 10) →
        E.card ≤ 7 := by
      intro E hE
      have hdisj : (E : Set (Finset (Fin 10 × Fin 10))).PairwiseDisjoint (fun T => T ∩ Far) := by
        intro T hT V hV hne
        exact (hE.1 T hT V hV hne).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsub : E.biUnion (fun T => T ∩ Far) ⊆ Far := by
        intro x hx
        obtain ⟨T, _, hxT⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_inter.mp hxT).2
      have hle1 : E.card ≤ ∑ T ∈ E, (T ∩ Far).card := by
        calc
          E.card = ∑ _T ∈ E, (1 : ℕ) := by simp
          _ ≤ ∑ T ∈ E, (T ∩ Far).card := Finset.sum_le_sum (fun T hT => (hTrans T (hE.2 T hT)).2)
      have hle2 : ∑ T ∈ E, (T ∩ Far).card ≤ Far.card := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_card hsub
      omega
    exact ⟨hFarCard, hTrans, hPack⟩
  refine ⟨hPart1, ?_⟩
  intro P e U hFive hSub
  have hFour : ∀ i j : Fin 4, i ≠ j →
      Function.Bijective (fun x : Fin 10 × Fin 10 => (P (e i) x, P (e j) x)) :=
    fun i j hne => hFive (e i) (e j) (fun h => hne (e.injective h))
  have hCap := (hPart1 (fun i => P (e i)) U hFour hSub).2.2
  have hexK : ∃ k : Fin 5, ∀ i : Fin 4, e i ≠ k := by
    have hlt : (Finset.univ.image e).card < (Finset.univ : Finset (Fin 5)).card := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      decide
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨k, fun i hi => hk (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩
  obtain ⟨k, hk⟩ := hexK
  let fib : Fin 10 → Finset (Fin 10 × Fin 10) := fun v =>
    Finset.univ.filter (fun x : Fin 10 × Fin 10 => P k x = v)
  have hfibTrans (v : Fin 10) (i : Fin 4) :
      (fib v).card = 10 ∧ ((fib v).image (P (e i))).card = 10 := by
    have hbij := hFive k (e i) (hk i).symm
    have hcard : (fib v).card = 10 := by
      have heq : (fib v).card = (Finset.univ : Finset (Fin 10)).card := by
        refine Finset.card_bij (fun x _ => P (e i) x) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x hx y hy hxy
          exact hbij.1 (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
        · intro w _
          obtain ⟨x, hx⟩ := hbij.2 (v, w)
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
      simpa using heq
    have hinj : Set.InjOn (P (e i)) (fib v : Set (Fin 10 × Fin 10)) := by
      intro x hx y hy hxy
      exact hbij.1 (Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy)
    rw [Finset.card_image_of_injOn hinj]
    exact ⟨hcard, hcard⟩
  have hfibInj : Function.Injective fib := by
    intro v w hvw
    have hpos : 0 < (fib v).card := by rw [(hfibTrans v 0).1]; decide
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx' : x ∈ fib w := hvw ▸ hx
    exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2
  let E : Finset (Finset (Fin 10 × Fin 10)) := Finset.univ.image fib
  have hEpack : (∀ T ∈ E, ∀ V ∈ E, T ≠ V → Disjoint T V) ∧
      ∀ T ∈ E, ∀ i : Fin 4, T.card = 10 ∧ (T.image (P (e i))).card = 10 := by
    constructor
    · intro T hT V hV hne
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hV
      have hvw : v ≠ w := fun h => hne (congrArg fib h)
      refine Finset.disjoint_left.mpr ?_
      intro x hxv hxw
      exact hvw ((Finset.mem_filter.mp hxv).2.symm.trans (Finset.mem_filter.mp hxw).2)
    · intro T hT i
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
      exact hfibTrans v i
  have hEcard : E.card = 10 := by
    rw [Finset.card_image_of_injective _ hfibInj, Finset.card_univ, Fintype.card_fin]
  have hle := hCap E hEpack
  omega
