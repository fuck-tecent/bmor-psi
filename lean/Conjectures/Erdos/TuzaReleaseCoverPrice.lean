import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pairwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

private lemma ite_one_zero_true {P : Prop} [Decidable P] (h : P) :
    (if P then (1 : ℕ) else 0) = 1 := by
  simp [h]

private lemma ite_one_zero_false {P : Prop} [Decidable P] (h : ¬ P) :
    (if P then (1 : ℕ) else 0) = 0 := by
  simp [h]

theorem Conjectures.Erdos.TuzaReleaseCoverPrice : (by
  classical
  exact ∀ {V C : Type} [DecidableEq V] [DecidableEq C]
    (E P : Finset (Finset V)) (L R : V → Finset C)
    (p : Finset V → C) (S : Set V),
    let Z := fun u => (L u).filter (fun j => ∀ e ∈ P, u ∈ e → p e ≠ j)
    let common := fun (W : V → Finset C) (e : Finset V) =>
      ∃ j : C, ∀ u ∈ e, j ∈ W u
    let Q := fun u => if u ∈ S then R u else Z u
    let Y := E.filter (common Q)
    let B := (E.biUnion id).biUnion (fun u => (L u \ Q u).image (fun j => (u,j)))
    let A₀ := P.filter (fun e => (∀ u ∈ e, u ∉ S) ∧ common Z e)
    let D₁ := P.filter (fun e => ∀ u ∈ e, u ∈ S ∧ p e ∈ R u)
    let F₁ := P.filter (fun e => (∀ u ∈ e, u ∈ S ∧ p e ∉ R u) ∧ common R e)
    (∀ e ∈ E, e.card = 2) → P ⊆ E →
    (∀ e ∈ P, ∀ u ∈ e, p e ∈ L u) →
    (∀ e ∈ P, ∀ f ∈ P, ∀ u ∈ e, u ∈ f → p e = p f → e = f) →
    (∀ u, Z u ⊆ R u ∧ R u ⊆ L u) →
    (∀ e ∈ E, common R e → e ∈ P) →
    (∀ e ∈ P, ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
      (p e ∈ R u ↔ ∃ j ∈ R u, j ∈ Z v)) →
    Y ⊆ P ∧ (∀ e ∈ E, ∀ j : C, (∀ u ∈ e, j ∈ L u) →
      e ∈ Y ∨ ∃ u ∈ e, (u,j) ∈ B) ∧
    B.card + Y.card + D₁.card = 2 * P.card + A₀.card + F₁.card) := by
  classical
  intro V C _ _ E P L R p S Z common Q Y B A₀ D₁ F₁ hcard hPE hpL hproper hZRL hR_in_P hcross
  have hQR : ∀ u, Q u ⊆ R u := by
    intro u
    dsimp only [Q]
    by_cases hu : u ∈ S
    · simp only [hu, ite_true]
      exact Finset.Subset.refl _
    · simp only [hu, ite_false]
      exact (hZRL u).1
  have hYP : Y ⊆ P := by
    intro e he
    have heE : e ∈ E := (Finset.mem_filter.mp he).1
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp he).2
    exact hR_in_P e heE ⟨j, fun u hu => hQR u (hj u hu)⟩
  have hcov : ∀ e ∈ E, ∀ j : C, (∀ u ∈ e, j ∈ L u) → e ∈ Y ∨ ∃ u ∈ e, (u, j) ∈ B := by
    intro e he j hjL
    by_cases hQ : ∀ u ∈ e, j ∈ Q u
    · left
      exact Finset.mem_filter.mpr ⟨he, ⟨j, hQ⟩⟩
    · right
      push Not at hQ
      obtain ⟨u, hue, huQ⟩ := hQ
      refine ⟨u, hue, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨u, Finset.mem_biUnion.mpr ⟨e, he, hue⟩, ?_⟩
      rw [Finset.mem_image]
      exact ⟨j, Finset.mem_sdiff.mpr ⟨hjL u hue, huQ⟩, rfl⟩
  refine ⟨hYP, hcov, ?_⟩
  let edgePairs : Finset V → Finset (V × C) := fun e => e.image (fun u => (u, p e))
  let U : Finset (V × C) := P.biUnion edgePairs
  have hU_disj : Set.PairwiseDisjoint (P : Set (Finset V)) edgePairs := by
    intro e he f hf hef
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Finset.mem_image] at hxe hxf
    obtain ⟨u, hue, rfl⟩ := hxe
    obtain ⟨v, hvf, hv_eq⟩ := hxf
    have huv : v = u := congrArg Prod.fst hv_eq
    have hp_eq : p f = p e := congrArg Prod.snd hv_eq
    subst huv
    exact hef (hproper e he f hf v hue hvf hp_eq.symm)
  have hU_card : U.card = 2 * P.card := by
    rw [Finset.card_biUnion hU_disj]
    have hterm : ∀ e ∈ P, (edgePairs e).card = 2 := by
      intro e he
      have hinj : Set.InjOn (fun u => (u, p e)) (e : Set V) := by
        intro u _ v _ h
        exact congrArg Prod.fst h
      rw [Finset.card_image_of_injOn hinj]
      exact hcard e (hPE he)
    rw [Finset.sum_const_nat hterm, mul_comm]
  have hB_sub_U : B ⊆ U := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨u, _, hxu⟩ := hx
    rw [Finset.mem_image] at hxu
    obtain ⟨j, hj, rfl⟩ := hxu
    have hjL : j ∈ L u := (Finset.mem_sdiff.mp hj).1
    have hjQ : j ∉ Q u := (Finset.mem_sdiff.mp hj).2
    have hjZ : j ∉ Z u := by
      intro hmem
      apply hjQ
      dsimp only [Q]
      by_cases hu : u ∈ S
      · simp only [hu, ite_true]
        exact (hZRL u).1 hmem
      · simp only [hu, ite_false]
        exact hmem
    have hnot : ¬ ∀ e ∈ P, u ∈ e → p e ≠ j := by
      intro hall
      exact hjZ (Finset.mem_filter.mpr ⟨hjL, hall⟩)
    push Not at hnot
    obtain ⟨e, heP, hue, hpe⟩ := hnot
    rw [Finset.mem_biUnion]
    refine ⟨e, heP, Finset.mem_image.mpr ⟨u, hue, ?_⟩⟩
    rw [hpe]
  let ret : Finset V → Finset (V × C) :=
    fun e => (e.filter (fun u => u ∈ S ∧ p e ∈ R u)).image (fun u => (u, p e))
  have hUB_eq : U \ B = P.biUnion ret := by
    ext ⟨u, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, U, B, edgePairs, ret]
    constructor
    · rintro ⟨⟨e, heP, hxe⟩, hnotB⟩
      rw [Finset.mem_image] at hxe
      obtain ⟨v, hve, hv_eq⟩ := hxe
      have huv : v = u := congrArg Prod.fst hv_eq
      have hpe : p e = j := congrArg Prod.snd hv_eq
      subst huv
      subst hpe
      have huQ : p e ∈ Q v := by
        by_contra hnotQ
        apply hnotB
        refine ⟨v, ⟨e, hPE heP, hve⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨p e, Finset.mem_sdiff.mpr ⟨hpL e heP v hve, hnotQ⟩, rfl⟩
      have hvS : v ∈ S := by
        by_contra hvnotS
        dsimp only [Q] at huQ
        simp only [hvnotS, ite_false] at huQ
        exact (Finset.mem_filter.mp huQ).2 e heP hve rfl
      have hvR : p e ∈ R v := by
        dsimp only [Q] at huQ
        simp only [hvS, ite_true] at huQ
        exact huQ
      refine ⟨e, heP, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hve, ⟨hvS, hvR⟩⟩, rfl⟩⟩
    · rintro ⟨e, heP, hxe⟩
      rw [Finset.mem_image] at hxe
      obtain ⟨v, hve, hv_eq⟩ := hxe
      have huv : v = u := congrArg Prod.fst hv_eq
      have hpe : p e = j := congrArg Prod.snd hv_eq
      subst huv
      subst hpe
      have hvmem := Finset.mem_filter.mp hve
      refine ⟨⟨e, heP, Finset.mem_image.mpr ⟨v, hvmem.1, rfl⟩⟩, ?_⟩
      rintro ⟨w, _, hxw⟩
      rw [Finset.mem_image] at hxw
      obtain ⟨k, hk, hwk⟩ := hxw
      have hvw : w = v := congrArg Prod.fst hwk
      have hkp : k = p e := congrArg Prod.snd hwk
      subst hvw
      subst hkp
      have hnotQ : p e ∉ Q w := (Finset.mem_sdiff.mp hk).2
      apply hnotQ
      dsimp only [Q]
      simp only [hvmem.2.1, ite_true]
      exact hvmem.2.2
  have hret_disj : Set.PairwiseDisjoint (P : Set (Finset V)) ret := by
    intro e he f hf hef
    exact (hU_disj he hf hef).mono
      (Finset.image_subset_image (Finset.filter_subset _ _))
      (Finset.image_subset_image (Finset.filter_subset _ _))
  have hB_plus_ret :
      B.card + ∑ e ∈ P, (e.filter (fun u => u ∈ S ∧ p e ∈ R u)).card = 2 * P.card := by
    have hsplit : B.card + (U \ B).card = U.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB_sub_U]
      have hle : B.card ≤ U.card := Finset.card_le_card hB_sub_U
      omega
    have hret_card : (U \ B).card = ∑ e ∈ P, (e.filter (fun u => u ∈ S ∧ p e ∈ R u)).card := by
      rw [hUB_eq, Finset.card_biUnion hret_disj]
      refine Finset.sum_congr rfl ?_
      intro e _
      have hinj : Set.InjOn (fun u => (u, p e)) ((e.filter (fun u => u ∈ S ∧ p e ∈ R u)) : Set V) := by
        intro u _ v _ h
        exact congrArg Prod.fst h
      exact Finset.card_image_of_injOn hinj
    omega
  have hY_eq : Y = P.filter (common Q) := by
    ext e
    simp only [Y, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨hYP (Finset.mem_filter.mpr h), h.2⟩
    · intro h
      exact ⟨hPE h.1, h.2⟩
  let indY : Finset V → ℕ := fun e => if common Q e then 1 else 0
  let indD : Finset V → ℕ := fun e => if ∀ u ∈ e, u ∈ S ∧ p e ∈ R u then 1 else 0
  let indA : Finset V → ℕ := fun e => if (∀ u ∈ e, u ∉ S) ∧ common Z e then 1 else 0
  let indF : Finset V → ℕ := fun e => if (∀ u ∈ e, u ∈ S ∧ p e ∉ R u) ∧ common R e then 1 else 0
  have hcardY : Y.card = ∑ e ∈ P, indY e := by
    rw [hY_eq, Finset.card_filter]
  have hcardD : D₁.card = ∑ e ∈ P, indD e := by
    rw [Finset.card_filter]
  have hcardA : A₀.card = ∑ e ∈ P, indA e := by
    rw [Finset.card_filter]
  have hcardF : F₁.card = ∑ e ∈ P, indF e := by
    rw [Finset.card_filter]
  have hpointwise : ∀ e ∈ P,
      indY e + indD e =
        (e.filter (fun u => u ∈ S ∧ p e ∈ R u)).card + indA e + indF e := by
    intro e he
    have he2 : e.card = 2 := hcard e (hPE he)
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he2
    have hmem_pair : ∀ w : V, w ∈ ({u, v} : Finset V) ↔ w = u ∨ w = v := by
      intro w
      simp
    have hcommon_pair : ∀ (W : V → Finset C),
        common W {u, v} ↔ ∃ j : C, j ∈ W u ∧ j ∈ W v := by
      intro W
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨j, hj u (by simp), hj v (by simp)⟩
      · rintro ⟨j, hju, hjv⟩
        exact ⟨j, fun w hw => by
          rcases (hmem_pair w).mp hw with rfl | rfl
          · exact hju
          · exact hjv⟩
    have hfilter_card :
        (({u, v} : Finset V).filter (fun w => w ∈ S ∧ p {u, v} ∈ R w)).card =
          (if u ∈ S ∧ p {u, v} ∈ R u then 1 else 0) +
          (if v ∈ S ∧ p {u, v} ∈ R v then 1 else 0) := by
      rw [Finset.card_filter, Finset.sum_pair huv]
    rw [hfilter_card]
    have hcu : p {u, v} ∈ R u ↔ ∃ j ∈ R u, j ∈ Z v :=
      hcross {u, v} he u (by simp) v (by simp) huv
    have hcv : p {u, v} ∈ R v ↔ ∃ j ∈ R v, j ∈ Z u :=
      hcross {u, v} he v (by simp) u (by simp) huv.symm
    dsimp only [indY, indD, indA, indF]
    by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
    · have hQu : Q u = R u := by dsimp only [Q]; simp only [huS, ite_true]
      have hQv : Q v = R v := by dsimp only [Q]; simp only [hvS, ite_true]
      have hY_iff : common Q {u, v} ↔ common R {u, v} := by
        rw [hcommon_pair Q, hcommon_pair R, hQu, hQv]
      have hA_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v}) := by
        intro h
        exact h.1 u (by simp) huS
      by_cases huR : p {u, v} ∈ R u <;> by_cases hvR : p {u, v} ∈ R v
      · have hcommR : common R {u, v} := (hcommon_pair R).mpr ⟨p {u, v}, huR, hvR⟩
        have hcommQ : common Q {u, v} := hY_iff.mpr hcommR
        have hD_true : ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
          intro w hw
          rcases (hmem_pair w).mp hw with rfl | rfl
          · exact ⟨huS, huR⟩
          · exact ⟨hvS, hvR⟩
        have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
          intro h
          exact (h.1 u (by simp)).2 huR
        rw [ite_one_zero_true hcommQ, ite_one_zero_true hD_true,
          ite_one_zero_true ⟨huS, huR⟩, ite_one_zero_true ⟨hvS, hvR⟩,
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
      · obtain ⟨j, hjRu, hjZv⟩ := hcu.mp huR
        have hcommR : common R {u, v} := (hcommon_pair R).mpr ⟨j, hjRu, (hZRL v).1 hjZv⟩
        have hcommQ : common Q {u, v} := hY_iff.mpr hcommR
        have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
          intro h
          exact hvR (h v (by simp)).2
        have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
          intro h
          exact (h.1 u (by simp)).2 huR
        rw [ite_one_zero_true hcommQ, ite_one_zero_false hD_false,
          ite_one_zero_true ⟨huS, huR⟩, ite_one_zero_false (fun h => hvR h.2),
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
      · obtain ⟨j, hjRv, hjZu⟩ := hcv.mp hvR
        have hcommR : common R {u, v} := (hcommon_pair R).mpr ⟨j, (hZRL u).1 hjZu, hjRv⟩
        have hcommQ : common Q {u, v} := hY_iff.mpr hcommR
        have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
          intro h
          exact huR (h u (by simp)).2
        have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
          intro h
          exact (h.1 v (by simp)).2 hvR
        rw [ite_one_zero_true hcommQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huR h.2), ite_one_zero_true ⟨hvS, hvR⟩,
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
      · have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
          intro h
          exact huR (h u (by simp)).2
        have hF_iff : ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) ↔
            common R {u, v} := by
          constructor
          · exact And.right
          · intro hR
            refine ⟨?_, hR⟩
            intro w hw
            rcases (hmem_pair w).mp hw with rfl | rfl
            · exact ⟨huS, huR⟩
            · exact ⟨hvS, hvR⟩
        by_cases hR : common R {u, v}
        · have hQ : common Q {u, v} := hY_iff.mpr hR
          have hF : (∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v} :=
            hF_iff.mpr hR
          rw [ite_one_zero_true hQ, ite_one_zero_false hD_false,
            ite_one_zero_false (fun h => huR h.2), ite_one_zero_false (fun h => hvR h.2),
            ite_one_zero_false hA_false, ite_one_zero_true hF]
        · have hQ : ¬ common Q {u, v} := fun h => hR (hY_iff.mp h)
          have hF : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) :=
            fun h => hR (hF_iff.mp h)
          rw [ite_one_zero_false hQ, ite_one_zero_false hD_false,
            ite_one_zero_false (fun h => huR h.2), ite_one_zero_false (fun h => hvR h.2),
            ite_one_zero_false hA_false, ite_one_zero_false hF]
    · have hQu : Q u = R u := by dsimp only [Q]; simp only [huS, ite_true]
      have hQv : Q v = Z v := by dsimp only [Q]; simp only [hvS, ite_false]
      have hY_iff : common Q {u, v} ↔ p {u, v} ∈ R u := by
        rw [hcommon_pair Q, hQu, hQv, hcu]
      have hA_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v}) := by
        intro h
        exact h.1 u (by simp) huS
      have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
        intro h
        exact hvS (h v (by simp)).1
      have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
        intro h
        exact hvS (h.1 v (by simp)).1
      by_cases huR : p {u, v} ∈ R u
      · have hQ : common Q {u, v} := hY_iff.mpr huR
        rw [ite_one_zero_true hQ, ite_one_zero_false hD_false,
          ite_one_zero_true ⟨huS, huR⟩, ite_one_zero_false (fun h => hvS h.1),
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
      · have hQ : ¬ common Q {u, v} := fun h => huR (hY_iff.mp h)
        rw [ite_one_zero_false hQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huR h.2), ite_one_zero_false (fun h => hvS h.1),
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
    · have hQu : Q u = Z u := by dsimp only [Q]; simp only [huS, ite_false]
      have hQv : Q v = R v := by dsimp only [Q]; simp only [hvS, ite_true]
      have hY_iff : common Q {u, v} ↔ p {u, v} ∈ R v := by
        rw [hcommon_pair Q, hQu, hQv, hcv]
        constructor
        · rintro ⟨j, hju, hjv⟩
          exact ⟨j, hjv, hju⟩
        · rintro ⟨j, hjv, hju⟩
          exact ⟨j, hju, hjv⟩
      have hA_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v}) := by
        intro h
        exact h.1 v (by simp) hvS
      have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
        intro h
        exact huS (h u (by simp)).1
      have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
        intro h
        exact huS (h.1 u (by simp)).1
      by_cases hvR : p {u, v} ∈ R v
      · have hQ : common Q {u, v} := hY_iff.mpr hvR
        rw [ite_one_zero_true hQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huS h.1), ite_one_zero_true ⟨hvS, hvR⟩,
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
      · have hQ : ¬ common Q {u, v} := fun h => hvR (hY_iff.mp h)
        rw [ite_one_zero_false hQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huS h.1), ite_one_zero_false (fun h => hvR h.2),
          ite_one_zero_false hA_false, ite_one_zero_false hF_false]
    · have hQu : Q u = Z u := by dsimp only [Q]; simp only [huS, ite_false]
      have hQv : Q v = Z v := by dsimp only [Q]; simp only [hvS, ite_false]
      have hY_iff : common Q {u, v} ↔ common Z {u, v} := by
        rw [hcommon_pair Q, hcommon_pair Z, hQu, hQv]
      have hA_iff : ((∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v}) ↔ common Z {u, v} := by
        constructor
        · exact And.right
        · intro hZ
          refine ⟨?_, hZ⟩
          intro w hw
          rcases (hmem_pair w).mp hw with rfl | rfl
          · exact huS
          · exact hvS
      have hD_false : ¬ ∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∈ R w := by
        intro h
        exact huS (h u (by simp)).1
      have hF_false : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∈ S ∧ p {u, v} ∉ R w) ∧ common R {u, v}) := by
        intro h
        exact huS (h.1 u (by simp)).1
      by_cases hZ : common Z {u, v}
      · have hQ : common Q {u, v} := hY_iff.mpr hZ
        have hA : (∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v} := hA_iff.mpr hZ
        rw [ite_one_zero_true hQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huS h.1), ite_one_zero_false (fun h => hvS h.1),
          ite_one_zero_true hA, ite_one_zero_false hF_false]
      · have hQ : ¬ common Q {u, v} := fun h => hZ (hY_iff.mp h)
        have hA : ¬ ((∀ w ∈ ({u, v} : Finset V), w ∉ S) ∧ common Z {u, v}) :=
          fun h => hZ (hA_iff.mp h)
        rw [ite_one_zero_false hQ, ite_one_zero_false hD_false,
          ite_one_zero_false (fun h => huS h.1), ite_one_zero_false (fun h => hvS h.1),
          ite_one_zero_false hA, ite_one_zero_false hF_false]
  have hsum_eq :
      (∑ e ∈ P, indY e) + (∑ e ∈ P, indD e) =
        (∑ e ∈ P, (e.filter (fun u => u ∈ S ∧ p e ∈ R u)).card) +
        (∑ e ∈ P, indA e) + (∑ e ∈ P, indF e) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpointwise
  omega
