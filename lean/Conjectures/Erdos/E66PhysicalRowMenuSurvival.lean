import Mathlib

open Finset

private theorem rowIndep {m : ℕ} (q : Fin m → ℕ) (I : Finset (Fin m))
    (A B : Finset ((i : Fin m) → ZMod (q i + 1)))
    (ha : ∀ t u : ((i : Fin m) → ZMod (q i + 1)), (∀ i ∈ I, t i = u i) → t ∈ A → u ∈ A)
    (hb : ∀ t u : ((i : Fin m) → ZMod (q i + 1)), (∀ i ∉ I, t i = u i) → t ∈ B → u ∈ B) :
    (A ∩ B).card * (∏ i, (q i + 1)) ≤ A.card * B.card := by
  classical
  let X := (i : Fin m) → ZMod (q i + 1)
  let switch : X × X → X × X := fun p =>
    (fun i => if i ∈ I then p.1 i else p.2 i,
     fun i => if i ∈ I then p.2 i else p.1 i)
  have inv : Function.Involutive switch := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ I <;> simp [switch,hi]
  have hc : (univ : Finset X).card = ∏ i, (q i + 1) := by
    simp [X,Fintype.card_pi,ZMod.card]
  rw [← hc, ← card_product, ← card_product]
  refine card_le_card_of_injOn switch ?_ inv.injective.injOn
  intro p hp
  obtain ⟨hA,hB⟩ := mem_inter.mp (mem_product.mp hp).1
  exact mem_product.mpr ⟨ha p.1 _ (fun i hi => by simp [switch,hi]) hA,
    hb p.1 _ (fun i hi => by simp [switch,hi]) hB⟩

open Finset

private theorem rowMenu {m : ℕ} (q : Fin m → ℕ) (keep : Fin m → ℕ)
    (menu : (i : Fin m) → ((j : Fin m) → ZMod (q j + 1)) → Finset (ZMod (q i + 1))) :
    let Phase := (i : Fin m) → ZMod (q i + 1)
    (∀ i (t u : Phase), (∀ j, j < i → t j = u j) → menu i t = menu i u) →
    (∀ i (t : Phase), (∀ j, j < i → t j ∈ menu j t) → keep i ≤ (menu i t).card) →
    (∏ i, keep i) ≤ ((Finset.univ : Finset Phase).filter (fun t => ∀ i, t i ∈ menu i t)).card := by
  classical
  intro Phase hmenu hkeep
  let A := fun n : ℕ => (Finset.univ : Finset Phase).filter (fun t =>
    (∀ j : Fin m, j.val < n → t j ∈ menu j t) ∧ (∀ j : Fin m, n ≤ j.val → t j = 0))
  let I := fun n : ℕ => (Finset.univ : Finset (Fin m)).filter (fun j => j.val < n)
  have extend (i : Fin m) : (A i.val).card * keep i ≤ (A (i.val + 1)).card := by
    let B := (A i.val).sigma (fun t => menu i t)
    have hB : (A i.val).card * keep i ≤ B.card := by
      unfold B
      rw [Finset.card_sigma]
      simpa only [Finset.sum_const, smul_eq_mul] using
        (Finset.sum_le_sum (s := A i.val) (f := fun _ => keep i)
          (g := fun t => (menu i t).card)
          (fun t ht => hkeep i t (fun j hj => (Finset.mem_filter.mp ht).2.1 j hj)))
    let f : (Σ _ : Phase, ZMod (q i + 1)) → Phase :=
      fun v => Function.update v.1 i v.2
    apply hB.trans
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨t, a⟩ hv
      obtain ⟨ht, ha⟩ := Finset.mem_sigma.mp hv
      obtain ⟨hpast, htail⟩ := (Finset.mem_filter.mp ht).2
      change a ∈ menu i t at ha
      change Function.update t i a ∈ A (i.val + 1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro j hj
        have hji : j ≤ i := Nat.le_of_lt_succ hj
        have hsame : menu j (Function.update t i a) = menu j t := by
          apply hmenu
          intro k hk
          exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hk hji)) _ _
        rw [hsame]
        rcases lt_or_eq_of_le hji with hlt | rfl
        · rw [Function.update_of_ne (ne_of_lt hlt)]
          exact hpast j hlt
        · rw [Function.update_self]
          exact ha
      · intro j hj
        have hij : i < j := hj
        rw [Function.update_of_ne (ne_of_gt hij)]
        exact htail j (le_of_lt hij)
    · rintro ⟨t,a⟩ ht ⟨u,b⟩ hu he
      have ht₀ : t i = 0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp ht).1).2.2 i le_rfl
      have hu₀ : u i = 0 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hu).1).2.2 i le_rfl
      change Function.update t i a = Function.update u i b at he
      have hab : a = b := by simpa only [Function.update_self] using congrFun he i
      have htu : t = u := by
        funext j
        by_cases h : j = i
        · subst j
          exact ht₀.trans hu₀.symm
        · simpa only [Function.update_of_ne h] using congrFun he j
      rw [hab, htu]
  have bound (n : ℕ) (hn : n ≤ m) : (∏ j ∈ I n, keep j) ≤ (A n).card := by
    induction n with
    | zero =>
      have hI : I 0 = ∅ := by simp [I]
      rw [hI, Finset.prod_empty]
      exact Finset.card_pos.mpr ⟨fun _ => 0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun j hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => rfl⟩⟩
    | succ n ih =>
      let i : Fin m := ⟨n, hn⟩
      have hI : I (n + 1) = insert i (I n) := by
        ext j
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [← Fin.val_inj]
        change j.val < n + 1 ↔ j.val = n ∨ j.val < n
        omega
      have hi : i ∉ I n := by simp [I, i]
      rw [hI, Finset.prod_insert hi, mul_comm]
      exact (Nat.mul_le_mul_right _ (ih (Nat.le_of_succ_le hn))).trans (extend i)
  have hI : I m = Finset.univ := by
    ext i
    simp [I]
  have h := bound m le_rfl
  rw [hI] at h
  apply h.trans
  apply Finset.card_le_card
  intro t ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => (Finset.mem_filter.mp ht).2.1 j j.isLt⟩
set_option maxHeartbeats 3500000 in
theorem Conjectures.Erdos.E66PhysicalRowMenuSurvival : (by
  classical
  exact ∀ (m r : ℕ) (q : Fin m → ℕ) (P : Finset ℤ)
    (lo hi : Fin m → ℤ) (C : (i : Fin m) → Finset (ZMod (q i + 1)))
    (rows : Fin r → Finset ℤ) (cap x : Fin r → ℝ) (keep : Fin m → ℕ)
    (menu : (i : Fin m) → ((j : Fin m) → ZMod (q j + 1)) → Finset (ZMod (q i + 1))),
    let Phase := (i : Fin m) → ZMod (q i + 1)
    let total : ℕ := ∏ i : Fin m, (q i + 1)
    let minMenu : ℕ := ∏ i : Fin m, keep i
    let active := fun (e : Fin r) =>
      (Finset.univ : Finset (Fin m)).filter
        (fun i => ∃ n ∈ rows e, ∃ a ∈ P, lo i ≤ n - a ∧ n - a < hi i)
    let value := fun (t : Phase) (n : ℤ) =>
      ∑ i : Fin m, ∑ a ∈ P,
        if lo i ≤ n - a ∧ n - a < hi i then
          (if ((n - a : ℤ) : ZMod (q i + 1)) - t i ∈ C i then (1 : ℝ) else 0) -
            ((C i).card : ℝ) / ((q i : ℝ) + 1)
        else 0
    let bad := fun (e : Fin r) =>
      (Finset.univ : Finset Phase).filter (fun t => ∃ n ∈ rows e, cap e < |value t n|)
    let adjacent := fun (e : Fin r) =>
      (Finset.univ : Finset (Fin r)).filter
        (fun j => j ≠ e ∧ ¬ Disjoint (active j) (active e))
    (∀ i (t u : Phase), (∀ j, j < i → t j = u j) → menu i t = menu i u) →
    (∀ i (t : Phase), (∀ j, j < i → t j ∈ menu j t) → keep i ≤ (menu i t).card) →
    (∀ e, 0 ≤ x e ∧ x e < 1) →
    (∀ e, ((bad e).card : ℝ) ≤
      (total : ℝ) * x e * ∏ j ∈ adjacent e, (1 - x j)) →
    (total : ℝ) < (minMenu : ℝ) + (total : ℝ) * ∏ e : Fin r, (1 - x e) →
    ∃ t : Phase, (∀ i, t i ∈ menu i t) ∧ ∀ e, ∀ n ∈ rows e, |value t n| ≤ cap e) := by
  classical
  intro m r q P lo hi C rows cap x keep menu Phase total minMenu active value bad adj hmenu hk hx hb hsize
  let good := fun S : Finset (Fin r) => (univ : Finset Phase).filter (fun t => ∀ e ∈ S, t ∉ bad e)
  let g := fun S => ((good S).card : ℝ)
  let p := fun S : Finset (Fin r) => ∏ i ∈ S, (1 - x i)
  have pt (S) : 0 ≤ p S := prod_nonneg (fun i _ => sub_nonneg.mpr (hx i).2.le)
  have gn (S) : 0 ≤ g S := Nat.cast_nonneg _
  have cardT : (univ : Finset Phase).card = total := by
    simp [Phase,total,Fintype.card_pi,ZMod.card]
  have tpos : 0 < (total : ℝ) := by
    rw [← cardT]
    exact_mod_cast (card_pos.mpr (univ_nonempty : (univ : Finset Phase).Nonempty))
  have localize (e) (t u : Phase) (he : ∀ i ∈ active e, t i = u i) (ht : t ∈ bad e) :
      u ∈ bad e := by
    obtain ⟨n,hn,hv⟩ := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨mem_univ _,n,hn,?_⟩
    have eq : value t n = value u n := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro a ha
      by_cases h : lo i ≤ n - a ∧ n - a < hi i
      · rw [he _ (mem_filter.mpr ⟨mem_univ _,n,hn,a,ha,h⟩)]
      · simp [h]
    rwa [← eq]
  have chain (S : Finset (Fin r))
      (step : ∀ U : Finset (Fin r), U ⊂ S → ∀ i ∈ S, i ∉ U → g U * (1 - x i) ≤ g (insert i U))
      (D : Finset (Fin r)) (hd : D ⊆ S) : g D * p (S \ D) ≤ g S := by
    have aux (U : Finset (Fin r)) (hs : U ⊆ S \ D) : g D * p U ≤ g (U ∪ D) := by
      induction U using Finset.induction_on with
      | empty => simp [p]
      | @insert i U hi ih =>
        obtain ⟨his,hid⟩ := mem_sdiff.mp (hs (mem_insert_self ..))
        have us := (subset_insert i U).trans hs
        have hn : i ∉ U ∪ D := by simp [hi,hid]
        have ult : U ∪ D ⊂ S := ⟨union_subset (us.trans sdiff_subset) hd,fun h => hn (h his)⟩
        have hp : p (insert i U) = p U * (1 - x i) := by rw [show p _ = _ from prod_insert hi, mul_comm]
        rw [hp,← mul_assoc,insert_union]
        exact (mul_le_mul_of_nonneg_right (ih us) (sub_nonneg.mpr (hx i).2.le)).trans
          (step _ ult _ his hn)
    simpa [sdiff_union_of_subset hd] using aux (S \ D) (Subset.refl _)
  have step : ∀ S : Finset (Fin r), ∀ e, e ∉ S → g S * (1 - x e) ≤ g (insert e S) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro e he
      let D := S \ adj e
      have ds : D ⊆ S := sdiff_subset
      have hl := chain S (fun U hu i _ hi => ih U hu i hi) D ds
      have hp : p (adj e) ≤ p (S \ D) := by
        have ss : S \ D ⊆ adj e := by intro i; simp [D]
        exact prod_le_prod_of_subset_of_le_one₀ ss (fun i _ => sub_nonneg.mpr (hx i).2.le) (fun i _ _ => sub_le_self _ (hx i).1)
      have hi := rowIndep q (active e) (bad e) (good D) (localize e) (by
        intro t u eq ht
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        intro j hj hu
        obtain ⟨js,hn⟩ := mem_sdiff.mp hj
        have jne : j ≠ e := by rintro rfl; contradiction
        have dis : Disjoint (active j) (active e) := by
          by_contra h
          exact hn (mem_filter.mpr ⟨mem_univ _,jne,h⟩)
        exact (mem_filter.mp ht).2 j hj (localize j u t (fun i h => (eq i (disjoint_left.mp dis h)).symm) hu))
      have hi' : ((bad e ∩ good D).card : ℝ) * total ≤ (bad e).card * g D := by
        unfold total g
        exact_mod_cast hi
      have sub : good S ⊆ good (insert e S) ∪ (bad e ∩ good D) := by
        intro t ht
        have ht' := (mem_filter.mp ht).2
        by_cases h : t ∈ bad e
        · exact mem_union_right _ (mem_inter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,fun i h => ht' i (ds h)⟩⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simp [h]; exact ht'⟩)
      have hs : g S ≤ g (insert e S) + ((bad e ∩ good D).card : ℝ) := by
        unfold g
        exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
      have hbd : ((bad e ∩ good D).card : ℝ) ≤ g S * x e := by
        apply le_of_mul_le_mul_right _ tpos
        calc
          _ ≤ _ := hi'
          _ ≤ (total * x e * p (adj e)) * g D := mul_le_mul_of_nonneg_right (hb e) (gn _)
          _ = g D * p (adj e) * x e * total := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hp (gn _)).trans hl) (hx e).1) tpos.le
      linarith
  have loG := chain univ (fun U _ i _ hi => step U i hi) ∅ (empty_subset _)
  have hg0 : g ∅ = total := by simp [g,good,cardT]
  rw [hg0,sdiff_empty] at loG
  let A := (univ : Finset Phase).filter (fun t => ∀ i, t i ∈ menu i t)
  have ha : (minMenu : ℝ) ≤ A.card := by exact_mod_cast rowMenu q keep menu hmenu hk
  have hne : (A ∩ good univ).Nonempty := by
    by_contra h
    have dis : Disjoint A (good univ) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
    have hc : (A.card : ℝ) + g univ ≤ total := by
      unfold g
      exact_mod_cast (card_union_of_disjoint dis).symm.le.trans ((card_le_card (subset_univ _)).trans_eq cardT)
    unfold p at loG
    linarith
  obtain ⟨t,ht⟩ := hne
  obtain ⟨h₁,h₂⟩ := mem_inter.mp ht
  refine ⟨t,(mem_filter.mp h₁).2,?_⟩
  intro e n hn
  by_contra! h
  exact (mem_filter.mp h₂).2 e (mem_univ e) (mem_filter.mpr ⟨mem_univ _,n,hn,h⟩)
