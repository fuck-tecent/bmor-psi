import Mathlib.Combinatorics.Hall.Basic

def dilworthWalk {α : Type*} (next : α → Option α) : ℕ → α → Option α
  | 0, x => some x
  | d + 1, x =>
    match next x with
    | none => none
    | some y => dilworthWalk next d y

def dilworthFinish {α : Type*} (next : α → Option α) : ℕ → α → α
  | 0, x => x
  | fuel + 1, x =>
    match next x with
    | none => x
    | some y => dilworthFinish next fuel y

theorem Conjectures.Goldbach.Dilworth1950PosetChainDecomposition : (letI := Classical.propDecidable;
∀ (n k : ℕ) (le : Fin n → Fin n → Prop),
  (∀ x, le x x) →
  (∀ x y, le x y → le y x → x = y) →
  (∀ x y z, le x y → le y z → le x z) →
  (∀ A : Finset (Fin n), (∀ x ∈ A, ∀ y ∈ A, le x y → x = y) → A.card ≤ k) →
  ∃ f : Fin n → Fin k,
    ∀ x y : Fin n, f x = f y → (le x y ∨ le y x)) := by
  intro n k le hrefl hanti htrans hwidth
  letI : DecidableRel le := fun _ _ => Classical.propDecidable _
  let lt : Fin n → Fin n → Prop := fun x y => le x y ∧ x ≠ y
  letI : DecidableRel lt := fun _ _ => Classical.propDecidable _
  let N : Fin n → Finset (Fin n) := fun x => Finset.univ.filter (fun y => lt x y)
  have hN_mem : ∀ x y, y ∈ N x ↔ lt x y := by
    intro x y
    simp [N]
  let HallSet := fun U : Finset (Fin n) => U.biUnion N
  have hdef : ∀ U : Finset (Fin n), U.card ≤ (HallSet U).card + k := by
    intro U
    let B := HallSet U
    let A := U \ B
    have hA : ∀ x ∈ A, ∀ y ∈ A, le x y → x = y := by
      intro x hx y hy hxy
      by_contra hne
      have hltxy : lt x y := ⟨hxy, hne⟩
      have hyN : y ∈ N x := (hN_mem x y).2 hltxy
      have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
      have hyB : y ∈ B := Finset.mem_biUnion.2 ⟨x, hxU, hyN⟩
      exact (Finset.mem_sdiff.mp hy).2 hyB
    have hAk : A.card ≤ k := hwidth A hA
    have hcardU : A.card + (U ∩ B).card = U.card :=
      Finset.card_sdiff_add_card_inter U B
    have hinter : (U ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    have hBeq : B = HallSet U := rfl
    rw [hBeq] at hcardU hinter
    omega
  let Right := Fin n ⊕ Fin k
  let T : Fin n → Finset Right := fun x =>
    (N x).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr
  have hT_card : ∀ U : Finset (Fin n), U.Nonempty →
      (U.biUnion T).card = (HallSet U).card + k := by
    intro U hU
    have hbi : U.biUnion T =
        (HallSet U).image Sum.inl ∪ (Finset.univ : Finset (Fin k)).image Sum.inr := by
      ext r
      simp only [T, HallSet, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, (⟨y, hy, rfl⟩ | ⟨j, rfl⟩)⟩
        · exact Or.inl ⟨y, ⟨x, hx, hy⟩, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨y, ⟨x, hx, hy⟩, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨x, hx, Or.inl ⟨y, hy, rfl⟩⟩
        · obtain ⟨x, hx⟩ := hU
          exact ⟨x, hx, Or.inr ⟨j, rfl⟩⟩
    have hdisj : Disjoint ((HallSet U).image Sum.inl)
        ((Finset.univ : Finset (Fin k)).image Sum.inr) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hr1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr2
      exact Sum.inl_ne_inr (hy.trans hj.symm)
    rw [hbi, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective,
      Finset.card_univ, Fintype.card_fin]
  have hHallAll : ∀ U : Finset (Fin n), U.card ≤ (U.biUnion T).card := by
    intro U
    by_cases hU : U.Nonempty
    · rw [hT_card U hU]
      exact hdef U
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.1 hU
      simp [hU0]
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective T).mp hHallAll
  let next : Fin n → Option (Fin n) := fun x =>
    match g x with
    | Sum.inl y => some y
    | Sum.inr _ => none
  have hnext_eq : ∀ x z, next x = some z ↔ g x = Sum.inl z := by
    intro x z
    cases hgx : g x with
    | inl y =>
      have hn : next x = some y := by simp [next, hgx]
      constructor
      · intro h
        rw [hn] at h
        have hyz : y = z := Option.some.inj h
        exact congrArg Sum.inl hyz
      · intro h
        have hyz : y = z := Sum.inl.inj h
        rw [hn, hyz]
    | inr j =>
      have hn : next x = none := by simp [next, hgx]
      constructor
      · intro h
        rw [hn] at h
        contradiction
      · intro h
        cases h
  have hnext_rel : ∀ x y, next x = some y → lt x y := by
    intro x y hxy
    have hgx : g x = Sum.inl y := (hnext_eq x y).mp hxy
    have hm := hg_mem x
    rw [hgx] at hm
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hm
    rcases hm with (⟨z, hz, heq⟩ | ⟨j, heq⟩)
    · have hzy : z = y := Sum.inl.inj heq
      rw [hzy] at hz
      exact (hN_mem x y).mp hz
    · exact False.elim (Sum.inr_ne_inl heq)
  have hnext_inj : ∀ x y z, next x = some z → next y = some z → x = y := by
    intro x y z hx hy
    have hgx := (hnext_eq x z).mp hx
    have hgy := (hnext_eq y z).mp hy
    exact hg_inj (hgx.trans hgy.symm)
  let R : Finset (Fin n) := Finset.univ.filter (fun r => next r = none)
  have hR_mem : ∀ r, r ∈ R ↔ next r = none := by
    intro r
    simp [R]
  have hdummy_ex : ∀ r, next r = none → ∃ j : Fin k, g r = Sum.inr j := by
    intro r hr
    cases hgr : g r with
    | inl y =>
      have hnext : next r = some y := by simp [next, hgr]
      rw [hnext] at hr
      exact False.elim (Option.some_ne_none y hr)
    | inr j => exact ⟨j, rfl⟩
  let J : {r : Fin n // r ∈ R} → Fin k := fun r =>
    Classical.choose (hdummy_ex r.val ((hR_mem r.val).mp r.property))
  have hJ_spec : ∀ r : {r : Fin n // r ∈ R}, g r.val = Sum.inr (J r) := by
    intro r
    exact Classical.choose_spec (hdummy_ex r.val ((hR_mem r.val).mp r.property))
  have hJ_inj : Function.Injective J := by
    intro r s hrs
    have hgr := hJ_spec r
    have hgs := hJ_spec s
    have hg : g r.val = g s.val := by rw [hgr, hgs, hrs]
    exact Subtype.ext (hg_inj hg)
  have hRcard : R.card ≤ k := by
    have hc := Fintype.card_le_of_injective J hJ_inj
    rwa [Fintype.card_coe, Fintype.card_fin] at hc
  let D : Fin n → Finset (Fin n) := fun x => Finset.univ.filter (fun z => le z x)
  let mu : Fin n → ℕ := fun x => (D x).card
  have hmu_le : ∀ x, mu x ≤ n := by
    intro x
    have hc := Finset.card_le_univ (D x)
    rwa [Fintype.card_fin] at hc
  have hmu_lt : ∀ x y, lt x y → mu x < mu y := by
    intro x y hxy
    have hsub : D x ⊆ D y := by
      intro z hz
      have hzx : le z x := by simpa [D] using hz
      have hzy : le z y := htrans z x y hzx hxy.1
      simpa [D] using hzy
    have hyD : y ∈ D y := by simp [D, hrefl y]
    have hyNotD : y ∉ D x := by
      intro h
      have hyx : le y x := by simpa [D] using h
      exact hxy.2 (hanti x y hxy.1 hyx)
    have hne : D x ≠ D y := by
      intro heq
      have hyx : y ∈ D x := by rw [heq]; exact hyD
      exact hyNotD hyx
    have hss : D x ⊂ D y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    exact Finset.card_lt_card hss
  let q : Fin n → ℕ := fun x => n - mu x
  have hq_step : ∀ x y, next x = some y → q y < q x := by
    intro x y h
    have hm := hmu_lt x y (hnext_rel x y h)
    have hx := hmu_le x
    have hy := hmu_le y
    show n - mu y < n - mu x
    omega
  let root : Fin n → Fin n := fun x => dilworthFinish next n x
  have hfinish_none : ∀ fuel x, q x ≤ fuel → next (dilworthFinish next fuel x) = none := by
    intro fuel
    induction fuel with
    | zero =>
      intro x hq
      cases hx : next x with
      | none => simp [dilworthFinish, hx]
      | some y =>
        have hlt := hq_step x y hx
        omega
    | succ fuel ih =>
      intro x hq
      cases hx : next x with
      | none => simp [dilworthFinish, hx]
      | some y =>
        have hlt := hq_step x y hx
        have hqy : q y ≤ fuel := by omega
        simpa [dilworthFinish, hx] using ih y hqy
  have hroot_none : ∀ x, next (root x) = none := by
    intro x
    have hq : q x ≤ n := by show n - mu x ≤ n; omega
    exact hfinish_none n x hq
  have hroot_mem : ∀ x, root x ∈ R := fun x => (hR_mem (root x)).mpr (hroot_none x)
  have hfinish_le : ∀ fuel x, le x (dilworthFinish next fuel x) := by
    intro fuel
    induction fuel with
    | zero => intro x; exact hrefl x
    | succ fuel ih =>
      intro x
      cases hx : next x with
      | none =>
        simpa [dilworthFinish, hx] using hrefl x
      | some y =>
        have hxy : le x y := (hnext_rel x y hx).1
        have hy : le y (dilworthFinish next fuel y) := ih y
        simpa [dilworthFinish, hx] using htrans x y _ hxy hy
  have hwalk_le : ∀ d x z, dilworthWalk next d x = some z → le x z := by
    intro d
    induction d with
    | zero =>
      intro x z h
      injection h with hz
      subst z
      exact hrefl x
    | succ d ih =>
      intro x z h
      cases hx : next x with
      | none => simp [dilworthWalk, hx] at h
      | some y =>
        simp [dilworthWalk, hx] at h
        exact htrans x y z (hnext_rel x y hx).1 (ih y z h)
  have hwalk_unique : ∀ d x y z,
      dilworthWalk next d x = some z →
      dilworthWalk next d y = some z → x = y := by
    intro d
    induction d with
    | zero =>
      intro x y z hx hy
      injection hx with hx
      injection hy with hy
      exact hx.trans hy.symm
    | succ d ih =>
      intro x y z hx hy
      cases hnx : next x with
      | none => simp [dilworthWalk, hnx] at hx
      | some x1 =>
        cases hny : next y with
        | none => simp [dilworthWalk, hny] at hy
        | some y1 =>
          simp [dilworthWalk, hnx] at hx
          simp [dilworthWalk, hny] at hy
          have hxy1 : x1 = y1 := ih x1 y1 z hx hy
          subst hxy1
          exact hnext_inj x y x1 hnx hny
  have hwalk_split : ∀ a b x z,
      dilworthWalk next (a + b) x = some z →
      ∃ w, dilworthWalk next b x = some w ∧ dilworthWalk next a w = some z := by
    intro a b
    induction b with
    | zero =>
      intro x z h
      exact ⟨x, rfl, h⟩
    | succ b ih =>
      intro x z h
      have hsum : a + (b + 1) = (a + b) + 1 := by omega
      rw [hsum] at h
      cases hnx : next x with
      | none => simp [dilworthWalk, hnx] at h
      | some y =>
        simp [dilworthWalk, hnx] at h
        obtain ⟨w, hw1, hw2⟩ := ih y z h
        refine ⟨w, ?_, hw2⟩
        simp [dilworthWalk, hnx, hw1]
  have hfinish_walk : ∀ fuel x, ∃ d ≤ fuel,
      dilworthWalk next d x = some (dilworthFinish next fuel x) := by
    intro fuel
    induction fuel with
    | zero =>
      intro x
      exact ⟨0, Nat.zero_le _, rfl⟩
    | succ fuel ih =>
      intro x
      cases hx : next x with
      | none =>
        refine ⟨0, Nat.zero_le _, ?_⟩
        simp [dilworthFinish, dilworthWalk, hx]
      | some y =>
        obtain ⟨d, hd, hwalk⟩ := ih y
        refine ⟨d + 1, Nat.succ_le_succ hd, ?_⟩
        simp [dilworthFinish, dilworthWalk, hx, hwalk]
  have hroot_cmp : ∀ x y, root x = root y → le x y ∨ le y x := by
    intro x y hr
    obtain ⟨dx, _, hdx⟩ := hfinish_walk n x
    obtain ⟨dy, _, hdy⟩ := hfinish_walk n y
    by_cases hxy : dx ≤ dy
    · have hdxr : dilworthWalk next dx x = some (root y) := by rw [←hr]; exact hdx
      let b := dy - dx
      have hdyadd : dy = dx + b := by omega
      have hdy' : dilworthWalk next (dx + b) y = some (root y) := by
        rw [←hdyadd]; exact hdy
      obtain ⟨z, hz1, hz2⟩ := hwalk_split dx b y (root y) hdy'
      have hzx : z = x := hwalk_unique dx z x (root y) hz2 hdxr
      subst z
      exact Or.inr (hwalk_le b y x hz1)
    · have hyx : dy ≤ dx := by omega
      have hdyr : dilworthWalk next dy y = some (root x) := by rw [hr]; exact hdy
      let b := dx - dy
      have hdxadd : dx = dy + b := by omega
      have hdx' : dilworthWalk next (dy + b) x = some (root x) := by
        rw [←hdxadd]; exact hdx
      obtain ⟨z, hz1, hz2⟩ := hwalk_split dy b x (root x) hdx'
      have hzy : z = y := hwalk_unique dy z y (root x) hz2 hdyr
      subst z
      exact Or.inl (hwalk_le b x y hz1)
  let f : Fin n → Fin k := fun x => J ⟨root x, hroot_mem x⟩
  refine ⟨f, ?_⟩
  intro x y hf
  have hsub : (⟨root x, hroot_mem x⟩ : {r : Fin n // r ∈ R}) =
      ⟨root y, hroot_mem y⟩ := hJ_inj hf
  have hr : root x = root y := congrArg Subtype.val hsub
  exact hroot_cmp x y hr
