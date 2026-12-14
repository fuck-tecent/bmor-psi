import Mathlib

theorem Conjectures.FiveFlow.IntegerModularEquivalence : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let ZI : (E → V) → (E → V) → (E → ℤ) → V → ℤ := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let BI : (E → V) → (E → V) → (E → K) → V → K := fun t h f x => ∑ e, ((if t e = x then f e else 0) - (if h e = x then f e else 0))
    let IntGood : (E → V) → (E → V) → (E → ℤ) → Prop := fun t h f => (∀ e, 1 ≤ |f e| ∧ |f e| ≤ 4) ∧ ∀ v, ZI t h f v = 0
    let Circ : (E → V) → (E → V) → (E → K) → Prop := fun t h f => ∀ v, BI t h f v = 0
    let Full : (E → V) → (E → V) → Prop := fun t h => ∃ f, Circ t h f ∧ ∀ e, f e ≠ 0
    ((∃ r, IntGood t h r) ↔ Full t h)) := by
  classical
  intro V E _ _ _ _ t h K ZI BI IntGood Circ Full
  have red (r : E → ℤ) (v : V) :
      BI t h (fun e => (r e : K)) v = ((ZI t h r v : ℤ) : K) := by
    simp only [BI, ZI, Int.cast_sum, Int.cast_sub, apply_ite Int.cast, Int.cast_zero]
  constructor
  · rintro ⟨r, hr, hz⟩
    refine ⟨fun e => (r e : K), ?_, ?_⟩
    · intro v
      rw [red, hz, Int.cast_zero]
    · intro e he
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (r e) 5).mp he
      obtain ⟨lo, hi⟩ := hr e
      by_cases hp : 0 ≤ r e
      · rw [abs_of_nonneg hp] at lo hi
        omega
      · rw [abs_of_neg (lt_of_not_ge hp)] at lo hi
        omega
  rintro ⟨f, hf, hn⟩
  let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
  let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
  let Path : (E → Prop) → (E → Prop) → V → V → (E → ℤ) → Prop := fun p q x y w => (∀ e, w e = 0 ∨ (w e = 1 ∧ p e) ∨ (w e = -1 ∧ q e)) ∧ ∀ v, ZI t h w v = (if x = v then 1 else 0) - (if y = v then 1 else 0)
  have push (w : E → ℤ) (d : E) (s : ℤ) (v : V) :
      ZI t h (fun e => w e + if e = d then s else 0) v =
      ZI t h w v + ((if t d = v then s else 0) - (if h d = v then s else 0)) := by
    let F (e : E) (u : ℤ) := (if t e = v then u else 0) - (if h e = v then u else 0)
    calc
      _ = ∑ e, (F e (w e) + if e = d then F e s else 0) := by
        refine Finset.sum_congr rfl ?_
        intro e _
        by_cases he : e = d
        · subst e
          by_cases ht : t d = v <;> by_cases hh : h d = v <;> simp [F, ht, hh]
          ring
        · simp [F, he]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have path (p q : E → Prop) (x y : V) (hr : Reach p q x y) :
      ∃ w, Path p q x y w ∧ ∀ e, w e ≠ 0 → t e ≠ h e := by
    let Good (S : Finset V) := ∀ v ∈ S, ∃ w, Path p q x v w ∧
      ∀ e, w e ≠ 0 → t e ∈ S ∧ h e ∈ S ∧ t e ≠ h e
    have grow (v : V) (hv : Reach p q x v) : ∃ S, Good S ∧ v ∈ S := by
      induction hv with
      | refl =>
        refine ⟨{x}, ?_, Finset.mem_singleton_self _⟩
        intro u hu
        have hux := Finset.mem_singleton.mp hu
        subst u
        refine ⟨fun _ => 0, ⟨fun _ => Or.inl rfl, ?_⟩, ?_⟩
        · intro v
          simp [ZI]
        · simp
      | @tail u v _ huv ih =>
        obtain ⟨S, hg, hu⟩ := ih
        by_cases hv : v ∈ S
        · exact ⟨S, hg, hv⟩
        refine ⟨insert v S, ?_, Finset.mem_insert_self _ _⟩
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · obtain ⟨w, ⟨hw, hc⟩, hs⟩ := hg u hu
          obtain ⟨d, hd⟩ := huv
          have hsp : ∃ s : ℤ, (s = 1 ∧ p d ∧ t d = u ∧ h d = a) ∨
              (s = -1 ∧ q d ∧ h d = u ∧ t d = a) := by
            rcases hd with hd | hd
            · exact ⟨1, Or.inl ⟨rfl, hd⟩⟩
            · exact ⟨-1, Or.inr ⟨rfl, hd⟩⟩
          obtain ⟨s, hs'⟩ := hsp
          have hwd : w d = 0 := by
            by_contra hn
            obtain ⟨hm, hn', _⟩ := hs d hn
            rcases hs' with ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
            · exact hv (he ▸ hn')
            · exact hv (he ▸ hm)
          refine ⟨fun e => w e + if e = d then s else 0, ⟨?_, ?_⟩, ?_⟩
          · intro e
            by_cases he : e = d
            · subst e
              simp only [ite_true, hwd, zero_add]
              rcases hs' with ⟨hs1, h1, _, _⟩ | ⟨hs1, h1, _, _⟩
              · exact Or.inr (Or.inl ⟨hs1, h1⟩)
              · exact Or.inr (Or.inr ⟨hs1, h1⟩)
            · simpa [he] using hw e
          · intro j
            rw [push, hc]
            rcases hs' with ⟨rfl, _, h1, h2⟩ | ⟨rfl, _, h1, h2⟩
            · rw [h1, h2]
              ring
            · rw [h1, h2]
              split_ifs <;> ring
          · intro e he
            by_cases he' : e = d
            · subst e
              have hua : u ≠ a := fun eq => hv (eq ▸ hu)
              rcases hs' with ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, hua⟩
              · rw [h1, h2]
                exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hua.symm⟩
            · obtain ⟨ht, hh, hne⟩ := hs e (by simpa [he'] using he)
              exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
        · obtain ⟨w, hw, hs⟩ := hg a ha
          refine ⟨w, hw, ?_⟩
          intro e he
          obtain ⟨ht, hh, hne⟩ := hs e he
          exact ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_of_mem hh, hne⟩
    obtain ⟨S, hg, hy⟩ := grow y hr
    obtain ⟨w, hw, hs⟩ := hg y hy
    exact ⟨w, hw, fun e he => (hs e he).2.2⟩
  have cut (r : E → ℤ) (S : Finset V) :
      (∑ v ∈ S, ZI t h r v) = ∑ e, ((if t e ∈ S then r e else 0)
        - (if h e ∈ S then r e else 0)) := by
    unfold ZI
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  have cutneg (r : E → ℤ) (p q : E → Prop) (x : V)
      (hp : ∀ e, 0 < r e → p e) (hq : ∀ e, r e < 0 → q e) :
      (∑ v ∈ Finset.univ.filter (Reach p q x), ZI t h r v) ≤ 0 := by
    let S := Finset.univ.filter (Reach p q x)
    rw [cut]
    apply Finset.sum_nonpos
    intro e _
    change (if t e ∈ S then r e else 0) - (if h e ∈ S then r e else 0) ≤ 0
    by_cases h1 : t e ∈ S <;> by_cases h2 : h e ∈ S
    · simp [h1, h2]
    · simp only [h1, h2, ite_true, ite_false, sub_zero]
      by_contra! he
      have ht : Reach p q x (t e) := (Finset.mem_filter.mp h1).2
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail ht ⟨e, Or.inl ⟨hp e he, rfl, rfl⟩⟩⟩)
    · simp only [h1, h2, ite_true, ite_false, zero_sub, neg_nonpos]
      by_contra! he
      have hh : Reach p q x (h e) := (Finset.mem_filter.mp h2).2
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Relation.ReflTransGen.tail hh ⟨e, Or.inr ⟨hq e he, rfl, rfl⟩⟩⟩)
    · simp [h1, h2]
  let Good (r : E → ℤ) := ∀ e, (1 ≤ |r e| ∧ |r e| ≤ 4) ∧ (r e : K) = f e
  let Cost (r : E → ℤ) := ∑ v, (ZI t h r v).toNat
  have exists_good : ∃ n : ℕ, ∃ r, Good r ∧ Cost r = n := by
    let r (e : E) : ℤ := ((f e).val : ℤ)
    refine ⟨Cost r, r, ?_, rfl⟩
    intro e
    have hu : (f e).val < 5 := (f e).val_lt
    have hl : 0 < (f e).val := ZMod.val_pos.mpr (hn e)
    refine ⟨?_, ?_⟩
    · unfold r
      rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ ↑(f e).val)]
      omega
    · unfold r
      rw [Int.cast_natCast]
      exact ZMod.natCast_zmod_val (f e)
  obtain ⟨r, hr, he⟩ := Nat.find_spec exists_good
  have hd (v : V) : (5 : ℤ) ∣ ZI t h r v := by
    have hred : (fun e => (r e : K)) = f := funext fun e => (hr e).2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp
    rw [← red, hred]
    exact hf v
  have le (x : V) : ZI t h r x ≤ 0 := by
    by_contra! hx
    let p (e : E) := 0 < r e
    let q (e : E) := r e < 0
    let S := Finset.univ.filter (Reach p q x)
    have hs : (∑ v ∈ S, ZI t h r v) ≤ 0 :=
      cutneg r p q x (fun _ a => a) (fun _ a => a)
    have hxs : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have hex : ∃ y ∈ S, ZI t h r y < 0 := by
      by_contra! h
      exact hs.not_gt (Finset.sum_pos' h ⟨x, hxs, hx⟩)
    obtain ⟨y, hy, hneg⟩ := hex
    have hxy : x ≠ y := fun e => hx.not_ge ((e.symm ▸ hneg).le)
    obtain ⟨w, ⟨hw, hwc⟩, _⟩ := path p q x y (Finset.mem_filter.mp hy).2
    let z (e : E) := r e - 5 * w e
    have hz : Good z := by
      intro e
      obtain ⟨⟨lo, hi⟩, hmod⟩ := hr e
      refine ⟨?_, ?_⟩
      · unfold z
        rcases hw e with he | ⟨he, hp⟩ | ⟨he, hq⟩
        · simpa [he] using And.intro lo hi
        · change 0 < r e at hp
          rw [abs_of_pos hp] at hi
          rw [abs_of_neg (by omega : r e - 5 * w e < 0)]
          omega
        · change r e < 0 at hq
          rw [abs_of_neg hq] at hi
          rw [abs_of_pos (by omega : 0 < r e - 5 * w e)]
          omega
      · have h5 : (5 : ZMod 5) = 0 := by decide
        simp only [z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, h5, zero_mul, sub_zero, hmod]
    have hchg (v : V) : ZI t h z v = ZI t h r v - 5 * ZI t h w v := by
      unfold ZI
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro e _
      by_cases ht : t e = v <;> by_cases hh : h e = v <;> simp [z, ht, hh]
      ring
    have hdec : Cost z < Cost r := by
      have hn5 := hd y
      have hp5 := hd x
      apply Finset.sum_lt_sum
      · intro v _
        rw [hchg, hwc]
        by_cases e1 : x = v
        · subst v
          simp only [ite_true, ite_eq_right (Ne.symm hxy)]
          omega
        by_cases e2 : y = v
        · subst v
          simp only [ite_true, ite_eq_right e1]
          omega
        simp [e1, e2]
      · refine ⟨x, Finset.mem_univ _, ?_⟩
        rw [hchg, hwc]
        simp only [ite_true, ite_eq_right (Ne.symm hxy)]
        omega
    exact hdec.not_ge (he.symm ▸ Nat.find_min' exists_good ⟨z, hz, rfl⟩)
  refine ⟨r, fun e => (hr e).1, ?_⟩
  have ht : (∑ v, ZI t h r v) = 0 := by
    simpa using cut r Finset.univ
  intro v
  exact (Finset.sum_eq_zero_iff_of_nonpos (fun v _ => le v)).mp ht v (Finset.mem_univ _)
