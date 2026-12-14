import Mathlib

theorem Conjectures.GoldbachOther.PeriodProduct : (by
  classical
  exact ∀ (n : ℕ) (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q ∧ Odd q) →
    let ρ : ℕ → ℕ := fun q => ((Finset.range q).filter (fun a => Nat.ModEq q n (2 * a ^ 2))).card
    let W : ℕ := ∏ q ∈ S, q
    let U : ℕ := ∏ q ∈ S, (q - ρ q)
    ((Finset.range W).filter (fun a => ∀ q ∈ S, ¬ Nat.ModEq q n (2 * a ^ 2))).card = U) := by
  classical
  intro n S good
  let bad (q a : ℕ) := Nat.ModEq q n (2*a^2)
  let survivors (U : Finset ℕ) :=
    (Finset.range (∏ r ∈ U, r)).filter (fun a => ∀ r ∈ U, ¬bad r a)
  let blocked (p : ℕ) := ((Finset.range p).filter (bad p)).card
  have move {p a b : ℕ} (eq : Nat.ModEq p a b) (safe : ¬bad p a) : ¬bad p b :=
    fun hit => safe (Nat.ModEq.trans hit ((eq.symm.pow 2).mul_left 2))
  change (survivors S).card = ∏ q ∈ S, (q-blocked q)
  induction S using Finset.induction_on with
  | empty => simp [survivors]
  | @insert p U fresh ih =>
    have pp := (good p (Finset.mem_insert_self _ _)).1
    have old : ∀ q ∈ U, Nat.Prime q ∧ Odd q :=
      fun q hq => good q (Finset.mem_insert_of_mem hq)
    let W := ∏ q ∈ U, q
    have wp : 0 < W := Finset.prod_pos (fun q hq => (old q hq).1.pos)
    have co : Nat.Coprime p W := Nat.Coprime.prod_right (fun q hq =>
      (Nat.coprime_primes pp (old q hq).1).mpr (fun eq => fresh (eq.symm ▸ hq)))
    let T := (Finset.range p).filter fun a => ¬bad p a
    have size : T.card = p - blocked p := by
      have split : blocked p + T.card = p := by
        simpa only [Finset.card_range] using
          Finset.card_filter_add_card_filter_not (s := Finset.range p) (bad p)
      omega
    have rangeW : ∏ q ∈ insert p U, q = p*W := Finset.prod_insert fresh
    have count : (survivors (insert p U)).card = (T ×ˢ survivors U).card := by
      refine Finset.card_bij (fun a _ => (Nat.mod a p,Nat.mod a W)) ?_ ?_ ?_
      · intro a ha
        have free := (Finset.mem_filter.mp ha).2
        apply Finset.mem_product.mpr
        constructor
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ pp.pos),
            move (Nat.mod_modEq a p).symm (free p (Finset.mem_insert_self _ _))⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ wp),?_⟩
          intro q hq
          have dv : q ∣ W := Finset.dvd_prod_of_mem id hq
          exact move (Nat.ModEq.of_dvd dv (Nat.mod_modEq a W).symm)
            (free q (Finset.mem_insert_of_mem hq))
      · intro a ha b hb eq
        have la := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        have lb := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        rw [rangeW] at la lb
        have hp : Nat.ModEq p a b := congrArg Prod.fst eq
        have hw : Nat.ModEq W a b := congrArg Prod.snd eq
        have ca := Nat.chineseRemainder_modEq_unique co hp hw
        have cb := Nat.chineseRemainder_modEq_unique co (Nat.ModEq.refl b) (Nat.ModEq.refl b)
        exact (ca.trans cb.symm).eq_of_lt_of_lt la lb
      · rintro ⟨a,b⟩ hab
        obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
        obtain ⟨al,af⟩ := Finset.mem_filter.mp ha
        obtain ⟨bl,bf⟩ := Finset.mem_filter.mp hb
        let c := Nat.chineseRemainder co a b
        have ca : Nat.ModEq p c.val a := c.property.1
        have cb : Nat.ModEq W c.val b := c.property.2
        refine ⟨c.val,Finset.mem_filter.mpr ⟨?_,?_⟩,Prod.ext ?_ ?_⟩
        · rw [Finset.mem_range,rangeW]
          exact Nat.chineseRemainder_lt_mul co a b pp.ne_zero wp.ne'
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl|hu
          · exact move ca.symm af
          · have dv : q ∣ W := Finset.dvd_prod_of_mem id hu
            exact move (Nat.ModEq.of_dvd dv cb.symm) (bf q hu)
        · exact ((Nat.mod_modEq c.val p).trans ca).eq_of_lt_of_lt
            (Nat.mod_lt _ pp.pos) (Finset.mem_range.mp al)
        · exact ((Nat.mod_modEq c.val W).trans cb).eq_of_lt_of_lt
            (Nat.mod_lt _ wp) (Finset.mem_range.mp bl)
    rw [count,Finset.card_product,size,ih old,Finset.prod_insert fresh]
