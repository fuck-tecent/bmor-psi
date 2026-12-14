import Mathlib
open Finset

theorem Conjectures.Goldbach.FixedEvenRosserLowerFirstFailureProjection : (by
  classical
  exact ∀ (P : Finset ℕ) (D : ℝ) (u : ℕ → ℝ),
    1 < D → (∀ p ∈ P, p.Prime ∧ (p : ℝ)^2 ≤ D ∧ 0 ≤ u p ∧ u p ≤ 1) →
    let prod := fun S : Finset ℕ => ∏ p ∈ S, (p : ℝ)
    let prev := fun (S : Finset ℕ) (p : ℕ) => S.filter (fun q => p < q)
    let ok := fun S : Finset ℕ => ∀ p ∈ S,
      Odd (prev S p).card → prod (prev S p) * (p : ℝ)^3 < D
    let lo := fun S : Finset ℕ => (∏ p ∈ S, p).minFac
    let bad := fun S : Finset ℕ => 0 < S.card ∧ Even S.card ∧ ok (S.erase (lo S)) ∧
      D ≤ prod (S.erase (lo S)) * (lo S : ℝ)^3
    let W := fun S : Finset ℕ => ∏ p ∈ S, u p
    let V := fun B : Finset ℕ => ∏ p ∈ B, (1-u p)
    let Z := fun B : Finset ℕ => ∑ S ∈ B.powerset.filter ok, (-1 : ℝ)^S.card * W S
    (∀ S ∈ P.powerset, ok S → prod S < D) ∧
    (∀ B ∈ P.powerset,
      Z B = V B - (∑ S ∈ B.powerset.filter bad, W S * V (B.filter (fun q => q < lo S))) ∧
      Z P ≤ Z B * V (P \ B) ∧ Z B * V (P \ B) ≤ V P)) := by
  classical
  intro P D u hD hp prod prev ok lo bad W V Z
  have pm (p) (h : p ∈ P) := (hp p h).1
  have bottom (S : Finset ℕ) (hs : S ⊆ P) (hne : 0 < S.card) :
      lo S ∈ S ∧ ∀ q ∈ S, lo S ≤ q := by
    have leq (q) (hq : q ∈ S) : lo S ≤ q :=
      Nat.minFac_le_of_dvd (pm q (hs hq)).two_le (dvd_prod_of_mem (fun i => i) hq)
    obtain ⟨a,ha⟩ := card_pos.mp hne
    have hn : (∏ p ∈ S, p) ≠ 1 := by
      intro he
      have dv : a ∣ ∏ p ∈ S, p := dvd_prod_of_mem (fun i => i) ha
      rw [he] at dv
      exact (pm a (hs ha)).ne_one (Nat.eq_one_of_dvd_one dv)
    have hl : (lo S).Prime := Nat.minFac_prime hn
    obtain ⟨q,hq,dv⟩ := (hl.prime.dvd_finsetProd_iff (fun i => i)).mp (Nat.minFac_dvd (∏ p ∈ S, p))
    exact ⟨((Nat.prime_dvd_prime_iff_eq hl (pm q (hs hq))).mp dv).symm ▸ hq,leq⟩
  have notin (p : ℕ) (S : Finset ℕ) (lt : ∀ q ∈ S, p < q) : p ∉ S :=
    fun h => lt_irrefl _ (lt p h)
  have inslo (p : ℕ) (S : Finset ℕ) (sub : insert p S ⊆ P)
      (lt : ∀ q ∈ S, p < q) : lo (insert p S) = p := by
    obtain ⟨hm,hl⟩ := bottom _ sub (by simp)
    have e := hl p (mem_insert_self _ _)
    exact (mem_insert.mp hm).resolve_right (fun h => (lt _ h).not_ge e)
  have iok (p : ℕ) (S : Finset ℕ) (lt : ∀ q ∈ S, p < q) :
      ok (insert p S) ↔ ok S ∧ (Odd S.card → prod S * (p:ℝ)^3 < D) := by
    have eq : prev (insert p S) p = S := by
      ext x; simp only [prev,mem_filter,mem_insert]; grind
    have eq' (q) (hq : q ∈ S) : prev (insert p S) q = prev S q := by
      simp [prev,filter_insert,(lt q hq).not_gt]
    constructor
    · intro h
      exact ⟨fun q hq => by simpa only [eq' q hq] using h q (mem_insert_of_mem hq),
        by simpa only [eq] using h p (mem_insert_self _ _)⟩
    · rintro ⟨h,h'⟩ q hq
      rcases mem_insert.mp hq with rfl|hq
      · simpa only [eq] using h'
      · simpa only [eq' q hq] using h q hq
  have ibad (p : ℕ) (S : Finset ℕ) (sub : insert p S ⊆ P)
      (lt : ∀ q ∈ S, p < q) :
      bad (insert p S) ↔ Odd S.card ∧ ok S ∧ D ≤ prod S * (p:ℝ)^3 := by
    simp [bad,inslo p S sub lt,card_insert_of_notMem (notin p S lt),erase_insert (notin p S lt),
      Nat.even_add_one,Nat.not_even_iff_odd]
  have size (S : Finset ℕ) (hs : S ⊆ P) (h : ok S) :
      prod S < D ∧ (Even S.card → prod S * (lo S:ℝ)^2 < D) := by
    induction S using Finset.induction_on_min with
    | empty => simpa [prod,lo] using hD
    | insert p S lt ih =>
      have hpP := hs (mem_insert_self _ _)
      have sub : S ⊆ P := (subset_insert _ _).trans hs
      have i := (iok p S lt).mp h
      have e : prod (insert p S) = prod S * p := by
        simp only [prod,prod_insert (notin p S lt),mul_comm]
      rw [e,inslo p S hs lt,card_insert_of_notMem (notin p S lt),Nat.even_add_one,
        Nat.not_even_iff_odd]
      have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (pm p hpP).two_le
      have nn : 0 ≤ prod S := prod_nonneg (fun _ _ => by positivity)
      constructor
      · rcases S.eq_empty_or_nonempty with rfl|hne
        · simp only [prod,prod_empty,one_mul]
          nlinarith [(hp p hpP).2.1]
        rcases Nat.even_or_odd S.card with ev|od
        · have pp : (p:ℝ) < lo S := by exact_mod_cast lt _ (bottom S sub (card_pos.mpr hne)).1
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by nlinarith : (p:ℝ) ≤ (lo S:ℝ)^2) nn)
            ((ih sub i.1).2 ev)
        · have hh : (p:ℝ) ≤ (p:ℝ)^3 := by nlinarith [mul_nonneg (show 0 ≤ (p:ℝ) by positivity) (show 0 ≤ (p:ℝ)^2-1 by nlinarith)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh nn) (i.2 od)
      · intro od
        rw [mul_assoc,← pow_succ']
        exact i.2 od
  let F (S : Finset ℕ) := if ok S then (-1:ℝ)^S.card * W S else 0
  let G (B S : Finset ℕ) := if bad S then W S * V (B.filter fun q => q < lo S) else 0
  have addone (p : ℕ) (B : Finset ℕ) (sub : insert p B ⊆ P)
      (lt : ∀ q ∈ B, p < q) (S : Finset ℕ) (hs : S ⊆ B) :
      (F S + G (insert p B) S) + (F (insert p S) + G (insert p B) (insert p S)) =
      (1-u p)*(F S + G B S) := by
    have l : ∀ q ∈ S, p < q := fun q hq => lt q (hs hq)
    have incl : insert p S ⊆ P := (insert_subset_insert p hs).trans sub
    have old : G (insert p B) S = (1-u p)*G B S := by
      by_cases hb : bad S
      · have ls : p < lo S := l _ (bottom S ((subset_insert p S).trans incl) hb.1).1
        have ha : p ∉ B.filter (fun q => q < lo S) :=
          fun h => notin p B lt (mem_filter.mp h).1
        simp only [G,if_pos hb,filter_insert,if_pos ls,V,prod_insert ha]
        ring
      · simp [G,hb]
    have empty : B.filter (fun q => q < p) = ∅ := by
      ext q
      simp only [mem_filter,notMem_empty,iff_false]
      exact fun h => (lt q h.1).not_gt h.2
    rw [old]
    have ins : W (insert p S) = u p * W S := prod_insert (notin p S l)
    have aux : F (insert p S) + G (insert p B) (insert p S) = -u p * F S := by
      have vv : V ((insert p B).filter (fun q => q < lo (insert p S))) = 1 := by
        simp [inslo p S incl l, filter_insert, empty,V]
      simp only [F,G,iok p S l,ibad p S incl l,vv,mul_one,card_insert_of_notMem (notin p S l),
        pow_succ,ins]
      by_cases h : ok S
      · by_cases o : Odd S.card
        · simp [h,o,o.neg_one_pow]
          split_ifs <;> first | ring1 | linarith
        · simp [h,o]; ring
      · simp [h]
    rw [aux]
    ring
  have identity (B : Finset ℕ) (hb : B ⊆ P) :
      (∑ S ∈ B.powerset, (F S + G B S)) = V B := by
    induction B using Finset.induction_on_min with
    | empty => simp [F,G,V,W,bad,ok]
    | insert p B lt ih =>
      have hn := notin p B lt
      rw [sum_powerset_insert hn, ← sum_add_distrib]
      have v : V (insert p B) = (1-u p)*V B := prod_insert hn
      rw [v, ← ih ((subset_insert _ _).trans hb),mul_sum]
      exact sum_congr rfl fun S hs => addone p B hb lt S (mem_powerset.mp hs)
  have vn (B : Finset ℕ) (hb : B ⊆ P) : 0 ≤ V B :=
    prod_nonneg fun i hi => sub_nonneg.mpr (hp i (hb hi)).2.2.2
  have wn (B : Finset ℕ) (hb : B ⊆ P) : 0 ≤ W B :=
    prod_nonneg fun i hi => (hp i (hb hi)).2.2.1
  have vd (A B : Finset ℕ) (ha : A ⊆ B) : V A * V (B \ A) = V B := by
    rw [mul_comm]
    exact prod_sdiff ha
  let R (B : Finset ℕ) := ∑ S ∈ B.powerset.filter bad, W S * V (B.filter fun q => q < lo S)
  have dec (B : Finset ℕ) (hb : B ⊆ P) : Z B = V B - R B := by
    rw [eq_sub_iff_add_eq]
    simpa only [sum_add_distrib, Z, R, sum_filter,F,G] using identity B hb
  have rn (B : Finset ℕ) (hb : B ⊆ P) : 0 ≤ R B := by
    refine sum_nonneg fun S hs => mul_nonneg (wn S ((mem_powerset.mp (mem_filter.mp hs).1).trans hb)) ?_
    exact vn _ ((filter_subset _ _).trans hb)
  refine ⟨fun S hs h => (size S (mem_powerset.mp hs) h).1, ?_⟩
  intro B hb'
  have hb := mem_powerset.mp hb'
  refine ⟨dec B hb, ?_⟩
  have fs : P \ B ⊆ P := sdiff_subset
  have lift : R B * V (P \ B) ≤ R P := by
    unfold R
    rw [sum_mul]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show B.powerset.filter bad ⊆ P.powerset.filter bad from
        filter_subset_filter _ (powerset_mono.mpr hb)) (by
          intro S hs _
          exact mul_nonneg (wn _ (mem_powerset.mp (mem_filter.mp hs).1))
            (vn _ (filter_subset _ _))))
    refine sum_le_sum fun S hs => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (wn _ ((mem_powerset.mp (mem_filter.mp hs).1).trans hb))
    let f := fun q => q < lo S
    have hh : B.filter f ⊆ P.filter f := filter_subset_filter f hb
    rw [← vd _ _ hh]
    apply mul_le_mul_of_nonneg_left _ (vn _ ((filter_subset _ _).trans hb))
    have incl : P.filter f \ B.filter f ⊆ P \ B := by
      intro q hq
      obtain ⟨l,r⟩ := mem_sdiff.mp hq
      exact mem_sdiff.mpr ⟨(mem_filter.mp l).1, fun h => r (mem_filter.mpr ⟨h,(mem_filter.mp l).2⟩)⟩
    exact prod_le_prod_of_subset_of_le_one₀ incl
      (fun i hi => sub_nonneg.mpr (hp i (fs hi)).2.2.2)
      (fun i hi _ => sub_le_self _ (hp i (fs hi)).2.2.1)
  rw [dec P (Subset.refl _),dec B hb,sub_mul,vd B P hb]
  exact ⟨sub_le_sub_left lift _, sub_le_self _ (mul_nonneg (rn B hb) (vn _ fs))⟩
