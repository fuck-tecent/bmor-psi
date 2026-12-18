import Mathlib

open Finset

private lemma splitTarget (r n t : ℕ) (hr : 0 < r) (h : r ≤ 1 + n)
    (ht : t ≤ (r+1)*n) :
    ∃ a b : ℕ, a ≤ n ∧ b ≤ n ∧ a + r*b = t := by
  rw [Nat.add_mul, one_mul] at ht
  by_cases e : r*n ≤ t
  · exact ⟨t-r*n,n,by omega,le_rfl,by omega⟩
  have hm := Nat.mod_lt t hr
  have hd := (Nat.div_lt_iff_lt_mul hr).mpr (show t < n*r by rw [mul_comm]; omega)
  exact ⟨t % r,t/r,by omega,hd.le,Nat.mod_add_div t r⟩

private def weight (s : Finset ℕ) := ∏ p ∈ s, p

private lemma cover (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p)
    (hc : ∀ r ∈ s, r ≤ 1 + ∏ p ∈ s.filter (fun x => x < r), (p+1))
    (t : ℕ) (ht : t ≤ ∏ p ∈ s, (p+1)) :
    ∃ A ⊆ s.powerset, ∑ u ∈ A, weight u = t := by
  induction s using Finset.induction_on_max generalizing t with
  | empty =>
    rw [prod_empty] at ht
    by_cases h : t = 0
    · exact ⟨∅, empty_subset _, by simp [h]⟩
    exact ⟨{∅}, by simp, by simp [weight, show t = 1 by omega]⟩
  | insert r s hl ih =>
    have hn : r ∉ s := fun h => (lt_irrefl r) (hl r h)
    have hsmall : ∀ x ∈ s, x ≤ 1 + ∏ p ∈ s.filter (fun y => y < x), (p+1) := by
      intro x hx
      simpa [filter_insert, not_lt.mpr (hl x hx).le] using hc x (mem_insert_of_mem hx)
    have hb := hc r (mem_insert_self _ _)
    simp only [filter_insert, lt_self_iff_false, ite_false, filter_true_of_mem hl] at hb
    rw [prod_insert hn] at ht
    obtain ⟨a,b,ha,hb',he⟩ := splitTarget r _ t (hp r (mem_insert_self _ _)).pos hb ht
    have recov := ih (fun p h => hp p (mem_insert_of_mem h)) hsmall
    obtain ⟨A,hA,eA⟩ := recov a ha
    obtain ⟨B,hB,eB⟩ := recov b hb'
    have absent : ∀ u ∈ s.powerset, r ∉ u :=
      fun _ hu h => hn (mem_powerset.mp hu h)
    have hd : Disjoint A (B.image (insert r)) := by
      refine disjoint_left.mpr ?_
      intro u hu hv
      obtain ⟨v,_,rfl⟩ := mem_image.mp hv
      exact absent _ (hA hu) (mem_insert_self _ _)
    have hi : Set.InjOn (insert r) (↑B : Set (Finset ℕ)) := by
      intro u hu v hv eq
      simpa [absent u (hB hu), absent v (hB hv)] using
        congrArg (fun w : Finset ℕ => w.erase r) eq
    refine ⟨A ∪ B.image (insert r), ?_, ?_⟩
    · rw [powerset_insert]
      exact union_subset_union hA (image_mono (insert r) hB)
    rw [sum_union hd, sum_image hi, eA, ← he, ← eB, mul_sum]
    congr 1
    exact sum_congr rfl fun u hu => prod_insert (absent u (hB hu))

theorem Conjectures.Goldbach.Gs04PrefixPrimeSufficiency : (by
  classical
  exact
    let D := fun m : ℕ => (Finset.Icc 1 m).filter (fun d => d ∣ m ∧ Squarefree d)
    let P := fun m : ℕ => (Finset.Icc 1 m).filter (fun r => Nat.Prime r ∧ r ∣ m)
    let T := fun m r : ℕ => (P m).filter (fun s => s < r)
    let C := fun A : Finset ℕ => ∀ t : ℕ, t ≤ (∑ a ∈ A, a) → ∃ S : Finset ℕ, S ⊆ A ∧ (∑ a ∈ S, a) = t
    ∀ m : ℕ, 0 < m → (∀ r ∈ P m, r≤1+∏ s ∈ T m r,(s+1)) → C (D m)) := by
  classical
  intro D P T C m hm hc t ht
  have ep : P m = m.primeFactors := by
    ext p
    simp only [P, mem_filter, mem_Icc, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.2.1,h.2.2,hm.ne'⟩,
      fun h => ⟨⟨h.1.pos,Nat.le_of_dvd hm h.2.1⟩,h.1,h.2.1⟩⟩
  unfold T at hc
  rw [ep] at hc
  have hp : ∀ p ∈ m.primeFactors, Nat.Prime p :=
    fun _ h => (Nat.mem_primeFactors.mp h).1
  have inv : ∀ u ∈ m.primeFactors.powerset, (weight u).primeFactors = u :=
    fun _ hu => Nat.primeFactors_prod fun p h => hp p (mem_powerset.mp hu h)
  have inj : Set.InjOn weight (↑m.primeFactors.powerset : Set (Finset ℕ)) :=
    fun u hu v hv e => (inv u hu).symm.trans ((congrArg Nat.primeFactors e).trans (inv v hv))
  have ed : D m = m.primeFactors.powerset.image weight := by
    ext d
    constructor
    · intro h
      obtain ⟨_,hd,hs⟩ := mem_filter.mp h
      exact mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr (Nat.primeFactors_mono hd hm.ne'),
        Nat.prod_primeFactors_of_squarefree hs⟩
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      have hd : weight u ∣ ∏ p ∈ m.primeFactors, p :=
        prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hu)
      have hs := (Nat.squarefree_prod_primeFactors m).squarefree_of_dvd hd
      have hm' := hd.trans (Nat.prod_primeFactors_dvd m)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,Nat.le_of_dvd hm hm'⟩,hm',hs⟩
  rw [ed, sum_image inj] at ht
  obtain ⟨A,hA,eA⟩ := cover m.primeFactors hp hc t (by rw [prod_add_one]; exact ht)
  rw [ed]
  exact ⟨A.image weight,image_mono weight hA,by rw [sum_image (inj.mono hA)]; exact eA⟩

