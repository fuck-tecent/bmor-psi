import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.Erdos.Ms19ProjectiveFiber : (by
  classical
  exact
  ∀ d : ℕ, 2 ≤ d →
  ∀ (K : Type) [Field K] [NumberField K],
  let C := Fin 2 × Fin (d+1) → K
  let lift : Option K → Fin 2 → K := fun x => Option.elim x ![1,0] (fun z => ![z,1])
  let proj := fun v : Fin 2 → K => if v 1 = 0 then (none : Option K) else some (v 0 / v 1)
  let eval := fun (A : C) (v : Fin 2 → K) (i : Fin 2) =>
    ∑ j : Fin (d+1), A (i,j) * v 0 ^ j.val * v 1 ^ (d-j.val)
  let good := fun A : C => ∀ x y : AlgebraicClosure K, x ≠ 0 ∨ y ≠ 0 →
    ∃ i : Fin 2, (∑ j : Fin (d+1), algebraMap K (AlgebraicClosure K) (A (i,j)) *
      x ^ j.val * y ^ (d-j.val)) ≠ 0
  let act := fun (A : C) (x : Option K) => proj (eval A (lift x))
  ∀ F : C, good F →
  let f := act F
  ∀ (y : Option K) (S : Finset (Option K)),
    (∀ x ∈ S, f x = y) → S.card ≤ d) := by
  classical
  intro d hd K _ _ C lift proj ev good act F hg f y S hs
  let L := AlgebraicClosure K
  let a := algebraMap K L
  let P : Fin 2 → Polynomial L := fun i =>
    ∑ j : Fin (d+1), Polynomial.monomial j.val (a (F (i,j)))
  have deg (i) : (P i).natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)
  have top (i) : (P i).coeff d = a (F (i,Fin.last d)) := by
    unfold P
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem (Fin.last d) (Finset.mem_univ _)]
    · simp [Polynomial.coeff_monomial]
    · intro j _ hj
      have h : j.val ≠ d := fun e => hj (Fin.ext e)
      simp [Polynomial.coeff_monomial, h]
  have infval {R : Type} [Field R] (b : Fin (d+1) → R) :
      (∑ j : Fin (d+1), b j * (1 : R)^j.val * (0 : R)^(d-j.val)) = b (Fin.last d) := by
    rw [Finset.sum_eq_single_of_mem (Fin.last d) (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      have h : j.val ≠ d := fun e => hj (Fin.ext e)
      have h' : d - j.val ≠ 0 := by omega
      simp [zero_pow h']
  have noinf : ∃ i, (P i).coeff d ≠ 0 := by
    obtain ⟨i,hi⟩ := hg 1 0 (.inl one_ne_zero)
    exact ⟨i, by rw [top]; rwa [infval] at hi⟩
  have nofin (x : L) : ∃ i, (P i).eval x ≠ 0 := by
    obtain ⟨i,hi⟩ := hg x 1 (.inr one_ne_zero)
    refine ⟨i, ?_⟩
    simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, a] using hi
  let V (p : Polynomial L) (x : Option K) := x.elim (p.coeff d) (fun z => p.eval (a z))
  have v (i x) : V (P i) x = a (ev F (lift x) i) := by
    cases x with
    | none =>
      simpa [V, top, ev, lift, Option.elim] using (infval (fun j => a (F (i,j)))).symm
    | some z =>
      simp [V, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, ev, lift, Option.elim]
  have bound (p : Polynomial L) (hp : p ≠ 0) (dp : p.natDegree ≤ d)
      (hz : ∀ x ∈ S, V p x = 0) : S.card ≤ d := by
    have sub : S.eraseNone.image a ⊆ p.roots.toFinset := by
      intro z hz'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz'
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        (hz (some x) (Finset.mem_eraseNone.mp hx)))
    have hb := (Finset.card_le_card sub).trans
      (p.roots.toFinset_card_le.trans (Polynomial.card_roots' p))
    rw [Finset.card_image_of_injective _ (algebraMap K L).injective] at hb
    by_cases hi : none ∈ S
    · rw [Finset.card_eraseNone_of_mem hi] at hb
      have hn : p.natDegree ≠ d := by
        intro he
        have h : p.coeff d = 0 := hz none hi
        rw [← he] at h
        exact Polynomial.leadingCoeff_ne_zero.mpr hp h
      omega
    · rw [Finset.card_eraseNone_of_notMem hi] at hb; exact hb.trans dp
  have nonzero (i j : Fin 2) (hij : i ≠ j) (c : L) :
      P i ≠ Polynomial.C c * P j := by
    intro he
    have ht : (P j).coeff d ≠ 0 := by
      intro h
      obtain ⟨k,hk⟩ := noinf
      have hor : k = i ∨ k = j := by omega
      rcases hor with rfl | rfl
      · simp [he, Polynomial.coeff_C_mul, h] at hk
      · exact hk h
    have hdg : (P j).degree ≠ 0 := by
      intro e
      have h0 : (P j).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some e
      exact ht (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P j) hdg
    change (P j).eval x = 0 at hx
    obtain ⟨k,hk⟩ := nofin x
    have hor : k = i ∨ k = j := by omega
    rcases hor with rfl | rfl
    · simp [he, hx] at hk
    · exact hk hx
  cases y with
  | none =>
    apply bound (P 1) (by simpa using nonzero 1 0 (by decide) 0) (deg 1)
    intro x hx
    have e := hs x hx
    simp [f, act, proj] at e
    rw [v, e, map_zero]
  | some z =>
    apply bound (P 0 - Polynomial.C (a z) * P 1)
      (sub_ne_zero.mpr (nonzero 0 1 (by decide) _))
      ((Polynomial.natDegree_sub_le_of_le (deg 0)
        ((Polynomial.natDegree_C_mul_le _ _).trans (deg 1))).trans (max_le le_rfl le_rfl))
    intro x hx
    have e := hs x hx
    change (if ev F (lift x) 1 = 0 then none else some (ev F (lift x) 0 / ev F (lift x) 1)) = some z at e
    split at e
    · contradiction
    next h =>
      have eq := (div_eq_iff h).mp (Option.some.inj e)
      have hv : V (P 0) x = a z * V (P 1) x := by rw [v, v, eq, map_mul]
      cases x <;> simpa [V, Option.elim, Polynomial.coeff_C_mul, sub_eq_zero] using hv
