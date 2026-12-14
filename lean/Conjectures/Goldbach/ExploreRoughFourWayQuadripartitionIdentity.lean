import Mathlib

private theorem roughFourWay_prod_lower (B : ℝ) (hB : 0 ≤ B) (L : List ℕ)
    (h : ∀ p ∈ L, B ≤ (p : ℝ)) : B ^ L.length ≤ (L.prod : ℝ) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
    exact mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))
      (by positivity) (by positivity)

private theorem roughFourWay_ordered_pair {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (he : n = p*q) : n.primeFactorsList = [p,q] := by
  have hsorted : ([p,q] : List ℕ).SortedLE := by simp [List.sortedLE_iff_pairwise, hpq]
  have hperm := Nat.primeFactorsList_unique (l := [p,q])
    (by simpa using he.symm)
    (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hp
        · exact hq)
  exact (List.Perm.eq_of_sortedLE hsorted (Nat.primeFactorsList_sorted n) hperm).symm

theorem Conjectures.Goldbach.ExploreRoughFourWayQuadripartitionIdentity : (letI := Classical.propDecidable;
∀ (N : ℕ) (B A : ℝ) (a : ℕ → ℝ),
  16 ≤ N → 2 ≤ B → B ≤ A → A ≤ B ^ 2 → A ^ 3 ≤ (N : ℝ) → (2 * (N : ℝ)) < B ^ 4 →
  let I_rough : Finset ℕ := (Finset.Icc N (2 * N - 2)).filter
    (fun n : ℕ => ∀ r : ℕ, Nat.Prime r → r ∣ n → B ≤ (r : ℝ));
  let I_semi_skew : Finset ℕ := I_rough.filter (fun n : ℕ =>
    n.primeFactorsList.length = 2 ∧
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ n = p₁ * p₂ ∧
      B ≤ (p₁ : ℝ) ∧ (p₁ : ℝ) < A ∧ p₁ < p₂);
  let I_semi_cent : Finset ℕ := I_rough.filter (fun n : ℕ =>
    n.primeFactorsList.length = 2 ∧
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ n = p₁ * p₂ ∧
      A ≤ (p₁ : ℝ) ∧ p₁ ≤ p₂);
  let I_tri : Finset ℕ := I_rough.filter (fun n : ℕ =>
    n.primeFactorsList.length = 3);
  (∑ p ∈ (Finset.Icc N (2 * N - 2)).filter Nat.Prime, a p) =
    (∑ n ∈ I_rough, a n) -
    (∑ n ∈ I_semi_skew, a n) -
    (∑ n ∈ I_semi_cent, a n) -
    (∑ n ∈ I_tri, a n)) := by
  classical
  intro N B A a hN hB hBA _hAB hA3 hB4
  dsimp only
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hnN,hnu⟩ := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hA1 : 1 ≤ A := by linarith
  have hAr : A ≤ (n : ℝ) := by
    have hA13 := pow_le_pow_right₀ hA1 (by decide : 1 ≤ 3)
    rw [pow_one] at hA13
    exact hA13.trans (hA3.trans (Nat.cast_le.mpr hnN))
  have hprimeRough (hp : n.Prime) : ∀ r : ℕ, r.Prime → r ∣ n → B ≤ (r : ℝ) := by
    intro r hr hrd
    have he := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrd
    simpa only [he] using hBA.trans hAr
  by_cases hrough : ∀ r : ℕ, r.Prime → r ∣ n → B ≤ (r : ℝ)
  · have hpB (p : ℕ) (hp : p ∈ n.primeFactorsList) : B ≤ (p : ℝ) :=
      hrough p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    have hpower := roughFourWay_prod_lower B (by linarith) n.primeFactorsList hpB
    rw [Nat.prod_primeFactorsList hn0] at hpower
    have hlt4 : n.primeFactorsList.length < 4 := by
      by_contra! hbad
      have hle := (pow_le_pow_right₀ (by linarith : 1 ≤ B) hbad).trans hpower
      have hnuR : (n : ℝ) ≤ 2 * (N : ℝ) := by
        exact_mod_cast (show n ≤ 2*N by omega)
      exact (not_le_of_gt hB4) (hle.trans hnuR)
    have hlen0 : n.primeFactorsList.length ≠ 0 := by
      intro hzero
      have he := (Nat.primeFactorsList_eq_nil n).mp (List.length_eq_zero_iff.mp hzero)
      omega
    have hcases : n.primeFactorsList.length = 1 ∨ n.primeFactorsList.length = 2 ∨
        n.primeFactorsList.length = 3 := by omega
    simp only [ite_eq_left hrough]
    rcases hcases with hlen | hlen | hlen
    · obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hlen
      have hpn : n = p := by
        simpa only [hp,List.prod_cons,List.prod_nil,mul_one]
          using (Nat.prod_primeFactorsList hn0).symm
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hp])
      have hpN : n.Prime := hpn.symm ▸ hpPrime
      simp [hlen,hpN]
    · obtain ⟨p,q,hpq⟩ := List.length_eq_two.mp hlen
      have hpMem : p ∈ n.primeFactorsList := by simp [hpq]
      have hqMem : q ∈ n.primeFactorsList := by simp [hpq]
      have hp := Nat.prime_of_mem_primeFactorsList hpMem
      have hq := Nat.prime_of_mem_primeFactorsList hqMem
      have hle : p ≤ q := by
        simpa [hpq, List.sortedLE_iff_pairwise] using Nat.primeFactorsList_sorted n
      have hprod : n = p*q := by simpa [hpq] using (Nat.prod_primeFactorsList hn0).symm
      have hnp : ¬ n.Prime := by
        intro hprime
        have hsingle : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hprime]
        omega
      have hcanonical {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
          (hxy : x ≤ y) (hd : n = x*y) : x = p ∧ y = q := by
        simpa using (roughFourWay_ordered_pair hx hy hxy hd).symm.trans hpq
      by_cases hcent : A ≤ (p : ℝ)
      · have hmid : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n = x*y ∧
            A ≤ (x : ℝ) ∧ x ≤ y := ⟨p,q,hp,hq,hprod,hcent,hle⟩
        have hnskew : ¬ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n = x*y ∧
            B ≤ (x : ℝ) ∧ (x : ℝ) < A ∧ x < y := by
          rintro ⟨x,y,hx,hy,hd,_,hsmall,hxy⟩
          exact (not_lt_of_ge hcent) ((hcanonical hx hy hxy.le hd).1 ▸ hsmall)
        simp only [hlen, Nat.reduceEqDiff, true_and, ite_false]
        simp only [ite_eq_right hnp, ite_eq_right hnskew, ite_eq_left hmid, sub_zero, sub_self]
      · have hlt : p < q := by
          by_contra! hnlt
          have he := le_antisymm hle hnlt
          have hsq : (n : ℝ) = (p : ℝ)^2 := by
            rw [hprod, ← he, Nat.cast_mul, pow_two]
          have hA2 := pow_le_pow_right₀ hA1 (by decide : 2 ≤ 3)
          have hpp : (p : ℝ)^2 < A^2 :=
            pow_lt_pow_left₀ (lt_of_not_ge hcent) (by positivity) (by decide)
          have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hnN
          exact (not_lt_of_ge (hA2.trans (hA3.trans (hNn.trans_eq hsq)))) hpp
        have hskew : ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n = x*y ∧
            B ≤ (x : ℝ) ∧ (x : ℝ) < A ∧ x < y :=
          ⟨p,q,hp,hq,hprod,hpB p hpMem,lt_of_not_ge hcent,hlt⟩
        have hnmid : ¬ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ n = x*y ∧
            A ≤ (x : ℝ) ∧ x ≤ y := by
          rintro ⟨x,y,hx,hy,hd,hcx,hxy⟩
          exact hcent ((hcanonical hx hy hxy hd).1 ▸ hcx)
        simp only [hlen, Nat.reduceEqDiff, true_and, ite_false]
        simp only [ite_eq_right hnp, ite_eq_left hskew, ite_eq_right hnmid, sub_self]
    · have hnp : ¬ n.Prime := by
        intro hprime
        have hsingle : n.primeFactorsList.length = 1 := by simp [Nat.primeFactorsList_prime hprime]
        omega
      simp [hlen,hnp]
  · have hp : ¬ n.Prime := fun h => hrough (hprimeRough h)
    simp only [ite_eq_right hrough, ite_eq_right hp, sub_zero]
