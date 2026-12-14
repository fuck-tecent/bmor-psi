import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

theorem Conjectures.TwinPrimes.SelbergSquareLabelSubsets : (
by
  classical
  exact
    let mu := fun n : ℕ => (ArithmeticFunction.moebius n : ℝ)
    ∀ D : Finset ℕ, D.Nonempty → (∀ d ∈ D, 0 < d ∧ Squarefree d ∧ ∀ k : ℕ, k ∣ d → k ∈ D) →
    let G := ∑ d ∈ D, 1 / (Nat.totient d : ℝ)
    let c := fun d : ℕ => mu d * d * (∑ h ∈ D, if d*h ∈ D then 1 / (Nat.totient h : ℝ) else 0) / ((Nat.totient d : ℝ)*G)
    let P := D.biUnion Nat.primeFactors
    let z := fun k t : ℕ => (∑ r ∈ t.divisors, if k*r ∈ D then mu r else 0)^2
    let f := fun A : Finset ℕ => ∑ d ∈ D, if d.primeFactors ⊆ A then c d else 0
    let w := fun A : Finset ℕ => ∏ p ∈ P, if p ∈ A then 1/(p:ℝ) else 1-1/(p:ℝ)
    (∀ T : Finset ℕ, T ⊆ P →
      let t := ∏ p ∈ T, p
      (∑ A ∈ P.powerset, if T ⊆ A then w A * (f A)^2 else 0) =
      (∑ k ∈ D, if k.Coprime t then z k t / Nat.totient k else 0) / (t*G^2)) ∧
    ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ k ∈ D, k.Coprime (p*q) →
    z k (p*q) = if (k*p ∉ D ∧ k*q ∉ D) ∨ (k*p ∈ D ∧ k*q ∈ D ∧ k*p*q ∉ D) then 1 else 0
) := by
  intro mu D hDne hD G c P z f w
  have hD_pos : ∀ {d : ℕ}, d ∈ D → 0 < d := fun {d} hd => (hD d hd).1
  have hD_ne0 : ∀ {d : ℕ}, d ∈ D → d ≠ 0 := fun hd => Nat.ne_of_gt (hD_pos hd)
  have hD_sq : ∀ {d : ℕ}, d ∈ D → Squarefree d := fun {d} hd => (hD d hd).2.1
  have hD_dvd : ∀ {d k : ℕ}, d ∈ D → k ∣ d → k ∈ D := fun {d _} hd hkd => (hD d hd).2.2 _ hkd
  have h1D : 1 ∈ D := by
    rcases hDne with ⟨d0, hd0⟩
    exact hD_dvd hd0 (one_dvd d0)
  have hP_prime : ∀ {p : ℕ}, p ∈ P → p.Prime := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpd⟩
    exact Nat.prime_of_mem_primeFactors hpd
  have hP_ne0 : ∀ {p : ℕ}, p ∈ P → (p : ℝ) ≠ 0 := by
    intro p hp
    exact Nat.cast_ne_zero.mpr (hP_prime hp).ne_zero
  have hpf_sub_P : ∀ {d : ℕ}, d ∈ D → d.primeFactors ⊆ P :=
    fun hd => Finset.subset_biUnion_of_mem Nat.primeFactors hd
  have htot_pos_of_pos : ∀ {n : ℕ}, 0 < n → (0 : ℝ) < (Nat.totient n : ℝ) := by
    intro n hn
    exact Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have htot_ne0_of_pos : ∀ {n : ℕ}, 0 < n → (Nat.totient n : ℝ) ≠ 0 :=
    fun hn => ne_of_gt (htot_pos_of_pos hn)
  have hG_pos : 0 < G := by
    have hle : 1 / (Nat.totient 1 : ℝ) ≤ G := by
      dsimp only [G]
      refine Finset.single_le_sum (f := fun d : ℕ => 1 / (Nat.totient d : ℝ)) (fun d hd => ?_) h1D
      exact div_nonneg zero_le_one (le_of_lt (htot_pos_of_pos (hD_pos hd)))
    have h1 : 1 / (Nat.totient 1 : ℝ) = 1 := by simp [Nat.totient_one]
    linarith
  have hG_ne0 : G ≠ 0 := ne_of_gt hG_pos
  have hmu_mul : ∀ {a b : ℕ}, a.Coprime b → mu (a * b) = mu a * mu b := by
    intro a b hab
    dsimp only [mu]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul]
  have hmu_sq : ∀ {n : ℕ}, Squarefree n → mu n ^ 2 = 1 := by
    intro n hn
    dsimp only [mu]
    have h : (ArithmeticFunction.moebius n : ℤ) ^ 2 = 1 :=
      ArithmeticFunction.moebius_sq_eq_one_of_squarefree hn
    exact_mod_cast h
  have hsum_mu_div : ∀ n : ℕ, (∑ s ∈ n.divisors, mu s) = if n = 1 then 1 else 0 := by
    intro n
    have h := congr_fun (congr_arg DFunLike.coe
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℝ))) n
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  have hprod_props : ∀ {S : Finset ℕ}, S ⊆ P →
      Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p) ≠ 0 ∧ (∏ p ∈ S, p).primeFactors = S := by
    intro S hS
    have hprime : ∀ p ∈ S, p.Prime := fun p hp => hP_prime (hS hp)
    have hsq : Squarefree (∏ p ∈ S, p) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        have ha : a.Prime := hprime a (Finset.mem_insert_self a s)
        have hs : s ⊆ P := Finset.Subset.trans (Finset.subset_insert a s) hS
        have hcop : a.Coprime (∏ p ∈ s, p) := by
          refine Nat.coprime_prod_right_iff.mpr ?_
          intro q hqs
          have hq : q.Prime := hP_prime (hs hqs)
          exact (Nat.coprime_primes ha hq).mpr (fun heq => has (heq ▸ hqs))
        rw [Finset.prod_insert has]
        exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs (fun p hp => hP_prime (hs hp))⟩
    have hne : (∏ p ∈ S, p) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero)
    have hpf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hprime
    exact ⟨hsq, hne, hpf⟩
  have htot_prod : ∀ {S : Finset ℕ}, S ⊆ P →
      (Nat.totient (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [Nat.totient_one]
    | @insert a s has ih =>
      have ha : a.Prime := hP_prime (hS (Finset.mem_insert_self a s))
      have hs : s ⊆ P := Finset.Subset.trans (Finset.subset_insert a s) hS
      have hcop : a.Coprime (∏ p ∈ s, p) := by
        refine Nat.coprime_prod_right_iff.mpr ?_
        intro q hqs
        exact (Nat.coprime_primes ha (hP_prime (hs hqs))).mpr (fun heq => has (heq ▸ hqs))
      rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul hcop, Nat.cast_mul,
          Nat.totient_prime ha, Nat.cast_sub ha.one_le, Nat.cast_one, ih hs]
  have htot_div_sq : ∀ {n : ℕ}, Squarefree n → n.primeFactors ⊆ P →
      (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) = (Nat.totient n : ℝ) / (n : ℝ) := by
    intro n hsq hsub
    have hrew : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) =
        ∏ p ∈ n.primeFactors, (((p : ℝ) - 1) / (p : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have hp0 := hP_ne0 (hsub hp)
      field_simp [hp0]
    rw [hrew, Finset.prod_div_distrib, ← htot_prod hsub,
        Nat.prod_primeFactors_of_squarefree hsq, ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hsq]
  have htot_div_sq2 : ∀ {n : ℕ}, Squarefree n → n.primeFactors ⊆ P →
      (∏ p ∈ n.primeFactors, (((p : ℝ) - 1) / (p : ℝ) ^ 2)) =
      (Nat.totient n : ℝ) / (n : ℝ) ^ 2 := by
    intro n hsq hsub
    rw [Finset.prod_div_distrib, ← htot_prod hsub, Nat.prod_primeFactors_of_squarefree hsq,
        Finset.prod_pow, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  let yval : Finset ℕ → ℕ → ℝ := fun A p => (if p ∈ A then (1 : ℝ) else 0) - 1 / (p : ℝ)
  let Y : Finset ℕ → Finset ℕ → ℝ := fun A S => ∏ p ∈ S, yval A p
  have hX_expand : ∀ (A : Finset ℕ) {d : ℕ}, d ∈ D →
      (if d.primeFactors ⊆ A then (1 : ℝ) else 0) =
      ∑ m ∈ d.divisors, Y A m.primeFactors * ((m : ℝ) / (d : ℝ)) := by
    intro A d hd
    have hprod_ind : (if d.primeFactors ⊆ A then (1 : ℝ) else 0) =
        ∏ p ∈ d.primeFactors, (if p ∈ A then (1 : ℝ) else 0) := by
      by_cases hsub : d.primeFactors ⊆ A
      · rw [if_pos hsub]
        symm
        exact Finset.prod_eq_one (fun p hp => if_pos (hsub hp))
      · rw [if_neg hsub]
        rcases Finset.not_subset.mp hsub with ⟨p, hp, hpA⟩
        symm
        exact Finset.prod_eq_zero hp (if_neg hpA)
    have hsplit : ∏ p ∈ d.primeFactors, (if p ∈ A then (1 : ℝ) else 0) =
        ∏ p ∈ d.primeFactors, (yval A p + 1 / (p : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro p _
      dsimp only [yval]
      ring
    rw [hprod_ind, hsplit, Finset.prod_add]
    refine Finset.sum_bij (fun M _ => ∏ p ∈ M, p) ?_ ?_ ?_ ?_
    · intro M hM
      have hMd : M ⊆ d.primeFactors := Finset.mem_powerset.mp hM
      refine Nat.mem_divisors.mpr ⟨?_, hD_ne0 hd⟩
      have hdvd := Finset.prod_dvd_prod_of_subset M d.primeFactors id hMd
      simpa [Nat.prod_primeFactors_of_squarefree (hD_sq hd)] using hdvd
    · intro M1 hM1 M2 hM2 heq
      have h1 := (hprod_props (Finset.Subset.trans (Finset.mem_powerset.mp hM1) (hpf_sub_P hd))).2.2
      have h2 := (hprod_props (Finset.Subset.trans (Finset.mem_powerset.mp hM2) (hpf_sub_P hd))).2.2
      rw [← h1, ← h2, heq]
    · intro m hm
      have hmd : m ∣ d := (Nat.mem_divisors.mp hm).1
      have hmsq : Squarefree m := (hD_sq hd).squarefree_of_dvd hmd
      refine ⟨m.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hmd (hD_ne0 hd)), ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hmsq
    · intro M hM
      have hMd : M ⊆ d.primeFactors := Finset.mem_powerset.mp hM
      have hMP : M ⊆ P := Finset.Subset.trans hMd (hpf_sub_P hd)
      have hpfM : (∏ p ∈ M, p).primeFactors = M := (hprod_props hMP).2.2
      have hm_ne0 : ((∏ p ∈ M, p : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hprod_props hMP).2.1
      have hd_ne0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_ne0 hd)
      have hcomp : (∏ p ∈ d.primeFactors \ M, (p : ℝ)) * (∏ p ∈ M, (p : ℝ)) = (d : ℝ) := by
        rw [Finset.prod_sdiff hMd, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (hD_sq hd)]
      have hcomp_ne0 : (∏ p ∈ d.primeFactors \ M, (p : ℝ)) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hcomp
        exact hd_ne0 hcomp.symm
      have hinv : (∏ p ∈ d.primeFactors \ M, (1 / (p : ℝ))) =
          ((∏ p ∈ M, p : ℕ) : ℝ) / (d : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Nat.cast_prod]
        field_simp [hcomp_ne0, hd_ne0]
        linarith
      rw [hpfM, hinv]
  have hc_div : ∀ {d : ℕ}, d ∈ D →
      c d / (d : ℝ) = (1 / G) * ∑ n ∈ D, if d ∣ n then mu d / (Nat.totient n : ℝ) else 0 := by
    intro d hd
    have hd_ne0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_ne0 hd)
    have htotd_ne0 : (Nat.totient d : ℝ) ≠ 0 := htot_ne0_of_pos (hD_pos hd)
    have hbij : (∑ h ∈ D, if d * h ∈ D then (1 / (Nat.totient h : ℝ)) / (Nat.totient d : ℝ) else 0) =
        ∑ n ∈ D, if d ∣ n then 1 / (Nat.totient n : ℝ) else 0 := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun h _ => d * h) ?_ ?_ ?_ ?_
      · intro h hh
        rw [Finset.mem_filter] at hh ⊢
        exact ⟨hh.2, dvd_mul_right d h⟩
      · intro h1 _ h2 _ heq
        exact Nat.eq_of_mul_eq_mul_left (hD_pos hd) heq
      · intro n hn
        rw [Finset.mem_filter] at hn
        refine ⟨n / d, Finset.mem_filter.mpr ⟨hD_dvd hn.1 (Nat.div_dvd_of_dvd hn.2), ?_⟩,
          Nat.mul_div_cancel' hn.2⟩
        rw [Nat.mul_div_cancel' hn.2]
        exact hn.1
      · intro h hh
        have hdh : d * h ∈ D := (Finset.mem_filter.mp hh).2
        have hcop : d.Coprime h := Nat.coprime_of_squarefree_mul (hD_sq hdh)
        have htoth_ne0 : (Nat.totient h : ℝ) ≠ 0 := htot_ne0_of_pos (hD_pos (Finset.mem_filter.mp hh).1)
        rw [Nat.totient_mul hcop, Nat.cast_mul]
        field_simp [htotd_ne0, htoth_ne0]
    have hstep : c d / (d : ℝ) =
        (mu d / G) * ∑ h ∈ D, if d * h ∈ D then (1 / (Nat.totient h : ℝ)) / (Nat.totient d : ℝ) else 0 := by
      dsimp only [c]
      have hsum_pull : (∑ h ∈ D, if d * h ∈ D then 1 / (Nat.totient h : ℝ) else 0) / (Nat.totient d : ℝ) =
          ∑ h ∈ D, if d * h ∈ D then (1 / (Nat.totient h : ℝ)) / (Nat.totient d : ℝ) else 0 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro h _
        split_ifs <;> simp [div_eq_mul_inv]
      rw [← hsum_pull]
      field_simp [hd_ne0, htotd_ne0, hG_ne0]
    rw [hstep, hbij, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n _
    split_ifs <;> ring
  have hcoeff_inv : ∀ {m : ℕ}, m ∈ D →
      (∑ d ∈ D, if m ∣ d then c d / (d : ℝ) else 0) = mu m / (G * (Nat.totient m : ℝ)) := by
    intro m hm
    have hrew : (∑ d ∈ D, if m ∣ d then c d / (d : ℝ) else 0) =
        (1 / G) * ∑ d ∈ D, ∑ n ∈ D,
          if m ∣ d ∧ d ∣ n then mu d / (Nat.totient n : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d hd
      by_cases hmd : m ∣ d
      · rw [if_pos hmd, hc_div hd]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro n _
        simp [hmd]
      · rw [if_neg hmd]
        have hzero : (∑ n ∈ D, if m ∣ d ∧ d ∣ n then mu d / (Nat.totient n : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro n _
          simp [hmd]
        rw [hzero, mul_zero]
    rw [hrew, Finset.sum_comm]
    have hinner : ∀ n ∈ D,
        (∑ d ∈ D, if m ∣ d ∧ d ∣ n then mu d / (Nat.totient n : ℝ) else 0) =
        if n = m then mu m / (Nat.totient m : ℝ) else 0 := by
      intro n hn
      have hpull : (∑ d ∈ D, if m ∣ d ∧ d ∣ n then mu d / (Nat.totient n : ℝ) else 0) =
          (∑ d ∈ D, if m ∣ d ∧ d ∣ n then mu d else 0) / (Nat.totient n : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro d _
        split_ifs <;> simp [div_eq_mul_inv]
      rw [hpull]
      by_cases hmn : m ∣ n
      · have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (hD_pos hn) hmn) (hD_pos hm)
        have hbij : (∑ d ∈ D, if m ∣ d ∧ d ∣ n then mu d else 0) =
            ∑ s ∈ (n / m).divisors, mu m * mu s := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij (fun s _ => m * s) ?_ ?_ ?_ ?_
          · intro s hs
            have hsd : s ∣ n / m := (Nat.mem_divisors.mp hs).1
            have hms_n : m * s ∣ n := by
              calc m * s ∣ m * (n / m) := mul_dvd_mul_left m hsd
                _ = n := Nat.mul_div_cancel' hmn
            exact Finset.mem_filter.mpr ⟨hD_dvd hn hms_n, dvd_mul_right m s, hms_n⟩
          · intro s1 _ s2 _ heq
            exact Nat.eq_of_mul_eq_mul_left (hD_pos hm) heq
          · intro d hd
            rw [Finset.mem_filter] at hd
            have hsd : d / m ∣ n / m := by
              refine Nat.dvd_of_mul_dvd_mul_left (hD_pos hm) ?_
              rw [Nat.mul_div_cancel' hd.2.1, Nat.mul_div_cancel' hmn]
              exact hd.2.2
            exact ⟨d / m, Nat.mem_divisors.mpr ⟨hsd, Nat.ne_of_gt hnm_pos⟩,
              Nat.mul_div_cancel' hd.2.1⟩
          · intro s hs
            have hsd : s ∣ n / m := (Nat.mem_divisors.mp hs).1
            have hms_n : m * s ∣ n := by
              calc m * s ∣ m * (n / m) := mul_dvd_mul_left m hsd
                _ = n := Nat.mul_div_cancel' hmn
            have hcop : m.Coprime s :=
              Nat.coprime_of_squarefree_mul ((hD_sq hn).squarefree_of_dvd hms_n)
            exact (hmu_mul hcop).symm
        rw [hbij, ← Finset.mul_sum, hsum_mu_div (n / m)]
        have hiff : n / m = 1 ↔ n = m := by
          constructor
          · intro h1
            have := Nat.mul_div_cancel' hmn
            rw [h1, mul_one] at this
            exact this.symm
          · intro heq
            subst heq
            exact Nat.div_self (hD_pos hm)
        by_cases heq : n = m
        · rw [if_pos (hiff.mpr heq), if_pos heq, heq, mul_one]
        · rw [if_neg (mt hiff.mp heq), if_neg heq, mul_zero, zero_div]
      · have hne : n ≠ m := fun heq => hmn (heq ▸ dvd_refl m)
        rw [if_neg hne]
        have hzero : (∑ d ∈ D, if m ∣ d ∧ d ∣ n then mu d else 0) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro d _
          rw [if_neg]
          intro hpair
          exact hmn (dvd_trans hpair.1 hpair.2)
        rw [hzero, zero_div]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' D m, if_pos hm]
    have htotm_ne0 := htot_ne0_of_pos (hD_pos hm)
    field_simp [hG_ne0, htotm_ne0]
  have hf_expand : ∀ A : Finset ℕ,
      f A = (1 / G) * ∑ m ∈ D, (mu m * (m : ℝ) / (Nat.totient m : ℝ)) * Y A m.primeFactors := by
    intro A
    have h1 : f A = ∑ d ∈ D, ∑ m ∈ D,
        if m ∣ d then c d * (Y A m.primeFactors * ((m : ℝ) / (d : ℝ))) else 0 := by
      dsimp only [f]
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hite : (if d.primeFactors ⊆ A then c d else 0) =
          c d * (if d.primeFactors ⊆ A then (1 : ℝ) else 0) := by split_ifs <;> ring
      rw [hite, hX_expand A hd, Finset.mul_sum]
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · intro h
        exact ⟨h.2, hD_ne0 hd⟩
      · intro h
        exact ⟨hD_dvd hd h.1, h.1⟩
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hpull : (∑ d ∈ D, if m ∣ d then c d * (Y A m.primeFactors * ((m : ℝ) / (d : ℝ))) else 0) =
        Y A m.primeFactors * (m : ℝ) * ∑ d ∈ D, if m ∣ d then c d / (d : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro d _
      split_ifs <;> ring
    rw [hpull, hcoeff_inv hm]
    have htotm_ne0 := htot_ne0_of_pos (hD_pos hm)
    field_simp [hG_ne0, htotm_ne0]
  constructor
  · intro T hTP t
    have ht_sq : Squarefree t := (hprod_props hTP).1
    have ht_ne0 : t ≠ 0 := (hprod_props hTP).2.1
    have ht_pf : t.primeFactors = T := (hprod_props hTP).2.2
    have ht_real_ne0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht_ne0
    let a_coef : ℕ → ℝ := fun k => ∑ r ∈ t.divisors, if k * r ∈ D then mu r else 0
    let Dk : Finset ℕ := D.filter (fun k => k.Coprime t)
    have hf_cond : ∀ A : Finset ℕ, T ⊆ A →
        f A = (1 / G) * ∑ k ∈ Dk,
          (a_coef k * mu k * (k : ℝ) / (Nat.totient k : ℝ)) * Y A k.primeFactors := by
      intro A hTA
      rw [hf_expand A]
      congr 1
      let S_kr : Finset (ℕ × ℕ) := (Dk ×ˢ t.divisors).filter (fun p => p.1 * p.2 ∈ D)
      have hbij : (∑ m ∈ D, (mu m * (m : ℝ) / (Nat.totient m : ℝ)) * Y A m.primeFactors) =
          ∑ p ∈ S_kr, (mu (p.1 * p.2) * ((p.1 * p.2 : ℕ) : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)) *
            Y A (p.1 * p.2).primeFactors := by
        symm
        refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          exact (Finset.mem_filter.mp hp).2
        · intro p1 hp1 p2 hp2 heq
          have hp1' := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
          have hp2' := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
          have hk1t : p1.1.Coprime t := (Finset.mem_filter.mp hp1'.1).2
          have hk2t : p2.1.Coprime t := (Finset.mem_filter.mp hp2'.1).2
          have hr1t : p1.2 ∣ t := (Nat.mem_divisors.mp hp1'.2).1
          have hr2t : p2.2 ∣ t := (Nat.mem_divisors.mp hp2'.2).1
          have hgcd1 : (p1.1 * p1.2).gcd t = p1.2 := by
            rw [Nat.Coprime.gcd_mul_left_cancel p1.2 hk1t, Nat.gcd_eq_left hr1t]
          have hgcd2 : (p2.1 * p2.2).gcd t = p2.2 := by
            rw [Nat.Coprime.gcd_mul_left_cancel p2.2 hk2t, Nat.gcd_eq_left hr2t]
          have hr_eq : p1.2 = p2.2 := by rw [← hgcd1, heq, hgcd2]
          have hr1_pos : 0 < p1.2 := Nat.pos_of_dvd_of_pos hr1t (Nat.pos_of_ne_zero ht_ne0)
          have hk_eq : p1.1 = p2.1 := Nat.eq_of_mul_eq_mul_right hr1_pos (hr_eq ▸ heq)
          exact Prod.ext hk_eq hr_eq
        · intro m hm
          let r := m.gcd t
          let k := m / r
          have hkr_eq : k * r = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m t)
          have hkD : k ∈ D := hD_dvd hm (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m t))
          have hr_div : r ∈ t.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m t, ht_ne0⟩
          have hkt : k.Coprime t := by
            by_contra hnc
            rcases Nat.Prime.not_coprime_iff_dvd.mp hnc with ⟨p, hp, hpk, hpt⟩
            have hpm : p ∣ m := dvd_trans hpk (hkr_eq ▸ dvd_mul_right k r)
            have hpr : p ∣ r := Nat.dvd_gcd hpm hpt
            have hpp : p * p ∣ m := hkr_eq ▸ mul_dvd_mul hpk hpr
            exact hp.not_isUnit (hD_sq hm p hpp)
          refine ⟨(k, r), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hkD, hkt⟩, hr_div⟩, hkr_eq.symm ▸ hm⟩,
            hkr_eq⟩
        · intro _ _
          rfl
      rw [hbij]
      have hterm_simp : ∀ p ∈ S_kr,
          (mu (p.1 * p.2) * ((p.1 * p.2 : ℕ) : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)) *
            Y A (p.1 * p.2).primeFactors =
          mu p.2 * (mu p.1 * (p.1 : ℝ) / (Nat.totient p.1 : ℝ)) * Y A p.1.primeFactors := by
        intro p hp
        have hp' := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hkD : p.1 ∈ D := (Finset.mem_filter.mp hp'.1).1
        have hkt : p.1.Coprime t := (Finset.mem_filter.mp hp'.1).2
        have hrt : p.2 ∣ t := (Nat.mem_divisors.mp hp'.2).1
        have hkr : p.1.Coprime p.2 := hkt.coprime_dvd_right hrt
        have hr_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hrt (Nat.pos_of_ne_zero ht_ne0)
        have hr_sq : Squarefree p.2 := ht_sq.squarefree_of_dvd hrt
        have hr_pf_sub_T : p.2.primeFactors ⊆ T := by
          rw [← ht_pf]
          exact Nat.primeFactors_mono hrt ht_ne0
        have hr_pf_sub_P : p.2.primeFactors ⊆ P := Finset.Subset.trans hr_pf_sub_T hTP
        have hdisj : Disjoint p.1.primeFactors p.2.primeFactors := by
          refine Finset.disjoint_left.mpr ?_
          intro q hq1 hq2
          have hqp := Nat.prime_of_mem_primeFactors hq1
          have hqd : q ∣ Nat.gcd p.1 p.2 :=
            Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq1) (Nat.dvd_of_mem_primeFactors hq2)
          rw [hkr.gcd_eq_one] at hqd
          exact hqp.not_dvd_one hqd
        have hY_mul : Y A (p.1 * p.2).primeFactors = Y A p.1.primeFactors * Y A p.2.primeFactors := by
          dsimp only [Y]
          rw [hkr.primeFactors_mul, Finset.prod_union hdisj]
        have hYr : Y A p.2.primeFactors = (Nat.totient p.2 : ℝ) / (p.2 : ℝ) := by
          have h1 : Y A p.2.primeFactors = ∏ q ∈ p.2.primeFactors, (1 - 1 / (q : ℝ)) := by
            dsimp only [Y, yval]
            refine Finset.prod_congr rfl ?_
            intro q hq
            rw [if_pos (hTA (hr_pf_sub_T hq))]
          rw [h1, htot_div_sq hr_sq hr_pf_sub_P]
        rw [hmu_mul hkr, Nat.totient_mul hkr, hY_mul, hYr]
        have hk_tot_ne0 := htot_ne0_of_pos (hD_pos hkD)
        have hr_tot_ne0 := htot_ne0_of_pos hr_pos
        have hr_real_ne0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos)
        push_cast
        field_simp [hk_tot_ne0, hr_tot_ne0, hr_real_ne0]
      rw [Finset.sum_congr rfl hterm_simp]
      dsimp only [S_kr]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro k _
      dsimp only [a_coef]
      simp only [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro r _
      split_ifs <;> ring
    let Q : Finset ℕ := P \ T
    have hdisj_TQ : Disjoint T Q := Finset.disjoint_sdiff
    have hunion_TQ : T ∪ Q = P := Finset.union_sdiff_of_subset hTP
    have hortho : ∀ (K1 K2 : Finset ℕ), K1 ⊆ Q → K2 ⊆ Q →
        (∑ A ∈ P.powerset, if T ⊆ A then w A * (Y A K1 * Y A K2) else 0) =
        if K1 = K2 then (1 / (t : ℝ)) * ∏ p ∈ K1, (((p : ℝ) - 1) / (p : ℝ) ^ 2) else 0 := by
      intro K1 K2 hK1 hK2
      rw [← Finset.sum_filter]
      have hbij_A : (∑ A ∈ P.powerset.filter (fun A => T ⊆ A), w A * (Y A K1 * Y A K2)) =
          ∑ B ∈ Q.powerset, w (T ∪ B) * (Y (T ∪ B) K1 * Y (T ∪ B) K2) := by
        symm
        refine Finset.sum_bij (fun B _ => T ∪ B) ?_ ?_ ?_ ?_
        · intro B hB
          have hBQ : B ⊆ Q := Finset.mem_powerset.mp hB
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.subset_union_left⟩
          rw [← hunion_TQ]
          exact Finset.union_subset_union_right hBQ
        · intro B1 hB1 B2 hB2 heq
          have hB1Q : B1 ⊆ Q := Finset.mem_powerset.mp hB1
          have hB2Q : B2 ⊆ Q := Finset.mem_powerset.mp hB2
          ext p
          have hmem := Finset.ext_iff.mp heq p
          simp only [Finset.mem_union] at hmem
          constructor
          · intro hp1
            have hpT : p ∉ T := Finset.disjoint_right.mp hdisj_TQ (hB1Q hp1)
            exact (hmem.mp (Or.inr hp1)).resolve_left hpT
          · intro hp2
            have hpT : p ∉ T := Finset.disjoint_right.mp hdisj_TQ (hB2Q hp2)
            exact (hmem.mpr (Or.inr hp2)).resolve_left hpT
        · intro A hA
          rw [Finset.mem_filter, Finset.mem_powerset] at hA
          refine ⟨A \ T, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hA.1 (Finset.Subset.refl T)),
            Finset.union_sdiff_of_subset hA.2⟩
        · intro _ _
          rfl
      rw [hbij_A]
      let g1 : ℕ → ℝ := fun p =>
        (1 / (p : ℝ)) * (if p ∈ K1 then 1 - 1 / (p : ℝ) else 1) * (if p ∈ K2 then 1 - 1 / (p : ℝ) else 1)
      let g0 : ℕ → ℝ := fun p =>
        (1 - 1 / (p : ℝ)) * (if p ∈ K1 then -(1 / (p : ℝ)) else 1) * (if p ∈ K2 then -(1 / (p : ℝ)) else 1)
      have hterm_B : ∀ B ∈ Q.powerset,
          w (T ∪ B) * (Y (T ∪ B) K1 * Y (T ∪ B) K2) =
          (1 / (t : ℝ)) * ((∏ p ∈ B, g1 p) * (∏ p ∈ Q \ B, g0 p)) := by
        intro B hB
        have hBQ : B ⊆ Q := Finset.mem_powerset.mp hB
        have hw_split : w (T ∪ B) =
            (1 / (t : ℝ)) * ∏ p ∈ Q, if p ∈ B then 1 / (p : ℝ) else 1 - 1 / (p : ℝ) := by
          dsimp only [w]
          rw [← hunion_TQ, Finset.prod_union hdisj_TQ]
          have hTprod : (∏ p ∈ T, if p ∈ T ∪ B then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) = 1 / (t : ℝ) := by
            have h1 : (∏ p ∈ T, if p ∈ T ∪ B then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) =
                ∏ p ∈ T, (1 / (p : ℝ)) :=
              Finset.prod_congr rfl (fun p hp => if_pos (Finset.mem_union_left B hp))
            rw [h1, Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod]
          have hQprod : (∏ p ∈ Q, if p ∈ T ∪ B then 1 / (p : ℝ) else 1 - 1 / (p : ℝ)) =
              ∏ p ∈ Q, if p ∈ B then 1 / (p : ℝ) else 1 - 1 / (p : ℝ) := by
            refine Finset.prod_congr rfl ?_
            intro p hpQ
            have hpT : p ∉ T := Finset.disjoint_right.mp hdisj_TQ hpQ
            simp [hpT]
          rw [hTprod, hQprod]
        have hY_ext : ∀ {K : Finset ℕ}, K ⊆ Q →
            Y (T ∪ B) K = ∏ p ∈ Q, if p ∈ K then yval B p else 1 := by
          intro K hKQ
          have h1 : (∏ p ∈ Q, if p ∈ K then yval B p else 1) = ∏ p ∈ K, yval B p := by
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hKQ]
          rw [h1]
          dsimp only [Y, yval]
          refine Finset.prod_congr rfl ?_
          intro p hpK
          have hpT : p ∉ T := Finset.disjoint_right.mp hdisj_TQ (hKQ hpK)
          simp [hpT]
        rw [hw_split, hY_ext hK1, hY_ext hK2, mul_assoc]
        congr 1
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        have hcomb_Q : (∏ p ∈ B, g1 p) * (∏ p ∈ Q \ B, g0 p) =
            ∏ p ∈ Q, if p ∈ B then g1 p else g0 p := by
          have hsplitQ : ∏ p ∈ Q, (if p ∈ B then g1 p else g0 p) =
              (∏ p ∈ Q \ B, if p ∈ B then g1 p else g0 p) *
              (∏ p ∈ B, if p ∈ B then g1 p else g0 p) :=
            (Finset.prod_sdiff hBQ).symm
          rw [hsplitQ, mul_comm]
          congr 1
          · exact (Finset.prod_congr rfl (fun p hp => if_neg (Finset.mem_sdiff.mp hp).2)).symm
          · exact (Finset.prod_congr rfl (fun p hp => if_pos hp)).symm
        rw [hcomb_Q]
        refine Finset.prod_congr rfl ?_
        intro p _
        dsimp only [g1, g0, yval]
        by_cases hpB : p ∈ B <;> by_cases hp1 : p ∈ K1 <;> by_cases hp2 : p ∈ K2 <;>
          simp [hpB, hp1, hp2] <;> ring
      rw [Finset.sum_congr rfl hterm_B, ← Finset.mul_sum, ← Finset.prod_add]
      have hfactor : ∀ p ∈ Q, g1 p + g0 p =
          if p ∈ K1 ∧ p ∈ K2 then ((p : ℝ) - 1) / (p : ℝ) ^ 2
          else if p ∉ K1 ∧ p ∉ K2 then 1 else 0 := by
        intro p hpQ
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hpQ).1
        have hp0 : (p : ℝ) ≠ 0 := hP_ne0 hpP
        dsimp only [g1, g0]
        by_cases hp1 : p ∈ K1 <;> by_cases hp2 : p ∈ K2 <;> simp [hp1, hp2]
        · field_simp [hp0]
          ring
        · ring
        · ring
      rw [Finset.prod_congr rfl hfactor]
      by_cases hEq : K1 = K2
      · rw [if_pos hEq]
        congr 1
        subst hEq
        have h1 : (∏ p ∈ Q, if p ∈ K1 ∧ p ∈ K1 then ((p : ℝ) - 1) / (p : ℝ) ^ 2
            else if p ∉ K1 ∧ p ∉ K1 then 1 else 0) =
            ∏ p ∈ Q, if p ∈ K1 then ((p : ℝ) - 1) / (p : ℝ) ^ 2 else 1 := by
          refine Finset.prod_congr rfl ?_
          intro p _
          by_cases hp1 : p ∈ K1 <;> simp [hp1]
        rw [h1, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hK1]
      · rw [if_neg hEq]
        have hex : ∃ p ∈ Q, (p ∈ K1 ∧ p ∉ K2) ∨ (p ∉ K1 ∧ p ∈ K2) := by
          by_contra hall
          push Not at hall
          apply hEq
          ext p
          constructor
          · intro hp1
            have hpQ : p ∈ Q := hK1 hp1
            exact (hall p hpQ).1 hp1
          · intro hp2
            have hpQ : p ∈ Q := hK2 hp2
            by_contra hp1
            exact (hall p hpQ).2 hp1 hp2
        rcases hex with ⟨p0, hp0Q, (⟨hp1, hp2⟩ | ⟨hp1, hp2⟩)⟩
        · have hz : (∏ p ∈ Q, if p ∈ K1 ∧ p ∈ K2 then ((p : ℝ) - 1) / (p : ℝ) ^ 2
              else if p ∉ K1 ∧ p ∉ K2 then 1 else 0) = 0 :=
            Finset.prod_eq_zero hp0Q (by simp [hp1, hp2])
          rw [hz, mul_zero]
        · have hz : (∏ p ∈ Q, if p ∈ K1 ∧ p ∈ K2 then ((p : ℝ) - 1) / (p : ℝ) ^ 2
              else if p ∉ K1 ∧ p ∉ K2 then 1 else 0) = 0 :=
            Finset.prod_eq_zero hp0Q (by simp [hp1, hp2])
          rw [hz, mul_zero]
    let b : ℕ → ℝ := fun k => a_coef k * mu k * (k : ℝ) / (Nat.totient k : ℝ)
    have hDk_sub_Q : ∀ {k : ℕ}, k ∈ Dk → k.primeFactors ⊆ Q := by
      intro k hk
      have hkD : k ∈ D := (Finset.mem_filter.mp hk).1
      have hkt : k.Coprime t := (Finset.mem_filter.mp hk).2
      refine Finset.subset_sdiff.mpr ⟨hpf_sub_P hkD, ?_⟩
      refine Finset.disjoint_left.mpr ?_
      intro p hpk hpT
      have hpp := Nat.prime_of_mem_primeFactors hpk
      have hpt : p ∣ t := Finset.dvd_prod_of_mem id hpT
      have hpd : p ∣ Nat.gcd k t := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpk) hpt
      rw [hkt.gcd_eq_one] at hpd
      exact hpp.not_dvd_one hpd
    have hsq_step : (∑ A ∈ P.powerset, if T ⊆ A then w A * (f A) ^ 2 else 0) =
        (1 / G ^ 2) * ∑ k1 ∈ Dk, ∑ k2 ∈ Dk, (b k1 * b k2) *
          (∑ A ∈ P.powerset, if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0) := by
      have h1 : (∑ A ∈ P.powerset, if T ⊆ A then w A * (f A) ^ 2 else 0) =
          (1 / G ^ 2) * ∑ A ∈ P.powerset, ∑ k1 ∈ Dk, ∑ k2 ∈ Dk,
            (b k1 * b k2) * (if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        by_cases hTA : T ⊆ A
        · rw [if_pos hTA, hf_cond A hTA, mul_pow, one_div, inv_pow, ← one_div]
          have hsum_sq : (∑ k ∈ Dk, b k * Y A k.primeFactors) ^ 2 =
              ∑ k1 ∈ Dk, ∑ k2 ∈ Dk, (b k1 * Y A k1.primeFactors) * (b k2 * Y A k2.primeFactors) := by
            rw [sq, Finset.sum_mul_sum]
          have hrew : (1 / G ^ 2) * ∑ k1 ∈ Dk, ∑ k2 ∈ Dk,
              (b k1 * b k2) * (if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0) =
              w A * ((1 / G ^ 2) * ∑ k1 ∈ Dk, ∑ k2 ∈ Dk,
                (b k1 * Y A k1.primeFactors) * (b k2 * Y A k2.primeFactors)) := by
            rw [← mul_assoc, mul_comm (w A), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k1 _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k2 _
            rw [if_pos hTA]
            ring
          change w A * ((1 / G ^ 2) * (∑ k ∈ Dk, b k * Y A k.primeFactors) ^ 2) = _
          rw [hsum_sq, hrew]
        · rw [if_neg hTA]
          symm
          have hzero : (∑ k1 ∈ Dk, ∑ k2 ∈ Dk,
              (b k1 * b k2) * (if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0)) = 0 := by
            refine Finset.sum_eq_zero ?_
            intro k1 _
            refine Finset.sum_eq_zero ?_
            intro k2 _
            rw [if_neg hTA, mul_zero]
          rw [hzero, mul_zero]
      rw [h1]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k1 _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k2 _
      rw [Finset.mul_sum]
    rw [hsq_step]
    have hdiag : (∑ k1 ∈ Dk, ∑ k2 ∈ Dk, (b k1 * b k2) *
          (∑ A ∈ P.powerset, if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0)) =
        (1 / (t : ℝ)) * ∑ k ∈ Dk, z k t / (Nat.totient k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k1 hk1
      have hk1D : k1 ∈ D := (Finset.mem_filter.mp hk1).1
      have hinner : ∀ k2 ∈ Dk, (b k1 * b k2) *
            (∑ A ∈ P.powerset, if T ⊆ A then w A * (Y A k1.primeFactors * Y A k2.primeFactors) else 0) =
          if k2 = k1 then (1 / (t : ℝ)) * (z k1 t / (Nat.totient k1 : ℝ)) else 0 := by
        intro k2 hk2
        have hk2D : k2 ∈ D := (Finset.mem_filter.mp hk2).1
        rw [hortho k1.primeFactors k2.primeFactors (hDk_sub_Q hk1) (hDk_sub_Q hk2)]
        have hpf_iff : k1.primeFactors = k2.primeFactors ↔ k2 = k1 := by
          constructor
          · intro hpf
            have h1 := Nat.prod_primeFactors_of_squarefree (hD_sq hk1D)
            have h2 := Nat.prod_primeFactors_of_squarefree (hD_sq hk2D)
            rw [← h1, ← h2, hpf]
          · intro heq
            rw [heq]
        by_cases heq : k2 = k1
        · rw [if_pos (hpf_iff.mpr heq), if_pos heq, heq]
          rw [htot_div_sq2 (hD_sq hk1D) (hpf_sub_P hk1D)]
          dsimp only [b, z, a_coef]
          have hmu1 : mu k1 ^ 2 = 1 := hmu_sq (hD_sq hk1D)
          have hk1_ne0 : (k1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hD_ne0 hk1D)
          have htot1_ne0 : (Nat.totient k1 : ℝ) ≠ 0 := htot_ne0_of_pos (hD_pos hk1D)
          field_simp [ht_real_ne0, hk1_ne0, htot1_ne0]
          rw [hmu1, mul_one]
        · rw [if_neg (mt hpf_iff.mp heq), if_neg heq, mul_zero]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' Dk k1, if_pos hk1]
    rw [hdiag]
    dsimp only [Dk]
    rw [Finset.sum_filter]
    field_simp [ht_real_ne0, hG_ne0]
  · intro p hpP q hqP hpq k hkD _
    have hp : p.Prime := hP_prime hpP
    have hq : q.Prime := hP_prime hqP
    have hp2 : 2 ≤ p := hp.two_le
    have hq2 : 2 ≤ q := hq.two_le
    have hdiv_pq : (p * q).divisors = {1, p, q, p * q} := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, _⟩
        rcases Nat.dvd_mul.mp hr with ⟨a, b, hap, hbq, rfl⟩
        rcases hp.eq_one_or_self_of_dvd a hap with rfl | rfl <;>
          rcases hq.eq_one_or_self_of_dvd b hbq with rfl | rfl <;>
          simp
      · rintro (hr | hr | hr | hr) <;> rw [hr]
        · exact ⟨one_dvd _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
        · exact ⟨dvd_mul_right p q, mul_ne_zero hp.ne_zero hq.ne_zero⟩
        · exact ⟨dvd_mul_left q p, mul_ne_zero hp.ne_zero hq.ne_zero⟩
        · exact ⟨dvd_refl _, mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have h1p : (1 : ℕ) ≠ p := hp.ne_one.symm
    have h1q : (1 : ℕ) ≠ q := hq.ne_one.symm
    have h1pq : (1 : ℕ) ≠ p * q := by nlinarith
    have hp_pq : p ≠ p * q := by nlinarith
    have hq_pq : q ≠ p * q := by nlinarith
    have hmu1 : mu 1 = 1 := by
      dsimp only [mu]
      simp
    have hmup : mu p = -1 := by
      dsimp only [mu]
      simp [ArithmeticFunction.moebius_apply_prime hp]
    have hmuq : mu q = -1 := by
      dsimp only [mu]
      simp [ArithmeticFunction.moebius_apply_prime hq]
    have hmupq : mu (p * q) = 1 := by
      rw [hmu_mul ((Nat.coprime_primes hp hq).mpr hpq), hmup, hmuq]
      norm_num
    have hsum_pq : (∑ r ∈ (p * q).divisors, if k * r ∈ D then mu r else 0) =
        1 + (if k * p ∈ D then (-1 : ℝ) else 0) + (if k * q ∈ D then (-1 : ℝ) else 0) +
        (if k * p * q ∈ D then (1 : ℝ) else 0) := by
      rw [hdiv_pq]
      rw [Finset.sum_insert (by simp [h1p, h1q, h1pq])]
      rw [Finset.sum_insert (by simp [hpq, hp_pq])]
      rw [Finset.sum_insert (by simp [hq_pq])]
      rw [Finset.sum_singleton]
      rw [mul_one, if_pos hkD, hmu1, hmup, hmuq, hmupq, ← mul_assoc]
      ring
    have hkpq_kp : k * p * q ∈ D → k * p ∈ D := fun h => hD_dvd h (dvd_mul_right (k * p) q)
    have hkpq_kq : k * p * q ∈ D → k * q ∈ D := fun h => hD_dvd h ⟨p, by ring⟩
    dsimp only [z]
    rw [hsum_pq]
    by_cases h1 : k * p ∈ D <;> by_cases h2 : k * q ∈ D <;> by_cases h3 : k * p * q ∈ D
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · exact absurd (hkpq_kq h3) h2
    · simp [h1, h2, h3]
    · exact absurd (hkpq_kp h3) h1
    · simp [h1, h2, h3]
    · exact absurd (hkpq_kp h3) h1
    · simp [h1, h2, h3]
