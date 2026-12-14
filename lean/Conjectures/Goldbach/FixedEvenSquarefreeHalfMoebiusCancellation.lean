import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

private lemma sum_powerset_neg_one_pow_zero {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) :
    (∑ S ∈ s.powerset, (-1 : ℤ) ^ S.card) = 0 := by
  rcases hs with ⟨a, ha⟩
  set t := s.erase a
  have hat : a ∉ t := Finset.notMem_erase a s
  have hst : s = insert a t := (Finset.insert_erase ha).symm
  have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro D h1 h2
    rw [Finset.mem_powerset] at h1
    rw [Finset.mem_image] at h2
    rcases h2 with ⟨E, _, rfl⟩
    exact hat (h1 (Finset.mem_insert_self a E))
  have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
    intro D1 h1 D2 h2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at h1 h2
    have h1a : a ∉ D1 := fun h => hat (h1 h)
    have h2a : a ∉ D2 := fun h => hat (h2 h)
    have her := congrArg (fun E => E.erase a) heq
    simpa [Finset.erase_insert h1a, Finset.erase_insert h2a] using her
  rw [hst, Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun D hD => ?_
  have hDa : a ∉ D := fun h => hat (Finset.mem_powerset.mp hD h)
  rw [Finset.card_insert_of_notMem hDa, pow_succ]
  ring

private lemma prod_primes_primeFactors_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ S, p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => (hS' p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_prime.ne_zero hprod_ne,
      ha_prime.primeFactors, ih hS']
    ext x
    simp

private lemma moebius_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes ha_prime (hS' p hp)).mpr hne
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime ha_prime, ih hS', pow_succ]
    ring

theorem Conjectures.Goldbach.FixedEvenSquarefreeHalfMoebiusCancellation : (by
  classical
  exact ∀ v : ℕ, 1 < v → Squarefree v →
    let H := ∑ d ∈ v.divisors.filter (fun d => d^2 < v), ArithmeticFunction.moebius d
    let P := v.primeFactors
    H = (∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p)^2 < v),
           (-1 : ℤ)^S.card) ∧
    (v.Prime → H = 1) ∧
    (¬ v.Prime → (Even P.card ∨ ∃ p ∈ P, v < p^2) → H = 0)) := by
  classical
  intro v hv hsf H P
  have hv0 : v ≠ 0 := by omega
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hprodP : (∏ p ∈ P, p) = v := Nat.prod_primeFactors_of_squarefree hsf
  have hpart1 : H = ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ^ 2 < v),
      (-1 : ℤ) ^ S.card := by
    dsimp [H]
    symm
    refine Finset.sum_nbij' (fun S => ∏ p ∈ S, p) (fun d => d.primeFactors) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨?_, hv0⟩, hS.2⟩
      rw [← hprodP]
      exact Finset.prod_dvd_prod_of_subset S P id hS.1
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_filter, Finset.mem_powerset]
      have hdsf : Squarefree d := hsf.squarefree_of_dvd hd.1.1
      have hprodd : (∏ p ∈ d.primeFactors, p) = d := Nat.prod_primeFactors_of_squarefree hdsf
      refine ⟨Nat.primeFactors_mono hd.1.1 hv0, ?_⟩
      rw [hprodd]
      exact hd.2
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact prod_primes_primeFactors_eq S (fun p hp => hP_prime p (hS.1 hp))
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.prod_primeFactors_of_squarefree (hsf.squarefree_of_dvd hd.1.1)
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact (moebius_prod_primes S (fun p hp => hP_prime p (hS.1 hp))).symm
  refine ⟨hpart1, ?_, ?_⟩
  · intro hvprime
    rw [hpart1]
    have hPeq : P = {v} := hvprime.primeFactors
    have hfilt : P.powerset.filter (fun S => (∏ p ∈ S, p) ^ 2 < v) = {∅} := by
      rw [hPeq]
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hlt⟩
        · rfl
        · simp only [Finset.prod_singleton] at hlt
          nlinarith
      · rintro rfl
        exact ⟨Or.inl rfl, by simpa using hv⟩
    rw [hfilt, Finset.sum_singleton]
    simp
  · intro hnotprime hcond
    rw [hpart1]
    rcases hcond with heven | ⟨p0, hp0P, hp0sq⟩
    · have hPne : P.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.prod_empty] at hprodP
        omega
      let L := P.powerset.filter (fun S => (∏ p ∈ S, p) ^ 2 < v)
      let G := P.powerset.filter (fun S => ¬ ((∏ p ∈ S, p) ^ 2 < v))
      have hdisj : Disjoint L G := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : L ∪ G = P.powerset := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter, L, G]
        tauto
      have htot : (∑ S ∈ L, (-1 : ℤ) ^ S.card) + (∑ S ∈ G, (-1 : ℤ) ^ S.card) = 0 := by
        rw [← Finset.sum_union hdisj, hunion]
        exact sum_powerset_neg_one_pow_zero P hPne
      have hno_sq : ∀ S ⊆ P, (∏ p ∈ S, p) ^ 2 ≠ v := by
        intro S hSP heq
        set d := ∏ p ∈ S, p
        have hd_gt1 : 1 < d := by
          by_contra hle
          have : d = 0 ∨ d = 1 := by omega
          rcases this with h0 | h1
          · rw [h0] at heq; omega
          · rw [h1] at heq; omega
        have hdvd : d * d ∣ v := ⟨1, by rw [mul_one, ← sq, heq]⟩
        have hu : IsUnit d := hsf d hdvd
        have := Nat.isUnit_iff.mp hu
        omega
      have hprod_compl : ∀ S ⊆ P, (∏ p ∈ S, p) * (∏ p ∈ P \ S, p) = v := by
        intro S hSP
        rw [mul_comm, Finset.prod_sdiff hSP, hprodP]
      have hsym : (∑ S ∈ G, (-1 : ℤ) ^ S.card) = ∑ S ∈ L, (-1 : ℤ) ^ S.card := by
        refine Finset.sum_nbij' (fun S => P \ S) (fun S => P \ S) ?_ ?_ ?_ ?_ ?_
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, ?_⟩
          have hge : v ≤ (∏ p ∈ S, p) ^ 2 := not_lt.mp hS.2
          have hne : (∏ p ∈ S, p) ^ 2 ≠ v := hno_sq S hS.1
          have hgt : v < (∏ p ∈ S, p) ^ 2 := lt_of_le_of_ne hge hne.symm
          have hmul := hprod_compl S hS.1
          have hsq : (∏ p ∈ S, p) ^ 2 * (∏ p ∈ P \ S, p) ^ 2 = v * v := by
            calc
              (∏ p ∈ S, p) ^ 2 * (∏ p ∈ P \ S, p) ^ 2 = ((∏ p ∈ S, p) * (∏ p ∈ P \ S, p)) ^ 2 := by ring
              _ = v * v := by rw [hmul, sq]
          nlinarith
        · intro S hS
          rw [Finset.mem_filter, Finset.mem_powerset] at hS
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨Finset.sdiff_subset, ?_⟩
          have hmul := hprod_compl S hS.1
          have hsq : (∏ p ∈ S, p) ^ 2 * (∏ p ∈ P \ S, p) ^ 2 = v * v := by
            calc
              (∏ p ∈ S, p) ^ 2 * (∏ p ∈ P \ S, p) ^ 2 = ((∏ p ∈ S, p) * (∏ p ∈ P \ S, p)) ^ 2 := by ring
              _ = v * v := by rw [hmul, sq]
          intro hlt2
          nlinarith [hS.2]
        · intro S hS
          exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
        · intro S hS
          exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
        · intro S hS
          have hSP : S ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hle : S.card ≤ P.card := Finset.card_le_card hSP
          have hcard : (P \ S).card = P.card - S.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSP]
          rw [hcard]
          rcases heven with ⟨k, hk⟩
          have hpar : (P.card - S.card) + S.card = 2 * k := by omega
          have h1 : (-1 : ℤ) ^ ((P.card - S.card) + S.card) = 1 := by
            rw [hpar, pow_mul]; norm_num
          rw [pow_add] at h1
          have hsq1 : (-1 : ℤ) ^ S.card * (-1 : ℤ) ^ S.card = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc
            (-1 : ℤ) ^ S.card = 1 * (-1 : ℤ) ^ S.card := (one_mul _).symm
            _ = ((-1 : ℤ) ^ (P.card - S.card) * (-1 : ℤ) ^ S.card) * (-1 : ℤ) ^ S.card := by rw [h1]
            _ = (-1 : ℤ) ^ (P.card - S.card) * ((-1 : ℤ) ^ S.card * (-1 : ℤ) ^ S.card) := by ring
            _ = (-1 : ℤ) ^ (P.card - S.card) := by rw [hsq1, mul_one]
      change ∑ S ∈ L, (-1 : ℤ) ^ S.card = 0
      linarith
    · have hfilt : P.powerset.filter (fun S => (∏ p ∈ S, p) ^ 2 < v) = (P.erase p0).powerset := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
        constructor
        · rintro ⟨hSP, hlt⟩
          refine ⟨hSP, ?_⟩
          intro hp0S
          have hp0_le : p0 ≤ ∏ p ∈ S, p := by
            have h1 := Finset.mul_prod_erase S id hp0S
            have hpos : 0 < ∏ p ∈ S.erase p0, p :=
              Finset.prod_pos fun p hp => (hP_prime p (hSP (Finset.mem_of_mem_erase hp))).pos
            dsimp at h1
            nlinarith
          nlinarith
        · rintro ⟨hSP, hp0not⟩
          refine ⟨hSP, ?_⟩
          have hSub_er : S ⊆ P.erase p0 := Finset.subset_erase.mpr ⟨hSP, hp0not⟩
          have hprod_le : (∏ p ∈ S, p) ≤ ∏ p ∈ P.erase p0, p :=
            Nat.le_of_dvd (Finset.prod_pos fun p hp => (hP_prime p (Finset.mem_of_mem_erase hp)).pos)
              (Finset.prod_dvd_prod_of_subset S (P.erase p0) id hSub_er)
          have hmul : p0 * (∏ p ∈ P.erase p0, p) = v := by
            have := Finset.mul_prod_erase P id hp0P
            simpa [hprodP] using this
          have hlt_er : (∏ p ∈ P.erase p0, p) ^ 2 < v := by
            have hsq : p0 ^ 2 * (∏ p ∈ P.erase p0, p) ^ 2 = v * v := by
              calc
                p0 ^ 2 * (∏ p ∈ P.erase p0, p) ^ 2 = (p0 * ∏ p ∈ P.erase p0, p) ^ 2 := by ring
                _ = v * v := by rw [hmul, sq]
            nlinarith
          have hsq_le : (∏ p ∈ S, p) ^ 2 ≤ (∏ p ∈ P.erase p0, p) ^ 2 :=
            Nat.pow_le_pow_left hprod_le 2
          omega
      have her_ne : (P.erase p0).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hPeq : P = {p0} := by
          rw [← Finset.insert_erase hp0P, hemp]
          rfl
        rw [hPeq, Finset.prod_singleton] at hprodP
        rw [← hprodP] at hnotprime
        exact hnotprime (hP_prime p0 hp0P)
      rw [hfilt]
      exact sum_powerset_neg_one_pow_zero (P.erase p0) her_ne
