import Mathlib

namespace Conjectures.OddPerfect.ZelinskyZ02Aux

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q → ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.prod_empty] at h
    exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a t ha ih =>
    intro h
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hpt
    · exact ⟨a, Finset.mem_insert_self a t, hpa⟩
    · rcases ih hpt with ⟨q, hqt, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqt, hpq⟩

private lemma prod_primeFactors_eq_self {R : ℕ} (hR0 : R ≠ 0) (hsq : Squarefree R) :
    ∏ p ∈ R.primeFactors, p = R := by
  revert hR0 hsq
  induction R using Nat.strong_induction_on with
  | ind R ih =>
    intro hR0 hsq
    by_cases hR1 : R = 1
    · subst hR1; simp
    · set p := R.minFac
      have hp : p.Prime := Nat.minFac_prime hR1
      have hdvd : p ∣ R := Nat.minFac_dvd R
      rcases hdvd with ⟨m, hm⟩
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hm; exact hR0 hm
      have hp_not_dvd_m : ¬ p ∣ m := by
        intro hpm
        rcases hpm with ⟨k, hk⟩
        have hpp : p * p ∣ R := ⟨k, by rw [hm, hk]; ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hsq_m : Squarefree m := hsq.squarefree_of_dvd ⟨p, by rw [hm, mul_comm]⟩
      have hm_lt : m < R := by
        have hp2 : 2 ≤ p := hp.two_le
        have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        nlinarith
      have hpf : R.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        simp
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact hp_not_dvd_m (Nat.mem_primeFactors.mp hmem).2.1
      rw [hpf, Finset.prod_insert hp_not_mem, ih m hm_lt hm0 hsq_m, ← hm]

private lemma coprime_of_disjoint_primes {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ q ∈ T, q.Prime) (hd : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ q ∈ T, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hcop_p : Nat.Coprime p (∏ q ∈ T, q) := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      rcases prime_dvd_finset_prod hp_prime T hdvd with ⟨q, hqT, hpq⟩
      have hq_prime : q.Prime := hT q hqT
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact Finset.disjoint_left.mp hd (Finset.mem_insert_self p s) (heq ▸ hqT)
    have hcop_s : Nat.Coprime (∏ x ∈ s, x) (∏ q ∈ T, q) :=
      ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
        (Disjoint.mono_left (Finset.subset_insert p s) hd)
    exact hcop_p.mul_left hcop_s

private lemma totient_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have := coprime_of_disjoint_primes (S := {p}) (T := s)
        (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ hp_prime)
        hs_prime (Finset.disjoint_singleton_left.mpr hp)
      simpa using this
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime, ih hs_prime]

private lemma odd_prod_ge {T : Finset ℕ} (hT : ∀ p ∈ T, 3 ≤ p) :
    2 * T.card + 1 ≤ ∏ p ∈ T, p := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp]
    have hp3 : 3 ≤ p := hT p (Finset.mem_insert_self p s)
    have hs := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
    nlinarith

private lemma odd_prod_of_odd {T : Finset ℕ} (hT : ∀ p ∈ T, Odd p) :
    Odd (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    exact (hT p (Finset.mem_insert_self p s)).mul (ih fun q hq => hT q (Finset.mem_insert_of_mem hq))

private lemma prod_le_one_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ f x) (h1 : ∀ x ∈ s, f x ≤ 1) :
    ∏ x ∈ s, f x ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := h0 x (Finset.mem_insert_self x t)
    have hx1 : f x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : 0 ≤ ∏ y ∈ t, f y :=
      Finset.prod_nonneg fun y hy => h0 y (Finset.mem_insert_of_mem hy)
    have ht1 : ∏ y ∈ t, f y ≤ 1 :=
      ih (fun y hy => h0 y (Finset.mem_insert_of_mem hy))
        (fun y hy => h1 y (Finset.mem_insert_of_mem hy))
    nlinarith

private lemma one_sub_prod_le_sum {α : Type*} (s : Finset α) {a : α → ℝ}
    (h0 : ∀ x ∈ s, 0 ≤ a x) (h1 : ∀ x ∈ s, a x ≤ 1) :
    1 - ∏ x ∈ s, (1 - a x) ≤ ∑ x ∈ s, a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ y ∈ t, 0 ≤ a y := fun y hy => h0 y (Finset.mem_insert_of_mem hy)
    have ht1 : ∀ y ∈ t, a y ≤ 1 := fun y hy => h1 y (Finset.mem_insert_of_mem hy)
    have hih := ih ht0 ht1
    have hP_le : ∏ y ∈ t, (1 - a y) ≤ 1 :=
      prod_le_one_nonneg t (fun y hy => by linarith [ht1 y hy]) (fun y hy => by linarith [ht0 y hy])
    nlinarith

private lemma subset_A_lt_B {R : ℕ} (hR1 : 1 < R) (hodd : Odd R) (hsq : Squarefree R)
    (htot : 2 * R.totient < R)
    (hgap : 2 * (R - 2 * R.totient) < R.primeFactors.card - 1 + R.minFac)
    {S : Finset ℕ} (hS : S ⊂ R.primeFactors) :
    ∏ p ∈ S, p < 2 * (∏ p ∈ S, p).totient := by
  set I := R.primeFactors
  set A := ∏ p ∈ S, p
  set B := 2 * A.totient
  set J := I \ S
  set C := ∏ p ∈ J, p
  have hI_prime : ∀ p ∈ I, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hS_sub : S ⊆ I := hS.subset
  have hJ_sub : J ⊆ I := Finset.sdiff_subset
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hI_prime p (hS_sub hp)
  have hJ_prime : ∀ p ∈ J, p.Prime := fun p hp => hI_prime p (hJ_sub hp)
  have hdisj : Disjoint S J := Finset.disjoint_sdiff
  have hunion : S ∪ J = I := Finset.union_sdiff_of_subset hS_sub
  have hR_eq : A * C = R := by
    calc A * C = ∏ p ∈ S ∪ J, p := (Finset.prod_union hdisj).symm
      _ = ∏ p ∈ I, p := by rw [hunion]
      _ = R := prod_primeFactors_eq_self (by omega) hsq
  have hcop : Nat.Coprime A C := coprime_of_disjoint_primes hS_prime hJ_prime hdisj
  have hphi_eq : R.totient = A.totient * C.totient := by
    rw [← hR_eq, Nat.totient_mul hcop]
  have hI_odd : ∀ p ∈ I, Odd p := by
    intro p hp
    have hdvd : p ∣ R := (Nat.mem_primeFactors.mp hp).2.1
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | hp_odd
    · exfalso
      have h2R : 2 ∣ R := dvd_trans ⟨k, by omega⟩ hdvd
      rcases hodd with ⟨m, hm⟩
      omega
    · exact hp_odd
  have hI_ge3 : ∀ p ∈ I, 3 ≤ p := by
    intro p hp
    have hp2 := (hI_prime p hp).two_le
    rcases hI_odd p hp with ⟨k, hk⟩
    omega
  have hA_odd : Odd A := odd_prod_of_odd fun p hp => hI_odd p (hS_sub hp)
  have hA_ge : 2 * S.card + 1 ≤ A := odd_prod_ge fun p hp => hI_ge3 p (hS_sub hp)
  have hJ_ne : J.Nonempty := Finset.sdiff_nonempty.mpr hS.2
  obtain ⟨q, hqJ⟩ := hJ_ne
  have hqI : q ∈ I := hJ_sub hqJ
  have hq_ge_min : R.minFac ≤ q :=
    Nat.minFac_le_of_dvd (hI_prime q hqI).two_le (Nat.mem_primeFactors.mp hqI).2.1
  have hmin_ge3 : 3 ≤ R.minFac := by
    have hmp : R.minFac ∈ I :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd R, by omega⟩
    exact hI_ge3 R.minFac hmp
  have hC_ge : R.minFac + (J.card - 1) ≤ C := by
    have hsplit : C = q * ∏ r ∈ J.erase q, r := (Finset.mul_prod_erase J id hqJ).symm
    have herase_ge : 2 * (J.erase q).card + 1 ≤ ∏ r ∈ J.erase q, r :=
      odd_prod_ge fun r hr => hI_ge3 r (hJ_sub (Finset.mem_of_mem_erase hr))
    have hcard_er : (J.erase q).card = J.card - 1 := Finset.card_erase_of_mem hqJ
    rw [hcard_er] at herase_ge
    nlinarith
  have hC_gt1 : 1 < C := by omega
  have hC_phi_lt : C.totient < C := Nat.totient_lt C hC_gt1
  have hI_card : I.card = S.card + J.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  by_contra hle
  push Not at hle
  have hBA_lt : B < A := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso
      rcases hA_odd with ⟨k, hk⟩
      dsimp only [B] at h
      omega
  have hD_ge : (A - 1) + C ≤ R - 2 * R.totient := by
    have hR_sub : 2 * R.totient = B * C.totient := by
      rw [hphi_eq]; dsimp only [B]; ring
    have h1 : B * C.totient + (A - 1 + C) ≤ A * C := by
      have hA1 : 1 ≤ A := by omega
      have hAB1 : B + 1 ≤ A := hBA_lt
      have hC1 : C.totient + 1 ≤ C := hC_phi_lt
      zify [hA1] at hAB1 hC1 ⊢
      nlinarith
    omega
  omega

private lemma zelinskyZ02_part1 :
    open scoped Classical in
    ∀ R : ℕ, 1 < R → Odd R → Squarefree R → 2*R.totient < R →
     let I := R.primeFactors
     2*(R-2*R.totient) < I.card-1+R.minFac →
     ∀ S : Finset ℕ, S ⊂ I →
     let A := ∏ p ∈ S, p
     let B := 2*A.totient
     let J := I \ S
     A < B ∧ Nat.gcd A B ∣ R-2*R.totient ∧
     ∀ q ∈ J, (∀ r ∈ J, q ≤ r) →
     (B-A)*q < J.card*B ∧ (2 ≤ J.card → B < (B-A)*q) := by
  classical
  intro R hR1 hodd hsq htot
  dsimp only
  intro hgap S hS
  set I := R.primeFactors
  set A := ∏ p ∈ S, p
  set B := 2 * A.totient
  set J := I \ S
  set C := ∏ p ∈ J, p
  have hI_prime : ∀ p ∈ I, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hS_sub : S ⊆ I := hS.subset
  have hJ_sub : J ⊆ I := Finset.sdiff_subset
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hI_prime p (hS_sub hp)
  have hJ_prime : ∀ p ∈ J, p.Prime := fun p hp => hI_prime p (hJ_sub hp)
  have hdisj : Disjoint S J := Finset.disjoint_sdiff
  have hunion : S ∪ J = I := Finset.union_sdiff_of_subset hS_sub
  have hR_eq : A * C = R := by
    calc A * C = ∏ p ∈ S ∪ J, p := (Finset.prod_union hdisj).symm
      _ = ∏ p ∈ I, p := by rw [hunion]
      _ = R := prod_primeFactors_eq_self (by omega) hsq
  have hcop : Nat.Coprime A C := coprime_of_disjoint_primes hS_prime hJ_prime hdisj
  have hphi_eq : R.totient = A.totient * C.totient := by
    rw [← hR_eq, Nat.totient_mul hcop]
  have hAB : A < B := subset_A_lt_B hR1 hodd hsq htot hgap hS
  refine ⟨hAB, ?_, ?_⟩
  · have hdvdR : Nat.gcd A B ∣ R := dvd_trans (Nat.gcd_dvd_left A B) ⟨C, hR_eq.symm⟩
    have hdvd2phi : Nat.gcd A B ∣ 2 * R.totient := by
      have : B ∣ 2 * R.totient := by
        rw [hphi_eq]; exact ⟨C.totient, by dsimp only [B]; ring⟩
      exact dvd_trans (Nat.gcd_dvd_right A B) this
    exact Nat.dvd_sub hdvdR hdvd2phi
  · intro q hqJ hqmin
    have hq_pos : 0 < q := (hJ_prime q hqJ).pos
    constructor
    · -- (B - A) * q < J.card * B
      have hA_pos : 0 < A := Finset.prod_pos fun p hp => (hS_prime p hp).pos
      have hB_pos : 0 < B := by omega
      have hC_pos : 0 < C := Finset.prod_pos fun r hr => (hJ_prime r hr).pos
      have hBphi_lt : B * C.totient < A * C := by
        have : 2 * R.totient = B * C.totient := by rw [hphi_eq]; dsimp only [B]; ring
        omega
      have hC_tot_eq : (C.totient : ℝ) / (C : ℝ) = ∏ r ∈ J, (1 - 1 / (r : ℝ)) := by
        have h1 : (C.totient : ℝ) = ∏ r ∈ J, ((r : ℝ) - 1) := by
          rw [totient_prod_primes hJ_prime]
          push_cast
          refine Finset.prod_congr rfl fun r hr => ?_
          have hr1 : 1 ≤ r := (hJ_prime r hr).one_le
          rw [Nat.cast_sub hr1, Nat.cast_one]
        have h2 : (C : ℝ) = ∏ r ∈ J, (r : ℝ) := by dsimp only [C]; push_cast; rfl
        rw [h1, h2, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun r hr => ?_
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (hJ_prime r hr).ne_zero
        field_simp [hr_ne]
      have hB_pos_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      have hC_pos_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hlt_real : (C.totient : ℝ) / (C : ℝ) < (A : ℝ) / (B : ℝ) := by
        rw [div_lt_div_iff₀ hC_pos_r hB_pos_r]
        have : ((B * C.totient : ℕ) : ℝ) < ((A * C : ℕ) : ℝ) := by exact_mod_cast hBphi_lt
        push_cast at this
        linarith
      have hbern : 1 - ∏ r ∈ J, (1 - 1 / (r : ℝ)) ≤ ∑ r ∈ J, (1 / (r : ℝ)) := by
        refine one_sub_prod_le_sum J ?_ ?_
        · intro r hr; positivity
        · intro r hr
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hJ_prime r hr).one_le
          rw [div_le_one (by linarith)]
          exact hr1
      have hsum_le : ∑ r ∈ J, (1 / (r : ℝ)) ≤ (J.card : ℝ) / (q : ℝ) := by
        calc ∑ r ∈ J, (1 / (r : ℝ))
            ≤ ∑ _r ∈ J, (1 / (q : ℝ)) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have hqr : (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hqmin r hr
              exact one_div_le_one_div_of_le hq_pos_r hqr
          _ = (J.card : ℝ) / (q : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hratio : ((B : ℝ) - (A : ℝ)) / (B : ℝ) < (J.card : ℝ) / (q : ℝ) := by
        have h1 : ((B : ℝ) - (A : ℝ)) / (B : ℝ) = 1 - (A : ℝ) / (B : ℝ) := by
          field_simp [ne_of_gt hB_pos_r]
        rw [h1]
        linarith [hC_tot_eq, hlt_real, hbern, hsum_le]
      rw [div_lt_div_iff₀ hB_pos_r hq_pos_r] at hratio
      have hsub_cast : (((B - A) * q : ℕ) : ℝ) < ((J.card * B : ℕ) : ℝ) := by
        rw [Nat.cast_mul ((B - A)) q, Nat.cast_sub hAB.le, Nat.cast_mul J.card B]
        exact hratio
      exact_mod_cast hsub_cast
    · -- 2 ≤ J.card → B < (B - A) * q
      intro hJ2
      have hqI : q ∈ I := hJ_sub hqJ
      have hq_notS : q ∉ S := (Finset.mem_sdiff.mp hqJ).2
      have hS'_sub : insert q S ⊆ I := Finset.insert_subset hqI hS_sub
      have hS'_ssub : insert q S ⊂ I := by
        rw [Finset.ssubset_iff_of_subset hS'_sub]
        have her_ne : (J.erase q).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hqJ]
          omega
        obtain ⟨r, hr⟩ := her_ne
        have hrJ : r ∈ J := Finset.mem_of_mem_erase hr
        have hr_ne : r ≠ q := Finset.ne_of_mem_erase hr
        refine ⟨r, hJ_sub hrJ, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hr_ne, (Finset.mem_sdiff.mp hrJ).2⟩
      have hAB' := subset_A_lt_B hR1 hodd hsq htot hgap hS'_ssub
      have hA'_eq : ∏ p ∈ insert q S, p = q * A := Finset.prod_insert hq_notS
      have hcop_qA : Nat.Coprime q A := by
        have := coprime_of_disjoint_primes (S := {q}) (T := S)
          (fun x hx => by simp only [Finset.mem_singleton] at hx; exact hx ▸ hI_prime q hqI)
          hS_prime (Finset.disjoint_singleton_left.mpr hq_notS)
        simpa using this
      rw [hA'_eq, Nat.totient_mul hcop_qA, Nat.totient_prime (hI_prime q hqI)] at hAB'
      have hq1 : 1 ≤ q := (hI_prime q hqI).one_le
      have h1 : B * (q - 1) = B * q - B := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h2 : (B - A) * q = B * q - A * q := Nat.mul_sub_right_distrib B A q
      have h3 : A * q < B * (q - 1) := by
        calc A * q = q * A := mul_comm A q
          _ < 2 * ((q - 1) * A.totient) := hAB'
          _ = B * (q - 1) := by dsimp only [B]; ring
      have hAq_lt : A * q < B * q := Nat.mul_lt_mul_of_pos_right hAB hq_pos
      have hB_le_Bq : B ≤ B * q := Nat.le_mul_of_pos_right B hq_pos
      omega

private lemma zelinskyZ02_part2 :
    open scoped Classical in
    ∀ A p q : ℕ, 0 < A → p.Prime → q.Prime → p ≠ q → ¬p ∣ A → ¬q ∣ A →
     let B : ℤ := 2*(A.totient:ℤ)
     let δ := B-A
     0 < δ → ∀ D : ℤ,
     (((A*p*q:ℕ):ℤ)-2*((A*p*q).totient:ℤ) = D ↔
       (δ*p-B)*(δ*q-B) = A*B-δ*D) := by
  intro A p q _hA hp hq hpq hnp hnq
  dsimp only
  intro hδ D
  have hcop_Ap : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hnp).symm
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_Ap_q : Nat.Coprime (A * p) q :=
    (hq.coprime_iff_not_dvd.mpr hnq).symm.mul_left hcop_pq
  have hphi : (A * p * q).totient = A.totient * (p - 1) * (q - 1) := by
    rw [Nat.totient_mul hcop_Ap_q, Nat.totient_mul hcop_Ap,
      Nat.totient_prime hp, Nat.totient_prime hq]
  have hphi_z : (((A * p * q).totient : ℕ) : ℤ) =
      (A.totient : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    rw [hphi]
    push_cast [hp.one_le, hq.one_le]
    ring
  rw [hphi_z]
  push_cast
  have hid : (2 * (A.totient : ℤ) - (A : ℤ)) *
      ((A : ℤ) * (p : ℤ) * (q : ℤ) - 2 * ((A.totient : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1))) =
      (A : ℤ) * (2 * (A.totient : ℤ)) -
      ((2 * (A.totient : ℤ) - (A : ℤ)) * (p : ℤ) - 2 * (A.totient : ℤ)) *
      ((2 * (A.totient : ℤ) - (A : ℤ)) * (q : ℤ) - 2 * (A.totient : ℤ)) := by ring
  constructor
  · intro h
    rw [← h, hid]
    ring
  · intro h
    have hmul : (2 * (A.totient : ℤ) - (A : ℤ)) *
        ((A : ℤ) * (p : ℤ) * (q : ℤ) - 2 * ((A.totient : ℤ) * ((p : ℤ) - 1) * ((q : ℤ) - 1))) =
        (2 * (A.totient : ℤ) - (A : ℤ)) * D := by
      linarith [hid, h]
    exact mul_left_cancel₀ (ne_of_gt hδ) hmul

lemma zelinskyZ02 :
    (
      open scoped Classical in
      ∀ R : ℕ, 1 < R → Odd R → Squarefree R → 2*R.totient < R →
       let I := R.primeFactors
       2*(R-2*R.totient) < I.card-1+R.minFac →
       ∀ S : Finset ℕ, S ⊂ I →
       let A := ∏ p ∈ S, p
       let B := 2*A.totient
       let J := I \ S
       A < B ∧ Nat.gcd A B ∣ R-2*R.totient ∧
       ∀ q ∈ J, (∀ r ∈ J, q ≤ r) →
       (B-A)*q < J.card*B ∧ (2 ≤ J.card → B < (B-A)*q)
    ) ∧
    (
      open scoped Classical in

      ∀ A p q : ℕ, 0 < A → p.Prime → q.Prime → p ≠ q → ¬p ∣ A → ¬q ∣ A →
       let B : ℤ := 2*(A.totient:ℤ)
       let δ := B-A
       0 < δ → ∀ D : ℤ,
       (((A*p*q:ℕ):ℤ)-2*((A*p*q).totient:ℤ) = D ↔
         (δ*p-B)*(δ*q-B) = A*B-δ*D)
    ) :=
  ⟨zelinskyZ02_part1, zelinskyZ02_part2⟩

end Conjectures.OddPerfect.ZelinskyZ02Aux

theorem Conjectures.OddPerfect.ZelinskyZ02 : ((
  open scoped Classical in
  ∀ R : ℕ, 1 < R → Odd R → Squarefree R → 2*R.totient < R →
   let I := R.primeFactors
   2*(R-2*R.totient) < I.card-1+R.minFac →
   ∀ S : Finset ℕ, S ⊂ I →
   let A := ∏ p ∈ S, p
   let B := 2*A.totient
   let J := I \ S
   A < B ∧ Nat.gcd A B ∣ R-2*R.totient ∧
   ∀ q ∈ J, (∀ r ∈ J, q ≤ r) →
   (B-A)*q < J.card*B ∧ (2 ≤ J.card → B < (B-A)*q)
) ∧
(
  open scoped Classical in

  ∀ A p q : ℕ, 0 < A → p.Prime → q.Prime → p ≠ q → ¬p ∣ A → ¬q ∣ A →
   let B : ℤ := 2*(A.totient:ℤ)
   let δ := B-A
   0 < δ → ∀ D : ℤ,
   (((A*p*q:ℕ):ℤ)-2*((A*p*q).totient:ℤ) = D ↔
     (δ*p-B)*(δ*q-B) = A*B-δ*D)
)) :=
  Conjectures.OddPerfect.ZelinskyZ02Aux.zelinskyZ02
