import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.ChernoffSimplex

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-!
Twisted Maynard quadratic-form bounds `Q1Div` and `Q2Div` with squarefree divisibility
constraints `a i ∣ d i` and `b i ∣ e i`, proved via unified `Tup2` diagonalization
and prime-by-prime fiber counting.
-/

/-- `Q1` quadratic form restricted to `(d, e) ∈ TupleBox^2` satisfying `a i ∣ d i` and `b i ∣ e i`. -/
noncomputable def Q1Div (K R W : ℕ) (lam : (Fin K → ℕ) → ℝ) (a b : Fin K → ℕ) : ℝ :=
  ∑ d ∈ TupleBox K R W, ∑ e ∈ TupleBox K R W,
    if (∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧
       (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
      lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))
    else 0

/-- `Q2` quadratic form restricted to `(d, e) ∈ TupleBox^2` (`d m = e m = 1`)
satisfying `a i ∣ d i` and `b i ∣ e i`. -/
noncomputable def Q2Div (K R W : ℕ) (m : Fin K) (lam : (Fin K → ℕ) → ℝ) (a b : Fin K → ℕ) : ℝ :=
  ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
    ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
      if (∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧
         (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
        lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
      else 0

/-- If `y` is supported on `TupleBox K R W`, then `lambdaOfY K R W y` vanishes outside `TupleBox K R W`. -/
lemma lambdaOfY_eq_zero_of_not_TupleBox {K R W : ℕ} {y : (Fin K → ℕ) → ℝ}
    (hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0) {d : Fin K → ℕ}
    (hd : d ∉ TupleBox K R W) : lambdaOfY K R W y d = 0 := by
  unfold lambdaOfY
  split_ifs with hsq
  · have hsum0 : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
        y r / (∏ i : Fin K, ((r i).totient : ℝ))) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_not : r ∉ TupleBox K R W := fun hrtb => by
        apply hd
        have hrtb' := mem_filter.mp hrtb
        have hr' := mem_SqfTupleBox_iff.mp hrtb'.1
        have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i :=
          Finset.prod_dvd_prod_of_dvd d r fun i _ => (mem_filter.mp hr).2 i
        have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
        exact mem_filter.mpr ⟨hsq, squarefree_of_dvd hrtb'.2.1 hprod_dvd,
          (Nat.le_of_dvd hr_pos hprod_dvd).trans hrtb'.2.2⟩
      rw [hy_supp r hr_not, zero_div]
    rw [hsum0, mul_zero]
  · rfl

/-! ### Multiplicative helper `psiC c n = ∏_{p ∣ n} (p - c)` and `totient2` moment bound -/

noncomputable def psiC (c : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p : ℝ) - c)

lemma psiC_pos {c : ℝ} (hc2 : c ≤ 2) {n : ℕ} (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    0 < psiC c n := by
  unfold psiC
  refine Finset.prod_pos fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
  linarith

lemma psiC_eq_totient {n : ℕ} (hn : Squarefree n) :
    psiC 1 n = (n.totient : ℝ) := by
  rw [totient_eq_prod_primeFactors hn hn.ne_zero]
  unfold psiC
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

lemma psiC_eq_totient2 {n : ℕ} (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    psiC 2 n = (totient2 n : ℝ) := by
  unfold psiC totient2
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : 2 ≤ p := by have := hodd p hp; omega
  rw [Nat.cast_sub hp2, Nat.cast_ofNat]

private lemma psiC_prod_eq_prime_powers {K : ℕ} (c : ℝ) (P : Finset ℕ)
    (hP_prime : ∀ p ∈ P, p.Prime) (f : Fin K → ℕ)
    (hf_sq : ∀ i : Fin K, Squarefree (f i))
    (hf_pf : ∀ i : Fin K, (f i).primeFactors ⊆ P) :
    (∏ i : Fin K, psiC c (f i)) =
      ∏ p ∈ P, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ f i)).card := by
  have h1 : ∀ i : Fin K, psiC c (f i) = ∏ p ∈ P, if p ∈ (f i).primeFactors then ((p : ℝ) - c) else 1 := fun i => by
    unfold psiC
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter]
    exact ⟨fun hp => ⟨hf_pf i hp, hp⟩, fun h => h.2⟩
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_comm]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := hP_prime p hp
  have hcongr : (∏ i : Fin K, if p ∈ (f i).primeFactors then ((p : ℝ) - c) else 1) =
      ∏ i : Fin K, if p ∣ f i then ((p : ℝ) - c) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hiff : p ∈ (f i).primeFactors ↔ p ∣ f i := by
      simp [Nat.mem_primeFactors, hpp, (hf_sq i).ne_zero]
    simp [hiff]
  rw [hcongr, ← Finset.prod_filter, Finset.prod_const]

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q) ≠ 0 := (Finset.prod_pos fun q hq => (hS' q hq).pos).ne'
    rw [Finset.prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod_ne, hpp.primeFactors, ih hS']
    ext q; simp [mem_insert]

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨Nat.Coprime.prod_right fun q hq => ?_, hpp.squarefree, ih hS'⟩
    have hqp := hS' q hq
    exact (hpp.coprime_iff_not_dvd).mpr fun hdiv => hp ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hdiv ▸ hq)

private lemma squarefree_lcm_two_tw {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle2 : 2 ≤ (Nat.lcm a b).factorization p :=
    (hp.pow_dvd_iff_le_factorization hne).mp (by simpa [sq] using hpp)
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply] at hle2
  rcases le_max_iff.mp hle2 with ha2 | hb2
  · exact (Nat.squarefree_iff_prime_squarefree.mp ha p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr ha2)
  · exact (Nat.squarefree_iff_prime_squarefree.mp hb p hp)
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr hb2)

lemma prime_dvd_lcm_two_iff_tw {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    have hmul : Nat.lcm a b ∣ a * b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    exact hp.dvd_mul.mp (h.trans hmul)
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private lemma sum_inv_prime_sub_two_sq_le (D R : ℕ) (hD10 : 10 ≤ D) :
    (∑ p ∈ (Finset.Ioc D R).filter Nat.Prime, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤ 4 / (D : ℝ) := by
  have h1 : (∑ p ∈ (Finset.Ioc D R).filter Nat.Prime, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤
      ∑ p ∈ (Finset.Ioc D R).filter Nat.Prime, 2 * ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hpD : D < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by omega)
    have hden1 : (0 : ℝ) < ((p : ℝ) - 2) ^ 2 := by nlinarith
    have hden2 : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ hden1 hden2]
    nlinarith
  rw [← Finset.mul_sum] at h1
  have h2 := mul_le_mul_of_nonneg_left (sum_inv_prime_sub_one_sq_le D R (by omega)) (by norm_num : (0 : ℝ) ≤ 2)
  exact h1.trans (h2.trans_eq (by ring))

private lemma sum_inv_totient_mul_totient2_le {D R : ℕ} (hD10 : 10 ≤ D) :
    (∑ e ∈ CoordSqf R (TZPS.primorial D), (1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ))) ≤
      Real.exp (4 / (D : ℝ)) := by
  set W := TZPS.primorial D
  set P := (Finset.Ioc D R).filter Nat.Prime
  have hcoord_pf : ∀ e ∈ CoordSqf R W, e.primeFactors ⊆ P := fun e he p hp => by
    have he' := mem_CoordSqf_iff.mp he
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpe := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (he'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpe ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, (Nat.le_of_dvd (by omega) hpe).trans he'.2.1⟩, hpp⟩
  have hpt : ∀ e ∈ CoordSqf R W,
      (1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ)) ≤ ∏ p ∈ e.primeFactors, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) := by
    intro e he
    have he' := mem_CoordSqf_iff.mp he
    have hodd : ∀ p ∈ e.primeFactors, 3 ≤ p := fun p hp => by
      have hpD := (mem_Ioc.mp (mem_filter.mp (hcoord_pf e he hp)).1).1; omega
    rw [← psiC_eq_totient he'.2.2.1, ← psiC_eq_totient2 hodd]
    unfold psiC
    rw [← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      positivity
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hodd p hp
      rw [one_div, inv_le_inv₀ (by nlinarith) (by nlinarith)]
      nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  have hinj : Set.InjOn Nat.primeFactors (CoordSqf R W : Set ℕ) := fun e1 he1 e2 he2 hpf => by
    have hsq1 := (mem_CoordSqf_iff.mp (Finset.mem_coe.mp he1)).2.2.1
    have hsq2 := (mem_CoordSqf_iff.mp (Finset.mem_coe.mp he2)).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
  have hsub : (CoordSqf R W).image Nat.primeFactors ⊆ P.powerset := fun S hS => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hS
    exact Finset.mem_powerset.mpr (hcoord_pf e he)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun S : Finset ℕ => ∏ p ∈ S, (1 : ℝ) / (((p : ℝ) - 2) ^ 2))
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  rw [Finset.sum_image hinj] at hle
  refine hle.trans ?_
  rw [← prod_one_add_eq_sum_powerset]
  have hexp : (∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 2) ^ 2))) ≤
      Real.exp (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
    rw [Real.exp_sum]
    refine prod_le_prod_nonneg (fun _ _ => by positivity) (fun p _ => ?_)
    linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 2) ^ 2))]
  exact hexp.trans (Real.exp_le_exp.mpr (sum_inv_prime_sub_two_sq_le D R hD10))

/-- Sharp 1D bound replacing `1 / φ(d)` by `1 / φ_2(d)` in `mI1` without any log loss. -/
lemma sum_mwt_sq_div_totient2_le {D R : ℕ} {B τ : ℝ} (hD10 : 10 ≤ D) (hR2 : 2 ≤ R) (hB : 0 ≤ B) :
    (∑ d ∈ CoordSqf R (TZPS.primorial D), (mwt (TZPS.primorial D) B τ R d) ^ 2 / (totient2 d : ℝ)) ≤
      Real.exp (4 / (D : ℝ)) * mI1 (TZPS.primorial D) B τ R := by
  set W := TZPS.primorial D
  have hodd : ∀ d ∈ CoordSqf R W, ∀ p ∈ d.primeFactors, 3 ≤ p := fun d hd p hp => by
    have hd' := mem_CoordSqf_iff.mp hd
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_gt : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (hd'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    omega
  have hid : ∀ d ∈ CoordSqf R W,
      (1 : ℝ) / (totient2 d : ℝ) =
        ∑ e ∈ d.divisors, (1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ) * ((d / e).totient : ℝ)) := by
    intro d hd
    have hd' := mem_CoordSqf_iff.mp hd
    have hd_odd := hodd d hd
    have htot2_pos : (0 : ℝ) < (totient2 d : ℝ) := by exact_mod_cast totient2_pos hd_odd
    have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd'.1
    have hdiv_sum : (∑ e ∈ d.divisors, (1 : ℝ) / (totient2 e : ℝ)) = (d.totient : ℝ) / (totient2 d : ℝ) := by
      have hdiv_eq : d.divisors = d.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
        ext e; simp only [Nat.mem_divisors, mem_image, Finset.mem_powerset]
        constructor
        · rintro ⟨hed, _⟩
          have hesq := squarefree_of_dvd hd'.2.2.1 hed
          exact ⟨e.primeFactors, Nat.primeFactors_mono hed hd'.2.2.1.ne_zero, Nat.prod_primeFactors_of_squarefree hesq⟩
        · rintro ⟨S, hS, rfl⟩
          have hdvd : (∏ p ∈ S, p) ∣ ∏ p ∈ d.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset S d.primeFactors id hS
          rw [Nat.prod_primeFactors_of_squarefree hd'.2.2.1] at hdvd
          exact ⟨hdvd, hd'.2.2.1.ne_zero⟩
      have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
        intro S1 hS1 S2 hS2 heq
        dsimp only at heq
        have h1 := primeFactors_prod_primes S1 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hS1) hp))
        have h2 := primeFactors_prod_primes S2 (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp (Finset.mem_coe.mp hS2) hp))
        rw [← h1, ← h2, heq]
      rw [hdiv_eq, Finset.sum_image hinj]
      have hterm : ∀ S ∈ d.primeFactors.powerset,
          (1 : ℝ) / (totient2 (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 2) := fun S hS => by
        have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
        have hpf := primeFactors_prod_primes S hSp
        have hSodd : ∀ p ∈ (∏ p ∈ S, p).primeFactors, 3 ≤ p := fun p hp => hd_odd p (Finset.mem_powerset.mp hS (hpf ▸ hp))
        rw [← psiC_eq_totient2 hSodd]; unfold psiC; rw [hpf, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun p _ => (one_div _).symm
      rw [Finset.sum_congr rfl hterm, ← prod_one_add_eq_sum_powerset,
          ← psiC_eq_totient hd'.2.2.1, ← psiC_eq_totient2 hd_odd]
      unfold psiC; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hd_odd p hp
      field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]; ring
    have hsplit : (∑ e ∈ d.divisors, (1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ) * ((d / e).totient : ℝ))) =
        (∑ e ∈ d.divisors, (1 : ℝ) / (totient2 e : ℝ)) / (d.totient : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun e he => ?_
      have hed : e ∣ d := Nat.dvd_of_mem_divisors he
      have hcop := coprime_div_of_squarefree hd'.2.2.1 hed
      have hmul := Nat.mul_div_cancel' hed
      have htot_eq : (d.totient : ℝ) = (e.totient : ℝ) * ((d / e).totient : ℝ) := by
        conv_lhs => rw [← hmul]
        exact_mod_cast Nat.totient_mul hcop
      rw [htot_eq]; ring
    rw [hsplit, hdiv_sum, div_div, mul_comm (totient2 d : ℝ), ← div_div, div_self htot_pos.ne']
  have hstep1 : (∑ d ∈ CoordSqf R W, (mwt W B τ R d) ^ 2 / (totient2 d : ℝ)) =
      ∑ d ∈ CoordSqf R W, ∑ e ∈ d.divisors,
        ((1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ))) * ((mwt W B τ R d) ^ 2 / ((d / e).totient : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [div_eq_mul_one_div, hid d hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [hstep1]
  have hstep2 : (∑ d ∈ CoordSqf R W, ∑ e ∈ d.divisors,
        ((1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ))) * ((mwt W B τ R d) ^ 2 / ((d / e).totient : ℝ))) ≤
      ∑ d ∈ CoordSqf R W, ∑ e ∈ d.divisors,
        ((1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ))) * ((mwt W B τ R (d / e)) ^ 2 / ((d / e).totient : ℝ)) := by
    refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun e he => ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity)
    have hmle : mwt W B τ R d ≤ mwt W B τ R (d / e) := by
      have hmul : d = (d / e) * e := (Nat.div_mul_cancel (Nat.dvd_of_mem_divisors he)).symm
      conv_lhs => rw [hmul]
      exact mwt_mul_le hB hR2
    exact pow_le_pow_left₀ (mwt_nonneg hB hR2) hmle 2
  refine hstep2.trans ?_
  set S := (CoordSqf R W).sigma (fun d => d.divisors)
  have hsig : (∑ d ∈ CoordSqf R W, ∑ e ∈ d.divisors,
        ((1 : ℝ) / ((e.totient : ℝ) * (totient2 e : ℝ))) * ((mwt W B τ R (d / e)) ^ 2 / ((d / e).totient : ℝ))) =
      ∑ x ∈ S, ((1 : ℝ) / ((x.2.totient : ℝ) * (totient2 x.2 : ℝ))) * ((mwt W B τ R (x.1 / x.2)) ^ 2 / ((x.1 / x.2).totient : ℝ)) :=
    (Finset.sum_sigma (CoordSqf R W) (fun d => d.divisors)
      (fun x : (d : ℕ) × ℕ => ((1 : ℝ) / ((x.2.totient : ℝ) * (totient2 x.2 : ℝ))) * ((mwt W B τ R (x.1 / x.2)) ^ 2 / ((x.1 / x.2).totient : ℝ)))).symm
  rw [hsig]
  have hinj : Set.InjOn (fun x : (d : ℕ) × ℕ => (x.2, x.1 / x.2)) (S : Set ((d : ℕ) × ℕ)) := by
    intro x1 hx1 x2 hx2 heq
    dsimp only at heq
    have h1d : x1.2 ∣ x1.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx1)).2
    have h2d : x2.2 ∣ x2.1 := Nat.dvd_of_mem_divisors (mem_sigma.mp (Finset.mem_coe.mp hx2)).2
    have h2eq : x1.2 = x2.2 := congrArg Prod.fst heq
    have hqeq : x1.1 / x1.2 = x2.1 / x2.2 := congrArg Prod.snd heq
    have h1eq : x1.1 = x2.1 := by rw [← Nat.mul_div_cancel' h1d, ← Nat.mul_div_cancel' h2d, hqeq, h2eq]
    cases x1; cases x2; dsimp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
  have hsub : S.image (fun x : (d : ℕ) × ℕ => (x.2, x.1 / x.2)) ⊆ CoordSqf R W ×ˢ CoordSqf R W := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨hx1, hx2⟩ := mem_sigma.mp hx
    have hd' := mem_CoordSqf_iff.mp hx1
    have hdn : x.2 ∣ x.1 := Nat.dvd_of_mem_divisors hx2
    have hqn : x.1 / x.2 ∣ x.1 := ⟨x.2, by rw [mul_comm, Nat.mul_div_cancel' hdn]⟩
    refine mem_product.mpr ⟨mem_CoordSqf_iff.mpr ⟨Nat.pos_of_mem_divisors hx2,
      (Nat.le_of_dvd hd'.1 hdn).trans hd'.2.1, squarefree_of_dvd hd'.2.2.1 hdn, hd'.2.2.2.coprime_dvd_left hdn⟩,
      mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd'.1 hdn) (Nat.pos_of_mem_divisors hx2),
        (Nat.div_le_self _ _).trans hd'.2.1, squarefree_of_dvd hd'.2.2.1 hqn, hd'.2.2.2.coprime_dvd_left hqn⟩⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ × ℕ => ((1 : ℝ) / ((p.1.totient : ℝ) * (totient2 p.1 : ℝ))) * ((mwt W B τ R p.2) ^ 2 / (p.2.totient : ℝ)))
    (fun _ _ _ => mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
  rw [Finset.sum_image hinj] at hle
  refine hle.trans ?_
  rw [Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have hmI1_eq : (∑ d' ∈ CoordSqf R W, (mwt W B τ R d') ^ 2 / (d'.totient : ℝ)) = mI1 W B τ R := by
    unfold mI1
    refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
    have h0 : mwt W B τ R d = 0 := mwt_of_neg fun hc => hnd (mem_CoordSqf_iff.mpr ⟨hc.1, (mem_Icc.mp hd).2, hc.2.2.1, hc.2.2.2⟩)
    rw [h0]; simp
  rw [hmI1_eq]
  have hmI1_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_right (sum_inv_totient_mul_totient2_le hD10) hmI1_nn

/-! ### Unified `Tup2` ratio sum bound (`c = 1` for `Q1Div`, `c = 2` for `Q2Div`) -/

private abbrev Loc2 (K : ℕ) := Option (Fin K ⊕ (Fin K × Fin K))

lemma exp_one_div_25_le_two : Real.exp (1 / 25 : ℝ) ≤ 2 := by
  have h := exp_le_quad_half (x := 1 / 25) (by norm_num) (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
lemma tup2_ratio_sum_le {K R D : ℕ} {c : ℝ}
    (hK : 1 ≤ K) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (GBox : Finset (Fin K → ℕ))
    (hG_sub : GBox ⊆ SqfTupleBox K R (TZPS.primorial D))
    (hG_dvd : ∀ g ∈ GBox, ∀ u : Fin K → ℕ, (∀ i : Fin K, u i ∣ g i) → u ∈ GBox)
    (SBox : Finset (Fin K × Fin K → ℕ))
    (hS_sub : SBox ⊆ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf R (TZPS.primorial D) else {1}))
    (a b : Fin K → ℕ)
    (hab_sq : Squarefree (∏ i : Fin K, Nat.lcm (a i) (b i)))
    (hab_pf : (∏ i : Fin K, Nat.lcm (a i) (b i)).primeFactors ⊆ (Finset.Ioc D R).filter Nat.Prime)
    (ha_pos : ∀ i : Fin K, 1 ≤ a i) (hb_pos : ∀ i : Fin K, 1 ≤ b i)
    (F : (Fin K → ℕ) → ℝ) (hF_nn : ∀ u, 0 ≤ F u) :
    let W := TZPS.primorial D
    let P := (Finset.Ioc D R).filter Nat.Prime
    let S_ab := (∏ i : Fin K, Nat.lcm (a i) (b i)).primeFactors
    let Tup2 := (GBox ×ˢ SBox).filter (fun gs => Squarefree ((∏ i : Fin K, gs.1 i) * ∏ q : Fin K × Fin K, gs.2 q))
    let bad2 : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → Finset ℕ := fun gs => P.filter (fun p => ∃ q : Fin K × Fin K, p ∣ gs.2 q)
    let uOf : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => ∏ p ∈ (gs.1 i).primeFactors \ (S_ab ∪ bad2 gs), p
    let tup2A' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => Nat.lcm (a i) (gs.1 i * ∏ j : Fin K, gs.2 (i, j))
    let tup2B' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => Nat.lcm (b j) (gs.1 j * ∏ i : Fin K, gs.2 (i, j))
    (∑ gs ∈ Tup2,
      ((∏ i : Fin K, psiC c (gs.1 i)) /
        ((∏ i : Fin K, psiC c (tup2A' gs i)) * (∏ j : Fin K, psiC c (tup2B' gs j)))) * F (uOf gs)) ≤
    2 * (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c)) *
      ∑ u ∈ GBox.filter (fun u => Squarefree (∏ i : Fin K, u i)),
        F u / (∏ i : Fin K, psiC c (u i)) := by
  classical
  intro W P S_ab Tup2 bad2 uOf tup2A' tup2B'
  have hP_prime : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hP_gtD : ∀ p ∈ P, D < p := fun _ hp => (mem_Ioc.mp (mem_filter.mp hp).1).1
  have hcoord_pf : ∀ x ∈ CoordSqf R W, x.primeFactors ⊆ P := fun x hx p hp => by
    have hx' := mem_CoordSqf_iff.mp hx
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpx := Nat.dvd_of_mem_primeFactors hp
    have hp_gt : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (hx'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpx ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_gt, (Nat.le_of_dvd (by omega) hpx).trans hx'.2.1⟩, hpp⟩
  have h1_mem_or_pf : ∀ s ∈ SBox, ∀ q : Fin K × Fin K,
      1 ≤ s q ∧ Squarefree (s q) ∧ (s q).primeFactors ⊆ P ∧ (q.1 = q.2 → s q = 1) := fun s hs q => by
    have hq := Fintype.mem_piFinset.mp (hS_sub hs) q
    split_ifs at hq with hne
    · have hq' := mem_CoordSqf_iff.mp hq
      exact ⟨hq'.1, hq'.2.2.1, hcoord_pf _ hq, fun h => absurd h hne⟩
    · have h1 := mem_singleton.mp hq
      rw [h1]; exact ⟨le_rfl, squarefree_one, by simp, fun _ => rfl⟩
  have hab_coord_sq : ∀ i : Fin K, Squarefree (a i) ∧ Squarefree (b i) ∧ (a i).primeFactors ⊆ P ∧ (b i).primeFactors ⊆ P := fun i => by
    have hlcm_dvd : Nat.lcm (a i) (b i) ∣ ∏ j : Fin K, Nat.lcm (a j) (b j) :=
      Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i)
    have hlcm_sq := squarefree_of_dvd hab_sq hlcm_dvd
    have ha_sq := squarefree_of_dvd hlcm_sq (Nat.dvd_lcm_left _ _)
    have hb_sq := squarefree_of_dvd hlcm_sq (Nat.dvd_lcm_right _ _)
    have hlcm_pf : (Nat.lcm (a i) (b i)).primeFactors ⊆ P :=
      (Nat.primeFactors_mono hlcm_dvd hab_sq.ne_zero).trans hab_pf
    exact ⟨ha_sq, hb_sq, (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hlcm_sq.ne_zero).trans hlcm_pf,
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hlcm_sq.ne_zero).trans hlcm_pf⟩
  -- For each `p ∈ S_ab`, pick the coordinate `coordOf p : Fin K` with `p ∣ lcm(a i, b i)`
  have hex_coord : ∀ p ∈ S_ab, ∃ i : Fin K, p ∣ Nat.lcm (a i) (b i) := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
    exact ⟨i, hi⟩
  let coordOf : (p : ℕ) → p ∈ S_ab → Fin K := fun p hp => Classical.choose (hex_coord p hp)
  have hcoordOf_dvd : ∀ (p : ℕ) (hp : p ∈ S_ab), p ∣ Nat.lcm (a (coordOf p hp)) (b (coordOf p hp)) :=
    fun p hp => Classical.choose_spec (hex_coord p hp)
  let locOf : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → ℕ → Loc2 K := fun gs p =>
    if h1 : ∃ i : Fin K, p ∣ gs.1 i then some (Sum.inl (Classical.choose h1))
    else if h2 : ∃ q : Fin K × Fin K, p ∣ gs.2 q then some (Sum.inr (Classical.choose h2))
    else none
  let wS : (p : ℕ) → p ∈ S_ab → Loc2 K → ℝ := fun p hp ℓ =>
    if ℓ = none ∨ ℓ = some (Sum.inl (coordOf p hp)) then (1 : ℝ) / ((p : ℝ) - c)
    else (1 : ℝ) / (((p : ℝ) - c) ^ 2)
  -- Helper: uniqueness of prime divisor in `Tup2`
  have huniq_gs : ∀ gs ∈ Tup2, ∀ {p : ℕ}, p.Prime →
      (∀ i j : Fin K, p ∣ gs.1 i → p ∣ gs.1 j → i = j) ∧
      (∀ q1 q2 : Fin K × Fin K, p ∣ gs.2 q1 → p ∣ gs.2 q2 → q1 = q2) ∧
      (∀ (i : Fin K) (q : Fin K × Fin K), p ∣ gs.1 i → ¬ p ∣ gs.2 q) := by
    intro gs hgs p hp
    have hsq := (mem_filter.mp hgs).2
    have hcop_gs := (Nat.squarefree_mul_iff.mp hsq).1
    have hsq_g := (Nat.squarefree_mul_iff.mp hsq).2.1
    have hsq_s := (Nat.squarefree_mul_iff.mp hsq).2.2
    refine ⟨fun i j hi hj => ?_, fun q1 q2 hq1 hq2 => ?_, fun i q hi hq => ?_⟩
    · by_contra hne
      have hdvd : gs.1 i * gs.1 j ∣ ∏ l : Fin K, gs.1 l := by
        have h := Finset.prod_dvd_prod_of_subset ({i, j} : Finset (Fin K)) Finset.univ gs.1 (Finset.subset_univ _)
        rwa [Finset.prod_pair hne] at h
      have hcop := (Nat.squarefree_mul_iff.mp (squarefree_of_dvd hsq_g hdvd)).1
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi hj)
    · by_contra hne
      have hdvd : gs.2 q1 * gs.2 q2 ∣ ∏ x : Fin K × Fin K, gs.2 x := by
        have h := Finset.prod_dvd_prod_of_subset ({q1, q2} : Finset (Fin K × Fin K)) Finset.univ gs.2 (Finset.subset_univ _)
        rwa [Finset.prod_pair hne] at h
      have hcop := (Nat.squarefree_mul_iff.mp (squarefree_of_dvd hsq_s hdvd)).1
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq1 hq2)
    · have hcop := (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
        (Finset.dvd_prod_of_mem gs.2 (mem_univ q))
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hi hq)
  -- Properties of `uOf gs` and pointwise ratio bound
  set GBox_sqf := GBox.filter (fun u => Squarefree (∏ i : Fin K, u i))
  have hpt_all : ∀ gs ∈ Tup2,
      uOf gs ∈ GBox_sqf ∧
      (∏ i : Fin K, psiC c (gs.1 i)) /
        ((∏ i : Fin K, psiC c (tup2A' gs i)) * (∏ j : Fin K, psiC c (tup2B' gs j))) ≤
      (1 / (∏ i : Fin K, psiC c (uOf gs i))) *
        (∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) *
        (∏ p ∈ bad2 gs \ S_ab, (1 : ℝ) / (((p : ℝ) - c) ^ 2)) := by
    intro gs hgs
    have hgs_m := mem_product.mp (mem_filter.mp hgs).1
    have hg_sqbox := hG_sub hgs_m.1
    have hg' := mem_SqfTupleBox_iff.mp hg_sqbox
    have hsq_all := (mem_filter.mp hgs).2
    have hsq_g := (Nat.squarefree_mul_iff.mp hsq_all).2.1
    have hsq_s := (Nat.squarefree_mul_iff.mp hsq_all).2.2
    have hu_dvd_g : ∀ i : Fin K, uOf gs i ∣ gs.1 i := fun i => by
      dsimp only [uOf]
      have h := Finset.prod_dvd_prod_of_subset ((gs.1 i).primeFactors \ (S_ab ∪ bad2 gs)) (gs.1 i).primeFactors (fun p => p) Finset.sdiff_subset
      rwa [Nat.prod_primeFactors_of_squarefree (hg' i).2.2.1] at h
    have hu_in_G : uOf gs ∈ GBox := hG_dvd gs.1 hgs_m.1 (uOf gs) hu_dvd_g
    have hu_sq_prod : Squarefree (∏ i : Fin K, uOf gs i) :=
      squarefree_of_dvd hsq_g (Finset.prod_dvd_prod_of_dvd (uOf gs) gs.1 fun i _ => hu_dvd_g i)
    have hu_pf : ∀ i : Fin K, (uOf gs i).primeFactors = (gs.1 i).primeFactors \ (S_ab ∪ bad2 gs) := fun i =>
      primeFactors_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hu_sq : ∀ i : Fin K, Squarefree (uOf gs i) := fun i => squarefree_of_dvd (hg' i).2.2.1 (hu_dvd_g i)
    have hu_pfP : ∀ i : Fin K, (uOf gs i).primeFactors ⊆ P := fun i =>
      (Nat.primeFactors_mono (hu_dvd_g i) (hg' i).2.2.1.ne_zero).trans (hcoord_pf _ ((Fintype.mem_piFinset.mp hg_sqbox) i))
    -- Squarefree and primeFactors ⊆ P for tup2A' and tup2B'
    have hA'_props : ∀ i : Fin K, Squarefree (tup2A' gs i) ∧ (tup2A' gs i).primeFactors ⊆ P := fun i => by
      have hprod_dvd : (gs.1 i * ∏ j : Fin K, gs.2 (i, j)) ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
        refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ i)) ?_
        have hsub : (Finset.univ : Finset (Fin K)).image (fun j => (i, j)) ⊆ Finset.univ := Finset.subset_univ _
        have hinj : Set.InjOn (fun j : Fin K => (i, j)) ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := fun _ _ _ _ h => congrArg Prod.snd h
        have h1 := Finset.prod_dvd_prod_of_subset _ Finset.univ gs.2 hsub
        rwa [Finset.prod_image hinj] at h1
      have hmul_sq := squarefree_of_dvd hsq_all hprod_dvd
      have hsqA := squarefree_lcm_two_tw (hab_coord_sq i).1 hmul_sq
      refine ⟨hsqA, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := (prime_dvd_lcm_two_iff_tw hpp).mp (Nat.dvd_of_mem_primeFactors hp)
      rcases hpd with ha | hm
      · exact (hab_coord_sq i).2.2.1 (Nat.mem_primeFactors.mpr ⟨hpp, ha, (hab_coord_sq i).1.ne_zero⟩)
      · rcases hpp.dvd_mul.mp hm with hg1 | hs1
        · exact hcoord_pf _ ((Fintype.mem_piFinset.mp hg_sqbox) i) (Nat.mem_primeFactors.mpr ⟨hpp, hg1, (hg' i).2.2.1.ne_zero⟩)
        · obtain ⟨j, _, hj⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
          exact (h1_mem_or_pf gs.2 hgs_m.2 (i, j)).2.2.1
            (Nat.mem_primeFactors.mpr ⟨hpp, hj, (h1_mem_or_pf gs.2 hgs_m.2 (i, j)).2.1.ne_zero⟩)
    have hB'_props : ∀ j : Fin K, Squarefree (tup2B' gs j) ∧ (tup2B' gs j).primeFactors ⊆ P := fun j => by
      have hprod_dvd : (gs.1 j * ∏ i : Fin K, gs.2 (i, j)) ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
        refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ j)) ?_
        have hsub : (Finset.univ : Finset (Fin K)).image (fun i => (i, j)) ⊆ Finset.univ := Finset.subset_univ _
        have hinj : Set.InjOn (fun i : Fin K => (i, j)) ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := fun _ _ _ _ h => congrArg Prod.fst h
        have h1 := Finset.prod_dvd_prod_of_subset _ Finset.univ gs.2 hsub
        rwa [Finset.prod_image hinj] at h1
      have hmul_sq := squarefree_of_dvd hsq_all hprod_dvd
      have hsqB := squarefree_lcm_two_tw (hab_coord_sq j).2.1 hmul_sq
      refine ⟨hsqB, fun p hp => ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := (prime_dvd_lcm_two_iff_tw hpp).mp (Nat.dvd_of_mem_primeFactors hp)
      rcases hpd with hb | hm
      · exact (hab_coord_sq j).2.2.2 (Nat.mem_primeFactors.mpr ⟨hpp, hb, (hab_coord_sq j).2.1.ne_zero⟩)
      · rcases hpp.dvd_mul.mp hm with hg1 | hs1
        · exact hcoord_pf _ ((Fintype.mem_piFinset.mp hg_sqbox) j) (Nat.mem_primeFactors.mpr ⟨hpp, hg1, (hg' j).2.2.1.ne_zero⟩)
        · obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
          exact (h1_mem_or_pf gs.2 hgs_m.2 (i, j)).2.2.1
            (Nat.mem_primeFactors.mpr ⟨hpp, hi, (h1_mem_or_pf gs.2 hgs_m.2 (i, j)).2.1.ne_zero⟩)
    refine ⟨mem_filter.mpr ⟨hu_in_G, hu_sq_prod⟩, ?_⟩
    rw [psiC_prod_eq_prime_powers c P hP_prime gs.1 (fun i => (hg' i).2.2.1) (fun i => hcoord_pf _ ((Fintype.mem_piFinset.mp hg_sqbox) i)),
        psiC_prod_eq_prime_powers c P hP_prime (tup2A' gs) (fun i => (hA'_props i).1) (fun i => (hA'_props i).2),
        psiC_prod_eq_prime_powers c P hP_prime (tup2B' gs) (fun j => (hB'_props j).1) (fun j => (hB'_props j).2),
        psiC_prod_eq_prime_powers c P hP_prime (uOf gs) hu_sq hu_pfP]
    set U := S_ab ∪ bad2 gs
    have hU_sub : U ⊆ P := Finset.union_subset hab_pf (Finset.filter_subset _ _)
    have hT_eq : bad2 gs \ S_ab = U \ S_ab := by ext p; simp [U, mem_sdiff]
    have hP_part : ∀ f : ℕ → ℝ, (∏ p ∈ P, f p) = (∏ p ∈ P \ U, f p) * (∏ p ∈ S_ab, f p) * (∏ p ∈ bad2 gs \ S_ab, f p) := fun f => by
      have h1 : (∏ p ∈ P, f p) = (∏ p ∈ P \ U, f p) * (∏ p ∈ U, f p) := by
        rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hU_sub]
      have h2 : (∏ p ∈ U, f p) = (∏ p ∈ S_ab, f p) * (∏ p ∈ bad2 gs \ S_ab, f p) := by
        rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
      rw [h1, h2, mul_assoc]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib, hP_part]
    have hu_U : (∏ p ∈ U, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hemp : Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ hpu
        have hmem : p ∈ (uOf gs i).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hP_prime p (hU_sub hp), hpu, (hu_sq i).ne_zero⟩
        rw [hu_pf i] at hmem; exact (mem_sdiff.mp hmem).2 hp
      rw [hemp, Finset.card_empty, pow_zero]
    have hu_split : (∏ p ∈ P, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card) =
        ∏ p ∈ P \ U, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card := by
      calc _ = (∏ p ∈ P \ U, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card) *
              (∏ p ∈ U, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card) := by
            rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hU_sub]
        _ = _ := by rw [hu_U, mul_one]
    rw [hu_split, one_div, ← Finset.prod_inv_distrib]
    -- Piece 1: `p ∈ P \ U` matches `((p - c)^(mu))⁻¹`
    have hgood_eq : (∏ p ∈ P \ U, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
          (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
            ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card)) =
        ∏ p ∈ P \ U, (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card)⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpP := (mem_sdiff.mp hp).1
      have hp_notU := (mem_sdiff.mp hp).2
      have hpp := hP_prime p hpP
      have hpc_pos : (0 : ℝ) < (p : ℝ) - c := by
        have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p hpP; omega)
        linarith
      have hp_notS : p ∉ S_ab := fun h => hp_notU (mem_union_left _ h)
      have hp_notB : p ∉ bad2 gs := fun h => hp_notU (mem_union_right _ h)
      have hnot_s : ∀ q : Fin K × Fin K, ¬ p ∣ gs.2 q := fun q hq => hp_notB (mem_filter.mpr ⟨hpP, q, hq⟩)
      have hnot_ab : ∀ i : Fin K, ¬ p ∣ a i ∧ ¬ p ∣ b i := fun i => by
        constructor <;> intro h
        · exact hp_notS (Nat.mem_primeFactors.mpr ⟨hpp, (h.trans (Nat.dvd_lcm_left _ _)).trans
            (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i)), hab_sq.ne_zero⟩)
        · exact hp_notS (Nat.mem_primeFactors.mpr ⟨hpp, (h.trans (Nat.dvd_lcm_right _ _)).trans
            (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i)), hab_sq.ne_zero⟩)
      have hAg : Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i) = Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i) := by
        ext i; simp only [mem_filter, mem_univ, true_and, tup2A', prime_dvd_lcm_two_iff_tw hpp]
        constructor
        · rintro (ha | hm)
          · exact absurd ha (hnot_ab i).1
          · rcases hpp.dvd_mul.mp hm with hg1 | hs1
            · exact hg1
            · obtain ⟨j, _, hj⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
              exact absurd hj (hnot_s (i, j))
        · intro h; exact Or.inr (h.trans (dvd_mul_right _ _))
      have hBg : Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j) = Finset.univ.filter (fun j : Fin K => p ∣ gs.1 j) := by
        ext j; simp only [mem_filter, mem_univ, true_and, tup2B', prime_dvd_lcm_two_iff_tw hpp]
        constructor
        · rintro (hb | hm)
          · exact absurd hb (hnot_ab j).2
          · rcases hpp.dvd_mul.mp hm with hg1 | hs1
            · exact hg1
            · obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
              exact absurd hi (hnot_s (i, j))
        · intro h; exact Or.inr (h.trans (dvd_mul_right _ _))
      have hug : Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i) = Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i) := by
        ext i; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.trans (hu_dvd_g i), fun h =>
          Finset.dvd_prod_of_mem id (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, h, (hg' i).2.2.1.ne_zero⟩, hp_notU⟩)⟩
      rw [hAg, hBg, hug]
      have hpow_ne : ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card ≠ 0 :=
        pow_ne_zero _ hpc_pos.ne'
      field_simp [hpow_ne]
    -- Piece 2: `p ∈ S_ab` bounded by `wS p hp (locOf gs p)`
    have hS_le : (∏ p ∈ S_ab, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
          (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
            ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card)) ≤
        ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1) := by
      rw [← Finset.prod_attach S_ab (fun p => ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
        (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
          ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card))]
      have hattach_eq : (∏ p ∈ S_ab.attach, ((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p.1 ∣ gs.1 i)).card /
            (((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i)).card *
              ((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j)).card)) =
          ∏ p : S_ab, ((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p.1 ∣ gs.1 i)).card /
            (((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i)).card *
              ((p.1 : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j)).card) := rfl
      rw [hattach_eq]
      refine prod_le_prod_nonneg (fun p _ => ?_) (fun p _ => ?_)
      · have hpc_pos : (0 : ℝ) < (p.1 : ℝ) - c := by
          have : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hP_gtD p.1 (hab_pf p.2); omega)
          linarith
        positivity
      · have hpp := hP_prime p.1 (hab_pf p.2)
        have hpc_ge1 : (1 : ℝ) ≤ (p.1 : ℝ) - c := by
          have : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hP_gtD p.1 (hab_pf p.2); omega)
          linarith
        have hpc_pos : (0 : ℝ) < (p.1 : ℝ) - c := by linarith
        set mg := (Finset.univ.filter (fun i : Fin K => p.1 ∣ gs.1 i)).card
        set mA := (Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i)).card
        set mB := (Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j)).card
        set i0 := coordOf p.1 p.2
        have hi0_ab : p.1 ∣ a i0 ∨ p.1 ∣ b i0 := (prime_dvd_lcm_two_iff_tw hpp).mp (hcoordOf_dvd p.1 p.2)
        have hi0_AB : i0 ∈ Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i) ∨
            i0 ∈ Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j) := by
          rcases hi0_ab with ha | hb
          · exact Or.inl (mem_filter.mpr ⟨mem_univ _, ha.trans (Nat.dvd_lcm_left _ _)⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hb.trans (Nat.dvd_lcm_left _ _)⟩)
        have hmAB1 : 1 ≤ mA + mB := by
          rcases hi0_AB with hA | hB
          · have := Finset.card_pos.mpr ⟨i0, hA⟩; omega
          · have := Finset.card_pos.mpr ⟨i0, hB⟩; omega
        dsimp only [wS]
        split_ifs with hcase
        · -- `locOf gs p = none` or `some (Sum.inl i0)`: need `mg + 1 ≤ mA + mB`
          have hge1 : mg + 1 ≤ mA + mB := by
            rcases hcase with hnone | hsame
            · have hmg0 : mg = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hi
                dsimp only [locOf] at hnone
                have hex : ∃ l : Fin K, p.1 ∣ gs.1 l := ⟨i, hi⟩
                rw [dif_pos hex] at hnone; cases hnone
              omega
            · have hmg1 : mg ≤ 1 := by
                refine Finset.card_le_one.mpr fun x hx y hy =>
                  (huniq_gs gs hgs hpp).1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
              have hi0_g : p.1 ∣ gs.1 i0 := by
                dsimp only [locOf] at hsame
                by_cases h1 : ∃ i : Fin K, p.1 ∣ gs.1 i
                · rw [dif_pos h1] at hsame
                  have heq : Classical.choose h1 = i0 := Sum.inl.inj (Option.some.inj hsame)
                  rw [← heq]; exact Classical.choose_spec h1
                · rw [dif_neg h1] at hsame
                  by_cases h2 : ∃ q : Fin K × Fin K, p.1 ∣ gs.2 q
                  · rw [dif_pos h2] at hsame; simp at hsame
                  · rw [dif_neg h2] at hsame; cases hsame
              have hA1 : 1 ≤ mA := Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _,
                (hi0_g.trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
              have hB1 : 1 ≤ mB := Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _,
                (hi0_g.trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
              omega
          rw [← pow_add, div_le_div_iff₀ (pow_pos hpc_pos _) hpc_pos, one_mul, ← pow_succ]
          exact pow_le_pow_right₀ hpc_ge1 hge1
        · -- Otherwise `locOf gs p = some (Sum.inl i1)` (`i1 ≠ i0`) or `some (Sum.inr q)`: need `mg + 2 ≤ mA + mB`
          have hge2 : mg + 2 ≤ mA + mB := by
            dsimp only [locOf] at hcase
            by_cases h1 : ∃ i : Fin K, p.1 ∣ gs.1 i
            · rw [dif_pos h1] at hcase
              set i1 := Classical.choose h1
              have hi1_g : p.1 ∣ gs.1 i1 := Classical.choose_spec h1
              have hne : i1 ≠ i0 := fun heq => hcase (Or.inr (by rw [heq]))
              have hmg1 : mg ≤ 1 := Finset.card_le_one.mpr fun x hx y hy =>
                (huniq_gs gs hgs hpp).1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
              have hi1_A : i1 ∈ Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i) :=
                mem_filter.mpr ⟨mem_univ _, (hi1_g.trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)⟩
              have hi1_B : i1 ∈ Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j) :=
                mem_filter.mpr ⟨mem_univ _, (hi1_g.trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)⟩
              rcases hi0_AB with hi0_A | hi0_B
              · have hA2 : 2 ≤ mA := by
                  have hsub : ({i1, i0} : Finset (Fin K)) ⊆ Finset.univ.filter (fun i : Fin K => p.1 ∣ tup2A' gs i) := by
                    intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact hi1_A; rw [mem_singleton.mp hx']; exact hi0_A
                  have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
                have hB1 : 1 ≤ mB := Finset.card_pos.mpr ⟨i1, hi1_B⟩
                omega
              · have hB2 : 2 ≤ mB := by
                  have hsub : ({i1, i0} : Finset (Fin K)) ⊆ Finset.univ.filter (fun j : Fin K => p.1 ∣ tup2B' gs j) := by
                    intro x hx; rcases mem_insert.mp hx with rfl | hx'; exact hi1_B; rw [mem_singleton.mp hx']; exact hi0_B
                  have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
                have hA1 : 1 ≤ mA := Finset.card_pos.mpr ⟨i1, hi1_A⟩
                omega
            · rw [dif_neg h1] at hcase
              have hmg0 : mg = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hi; exact h1 ⟨i, hi⟩
              by_cases h2 : ∃ q : Fin K × Fin K, p.1 ∣ gs.2 q
              · obtain ⟨q, hq⟩ := h2
                have hA1 : 1 ≤ mA := Finset.card_pos.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _,
                  ((hq.trans (Finset.dvd_prod_of_mem (fun j => gs.2 (q.1, j)) (mem_univ q.2))).trans
                    (dvd_mul_left _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
                have hB1 : 1 ≤ mB := Finset.card_pos.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _,
                  ((hq.trans (Finset.dvd_prod_of_mem (fun i => gs.2 (i, q.2)) (mem_univ q.1))).trans
                    (dvd_mul_left _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
                omega
              · rw [dif_neg h2] at hcase; exact absurd (Or.inl rfl) hcase
          rw [← pow_add, div_le_div_iff₀ (pow_pos hpc_pos _) (pow_pos hpc_pos 2), one_mul, ← pow_add]
          exact pow_le_pow_right₀ hpc_ge1 hge2
    -- Piece 3: `p ∈ bad2 gs \ S_ab` bounded by `1 / (p - c)^2`
    have hT_le : (∏ p ∈ bad2 gs \ S_ab, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
          (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
            ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card)) ≤
        ∏ p ∈ bad2 gs \ S_ab, (1 : ℝ) / (((p : ℝ) - c) ^ 2) := by
      refine prod_le_prod_nonneg (fun p hp => ?_) (fun p hp => ?_)
      · have hpP := (mem_filter.mp (mem_sdiff.mp hp).1).1
        have hpc_pos : (0 : ℝ) < (p : ℝ) - c := by
          have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p hpP; omega)
          linarith
        positivity
      · have hpB := (mem_sdiff.mp hp).1
        have hpP := (mem_filter.mp hpB).1
        obtain ⟨q, hq⟩ := (mem_filter.mp hpB).2
        have hpp := hP_prime p hpP
        have hpc_ge1 : (1 : ℝ) ≤ (p : ℝ) - c := by
          have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p hpP; omega)
          linarith
        have hpc_pos : (0 : ℝ) < (p : ℝ) - c := by linarith
        have hmg0 : (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _ hi
          exact (huniq_gs gs hgs hpp).2.2 i q hi hq
        have hA1 : 1 ≤ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card :=
          Finset.card_pos.mpr ⟨q.1, mem_filter.mpr ⟨mem_univ _,
            ((hq.trans (Finset.dvd_prod_of_mem (fun j => gs.2 (q.1, j)) (mem_univ q.2))).trans
              (dvd_mul_left _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
        have hB1 : 1 ≤ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card :=
          Finset.card_pos.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _,
            ((hq.trans (Finset.dvd_prod_of_mem (fun i => gs.2 (i, q.2)) (mem_univ q.1))).trans
              (dvd_mul_left _ _)).trans (Nat.dvd_lcm_right _ _)⟩⟩
        rw [hmg0, pow_zero, ← pow_add, div_le_div_iff₀ (pow_pos hpc_pos _) (pow_pos hpc_pos 2), one_mul, one_mul]
        exact pow_le_pow_right₀ hpc_ge1 (by omega)
    rw [hgood_eq]
    have hnn1 : 0 ≤ ∏ p ∈ P \ U, (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ uOf gs i)).card)⁻¹ :=
      Finset.prod_nonneg fun p hp => by
        have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p (mem_sdiff.mp hp).1; omega)
        have : (0 : ℝ) < (p : ℝ) - c := by linarith
        positivity
    have hnn2 : 0 ≤ ∏ p ∈ S_ab, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
          (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
            ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card) :=
      Finset.prod_nonneg fun p hp => by
        have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p (hab_pf hp); omega)
        have : (0 : ℝ) < (p : ℝ) - c := by linarith
        positivity
    have hnn3 : 0 ≤ ∏ p ∈ bad2 gs \ S_ab, ((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ gs.1 i)).card /
          (((p : ℝ) - c) ^ (Finset.univ.filter (fun i : Fin K => p ∣ tup2A' gs i)).card *
            ((p : ℝ) - c) ^ (Finset.univ.filter (fun j : Fin K => p ∣ tup2B' gs j)).card) :=
      Finset.prod_nonneg fun p hp => by
        have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p (mem_filter.mp (mem_sdiff.mp hp).1).1; omega)
        have : (0 : ℝ) < (p : ℝ) - c := by linarith
        positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hS_le hnn1) hT_le hnn3
      (mul_nonneg hnn1 (hnn2.trans hS_le))
  -- Apply pointwise bound and group by fiber `(uOf gs, bad2 gs \ S_ab)`
  have hstep1 : (∑ gs ∈ Tup2,
        ((∏ i : Fin K, psiC c (gs.1 i)) /
          ((∏ i : Fin K, psiC c (tup2A' gs i)) * (∏ j : Fin K, psiC c (tup2B' gs j)))) * F (uOf gs)) ≤
      ∑ u ∈ GBox_sqf, (F u / (∏ i : Fin K, psiC c (u i))) *
        ∑ T ∈ (P \ S_ab).powerset,
          (∑ gs ∈ Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T),
            ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) *
          (∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2)) := by
    have hpt1 : ∀ gs ∈ Tup2,
        ((∏ i : Fin K, psiC c (gs.1 i)) /
          ((∏ i : Fin K, psiC c (tup2A' gs i)) * (∏ j : Fin K, psiC c (tup2B' gs j)))) * F (uOf gs) ≤
        (F (uOf gs) / (∏ i : Fin K, psiC c (uOf gs i))) *
          (∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) *
          (∏ p ∈ bad2 gs \ S_ab, (1 : ℝ) / (((p : ℝ) - c) ^ 2)) := fun gs hgs => by
      have hm := mul_le_mul_of_nonneg_right (hpt_all gs hgs).2 (hF_nn (uOf gs))
      refine hm.trans_eq (by ring)
    refine (Finset.sum_le_sum hpt1).trans ?_
    have hmaps : ∀ gs ∈ Tup2, (uOf gs, bad2 gs \ S_ab) ∈ GBox_sqf ×ˢ (P \ S_ab).powerset := fun gs hgs =>
      mem_product.mpr ⟨(hpt_all gs hgs).1, Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) Subset.rfl)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    have hfeq : Tup2.filter (fun gs => (uOf gs, bad2 gs \ S_ab) = (u, T)) =
        Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T) := by
      ext gs; simp [Prod.mk.injEq]
    rw [hfeq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun gs hgs => ?_
    obtain ⟨rfl, rfl⟩ := (mem_filter.mp hgs).2
    exact le_of_eq (by ring)
  -- Bound each fiber sum via injection into `(S_ab → Loc2 K) × (T → Fin K × Fin K)`
  have hfiber : ∀ u ∈ GBox_sqf, ∀ T ∈ (P \ S_ab).powerset,
      (∑ gs ∈ Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T),
        ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) ≤
      (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c)) * ((K * K : ℕ) : ℝ) ^ T.card := by
    intro u _ T hT
    set Fib := Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T)
    let q0 : Fin K × Fin K := (⟨0, hK⟩, ⟨0, hK⟩)
    let sigOf : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → ℕ → Fin K × Fin K := fun gs p =>
      if h : ∃ q : Fin K × Fin K, p ∣ gs.2 q then Classical.choose h else q0
    let enc : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (S_ab → Loc2 K) × (T → Fin K × Fin K) :=
      fun gs => (fun p => locOf gs p.1, fun p => sigOf gs p.1)
    have heq_sqf : ∀ a1 a2 : ℕ, Squarefree a1 → Squarefree a2 → (∀ p, p.Prime → (p ∣ a1 ↔ p ∣ a2)) → a1 = a2 :=
      fun a1 a2 h1 h2 hiff => by
        rw [← Nat.prod_primeFactors_of_squarefree h1, ← Nat.prod_primeFactors_of_squarefree h2]
        congr 1; ext p; simp only [Nat.mem_primeFactors]
        exact ⟨fun ⟨hp, hd, _⟩ => ⟨hp, (hiff p hp).mp hd, h2.ne_zero⟩,
               fun ⟨hp, hd, _⟩ => ⟨hp, (hiff p hp).mpr hd, h1.ne_zero⟩⟩
    have hinj : Set.InjOn enc (Fib : Set ((Fin K → ℕ) × (Fin K × Fin K → ℕ))) := by
      intro gs1 h1 gs2 h2 heq
      obtain ⟨hgs1, hu1, hT1⟩ := mem_filter.mp (Finset.mem_coe.mp h1)
      obtain ⟨hgs2, hu2, hT2⟩ := mem_filter.mp (Finset.mem_coe.mp h2)
      have hm1 := mem_product.mp (mem_filter.mp hgs1).1
      have hm2 := mem_product.mp (mem_filter.mp hgs2).1
      have hg1' := mem_SqfTupleBox_iff.mp (hG_sub hm1.1)
      have hg2' := mem_SqfTupleBox_iff.mp (hG_sub hm2.1)
      have hloc_eq : ∀ p : S_ab, locOf gs1 p.1 = locOf gs2 p.1 := fun p => congrFun (congrArg Prod.fst heq) p
      have hsig_eq : ∀ p : T, sigOf gs1 p.1 = sigOf gs2 p.1 := fun p => congrFun (congrArg Prod.snd heq) p
      have hloc_iff : ∀ gs ∈ Tup2, ∀ {p : ℕ}, p.Prime →
          (∀ i : Fin K, p ∣ gs.1 i ↔ locOf gs p = some (Sum.inl i)) ∧
          (∀ q : Fin K × Fin K, p ∣ gs.2 q ↔ locOf gs p = some (Sum.inr q)) := fun gs hgs p hpp => by
        refine ⟨fun i => ⟨fun hi => ?_, fun hloc => ?_⟩, fun q => ⟨fun hq => ?_, fun hloc => ?_⟩⟩
        · dsimp only [locOf]
          have hex : ∃ l : Fin K, p ∣ gs.1 l := ⟨i, hi⟩
          rw [dif_pos hex]
          have heqi := (huniq_gs gs hgs hpp).1 (Classical.choose hex) i (Classical.choose_spec hex) hi
          rw [heqi]
        · dsimp only [locOf] at hloc
          by_cases h1' : ∃ i : Fin K, p ∣ gs.1 i
          · rw [dif_pos h1'] at hloc
            have heqi := Sum.inl.inj (Option.some.inj hloc)
            rw [← heqi]; exact Classical.choose_spec h1'
          · rw [dif_neg h1'] at hloc
            by_cases h2' : ∃ q : Fin K × Fin K, p ∣ gs.2 q
            · rw [dif_pos h2'] at hloc; simp at hloc
            · rw [dif_neg h2'] at hloc; cases hloc
        · dsimp only [locOf]
          have hno1 : ¬ ∃ i : Fin K, p ∣ gs.1 i := fun ⟨i, hi⟩ => (huniq_gs gs hgs hpp).2.2 i q hi hq
          have hex : ∃ q' : Fin K × Fin K, p ∣ gs.2 q' := ⟨q, hq⟩
          rw [dif_neg hno1, dif_pos hex]
          have heqq := (huniq_gs gs hgs hpp).2.1 (Classical.choose hex) q (Classical.choose_spec hex) hq
          rw [heqq]
        · dsimp only [locOf] at hloc
          by_cases h1' : ∃ i : Fin K, p ∣ gs.1 i
          · rw [dif_pos h1'] at hloc; simp at hloc
          · rw [dif_neg h1'] at hloc
            by_cases h2' : ∃ q : Fin K × Fin K, p ∣ gs.2 q
            · rw [dif_pos h2'] at hloc
              have heqq := Sum.inr.inj (Option.some.inj hloc)
              rw [← heqq]; exact Classical.choose_spec h2'
            · rw [dif_neg h2'] at hloc; cases hloc
      have hg_eq : gs1.1 = gs2.1 := by
        funext i
        refine heq_sqf _ _ (hg1' i).2.2.1 (hg2' i).2.2.1 fun p hpp => ?_
        by_cases hpP : p ∈ P
        · by_cases hpS : p ∈ S_ab
          · rw [(hloc_iff gs1 hgs1 hpp).1 i, (hloc_iff gs2 hgs2 hpp).1 i, hloc_eq ⟨p, hpS⟩]
          · by_cases hpT : p ∈ T
            · have hpB1 : p ∈ bad2 gs1 := (mem_sdiff.mp (hT1.symm ▸ hpT)).1
              have hpB2 : p ∈ bad2 gs2 := (mem_sdiff.mp (hT2.symm ▸ hpT)).1
              obtain ⟨q1, hq1⟩ := (mem_filter.mp hpB1).2
              obtain ⟨q2, hq2⟩ := (mem_filter.mp hpB2).2
              exact ⟨fun h => absurd hq1 ((huniq_gs gs1 hgs1 hpp).2.2 i q1 h),
                     fun h => absurd hq2 ((huniq_gs gs2 hgs2 hpp).2.2 i q2 h)⟩
            · have hnotU1 : p ∉ S_ab ∪ bad2 gs1 := by
                intro hu; rcases mem_union.mp hu with hS | hB
                · exact hpS hS
                · exact hpT (hT1 ▸ mem_sdiff.mpr ⟨hB, hpS⟩)
              have hnotU2 : p ∉ S_ab ∪ bad2 gs2 := by
                intro hu; rcases mem_union.mp hu with hS | hB
                · exact hpS hS
                · exact hpT (hT2 ▸ mem_sdiff.mpr ⟨hB, hpS⟩)
              have hiff_u : ∀ (gs : (Fin K → ℕ) × (Fin K × Fin K → ℕ)),
                  Squarefree (gs.1 i) → uOf gs = u → p ∉ S_ab ∪ bad2 gs → (p ∣ gs.1 i ↔ p ∣ u i) :=
                fun gs hsqg hug hnotU => by
                  constructor
                  · intro hd
                    rw [← hug]; dsimp only [uOf]
                    exact Finset.dvd_prod_of_mem id (mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd, hsqg.ne_zero⟩, hnotU⟩)
                  · intro hd
                    rw [← hug] at hd; dsimp only [uOf] at hd
                    have hsub := Finset.prod_dvd_prod_of_subset ((gs.1 i).primeFactors \ (S_ab ∪ bad2 gs)) (gs.1 i).primeFactors (fun p => p) Finset.sdiff_subset
                    rw [Nat.prod_primeFactors_of_squarefree hsqg] at hsub
                    exact hd.trans hsub
              rw [hiff_u gs1 (hg1' i).2.2.1 hu1 hnotU1, hiff_u gs2 (hg2' i).2.2.1 hu2 hnotU2]
        · constructor <;> intro hd
          · exact absurd (hcoord_pf _ ((Fintype.mem_piFinset.mp (hG_sub hm1.1)) i) (Nat.mem_primeFactors.mpr ⟨hpp, hd, (hg1' i).2.2.1.ne_zero⟩)) hpP
          · exact absurd (hcoord_pf _ ((Fintype.mem_piFinset.mp (hG_sub hm2.1)) i) (Nat.mem_primeFactors.mpr ⟨hpp, hd, (hg2' i).2.2.1.ne_zero⟩)) hpP
      have hs_eq : gs1.2 = gs2.2 := by
        funext q
        have hsq1 := (h1_mem_or_pf gs1.2 hm1.2 q).2.1
        have hsq2 := (h1_mem_or_pf gs2.2 hm2.2 q).2.1
        refine heq_sqf _ _ hsq1 hsq2 fun p hpp => ?_
        by_cases hpP : p ∈ P
        · by_cases hpS : p ∈ S_ab
          · rw [(hloc_iff gs1 hgs1 hpp).2 q, (hloc_iff gs2 hgs2 hpp).2 q, hloc_eq ⟨p, hpS⟩]
          · by_cases hpT : p ∈ T
            · have hpB1 : p ∈ bad2 gs1 := (mem_sdiff.mp (hT1.symm ▸ hpT)).1
              have hpB2 : p ∈ bad2 gs2 := (mem_sdiff.mp (hT2.symm ▸ hpT)).1
              have hsig_iff : ∀ gs ∈ Tup2, p ∈ bad2 gs → (p ∣ gs.2 q ↔ q = sigOf gs p) := fun gs hgs hpB => by
                have hex : ∃ q' : Fin K × Fin K, p ∣ gs.2 q' := (mem_filter.mp hpB).2
                dsimp only [sigOf]; rw [dif_pos hex]
                exact ⟨fun hq => (huniq_gs gs hgs hpp).2.1 q (Classical.choose hex) hq (Classical.choose_spec hex),
                       fun hq => hq ▸ Classical.choose_spec hex⟩
              rw [hsig_iff gs1 hgs1 hpB1, hsig_iff gs2 hgs2 hpB2, hsig_eq ⟨p, hpT⟩]
            · constructor <;> intro hq
              · exact absurd (hT1 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, q, hq⟩, hpS⟩) hpT
              · exact absurd (hT2 ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨hpP, q, hq⟩, hpS⟩) hpT
        · constructor <;> intro hq
          · exact absurd ((h1_mem_or_pf gs1.2 hm1.2 q).2.2.1 (Nat.mem_primeFactors.mpr ⟨hpp, hq, hsq1.ne_zero⟩)) hpP
          · exact absurd ((h1_mem_or_pf gs2.2 hm2.2 q).2.2.1 (Nat.mem_primeFactors.mpr ⟨hpp, hq, hsq2.ne_zero⟩)) hpP
      cases gs1; cases gs2; dsimp only at hg_eq hs_eq; rw [hg_eq, hs_eq]
    have hwS_nn : ∀ (p : S_ab) (ℓ : Loc2 K), 0 ≤ wS p.1 p.2 ℓ := fun p ℓ => by
      dsimp only [wS]
      have hpc_pos : (0 : ℝ) < (p.1 : ℝ) - c := by
        have : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hP_gtD p.1 (hab_pf p.2); omega)
        linarith
      split_ifs <;> positivity
    have hsub_sum : (∑ gs ∈ Fib, ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) ≤
        ∑ x ∈ (Finset.univ : Finset (S_ab → Loc2 K)) ×ˢ (Finset.univ : Finset (T → Fin K × Fin K)),
          ∏ p : S_ab, wS p.1 p.2 (x.1 p) := by
      have hsub : Fib.image enc ⊆ Finset.univ ×ˢ Finset.univ := fun _ _ => mem_product.mpr ⟨mem_univ _, mem_univ _⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun x : (S_ab → Loc2 K) × (T → Fin K × Fin K) => ∏ p : S_ab, wS p.1 p.2 (x.1 p))
        (fun _ _ _ => Finset.prod_nonneg fun p _ => hwS_nn p _)
      rwa [Finset.sum_image hinj] at hle
    refine hsub_sum.trans ?_
    rw [Finset.sum_product]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, mul_comm]
    have hcard_T : (Fintype.card (T → Fin K × Fin K) : ℝ) = ((K * K : ℕ) : ℝ) ^ T.card := by
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
    rw [hcard_T]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
    have hprod_sum : (∑ f : S_ab → Loc2 K, ∏ p : S_ab, wS p.1 p.2 (f p)) =
        ∏ p : S_ab, ∑ ℓ : Loc2 K, wS p.1 p.2 ℓ := (Fintype.prod_sum (fun (p : S_ab) (ℓ : Loc2 K) => wS p.1 p.2 ℓ)).symm
    rw [hprod_sum]
    have hattach_rhs : (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c)) = ∏ p : S_ab, (3 : ℝ) / ((p.1 : ℝ) - c) :=
      (Finset.prod_attach S_ab (fun p => (3 : ℝ) / ((p : ℝ) - c))).symm
    rw [hattach_rhs]
    refine prod_le_prod_nonneg (fun p _ => Finset.sum_nonneg fun ℓ _ => hwS_nn p ℓ) (fun p _ => ?_)
    have hpc_pos : (0 : ℝ) < (p.1 : ℝ) - c := by
      have : (10 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (show 10 < p.1 by have := hP_gtD p.1 (hab_pf p.2); omega)
      linarith
    have hloc_sum : (∑ ℓ : Loc2 K, wS p.1 p.2 ℓ) =
        wS p.1 p.2 none + (∑ i : Fin K, wS p.1 p.2 (some (Sum.inl i))) +
          (∑ q : Fin K × Fin K, wS p.1 p.2 (some (Sum.inr q))) := by
      rw [Fintype.sum_option, Fintype.sum_sum_type, add_assoc]
    rw [hloc_sum]
    have hnone : wS p.1 p.2 none = 1 / ((p.1 : ℝ) - c) := by simp [wS]
    have hinl : (∑ i : Fin K, wS p.1 p.2 (some (Sum.inl i))) ≤
        1 / ((p.1 : ℝ) - c) + (K : ℝ) / (((p.1 : ℝ) - c) ^ 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ (coordOf p.1 p.2))]
      have hself : wS p.1 p.2 (some (Sum.inl (coordOf p.1 p.2))) = 1 / ((p.1 : ℝ) - c) := by simp [wS]
      rw [hself]
      have hrest : (∑ i ∈ Finset.univ.erase (coordOf p.1 p.2), wS p.1 p.2 (some (Sum.inl i))) ≤
          (K : ℝ) / (((p.1 : ℝ) - c) ^ 2) := by
        have hterm : ∀ i ∈ Finset.univ.erase (coordOf p.1 p.2),
            wS p.1 p.2 (some (Sum.inl i)) = 1 / (((p.1 : ℝ) - c) ^ 2) := fun i hi => by
          have hne : i ≠ coordOf p.1 p.2 := (mem_erase.mp hi).1
          simp [wS, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hcle : ((Finset.univ.erase (coordOf p.1 p.2)).card : ℝ) ≤ (K : ℝ) := by
          exact_mod_cast (Finset.card_erase_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
        exact div_le_div_of_nonneg_right hcle (sq_nonneg _)
      linarith
    have hinr : (∑ q : Fin K × Fin K, wS p.1 p.2 (some (Sum.inr q))) =
        ((K * K : ℕ) : ℝ) / (((p.1 : ℝ) - c) ^ 2) := by
      have hterm : ∀ q : Fin K × Fin K, wS p.1 p.2 (some (Sum.inr q)) = 1 / (((p.1 : ℝ) - c) ^ 2) := fun q => by
        simp [wS]
      rw [Finset.sum_congr rfl fun q _ => hterm q, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    have hK_le_pc : (K : ℝ) + ((K * K : ℕ) : ℝ) ≤ (p.1 : ℝ) - c := by
      have hpD : D < p.1 := hP_gtD p.1 (hab_pf p.2)
      have hKK : K ≤ K * K := Nat.le_mul_self K
      have hnat : K + K * K + 2 ≤ p.1 := by omega
      have hnatR : (K : ℝ) + ((K * K : ℕ) : ℝ) + 2 ≤ (p.1 : ℝ) := by exact_mod_cast hnat
      linarith
    have hfrac : (K : ℝ) / (((p.1 : ℝ) - c) ^ 2) + ((K * K : ℕ) : ℝ) / (((p.1 : ℝ) - c) ^ 2) ≤ 1 / ((p.1 : ℝ) - c) := by
      rw [← add_div, div_le_div_iff₀ (sq_pos_of_pos hpc_pos) hpc_pos]
      nlinarith
    have h3eq : (1 : ℝ) / ((p.1 : ℝ) - c) + 1 / ((p.1 : ℝ) - c) + 1 / ((p.1 : ℝ) - c) = 3 / ((p.1 : ℝ) - c) := by ring
    linarith
  -- Sum over `T ∈ (P \ S_ab).powerset`
  have hT_sum : (∑ T ∈ (P \ S_ab).powerset,
        ((K * K : ℕ) : ℝ) ^ T.card * ∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2)) ≤ 2 := by
    have hrew : (∑ T ∈ (P \ S_ab).powerset,
          ((K * K : ℕ) : ℝ) ^ T.card * ∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2)) =
        ∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - c) ^ 2)) := by
      have hpt : ∀ T ∈ (P \ S_ab).powerset,
          ((K * K : ℕ) : ℝ) ^ T.card * ∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2) =
          ∏ p ∈ T, ((K * K : ℕ) : ℝ) / (((p : ℝ) - c) ^ 2) := fun T _ => by
        rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => by ring
      rw [Finset.sum_congr rfl hpt, prod_one_add_eq_sum_powerset]
    rw [hrew]
    have hexp : (∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - c) ^ 2))) ≤
        Real.exp (((K * K : ℕ) : ℝ) * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
      have h1 : (∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - c) ^ 2))) ≤
          ∏ p ∈ P, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
        have hle1 : (∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - c) ^ 2))) ≤
            ∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
          refine prod_le_prod_nonneg (fun _ _ => by positivity) (fun p hp => ?_)
          have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p (mem_sdiff.mp hp).1; omega)
          have hden : ((p : ℝ) - 2) ^ 2 ≤ ((p : ℝ) - c) ^ 2 := by nlinarith
          have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (K * K)) (by nlinarith) hden
          linarith
        refine hle1.trans ?_
        have hsub : P \ S_ab ⊆ P := Finset.sdiff_subset
        have hsplit : (∏ p ∈ P, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2))) =
            (∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2))) *
              ∏ p ∈ P \ (P \ S_ab), (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
        rw [hsplit]
        have hge1 : 1 ≤ ∏ p ∈ P \ (P \ S_ab), (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2)) := by
          conv_lhs => rw [← Finset.prod_const_one (s := P \ (P \ S_ab))]
          exact prod_le_prod_nonneg (fun _ _ => zero_le_one) fun p _ => by
            linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (K * K)) (sq_nonneg ((p : ℝ) - 2))]
        have hnn : 0 ≤ ∏ p ∈ P \ S_ab, (1 + ((K * K : ℕ) : ℝ) / (((p : ℝ) - 2) ^ 2)) :=
          Finset.prod_nonneg fun _ _ => by positivity
        nlinarith
      refine h1.trans ?_
      rw [Finset.mul_sum, Real.exp_sum]
      refine prod_le_prod_nonneg (fun _ _ => by positivity) (fun p _ => ?_)
      have hre : ((K * K : ℕ) : ℝ) * (1 / ((p : ℝ) - 2) ^ 2) = ((K * K : ℕ) : ℝ) / ((p : ℝ) - 2) ^ 2 := by ring
      rw [hre]; linarith [Real.add_one_le_exp (((K * K : ℕ) : ℝ) / ((p : ℝ) - 2) ^ 2)]
    refine hexp.trans ?_
    have harg : ((K * K : ℕ) : ℝ) * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 1 / 25 := by
      have h1 := mul_le_mul_of_nonneg_left (sum_inv_prime_sub_two_sq_le D R hD10) (Nat.cast_nonneg (K * K))
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      have hDKR : (100 : ℝ) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
        have hnat : 100 * (K * K) ≤ D := by omega
        exact_mod_cast hnat
      have h2 : ((K * K : ℕ) : ℝ) * (4 / (D : ℝ)) ≤ 1 / 25 := by
        rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      exact h1.trans h2
    exact (Real.exp_le_exp.mpr harg).trans exp_one_div_25_le_two
  -- Combine `hstep1`, `hfiber`, and `hT_sum`
  refine hstep1.trans ?_
  have hS_prod_nn : 0 ≤ ∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c) := Finset.prod_nonneg fun p hp => by
    have : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hP_gtD p (hab_pf hp); omega)
    have : (0 : ℝ) < (p : ℝ) - c := by linarith
    positivity
  have hstep2 : (∑ u ∈ GBox_sqf, (F u / (∏ i : Fin K, psiC c (u i))) *
        ∑ T ∈ (P \ S_ab).powerset,
          (∑ gs ∈ Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T),
            ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) *
          (∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2))) ≤
      ∑ u ∈ GBox_sqf, (F u / (∏ i : Fin K, psiC c (u i))) * (2 * ∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c)) := by
    refine Finset.sum_le_sum fun u hu => ?_
    have hu_nn : 0 ≤ F u / (∏ i : Fin K, psiC c (u i)) := by
      refine div_nonneg (hF_nn u) (Finset.prod_nonneg fun i _ => ?_)
      have hodd : ∀ p ∈ (u i).primeFactors, 3 ≤ p := fun p hp => by
        have hpD := hP_gtD p (hcoord_pf _ ((Fintype.mem_piFinset.mp (hG_sub (mem_filter.mp hu).1)) i) hp); omega
      exact (psiC_pos hc2 hodd).le
    refine mul_le_mul_of_nonneg_left ?_ hu_nn
    have hinner : (∑ T ∈ (P \ S_ab).powerset,
          (∑ gs ∈ Tup2.filter (fun gs => uOf gs = u ∧ bad2 gs \ S_ab = T),
            ∏ p : S_ab, wS p.1 p.2 (locOf gs p.1)) *
          (∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2))) ≤
        (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - c)) *
          ∑ T ∈ (P \ S_ab).powerset, ((K * K : ℕ) : ℝ) ^ T.card * ∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun T hT => ?_
      have hT_prod_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / (((p : ℝ) - c) ^ 2) :=
        Finset.prod_nonneg fun p _ => div_nonneg zero_le_one (sq_nonneg ((p : ℝ) - c))
      have hm := mul_le_mul_of_nonneg_right (hfiber u hu T hT) hT_prod_nn
      exact hm.trans_eq (by ring)
    exact hinner.trans (by rw [mul_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left hT_sum hS_prod_nn)
  refine hstep2.trans_eq ?_
  rw [← Finset.sum_mul, mul_comm]

/-! ### `Q1Div` bound -/

lemma squarefree_prod_Tup2_helper {K R W : ℕ}
    {d e g : Fin K → ℕ} {s : Fin K × Fin K → ℕ}
    (hd : d ∈ TupleBox K R W) (he : e ∈ TupleBox K R W)
    (hs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → s p = 1)
    (hg_d : ∀ i : Fin K, g i ∣ d i ∧ g i ∣ e i)
    (hs_d : ∀ p : Fin K × Fin K, s p ∣ d p.1 ∧ s p ∣ e p.2) :
    Squarefree ((∏ i : Fin K, g i) * ∏ p : Fin K × Fin K, s p) := by
  have hd_sq := (mem_filter.mp hd).1
  have hd' := mem_SqfTupleBox_iff.mp hd_sq
  have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd).2.1
  have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he).2.1
  have hg_sq : ∀ i : Fin K, Squarefree (g i) := fun i => squarefree_of_dvd (hd' i).2.2.1 (hg_d i).1
  have hs_sq : ∀ p : Fin K × Fin K, Squarefree (s p) := fun p => squarefree_of_dvd (hd' p.1).2.2.1 (hs_d p).1
  have hg_pair : ∀ i j : Fin K, i ≠ j → Nat.Coprime (g i) (g j) := fun i j hne =>
    (hd_pair i j hne).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hg_d j).1
  have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (s p) (s q) := fun p q hne => by
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      exact (he_pair p.2 q.2 h2).coprime_dvd_left (hs_d p).2 |>.coprime_dvd_right (hs_d q).2
    · exact (hd_pair p.1 q.1 h1).coprime_dvd_left (hs_d p).1 |>.coprime_dvd_right (hs_d q).1
  have hgs_cop : ∀ (i : Fin K) (p : Fin K × Fin K), Nat.Coprime (g i) (s p) := fun i p => by
    by_cases h1 : p.1 = p.2
    · rw [hs_diag p h1]; exact Nat.coprime_one_right _
    · by_cases hi1 : i = p.1
      · have hi2 : i ≠ p.2 := fun h => h1 (hi1.symm.trans h)
        exact (he_pair i p.2 hi2).coprime_dvd_left (hg_d i).2 |>.coprime_dvd_right (hs_d p).2
      · exact (hd_pair i p.1 hi1).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hs_d p).1
  have hsq_g : Squarefree (∏ i : Fin K, g i) := squarefree_prod_of_pairwise_coprime hg_sq hg_pair
  have hsq_s : Squarefree (∏ p : Fin K × Fin K, s p) := by
    have hgen : ∀ U : Finset (Fin K × Fin K), Squarefree (∏ p ∈ U, s p) := by
      intro U; induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
        exact ⟨Nat.Coprime.prod_right fun q hq => hs_pair a q (fun heq => ha (heq ▸ hq)), hs_sq a, ih⟩
    exact hgen Finset.univ
  rw [Nat.squarefree_mul_iff]
  exact ⟨Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun p _ => hgs_cop i p, hsq_g, hsq_s⟩

lemma tup2_div_iff_helper {K : ℕ} {g d e : Fin K → ℕ} {s : Fin K × Fin K → ℕ}
    (hsq_all : Squarefree ((∏ i : Fin K, g i) * ∏ p : Fin K × Fin K, s p)) :
    ((∀ i : Fin K, g i * (∏ j : Fin K, s (i, j)) ∣ d i) ∧
     (∀ j : Fin K, g j * (∏ i : Fin K, s (i, j)) ∣ e j)) ↔
    (∀ i : Fin K, g i ∣ d i ∧ g i ∣ e i) ∧ (∀ p : Fin K × Fin K, s p ∣ d p.1 ∧ s p ∣ e p.2) := by
  constructor
  · rintro ⟨hA, hB⟩
    refine ⟨fun i => ⟨(dvd_mul_right _ _).trans (hA i), (dvd_mul_right _ _).trans (hB i)⟩,
      fun p => ⟨((Finset.dvd_prod_of_mem (fun j => s (p.1, j)) (mem_univ p.2)).trans (dvd_mul_left _ _)).trans (hA p.1),
        ((Finset.dvd_prod_of_mem (fun i => s (i, p.2)) (mem_univ p.1)).trans (dvd_mul_left _ _)).trans (hB p.2)⟩⟩
  · rintro ⟨hg, hs⟩
    have hcop_gs := (Nat.squarefree_mul_iff.mp hsq_all).1
    have hsq_s := (Nat.squarefree_mul_iff.mp hsq_all).2.2
    have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (s p) (s q) := fun p q hne => by
      have hdvd : s p * s q ∣ ∏ x : Fin K × Fin K, s x := by
        have h := Finset.prod_dvd_prod_of_subset ({p, q} : Finset (Fin K × Fin K)) Finset.univ s (Finset.subset_univ _)
        rwa [Finset.prod_pair hne] at h
      exact (Nat.squarefree_mul_iff.mp (squarefree_of_dvd hsq_s hdvd)).1
    have hprod_dvd : ∀ (U : Finset (Fin K)) (f : Fin K → ℕ) (n : ℕ),
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Nat.Coprime (f x) (f y)) → (∀ x ∈ U, f x ∣ n) → (∏ x ∈ U, f x) ∣ n := by
      intro U f n hpc hfd
      classical
      induction U using Finset.induction_on with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.prod_insert ha]
        exact (Nat.Coprime.prod_right fun y hy => hpc a (mem_insert_self a U) y (mem_insert_of_mem hy)
          (fun heq => ha (heq ▸ hy))).mul_dvd_of_dvd_of_dvd (hfd a (mem_insert_self a U))
          (ih (fun x hx y hy hne => hpc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)
            (fun x hx => hfd x (mem_insert_of_mem hx)))
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hcop_i : Nat.Coprime (g i) (∏ j : Fin K, s (i, j)) :=
        Nat.Coprime.prod_right fun j _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem g (mem_univ i))).coprime_dvd_right
            (Finset.dvd_prod_of_mem s (mem_univ (i, j)))
      refine hcop_i.mul_dvd_of_dvd_of_dvd (hg i).1 (hprod_dvd Finset.univ (fun j => s (i, j)) (d i) ?_ (fun j _ => (hs (i, j)).1))
      intro j1 _ j2 _ hne; exact hs_pair (i, j1) (i, j2) (fun h => hne (congrArg Prod.snd h))
    · have hcop_j : Nat.Coprime (g j) (∏ i : Fin K, s (i, j)) :=
        Nat.Coprime.prod_right fun i _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem g (mem_univ j))).coprime_dvd_right
            (Finset.dvd_prod_of_mem s (mem_univ (i, j)))
      refine hcop_j.mul_dvd_of_dvd_of_dvd (hg j).2 (hprod_dvd Finset.univ (fun i => s (i, j)) (e j) ?_ (fun i _ => (hs (i, j)).2))
      intro i1 _ i2 _ hne; exact hs_pair (i1, j) (i2, j) (fun h => hne (congrArg Prod.fst h))

set_option maxHeartbeats 800000 in
/-- Sharp upper bound for the twisted quadratic form `Q1Div` with `y = yMaynard`. -/
lemma abs_Q1Div_le {K R D : ℕ} {B τ : ℝ}
    (hK : 1 ≤ K) (hR2 : 2 ≤ R) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D)
    (hB : 0 ≤ B)
    (a b : Fin K → ℕ)
    (hab_sq : Squarefree (∏ i : Fin K, Nat.lcm (a i) (b i)))
    (hab_cop : ∀ i : Fin K, Nat.Coprime (Nat.lcm (a i) (b i)) (TZPS.primorial D)) :
    let W := TZPS.primorial D
    let S_ab := (∏ i : Fin K, Nat.lcm (a i) (b i)).primeFactors
    |Q1Div K R W (lambdaOfY K R W (yMaynard W B τ R)) a b| ≤
      2 * (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - 1)) * (mI1 W B τ R) ^ K := by
  intro W S_ab
  set y := yMaynard W B τ R (K := K)
  set lam := lambdaOfY K R W y
  have hI_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hS_gtD : ∀ p ∈ S_ab, D < p := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
    by_contra hle
    exact hpp.not_dvd_one ((hab_cop i).gcd_eq_one ▸ Nat.dvd_gcd hi ((prime_dvd_primorial_iff hpp).mpr (by omega)))
  have hS_prod_nn : 0 ≤ ∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - 1) := Finset.prod_nonneg fun p hp => by
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hS_gtD p hp; omega)
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  -- Edge case: if some `a i > R` or `b i > R`, then `Q1Div = 0`
  by_cases hleR : ∀ i : Fin K, a i ≤ R ∧ b i ≤ R
  · set P := (Finset.Ioc D R).filter Nat.Prime
    have ha_pos : ∀ i : Fin K, 1 ≤ a i := fun i => by
      have hlcm_ne : Nat.lcm (a i) (b i) ≠ 0 :=
        (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))).ne_zero
      exact Nat.pos_of_ne_zero fun h0 => hlcm_ne (by simp [h0])
    have hb_pos : ∀ i : Fin K, 1 ≤ b i := fun i => by
      have hlcm_ne : Nat.lcm (a i) (b i) ≠ 0 :=
        (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))).ne_zero
      exact Nat.pos_of_ne_zero fun h0 => hlcm_ne (by simp [h0])
    have hab_pf : S_ab ⊆ P := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
      have hle : p ≤ R := by
        rcases (prime_dvd_lcm_two_iff_tw hpp).mp hi with ha | hb
        · exact (Nat.le_of_dvd (ha_pos i) ha).trans (hleR i).1
        · exact (Nat.le_of_dvd (hb_pos i) hb).trans (hleR i).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hS_gtD p hp, hle⟩, hpp⟩
    have hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0 := fun _ hr => yMaynard_supp hr
    have hy_supp_sq : ∀ r, r ∉ SqfTupleBox K R W → y r = 0 := fun r hr => hy_supp r fun htb => hr (mem_filter.mp htb).1
    have hy_nn : ∀ r, 0 ≤ y r := fun r => yMaynard_nonneg hB hR2 r
    have hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r := fun r c hc => yMaynard_dec hB hR2 r c hc
    have h1_mem : 1 ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left W⟩
    set GBox := SqfTupleBox K R W
    set SBox := Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf R W else {1})
    set Tup2 := (GBox ×ˢ SBox).filter (fun gs => Squarefree ((∏ i : Fin K, gs.1 i) * ∏ q : Fin K × Fin K, gs.2 q))
    let tup2A : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => gs.1 i * ∏ j : Fin K, gs.2 (i, j)
    let tup2B : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => gs.1 j * ∏ i : Fin K, gs.2 (i, j)
    let tup2A' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => Nat.lcm (a i) (tup2A gs i)
    let tup2B' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => Nat.lcm (b j) (tup2B gs j)
    -- Expand `Q1Div` over `Tup2`
    have hQ1_exp : Q1Div K R W lam a b =
        ∑ gs ∈ Tup2,
          (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
            (y (tup2A' gs) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * ((tup2A' gs i).totient : ℝ))) *
            (y (tup2B' gs) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * ((tup2B' gs j).totient : ℝ))) := by
      have hstep1 : ∀ d ∈ TupleBox K R W, ∀ e ∈ TupleBox K R W,
          (if (∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ))
          else 0) =
          (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
            ∑ gs ∈ Tup2,
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0 := by
        intro d hd e he
        have hd_sq := (mem_filter.mp hd).1
        have he_sq := (mem_filter.mp he).1
        have hd' := mem_SqfTupleBox_iff.mp hd_sq
        have he' := mem_SqfTupleBox_iff.mp he_sq
        have hsum_inner : (∑ gs ∈ Tup2,
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
            if ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i then
              (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) *
                (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0)
            else 0 := by
          by_cases hab_de : ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i
          · rw [if_pos hab_de]
            have hiff_ab : ∀ gs ∈ Tup2,
                ((∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j)) ↔
                (∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2) := by
              intro gs hgs
              have h1 : ((∀ i, tup2A' gs i ∣ d i) ∧ (∀ j, tup2B' gs j ∣ e j)) ↔
                  ((∀ i, tup2A gs i ∣ d i) ∧ (∀ j, tup2B gs j ∣ e j)) := by
                constructor
                · rintro ⟨hA, hB⟩
                  exact ⟨fun i => (Nat.dvd_lcm_right _ _).trans (hA i), fun j => (Nat.dvd_lcm_right _ _).trans (hB j)⟩
                · rintro ⟨hA, hB⟩
                  exact ⟨fun i => Nat.lcm_dvd (hab_de i).1 (hA i), fun j => Nat.lcm_dvd (hab_de j).2 (hB j)⟩
              rw [h1]
              exact tup2_div_iff_helper (mem_filter.mp hgs).2
            have hsub_eq : (∑ gs ∈ Tup2,
                  if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                    (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                  else 0) =
                ∑ gs ∈ GBox ×ˢ SBox,
                  (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then ((gs.1 i).totient : ℝ) else 0) *
                  (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
              have hpt_in : ∀ gs ∈ Tup2,
                  (if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                    (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                  else 0) =
                  (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then ((gs.1 i).totient : ℝ) else 0) *
                  (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
                intro gs hgs
                split_ifs with hc
                · obtain ⟨hg, hs⟩ := (hiff_ab gs hgs).mp hc
                  congr 1
                  · exact Finset.prod_congr rfl fun i _ => by simp [hg i]
                  · exact Finset.prod_congr rfl fun p _ => by simp [hs p]
                · have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                    fun h => hc ((hiff_ab gs hgs).mpr h)
                  by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
                  · obtain ⟨p0, hp0⟩ := not_forall.mp (fun hs => hnc ⟨hg, hs⟩)
                    rw [Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
                  · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                    rw [Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
              rw [Finset.sum_congr rfl hpt_in]
              refine Finset.sum_subset (Finset.filter_subset _ _) fun gs hgs hnot => ?_
              have hhs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → gs.2 p = 1 := fun p heq => by
                have hp := Fintype.mem_piFinset.mp (mem_product.mp hgs).2 p
                simp only [heq, ne_eq, not_true_eq_false, ↓reduceIte, mem_singleton] at hp; exact hp
              have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                fun ⟨hg, hs⟩ => hnot (mem_filter.mpr ⟨hgs, squarefree_prod_Tup2_helper hd he hhs_diag hg hs⟩)
              by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
              · obtain ⟨p0, hp0⟩ := not_forall.mp (fun hs => hnc ⟨hg, hs⟩)
                rw [Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
              · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                rw [Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
            rw [hsub_eq, Finset.sum_product]
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
            have hG : (∑ g ∈ GBox, ∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then ((g i).totient : ℝ) else 0) =
                ∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ) := by
              dsimp only [GBox, SqfTupleBox]
              rw [← Finset.prod_univ_sum (t := fun _ : Fin K => CoordSqf R W)
                (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (x.totient : ℝ) else 0)]
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [← Finset.sum_filter]
              have hfeq : (CoordSqf R W).filter (fun x => x ∣ d i ∧ x ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
                ext x; simp only [mem_filter, mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
                constructor
                · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
                · rintro ⟨⟨h1, h2⟩, _⟩
                  exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' i).1, (Nat.le_of_dvd (hd' i).1 h1).trans (hd' i).2.1,
                    squarefree_of_dvd (hd' i).2.2.1 h1, (hd' i).2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
              rw [hfeq]; exact_mod_cast Nat.sum_totient (Nat.gcd (d i) (e i))
            have hS : (∑ s ∈ SBox, ∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
                if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0 := by
              dsimp only [SBox]
              rw [← Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf R W else {1})
                (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
              have hpt : ∀ p : Fin K × Fin K,
                  (∑ x ∈ (if p.1 ≠ p.2 then CoordSqf R W else {1}),
                    if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0) =
                  if p.1 ≠ p.2 then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1 := fun p => by
                by_cases hne : p.1 ≠ p.2
                · have hset1 : (if p.1 ≠ p.2 then CoordSqf R W else {1}) = CoordSqf R W := if_pos hne
                  rw [hset1, if_pos hne, ← Finset.sum_filter]
                  exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp hd_sq) p.1) ((Fintype.mem_piFinset.mp he_sq) p.2)
                · simp [hne]
              rw [Finset.prod_congr rfl fun p _ => hpt p]
              by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
              · rw [if_pos hcop]
                exact Finset.prod_eq_one fun p _ => by by_cases hne : p.1 ≠ p.2 <;> simp [hne, hcop]
              · rw [if_neg hcop]
                push Not at hcop; obtain ⟨u, v, hne, hnc⟩ := hcop
                exact Finset.prod_eq_zero (mem_univ (u, v)) (by simp [hne, hnc])
            rw [hG, hS]
          · rw [if_neg hab_de]
            refine Finset.sum_eq_zero fun gs _ => ?_
            have hneg : ¬ ((∀ i, tup2A' gs i ∣ d i) ∧ (∀ j, tup2B' gs j ∣ e j)) := fun ⟨hA, hB⟩ =>
              hab_de fun i => ⟨(Nat.dvd_lcm_left _ _).trans (hA i), (Nat.dvd_lcm_left _ _).trans (hB i)⟩
            simp [hneg]
        rw [hsum_inner]
        by_cases h1 : ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i
        · by_cases h2 : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
            have hlcm_eq : (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) *
                (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) =
                (∏ i : Fin K, (d i : ℝ)) * (∏ i : Fin K, (e i : ℝ)) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              have hnat : Nat.lcm (d i) (e i) * Nat.gcd (d i) (e i) = d i * e i := by
                rw [mul_comm]; exact Nat.gcd_mul_lcm (d i) (e i)
              exact_mod_cast hnat
            have hd0 : (∏ i : Fin K, (d i : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (show d i ≠ 0 by have := (hd' i).1; omega)
            have he0 : (∏ i : Fin K, (e i : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (show e i ≠ 0 by have := (he' i).1; omega)
            have hl0 : (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
              exact_mod_cast Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero
            field_simp [hd0, he0, hl0]
            calc lam d * lam e * (∏ i : Fin K, (d i : ℝ)) * (∏ i : Fin K, (e i : ℝ))
                = lam d * lam e * ((∏ i : Fin K, (d i : ℝ)) * (∏ i : Fin K, (e i : ℝ))) := by ring
              _ = lam d * lam e * ((∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ))) := by rw [hlcm_eq]
              _ = lam d * lam e * (∏ i : Fin K, ((Nat.lcm (d i) (e i) : ℕ) : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i) : ℕ) : ℝ)) := by ring
          · simp [h1, h2]
        · simp [h1]
      unfold Q1Div
      rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hstep1 d hd e he]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcomm : (∑ e ∈ TupleBox K R W, ∑ d ∈ TupleBox K R W, ∑ gs ∈ Tup2,
            (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
          ∑ gs ∈ Tup2, ∑ e ∈ TupleBox K R W, ∑ d ∈ TupleBox K R W,
            (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0 := by
        calc _ = ∑ e ∈ TupleBox K R W, ∑ gs ∈ Tup2, ∑ d ∈ TupleBox K R W, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun gs hgs => ?_
      have hfactor_gs : (∑ e ∈ TupleBox K R W, ∑ d ∈ TupleBox K R W,
            (lam d / (∏ i : Fin K, (d i : ℝ))) * (lam e / (∏ j : Fin K, (e j : ℝ))) *
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
          (∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
            (∑ d ∈ (TupleBox K R W).filter (fun d => ∀ i : Fin K, tup2A' gs i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) *
            (∑ e ∈ (TupleBox K R W).filter (fun e => ∀ j : Fin K, tup2B' gs j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) := by
        rw [Finset.sum_filter (s := TupleBox K R W), Finset.sum_filter (s := TupleBox K R W), Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases heB : ∀ j : Fin K, tup2B' gs j ∣ e j
        · rw [if_pos heB, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by by_cases hdA : ∀ i : Fin K, tup2A' gs i ∣ d i <;> simp [hdA, heB] <;> ring
        · rw [if_neg heB, mul_zero]
          refine Finset.sum_eq_zero fun d _ => ?_
          have hneg : ¬ ((∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j)) := fun h => heB h.2
          rw [if_neg hneg, mul_zero]
      rw [hfactor_gs]
      have hsq_all := (mem_filter.mp hgs).2
      have hgs_m := mem_product.mp (mem_filter.mp hgs).1
      have hg' := mem_SqfTupleBox_iff.mp hgs_m.1
      have hA_props : ∀ i : Fin K, 1 ≤ tup2A' gs i ∧ Squarefree (tup2A' gs i) ∧ Nat.Coprime (tup2A' gs i) W := fun i => by
        have hprod_dvd : tup2A gs i ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
          refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ i)) ?_
          have hsub : (Finset.univ : Finset (Fin K)).image (fun j => (i, j)) ⊆ Finset.univ := Finset.subset_univ _
          have hinj : Set.InjOn (fun j : Fin K => (i, j)) ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := fun _ _ _ _ h => congrArg Prod.snd h
          have h1 := Finset.prod_dvd_prod_of_subset _ Finset.univ gs.2 hsub
          rwa [Finset.prod_image hinj] at h1
        have hsq_a := squarefree_of_dvd (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))) (Nat.dvd_lcm_left _ _)
        have hsq_A := squarefree_lcm_two_tw hsq_a (squarefree_of_dvd hsq_all hprod_dvd)
        have hcop_a := (hab_cop i).coprime_dvd_left (Nat.dvd_lcm_left _ _)
        have hcop_s : Nat.Coprime (∏ j : Fin K, gs.2 (i, j)) W := Nat.Coprime.prod_left fun j _ => by
          have hj := Fintype.mem_piFinset.mp hgs_m.2 (i, j)
          split_ifs at hj
          · exact (mem_CoordSqf_iff.mp hj).2.2.2
          · rw [mem_singleton.mp hj]; exact Nat.coprime_one_left W
        have hcop_A := (hcop_a.mul_left ((hg' i).2.2.2.mul_left hcop_s)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        exact ⟨Nat.pos_of_ne_zero hsq_A.ne_zero, hsq_A, hcop_A⟩
      have hB_props : ∀ j : Fin K, 1 ≤ tup2B' gs j ∧ Squarefree (tup2B' gs j) ∧ Nat.Coprime (tup2B' gs j) W := fun j => by
        have hprod_dvd : tup2B gs j ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
          refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ j)) ?_
          have hsub : (Finset.univ : Finset (Fin K)).image (fun i => (i, j)) ⊆ Finset.univ := Finset.subset_univ _
          have hinj : Set.InjOn (fun i : Fin K => (i, j)) ((Finset.univ : Finset (Fin K)) : Set (Fin K)) := fun _ _ _ _ h => congrArg Prod.fst h
          have h1 := Finset.prod_dvd_prod_of_subset _ Finset.univ gs.2 hsub
          rwa [Finset.prod_image hinj] at h1
        have hsq_b := squarefree_of_dvd (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun l => Nat.lcm (a l) (b l)) (mem_univ j))) (Nat.dvd_lcm_right _ _)
        have hsq_B := squarefree_lcm_two_tw hsq_b (squarefree_of_dvd hsq_all hprod_dvd)
        have hcop_b := (hab_cop j).coprime_dvd_left (Nat.dvd_lcm_right _ _)
        have hcop_s : Nat.Coprime (∏ i : Fin K, gs.2 (i, j)) W := Nat.Coprime.prod_left fun i _ => by
          have hi := Fintype.mem_piFinset.mp hgs_m.2 (i, j)
          split_ifs at hi
          · exact (mem_CoordSqf_iff.mp hi).2.2.2
          · rw [mem_singleton.mp hi]; exact Nat.coprime_one_left W
        have hcop_B := (hcop_b.mul_left ((hg' j).2.2.2.mul_left hcop_s)).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        exact ⟨Nat.pos_of_ne_zero hsq_B.ne_zero, hsq_B, hcop_B⟩
      have hsum_A : (∑ d ∈ (TupleBox K R W).filter (fun d => ∀ i : Fin K, tup2A' gs i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) =
          y (tup2A' gs) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * ((tup2A' gs i).totient : ℝ)) := by
        have heq_sq : (∑ d ∈ (TupleBox K R W).filter (fun d => ∀ i : Fin K, tup2A' gs i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ))) =
            ∑ d ∈ (SqfTupleBox K R W).filter (fun d => ∀ i : Fin K, tup2A' gs i ∣ d i), lam d / (∏ i : Fin K, (d i : ℝ)) := by
          refine Finset.sum_subset (fun d hd => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩) fun d hd hnd => ?_
          have hntb : d ∉ TupleBox K R W := fun htb => hnd (mem_filter.mpr ⟨htb, (mem_filter.mp hd).2⟩)
          dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox hy_supp hntb, zero_div]
        rw [heq_sq]
        exact sum_lambdaOfY_div_eq y hy_supp_sq (tup2A' gs) (fun i => (hA_props i).1) (fun i => (hA_props i).2.1) (fun i => (hA_props i).2.2)
      have hsum_B : (∑ e ∈ (TupleBox K R W).filter (fun e => ∀ j : Fin K, tup2B' gs j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) =
          y (tup2B' gs) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * ((tup2B' gs j).totient : ℝ)) := by
        have heq_sq : (∑ e ∈ (TupleBox K R W).filter (fun e => ∀ j : Fin K, tup2B' gs j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ))) =
            ∑ e ∈ (SqfTupleBox K R W).filter (fun e => ∀ j : Fin K, tup2B' gs j ∣ e j), lam e / (∏ j : Fin K, (e j : ℝ)) := by
          refine Finset.sum_subset (fun e he => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩) fun e he hne => ?_
          have hntb : e ∉ TupleBox K R W := fun htb => hne (mem_filter.mpr ⟨htb, (mem_filter.mp he).2⟩)
          dsimp only [lam]; rw [lambdaOfY_eq_zero_of_not_TupleBox hy_supp hntb, zero_div]
        rw [heq_sq]
        exact sum_lambdaOfY_div_eq y hy_supp_sq (tup2B' gs) (fun j => (hB_props j).1) (fun j => (hB_props j).2.1) (fun j => (hB_props j).2.2)
      rw [hsum_A, hsum_B]
    rw [hQ1_exp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let bad2 : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → Finset ℕ := fun gs => P.filter (fun p => ∃ q : Fin K × Fin K, p ∣ gs.2 q)
    let uOf : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => ∏ p ∈ (gs.1 i).primeFactors \ (S_ab ∪ bad2 gs), p
    have hpt_abs : ∀ gs ∈ Tup2,
        |(∏ i : Fin K, ((gs.1 i).totient : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
          (y (tup2A' gs) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * ((tup2A' gs i).totient : ℝ))) *
          (y (tup2B' gs) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * ((tup2B' gs j).totient : ℝ)))| ≤
        ((∏ i : Fin K, psiC 1 (gs.1 i)) /
          ((∏ i : Fin K, psiC 1 (tup2A' gs i)) * (∏ j : Fin K, psiC 1 (tup2B' gs j)))) * (y (uOf gs)) ^ 2 := by
      intro gs hgs
      have hsq_all := (mem_filter.mp hgs).2
      have hgs_m := mem_product.mp (mem_filter.mp hgs).1
      have hg' := mem_SqfTupleBox_iff.mp hgs_m.1
      have habs_mu : ∀ n : ℕ, Squarefree n → |(ArithmeticFunction.moebius n : ℝ)| = 1 := fun n hn => by
        have hsq := moebius_sq_of_squarefree hn
        nlinarith only [sq_abs (ArithmeticFunction.moebius n : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
      have hsq_A : ∀ i : Fin K, Squarefree (tup2A' gs i) := fun i => by
        have hprod_dvd : tup2A gs i ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
          refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ i)) ?_
          have h1 := Finset.prod_dvd_prod_of_subset ((Finset.univ : Finset (Fin K)).image (fun j => (i, j))) Finset.univ gs.2 (Finset.subset_univ _)
          rwa [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.snd h)] at h1
        exact squarefree_lcm_two_tw (squarefree_of_dvd (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))) (Nat.dvd_lcm_left _ _))
          (squarefree_of_dvd hsq_all hprod_dvd)
      have hsq_B : ∀ j : Fin K, Squarefree (tup2B' gs j) := fun j => by
        have hprod_dvd : tup2B gs j ∣ (∏ l : Fin K, gs.1 l) * ∏ q : Fin K × Fin K, gs.2 q := by
          refine mul_dvd_mul (Finset.dvd_prod_of_mem gs.1 (mem_univ j)) ?_
          have h1 := Finset.prod_dvd_prod_of_subset ((Finset.univ : Finset (Fin K)).image (fun i => (i, j))) Finset.univ gs.2 (Finset.subset_univ _)
          rwa [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)] at h1
        exact squarefree_lcm_two_tw (squarefree_of_dvd (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun l => Nat.lcm (a l) (b l)) (mem_univ j))) (Nat.dvd_lcm_right _ _))
          (squarefree_of_dvd hsq_all hprod_dvd)
      have hmu_s : (∏ p : Fin K × Fin K, |(ArithmeticFunction.moebius (gs.2 p) : ℝ)|) = 1 :=
        Finset.prod_eq_one fun p _ => habs_mu _ (by
          have hp := Fintype.mem_piFinset.mp hgs_m.2 p
          split_ifs at hp; exact (mem_CoordSqf_iff.mp hp).2.2.1; rw [mem_singleton.mp hp]; exact squarefree_one)
      have hmu_A : (∏ i : Fin K, |(ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * ((tup2A' gs i).totient : ℝ)|) =
          ∏ i : Fin K, psiC 1 (tup2A' gs i) := Finset.prod_congr rfl fun i _ => by
        rw [abs_mul, habs_mu _ (hsq_A i), one_mul, abs_of_nonneg (Nat.cast_nonneg _), psiC_eq_totient (hsq_A i)]
      have hmu_B : (∏ j : Fin K, |(ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * ((tup2B' gs j).totient : ℝ)|) =
          ∏ j : Fin K, psiC 1 (tup2B' gs j) := Finset.prod_congr rfl fun j _ => by
        rw [abs_mul, habs_mu _ (hsq_B j), one_mul, abs_of_nonneg (Nat.cast_nonneg _), psiC_eq_totient (hsq_B j)]
      have hpsi_g : (∏ i : Fin K, ((gs.1 i).totient : ℝ)) = ∏ i : Fin K, psiC 1 (gs.1 i) :=
        Finset.prod_congr rfl fun i _ => (psiC_eq_totient (hg' i).2.2.1).symm
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
          abs_of_nonneg (hy_nn _), abs_of_nonneg (hy_nn _),
          Finset.abs_prod, Finset.abs_prod, Finset.abs_prod,
          hmu_s, mul_one, hmu_A, hmu_B, hpsi_g]
      have hu_dvd_g : ∀ i : Fin K, uOf gs i ∣ gs.1 i := fun i => by
        dsimp only [uOf]
        have h := Finset.prod_dvd_prod_of_subset ((gs.1 i).primeFactors \ (S_ab ∪ bad2 gs)) (gs.1 i).primeFactors (fun p => p) Finset.sdiff_subset
        rwa [Nat.prod_primeFactors_of_squarefree (hg' i).2.2.1] at h
      have hu_pos : ∀ i : Fin K, 1 ≤ uOf gs i := fun i => Nat.pos_of_dvd_of_pos (hu_dvd_g i) (hg' i).1
      have hyA : y (tup2A' gs) ≤ y (uOf gs) := by
        have hdvd : ∀ i : Fin K, uOf gs i ∣ tup2A' gs i := fun i =>
          ((hu_dvd_g i).trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)
        have hmul : tup2A' gs = fun i => uOf gs i * (tup2A' gs i / uOf gs i) := by
          funext i; exact (Nat.mul_div_cancel' (hdvd i)).symm
        rw [hmul]; exact hy_dec (uOf gs) _ fun i => Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq_A i).ne_zero) (hdvd i)) (hu_pos i)
      have hyB : y (tup2B' gs) ≤ y (uOf gs) := by
        have hdvd : ∀ j : Fin K, uOf gs j ∣ tup2B' gs j := fun j =>
          ((hu_dvd_g j).trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)
        have hmul : tup2B' gs = fun j => uOf gs j * (tup2B' gs j / uOf gs j) := by
          funext j; exact (Nat.mul_div_cancel' (hdvd j)).symm
        rw [hmul]; exact hy_dec (uOf gs) _ fun j => Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (hsq_B j).ne_zero) (hdvd j)) (hu_pos j)
      have hre : (∏ i : Fin K, psiC 1 (gs.1 i)) * (y (tup2A' gs) / (∏ i : Fin K, psiC 1 (tup2A' gs i))) *
            (y (tup2B' gs) / (∏ j : Fin K, psiC 1 (tup2B' gs j))) =
          ((∏ i : Fin K, psiC 1 (gs.1 i)) /
            ((∏ i : Fin K, psiC 1 (tup2A' gs i)) * (∏ j : Fin K, psiC 1 (tup2B' gs j)))) *
          (y (tup2A' gs) * y (tup2B' gs)) := by ring
      rw [hre]
      have hrat_nn : 0 ≤ (∏ i : Fin K, psiC 1 (gs.1 i)) /
          ((∏ i : Fin K, psiC 1 (tup2A' gs i)) * (∏ j : Fin K, psiC 1 (tup2B' gs j))) := by
        have h1 : ∀ i, 0 ≤ psiC 1 (gs.1 i) := fun i => by rw [psiC_eq_totient (hg' i).2.2.1]; exact Nat.cast_nonneg _
        have h2 : ∀ i, 0 ≤ psiC 1 (tup2A' gs i) := fun i => by rw [psiC_eq_totient (hsq_A i)]; exact Nat.cast_nonneg _
        have h3 : ∀ j, 0 ≤ psiC 1 (tup2B' gs j) := fun j => by rw [psiC_eq_totient (hsq_B j)]; exact Nat.cast_nonneg _
        exact div_nonneg (Finset.prod_nonneg fun i _ => h1 i)
          (mul_nonneg (Finset.prod_nonneg fun i _ => h2 i) (Finset.prod_nonneg fun j _ => h3 j))
      exact mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul hyA hyB (hy_nn _) (hy_nn _)) hrat_nn
    refine (Finset.sum_le_sum hpt_abs).trans ?_
    have hG_dvd : ∀ g ∈ GBox, ∀ u : Fin K → ℕ, (∀ i : Fin K, u i ∣ g i) → u ∈ GBox := fun g hg u hu => by
      have hg' := mem_SqfTupleBox_iff.mp hg
      rw [mem_SqfTupleBox_iff]; intro i
      exact ⟨Nat.pos_of_dvd_of_pos (hu i) (hg' i).1, (Nat.le_of_dvd (hg' i).1 (hu i)).trans (hg' i).2.1,
        squarefree_of_dvd (hg' i).2.2.1 (hu i), (hg' i).2.2.2.coprime_dvd_left (hu i)⟩
    have hratio := tup2_ratio_sum_le hK hD10 hDK (c := 1) le_rfl (by norm_num)
      GBox Subset.rfl hG_dvd SBox Subset.rfl a b hab_sq hab_pf ha_pos hb_pos
      (fun u => (y u) ^ 2) (fun _ => sq_nonneg _)
    refine hratio.trans ?_
    have hDsqf_eq : (∑ u ∈ GBox.filter (fun u => Squarefree (∏ i : Fin K, u i)),
          (y u) ^ 2 / (∏ i : Fin K, psiC 1 (u i))) = D_sqf K R W y := by
      unfold D_sqf
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := mem_SqfTupleBox_iff.mp (mem_filter.mp hu).1
      congr 1; exact Finset.prod_congr rfl fun i _ => psiC_eq_totient (hu' i).2.2.1
    rw [hDsqf_eq]
    exact mul_le_mul_of_nonneg_left (D_sqf_yMaynard_le hB hR2) (mul_nonneg (by norm_num) hS_prod_nn)
  · have hQ0 : Q1Div K R W lam a b = 0 := by
      unfold Q1Div
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he => ?_
      have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd).1
      have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he).1
      have hneg : ¬ ((∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v))) := by
        rintro ⟨hab_d, _⟩
        apply hleR; intro i
        exact ⟨(Nat.le_of_dvd (hd' i).1 (hab_d i).1).trans (hd' i).2.1,
               (Nat.le_of_dvd (he' i).1 (hab_d i).2).trans (he' i).2.1⟩
      simp [hneg]
    rw [hQ0, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hS_prod_nn) (pow_nonneg hI_nn K)

end AkenoGap
