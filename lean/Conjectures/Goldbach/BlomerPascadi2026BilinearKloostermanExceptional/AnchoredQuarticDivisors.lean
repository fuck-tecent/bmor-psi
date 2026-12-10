import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuarticChineseRemainder
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuarticPairings
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.WeilStepanov

section

open scoped BigOperators

namespace BlomerPascadiResearch

private theorem root_factorization {F : Type*} [Field F] [DecidableEq F]
    (h : Fin 4 → F) (x : F) :
    (∏ a ∈ shiftRoots h, (x - a) ^ (Finset.univ.filter (fun i => - h i = a)).card) =
      ∏ i, (h i + x) := by
  classical
  have hm (i : Fin 4) (_ : i ∈ (Finset.univ : Finset (Fin 4))) : - h i ∈ shiftRoots h :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simpa [add_comm] using Finset.prod_fiberwise_of_maps_to' hm (fun a => x - a)

/-- A shift with a singleton fiber makes the quartic polynomial nondegenerate for Weil's bound. -/
theorem shiftSum_bound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (h : Fin 4 → ZMod p) (hn : ¬ paired h) :
    |(shiftSum h : ℝ)| ≤ ((shiftRoots h).card - 1 : ℝ) * Real.sqrt (p : ℝ) := by
  classical
  let χ : DirichletCharacter ℂ p :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    exact quadraticChar_ne_one (by rwa [ZMod.ringChar_zmod_n])
  let A := shiftRoots h
  let e (a : ZMod p) := (Finset.univ.filter (fun i => - h i = a)).card
  obtain ⟨i, hi⟩ := singleton_of_not_paired h hn
  have ha : - h i ∈ A := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hfilter : (Finset.univ.filter (fun j => - h j = - h i)) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_inj, Finset.mem_singleton]
    exact ⟨hi j, fun he => congrArg h he⟩
  have he : e (- h i) = 1 := by simp only [e, hfilter, Finset.card_singleton]
  have hnond : ¬ (∀ a ∈ A, orderOf χ ∣ e a) := by
    intro hall
    have hd := hall _ ha
    rw [he] at hd
    exact hχ (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))
  have hw := Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.weil_poly_char_sum
    (Fact.out : p.Prime) hχ ⟨_, ha⟩ e hnond
  have hc : (∑ x : ZMod p, χ (∏ a ∈ A, (x - a) ^ e a)) = (shiftSum h : ℂ) := by
    unfold shiftSum
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    have hf := root_factorization h x
    change (∏ a ∈ A, (x - a) ^ e a) = _ at hf
    rw [hf, map_prod]
    rfl
  rwa [hc, Complex.norm_intCast] at hw

theorem abs_quartic_generic {p : ℕ} [Fact p.Prime] [NeZero (2 : ZMod p)]
    (hp : p ≠ 2) (h : Fin 4 → ZMod p) (hn : ¬ paired h) :
    |quarticCorrelation h| ≤ 9 * (p : ℤ) + 2 := by
  have hc : (shiftRoots h).card ≤ 4 := by
    simpa [shiftRoots] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := fun i => - h i))
  have hcr : ((shiftRoots h).card : ℝ) ≤ 4 := by exact_mod_cast hc
  have hraw := shiftSum_bound hp h hn
  have hsmall : |(shiftSum h : ℝ)| ≤ 3 * Real.sqrt (p : ℝ) :=
    hraw.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  have hsquare : (shiftSum h : ℝ) ^ 2 ≤ 9 * p := by
    have hs := sq_le_sq' ((abs_le.mp hsmall).1) ((abs_le.mp hsmall).2)
    nlinarith [Real.sq_sqrt (show 0 ≤ (p : ℝ) by positivity)]
  have hsquareInt : shiftSum h ^ 2 ≤ 9 * (p : ℤ) := by exact_mod_cast hsquare
  rw [complete_quartic_eq_square, abs_le]
  constructor
  · nlinarith [sq_nonneg (shiftSum h), Nat.cast_nonneg (α := ℤ) p,
      Nat.cast_nonneg (α := ℤ) (shiftRoots h).card]
  · have hci : ((shiftRoots h).card : ℤ) ≤ 4 := by exact_mod_cast hc
    linarith

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

def pairedModulo (p : ℕ) (h : Fin 4 → ℤ) : Prop :=
  paired (fun i => (h i : ZMod p))

instance (p : ℕ) (h : Fin 4 → ℤ) : Decidable (pairedModulo p h) := by
  unfold pairedModulo
  infer_instance

def pairedFactor (q : ℕ) (h : Fin 4 → ℤ) : ℕ :=
  ∏ p ∈ q.primeFactors.filter (fun p => pairedModulo p h), p

private theorem prime_jacobi_bound {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : Fin 4 → ℤ) :
    |jacobiCorrelation p h| ≤ (10 : ℤ) * p * (if pairedModulo p h then (p : ℤ) else 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (2 : ZMod p) := ⟨by
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (lt_of_le_of_ne hp.two_le hp2.symm)
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz)⟩
  rw [jacobiCorrelation_prime]
  by_cases hpair : pairedModulo p h
  · rw [ite_eq_left hpair]
    have htriv := abs_quartic_le_card_sq (ZMod p) (fun i => (h i : ZMod p))
    rw [ZMod.card] at htriv
    nlinarith [sq_nonneg (p : ℤ)]
  · rw [ite_eq_right hpair, mul_one]
    have hs := abs_quartic_generic hp2 (fun i => (h i : ZMod p)) hpair
    have h₂ : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    linarith

/-- The exceptional primes are exactly those at which the four shifts can be paired.
Their product is retained explicitly for the subsequent average over shifts. -/
theorem squarefree_jacobi_correlation_bound (q : ℕ) (hq : Squarefree q) (hodd : ¬ 2 ∣ q)
    (h : Fin 4 → ℤ) :
    |jacobiCorrelation q h| ≤ (10 : ℤ) ^ q.primeFactors.card * q * pairedFactor q h := by
  classical
  rw [jacobiCorrelation_squarefree q hq, Finset.abs_prod]
  calc
    _ ≤ ∏ p ∈ q.primeFactors,
        ((10 : ℤ) * p * (if pairedModulo p h then (p : ℤ) else 1)) := by
      apply Finset.prod_le_prod₀ fun p _ => abs_nonneg _
      intro p hp
      exact prime_jacobi_bound (Nat.prime_of_mem_primeFactors hp)
        (fun he => hodd (he ▸ Nat.dvd_of_mem_primeFactors hp)) h
    _ = _ := by
      have hbase : (∏ p ∈ q.primeFactors, (p : ℤ)) = (q : ℤ) := by
        simpa only [Nat.cast_prod] using congrArg (fun n : ℕ => (n : ℤ))
          (Nat.prod_primeFactors_of_squarefree hq)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hbase]
      congr 1
      simp only [pairedFactor, Nat.cast_prod, Finset.prod_filter]
      exact Finset.prod_congr rfl fun p _ => by by_cases hpair : pairedModulo p h <;> simp [hpair]

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

theorem paired_has_partner {A : Type*} {h : Fin 4 → A} (hp : paired h) (i : Fin 4) :
    ∃ j, j ≠ i ∧ h j = h i := by
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨(![1, 0, 3, 2] : Fin 4 → Fin 4) i, ?_, ?_⟩ <;> fin_cases i <;> simp_all
  · refine ⟨(![2, 3, 0, 1] : Fin 4 → Fin 4) i, ?_, ?_⟩ <;> fin_cases i <;> simp_all
  · refine ⟨(![3, 2, 1, 0] : Fin 4 → Fin 4) i, ?_, ?_⟩ <;> fin_cases i <;> simp_all

theorem product_of_prime_divisors {K : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ∣ K) : (∏ p ∈ s, p) ∣ K := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    obtain ⟨ha, hd⟩ := hs a (Finset.mem_insert_self _ _)
    have ht (p : ℕ) (hp : p ∈ t) := hs p (Finset.mem_insert_of_mem hp)
    have hcp : a.Coprime (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha (ht p hp).1).mpr (fun e => hat (e ▸ hp))
    rw [Finset.prod_insert hat]
    exact hcp.mul_dvd_of_dvd_of_dvd hd (ih ht)

/-- Every paired prime divides some difference from any specified anchor. -/
theorem pairedFactor_dvd_anchor (q : ℕ) (h : Fin 4 → ℤ) (i : Fin 4) :
    pairedFactor q h ∣ ∏ j ∈ Finset.univ.erase i, q.gcd (h i - h j).natAbs := by
  classical
  apply product_of_prime_divisors
  intro p hp
  obtain ⟨hf, hpairs⟩ := Finset.mem_filter.mp hp
  refine ⟨Nat.prime_of_mem_primeFactors hf, ?_⟩
  obtain ⟨j, hji, he⟩ := paired_has_partner (h := fun j => (h j : ZMod p)) hpairs i
  have hd : (p : ℤ) ∣ h i - h j := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact dvd_trans (Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hf) (Int.natCast_dvd.mp hd))
    (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))

theorem pairedFactor_le_anchor (q : ℕ) (hq : 0 < q) (h : Fin 4 → ℤ) (i : Fin 4) :
    pairedFactor q h ≤ ∏ j ∈ Finset.univ.erase i, q.gcd (h i - h j).natAbs :=
  Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ hq)
    (pairedFactor_dvd_anchor q h i)

private theorem multiples_in_Icc (d D : ℕ) (hd : 0 < d) :
    (Finset.Icc 1 D).filter (fun k => d ∣ k) =
      (Finset.Icc 1 (D / d)).image (fun k => k * d) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hk1, hkD⟩, ⟨x, rfl⟩⟩
    exact ⟨x, ⟨Nat.pos_of_mul_pos_left hk1, (Nat.le_div_iff_mul_le hd).mpr (by simpa [mul_comm] using hkD)⟩,
      Nat.mul_comm _ _⟩
  · rintro ⟨x, ⟨hx1, hxD⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hx1 hd, (Nat.le_div_iff_mul_le hd).mp hxD⟩, dvd_mul_left _ _⟩

/-- The zero difference is excluded. This avoids an additive term proportional to q. -/
theorem positive_difference_gcd_sum (q D : ℕ) (hq : 0 < q) :
    (∑ k ∈ Finset.Icc 1 D, q.gcd k) ≤ q.divisors.card * D := by
  classical
  have point (k : ℕ) : q.gcd k ≤ ∑ d ∈ q.divisors, if d ∣ k then d else 0 := by
    have hg : q.gcd k ∈ q.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hq.ne'⟩
    simpa only [ite_eq_left (Nat.gcd_dvd_right q k)] using
      (Finset.single_le_sum (f := fun d => if d ∣ k then d else 0) (fun _ _ => Nat.zero_le _) hg)
  have column (d : ℕ) (hd : d ∈ q.divisors) :
      (∑ k ∈ Finset.Icc 1 D, if d ∣ k then d else 0) ≤ D := by
    have hd0 := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, multiples_in_Icc d D hd0, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.Icc 1 (D / d)).image (fun k => k * d)).card ≤ D / d :=
      (Finset.card_image_le).trans (by simp)
    exact (Nat.mul_le_mul_right d hcard).trans (Nat.div_mul_le_self _ _)
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 D, ∑ d ∈ q.divisors, if d ∣ k then d else 0 :=
      Finset.sum_le_sum fun k _ => point k
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _d ∈ q.divisors, D := Finset.sum_le_sum column
    _ = _ := by simp

end BlomerPascadiResearch

end
