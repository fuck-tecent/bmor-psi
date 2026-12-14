import Mathlib

/- The pole and dominated-convergence argument below adapts the proof in
   Conjectures.Goldbach.TaoTeravainen2018OddOrderLogAveragedChowla.ProofDilationComparison
   (OddLogChowla.reciprocal_primes_in_class_diverge, Tau Ceti contributors),
   using ordinary natural-number indices throughout. -/
noncomputable section
open Filter Finset ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology
namespace Five.Aux

variable {q : ℕ}

private def reciprocalInClass (a : ZMod q) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ZMod q) = a then 1/(n : ℝ) else 0

private def nonprimeWeight (a : ZMod q) (n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n)/(n : ℝ)

private theorem dominated_residue {a : ZMod q} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (n : ℕ) :
    ‖t * (residueClass a n / (n : ℝ)^(1+t))‖ ≤ reciprocalInClass a n + nonprimeWeight a n := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (div_nonneg (residueClass_nonneg a n)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)))]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [reciprocalInClass, nonprimeWeight]
  have hR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hR₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hp : n.Prime
  · by_cases ha : (n : ZMod q) = a
    · simp only [reciprocalInClass, nonprimeWeight, hp, ha, and_self, ↓reduceIte, zero_div, add_zero]
      have hv : residueClass a n = Real.log n := by
        simp [residueClass, ha, vonMangoldt_apply_prime hp]
      have hpow := (le_div_iff₀ ht).mp (Real.log_le_rpow_div hR.le ht)
      have hfrac : t*Real.log n/(n : ℝ)^t ≤ 1 :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hR t)).mpr (by linarith only [hpow])
      calc
        _ = (t*Real.log n/(n : ℝ)^t)/(n : ℝ) := by
          rw [hv, Real.rpow_add hR, Real.rpow_one]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hfrac hR.le
    · simp [reciprocalInClass, nonprimeWeight, residueClass, hp, ha]
  · simp only [reciprocalInClass, nonprimeWeight, hp, false_and, ↓reduceIte, zero_add]
    calc
      _ ≤ 1 * (residueClass a n / (n : ℝ)^(1+t)) :=
        mul_le_mul_of_nonneg_right ht' (div_nonneg (residueClass_nonneg a n) (Real.rpow_nonneg hR.le _))
      _ ≤ _ := by
        rw [one_mul]
        apply div_le_div_of_nonneg_left (residueClass_nonneg a n) hR
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR₁ (show 1 ≤ 1+t by linarith)

private theorem reciprocal_diverges [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (reciprocalInClass a) := by
  intro hnat
  let f (t : ℝ) (n : ℕ) := t * (residueClass a n / (n : ℝ)^(1+t))
  have hpoint (n : ℕ) : Tendsto (f · n) (𝓝[>] 0) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [f]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hc : ContinuousAt (f · n) 0 := by dsimp [f]; fun_prop (disch := positivity)
    simpa [f] using (hc.continuousWithinAt (s := Set.Ioi 0)).tendsto
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
  have hdom := tendsto_tsum_of_dominated_convergence
    (hnat.add (summable_residueClass_non_primes_div a)) hpoint
    (hsmall.mono fun t ht n => dominated_residue (a := a) ht.1 ht.2 n)
  have hzero : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by simpa using hdom
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have hlow : ∀ᶠ t : ℝ in 𝓝[>] 0, (q.totient : ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [hsmall] with t ht
    have hi := hC (x := 1+t) (show 1+t ∈ Set.Ioc 1 2 by constructor <;> linarith [ht.1,ht.2])
    rw [add_sub_cancel_left] at hi
    have hm := mul_le_mul_of_nonneg_left hi ht.1.le
    have he : t*((q.totient : ℝ)⁻¹/t-C) = (q.totient : ℝ)⁻¹ - t*C := by
      rw [mul_sub, mul_div_cancel₀ _ ht.1.ne']
    rwa [he, ← tsum_mul_left] at hm
  have hleft : Tendsto (fun t : ℝ => (q.totient : ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient : ℝ)⁻¹) := by
    simpa using (tendsto_const_nhds (x := (q.totient : ℝ)⁻¹)).sub
      ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul_const C)
  have habs := le_of_tendsto_of_tendsto hleft hzero hlow
  exact (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero : (0 : ℝ) < q.totient)).not_ge habs

private theorem prime_selection [NeZero q] (a : ZMod q) (ha : IsUnit a) (P : ℕ)
    (K : ℝ) (hK : 0 < K) :
    ∃ S : Finset ℕ, K ≤ (∑ p ∈ S, 1 / (p:ℝ)) ∧ (∑ p ∈ S, 1 / (p:ℝ)) ≤ K + 1 ∧
      ∀ p ∈ S, p.Prime ∧ P < p ∧ (p : ZMod q) = a := by
  let good := fun p : ℕ => p.Prime ∧ P < p ∧ (p : ZMod q) = a
  let f := fun p : ℕ => if good p then 1 / (p : ℝ) else 0
  have hsum : ¬ Summable f := by
    intro h
    apply reciprocal_diverges a ha
    apply h.congr_atTop
    filter_upwards [eventually_gt_atTop P] with p hp
    simp [f, good, hp, reciprocalInClass]
  have hnonneg : ∀ p, 0 ≤ f p := by
    intro p
    dsimp [f]
    split <;> positivity
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp hsum
  have hex := (h.eventually (eventually_ge_atTop K)).exists
  change ∃ n : ℕ, K ≤ ∑ p ∈ range n, f p at hex
  have hl := Nat.find_spec hex
  have hu : (∑ p ∈ range (Nat.find hex), f p) ≤ K + 1 := by
    cases he : Nat.find hex with
    | zero => simpa using (show (0:ℝ) ≤ K + 1 by positivity)
    | succ n =>
      have hlt : (∑ p ∈ range n, f p) < K :=
        lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
      have hle : f n ≤ 1 := by
        dsimp [f]
        split
        next hn =>
          have hpos : 1 ≤ (n : ℝ) := by exact_mod_cast hn.1.one_le
          exact div_le_self zero_le_one hpos
        exact zero_le_one
      rw [sum_range_succ]
      exact add_le_add hlt.le hle
  exact ⟨(range (Nat.find hex)).filter good, by rw [sum_filter]; exact hl,
    by rw [sum_filter]; exact hu, fun _ hp => (mem_filter.mp hp).2⟩

private theorem half_data {p d : ℕ} (hp : p.Prime) (ha : (p : ZMod (8 * d)) = -1) :
    p % 8 = 7 ∧ 0 < (p-1)/2 ∧ ((p-1)/2).Coprime d ∧ Odd ((p-1)/2) ∧
      orderOf (2 : ZMod p) ∣ (p-1)/2 := by
  have hd : 8 * d ∣ p + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ha, neg_add_cancel]
  have h8 : 8 ∣ p + 1 := (dvd_mul_right _ _).trans hd
  have h7 : p % 8 = 7 := by omega
  have h2 : 2 * d ∣ 2 * ((p-1)/2 + 1) := by
    rw [show 2 * ((p-1)/2 + 1) = p+1 by omega]
    exact (show 2 * d ∣ 8 * d from ⟨4, by ring⟩).trans hd
  have hcop : ((p-1)/2).Coprime d :=
    Nat.Coprime.of_dvd_right (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2)
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))
  refine ⟨h7, by omega, hcop, Nat.odd_iff.mpr (by omega), ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr h7)
  have hn : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hz0 : z ≠ 0 := by
    intro he
    exact hn (by rw [hz, he, zero_mul])
  apply orderOf_dvd_of_pow_eq_one
  rw [hz, ← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hz0

/-- A large reciprocal mass of primes with a common power-of-two period
coprime to a prescribed period. -/
theorem aux_prime_set (P d : ℕ) (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∃ (S : Finset ℕ) (D : ℕ), 0 < D ∧ D.Coprime d ∧ K ≤ (∑ p ∈ S, 1/(p:ℝ)) ∧
      (∑ p ∈ S, 1/(p:ℝ)) ≤ K+1 ∧
      ∀ p ∈ S, p.Prime ∧ P < p ∧ p % 8 = 7 ∧ Odd (orderOf (2 : ZMod p)) ∧
        orderOf (2 : ZMod p) ∣ D ∧ 2^D ≡ 1 [MOD p] := by
  have : NeZero (8 * d) := ⟨by positivity⟩
  obtain ⟨S, h1, h2, hs⟩ := prime_selection (-1 : ZMod (8*d)) isUnit_one.neg P K hK
  let D := ∏ p ∈ S, (p-1)/2
  have hf := fun p hp => half_data (hs p hp).1 (hs p hp).2.2
  refine ⟨S, D, Finset.prod_pos (fun p hp => (hf p hp).2.1),
    Nat.coprime_prod_left_iff.mpr (fun p hp => (hf p hp).2.2.1), h1, h2, ?_⟩
  intro p hp
  obtain ⟨h7, _, _, ho, hh⟩ := hf p hp
  have hv : orderOf (2 : ZMod p) ∣ D := hh.trans (Finset.dvd_prod_of_mem _ hp)
  refine ⟨(hs p hp).1, (hs p hp).2.1, h7, ho.of_dvd_nat hh, hv, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact orderOf_dvd_iff_pow_eq_one.mp hv

private theorem factor_bound {p : ℕ} (hp : p.Prime) :
    Real.exp (1/(p:ℝ)) ≤ (1-1/(p:ℝ))⁻¹ ∧
    (1-1/(p:ℝ))⁻¹ ≤ Real.exp (2*(1/(p:ℝ))) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < (p:ℝ) := by linarith
  let x := 1 / (p:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hhalf : x ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) h2)
  have hxp : 0 < 1-x := by linarith
  constructor
  · have h : 1-x ≤ (Real.exp x)⁻¹ := by
      rw [← Real.exp_neg, sub_eq_neg_add]
      exact Real.add_one_le_exp _
    simpa [x] using (one_div_le_one_div_of_le hxp h)
  · apply le_trans _ (Real.add_one_le_exp (2*x))
    rw [inv_le_iff_one_le_mul₀ hxp]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hhalf)]

theorem aux_product {S : Finset ℕ} {P D : ℕ} {K : ℝ}
    (h1 : K ≤ (∑ p ∈ S, 1/(p:ℝ))) (h2 : (∑ p ∈ S, 1/(p:ℝ)) ≤ K+1)
    (hs : ∀ p ∈ S, p.Prime ∧ P < p ∧ p % 8 = 7 ∧ Odd (orderOf (2 : ZMod p)) ∧
      orderOf (2 : ZMod p) ∣ D ∧ 2^D ≡ 1 [MOD p]) :
    let B := ∏ p ∈ S, p
    0 < B ∧ Odd B ∧ Squarefree B ∧ 2^D ≡ 1 [MOD B] ∧ (∀ p : ℕ, p.Prime → p ∣ B → P < p) ∧
    Real.exp K ≤ (B:ℝ)/B.totient ∧ (B:ℝ)/B.totient ≤ Real.exp (2*(K+1)) ∧
    (B:ℝ)/B.totient = ∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹ := by
  let B := ∏ p ∈ S, p
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hs p hp).1
  have hB : 0 < B := Finset.prod_pos (fun p hp => (hprime p hp).pos)
  have hfac : B.primeFactors = S := Nat.primeFactors_prod hprime
  have ht : (B.totient:ℝ) = B * ∏ p ∈ S, (1 - 1/(p:ℝ)) := by
    have htq := congrArg (fun z : ℚ => (z : ℝ)) (Nat.totient_eq_mul_prod_factors B)
    simpa [hfac, one_div] using htq
  have eq : (B:ℝ)/B.totient = ∏ p ∈ S, (1 - 1/(p:ℝ))⁻¹ := by
    rw [ht, Finset.prod_inv_distrib, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (B:ℝ) ≠ 0), one_mul]
  refine ⟨hB, ?_, ?_, ?_, ?_, ?_, ?_, eq⟩
  · refine Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr (fun p hp => ?_))
    have h := (hs p hp).2.2.1
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  · simpa only [hfac] using Nat.squarefree_prod_primeFactors B
  · have hd : 1 ≤ 2^D := Nat.succ_le_of_lt (by positivity)
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' hd).mpr
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq h =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr h)) ?_
    exact fun p hp => (Nat.modEq_iff_dvd' hd).mp (hs p hp).2.2.2.2.2.symm
  · intro p hp hd
    have hp' := Nat.mem_primeFactors.mpr ⟨hp, hd, hB.ne'⟩
    rw [hfac] at hp'
    exact (hs p hp').2.1
  · apply (Real.exp_le_exp.mpr h1).trans
    rw [Real.exp_sum, eq]
    exact Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
      (fun p hp => (factor_bound (hprime p hp)).1)
  · apply le_trans _ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)))
    rw [Finset.mul_sum, Real.exp_sum, eq]
    exact Finset.prod_le_prod₀ (fun p hp =>
      (Real.exp_pos _).le.trans (factor_bound (hprime p hp)).1)
      (fun p hp => (factor_bound (hprime p hp)).2)

end Five.Aux
