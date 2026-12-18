import Conjectures.Erdos.P1057.Part018

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_interval_count_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) (A B : ℕ) {z : ℝ} {h : ℕ},
      1 < z → A ≤ B → 1 ≤ h → Even h →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      |(((Ioc A B).filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card : ℝ) -
          ((B : ℝ) - A) * (∏ p ∈ P, (1 - 1 / (p : ℝ)))| ≤
        ((B : ℝ) - A) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) * K * Real.exp (-(h : ℝ)) +
          z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hsieve⟩ := exists_reciprocal_prime_sieve_events
  refine ⟨K, hK, ?_⟩
  intro P A B z h hz hAB hh heven hP hPz
  have hX : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hcount := hsieve P (Ioc A B) (fun _ => 1) (fun n p => p ∣ n)
    (intervalDivisibilityRemainder A B) hz hX hh heven hP hPz (by intros; norm_num)
    (fun S hS => interval_prime_intersection_moment P hP A B S (mem_powerset.mp hS))
  have hrem := interval_divisibility_remainder_sum_le P hP A B hAB
    (z^(4 * (h : ℝ) + 2)) (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
  have hresult := hcount.trans (add_le_add le_rfl hrem)
  simpa only [sum_const, nsmul_eq_mul, mul_one] using hresult
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def natSieveCoefficient (P : Finset ℕ) (D : ℝ)
    (a : Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∈ blockSieveModuli P D then a d.primeFactors else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_modulus_primeFactors_subset (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D : ℝ) {d : ℕ} (hd : d ∈ blockSieveModuli P D) :
    d.primeFactors ⊆ P := by
  have hm := block_sieve_modulus_properties P hP D hd
  have hp0 : (∏ p ∈ P, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  simpa only [Nat.primeFactors_prod hP] using Nat.primeFactors_mono hm.2.2.2 hp0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_coefficient_abs_le_one (P : Finset ℕ) (D : ℝ)
    (a : Finset ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime)
    (ha : ∀ S ∈ P.powerset, |a S| ≤ 1) (d : ℕ) :
    |natSieveCoefficient P D a d| ≤ 1 := by
  unfold natSieveCoefficient
  split_ifs with hd
  · exact ha _ (mem_powerset.mpr (block_sieve_modulus_primeFactors_subset P hP D hd))
  · norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_coefficient_support (P : Finset ℕ) (D : ℝ)
    (a : Finset ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime) {d : ℕ}
    (hd : natSieveCoefficient P D a d ≠ 0) :
    0 < d ∧ (d : ℝ) ≤ D ∧ Squarefree d ∧ d ∣ ∏ p ∈ P, p := by
  have hm : d ∈ blockSieveModuli P D := by
    by_contra hm
    exact hd (by simp [natSieveCoefficient, hm])
  exact block_sieve_modulus_properties P hP D hm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_moduli_eq_subset_products (P : Finset ℕ) (D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) :
    blockSieveModuli P D =
      (P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)).image
        (fun S => ∏ p ∈ S, p) := by
  ext d
  constructor
  · intro hd
    have hm := block_sieve_modulus_properties P hP D hd
    have heq := Nat.prod_primeFactors_of_squarefree hm.2.2.1
    refine mem_image.mpr ⟨d.primeFactors, mem_filter.mpr ⟨?_, ?_⟩, heq⟩
    · exact mem_powerset.mpr (block_sieve_modulus_primeFactors_subset P hP D hd)
    · simpa only [heq] using hm.2.1
  · intro hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    obtain ⟨hS, hD⟩ := mem_filter.mp hS
    have hSP : S ⊆ P := mem_powerset.mp hS
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨?_, Nat.le_floor hD⟩, ?_⟩
    · exact prod_pos (fun p hp => (hP p (hSP hp)).pos)
    · exact prod_dvd_prod_of_subset S P (fun p => p) hSP
section
variable
  (P : Finset ℕ)
  (D : ℝ)
  (a : Finset ℕ → ℝ)
  (hP : ∀ p ∈ P, p.Prime)
include P D a hP
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_coefficient_sum
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
    (F : ℕ → ℝ) :
    (∑ S ∈ P.powerset, a S * F (∏ p ∈ S, p)) =
      ∑ d ∈ blockSieveModuli P D, natSieveCoefficient P D a d * F d := by
  let L := P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
  have hLP : L ⊆ P.powerset := filter_subset _ _
  have himage : blockSieveModuli P D = L.image (fun S => ∏ p ∈ S, p) :=
    block_sieve_moduli_eq_subset_products P D hP
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) L := by
    intro S hS T hT heq
    have hs : (∏ p ∈ S, p).primeFactors = S :=
      Nat.primeFactors_prod (fun p hp => hP p ((mem_powerset.mp (hLP hS)) hp))
    have ht : (∏ p ∈ T, p).primeFactors = T :=
      Nat.primeFactors_prod (fun p hp => hP p ((mem_powerset.mp (hLP hT)) hp))
    rw [← hs, ← ht]
    exact congrArg Nat.primeFactors heq
  have hcoef : ∀ S ∈ L, natSieveCoefficient P D a (∏ p ∈ S, p) = a S := by
    intro S hS
    have hm : (∏ p ∈ S, p) ∈ blockSieveModuli P D := by
      rw [himage]
      exact mem_image.mpr ⟨S, hS, rfl⟩
    have hpf : (∏ p ∈ S, p).primeFactors = S :=
      Nat.primeFactors_prod (fun p hp => hP p ((mem_powerset.mp (hLP hS)) hp))
    simp only [natSieveCoefficient, if_pos hm, hpf]
  symm
  calc
    _ = ∑ S ∈ L, natSieveCoefficient P D a (∏ p ∈ S, p) * F (∏ p ∈ S, p) := by
      rw [himage, sum_image hinj]
    _ = ∑ S ∈ L, a S * F (∏ p ∈ S, p) :=
      sum_congr rfl (fun S hS => by rw [hcoef S hS])
    _ = _ := by
      apply sum_subset hLP
      intro S hS hn
      have hz : a S = 0 := by
        by_contra hz
        exact hn (mem_filter.mpr ⟨hS, hlevel S hS hz⟩)
      rw [hz, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_coefficient_harmonic_bound
    (ha : ∀ S ∈ P.powerset, |a S| ≤ 1)
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D) :
    (∑ d ∈ blockSieveModuli P D, |natSieveCoefficient P D a d| / (d : ℝ)) ≤
      ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  have hlevel' : ∀ S ∈ P.powerset, |a S| ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D := by
    intro S hS hz
    exact hlevel S hS (abs_ne_zero.mp hz)
  calc
    _ = ∑ d ∈ blockSieveModuli P D,
        natSieveCoefficient P D (fun S => |a S|) d * (1 / (d : ℝ)) := by
      apply sum_congr rfl
      intro d hd
      simp only [natSieveCoefficient, if_pos hd]
      ring
    _ = ∑ S ∈ P.powerset, |a S| * (1 / ((∏ p ∈ S, p : ℕ) : ℝ)) :=
      (nat_sieve_coefficient_sum P D (fun S => |a S|) hP hlevel' (fun d => 1 / (d : ℝ))).symm
    _ ≤ ∑ S ∈ P.powerset, 1 / ((∏ p ∈ S, p : ℕ) : ℝ) := by
      apply sum_le_sum
      intro S hS
      exact mul_le_of_le_one_left (by positivity) (ha S hS)
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, 1 / (p : ℝ) := by
      apply sum_congr rfl
      intro S _
      simp only [Nat.cast_prod, one_div, prod_inv_distrib]
    _ = _ := (prod_one_add P).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_polynomial_eq_divisor_sum
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
    (n : ℕ) :
    subsetPolynomial P a (fun p => if p ∣ n then 1 else 0) =
      ∑ d ∈ blockSieveModuli P D, if d ∣ n then natSieveCoefficient P D a d else 0 := by
  calc
    _ = ∑ S ∈ P.powerset, a S * (if (∏ p ∈ S, p) ∣ n then 1 else 0) := by
      apply sum_congr rfl
      intro S hS
      rw [finite_bad_event_indicator_product]
      simp only [prime_subset_product_dvd_iff S
        (fun p hp => hP p ((mem_powerset.mp hS) hp)) n]
    _ = ∑ d ∈ blockSieveModuli P D,
        natSieveCoefficient P D a d * (if d ∣ n then 1 else 0) :=
      nat_sieve_coefficient_sum P D a hP hlevel (fun d => if d ∣ n then 1 else 0)
    _ = _ := by
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sieve_polynomial_eq_sum_divisors
    (hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
    {n : ℕ} (hn : n ≠ 0) :
    subsetPolynomial P a (fun p => if p ∣ n then 1 else 0) =
      ∑ d ∈ n.divisors, natSieveCoefficient P D a d := by
  rw [nat_sieve_polynomial_eq_divisor_sum P D a hP hlevel n, ← sum_filter]
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
  · intro d hd hnot
    have hm : d ∉ blockSieveModuli P D := by
      intro hm
      exact hnot (mem_filter.mpr ⟨hm, Nat.dvd_of_mem_divisors hd⟩)
    simp only [natSieveCoefficient, if_neg hm]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughBlockUpper (J : Finset ℕ) (B : ℕ → Finset ℕ) (h n : ℕ) : ℝ :=
  blockSieveUpper J B (fun p => if p ∣ n then 1 else 0) (fun j => (j + 1) * h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_block_sieve_overcount (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (A B : ℕ) {z C : ℝ} {h : ℕ} (hz : 1 < z) (hC : 0 ≤ C)
    (hAB : A ≤ B) (hh : 1 ≤ h) (heven : Even h)
    (hdisj : (J : Set ℕ).PairwiseDisjoint P)
    (hprime : ∀ j ∈ J, ∀ p ∈ P j, p.Prime)
    (hsize : ∀ j ∈ J, ∀ p ∈ P j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j)
    (hsum : ∀ j ∈ J, (∑ p ∈ P j, 1 / (p : ℝ)) ≤ C) :
    let M := (∑ n ∈ Ioc A B, roughBlockUpper J P h n) -
      (((Ioc A B).filter (fun n => ∀ p ∈ J.biUnion P, ¬p ∣ n)).card : ℝ)
    0 ≤ M ∧ M ≤ ((B : ℝ) - A) * blockSieveModelErrorConstant C (1/2) *
      Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  have hX : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hP : ∀ p ∈ J.biUnion P, p.Prime := by
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    exact hprime j hj p hp
  have hg : ∀ j ∈ J, ∀ p ∈ P j, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 - (1/2 : ℝ) := by
    intro j hj p hp
    have hp2 : (2 : ℝ) ≤ p := Nat.cast_le.mpr (hprime j hj p hp).two_le
    refine ⟨by positivity, ?_⟩
    have hd := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at hd ⊢
    exact hd
  have hresult := finite_block_sieve_event_overcount J P (Ioc A B) (fun _ => 1)
    (fun n p => p ∣ n) (fun p => 1 / (p : ℝ)) (intervalDivisibilityRemainder A B)
    hz.le hX hC (by norm_num) hh heven hdisj hprime hsize (by intros; norm_num) hg hsum
    (fun S hS => interval_prime_intersection_moment (J.biUnion P) hP A B S (mem_powerset.mp hS))
  dsimp only at hresult ⊢
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at hresult
  have hproduct : (∏ p ∈ J.biUnion P, (1 - 1 / (p : ℝ))) ≤ 1 := by
    apply prod_le_one₀
    · intro p hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hP p hp).one_lt.le
      apply sub_nonneg.mpr
      simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1
    · intro p _
      exact sub_le_self 1 (by positivity)
  have hmain : ((B : ℝ) - A) * (∏ p ∈ J.biUnion P, (1 - 1 / (p : ℝ))) *
      blockSieveModelErrorConstant C (1/2) * Real.exp (-(h : ℝ)) ≤
      ((B : ℝ) - A) * blockSieveModelErrorConstant C (1/2) * Real.exp (-(h : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (block_sieve_model_error_constant_pos C (1/2)).le
    exact mul_le_of_le_one_right hX hproduct
  have hrem := interval_divisibility_remainder_sum_le (J.biUnion P) hP A B hAB
    (z^(4 * (h : ℝ) + 2)) (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
  exact ⟨hresult.1, hresult.2.trans (add_le_add hmain hrem)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_interval_sieve_blocks :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) {z : ℝ}, 1 < z →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      ∃ (J : Finset ℕ) (B : ℕ → Finset ℕ), J.biUnion B = P ∧
        (J : Set ℕ).PairwiseDisjoint B ∧
        (∀ j ∈ J, ∀ p ∈ B j, Real.log (p : ℝ) ≤ Real.log z / (2 : ℝ)^j) ∧
        ∀ h : ℕ, 1 ≤ h → Even h →
          (∀ n : ℕ, 0 ≤ roughBlockUpper J B h n ∧
            (if ∀ p ∈ P, ¬p ∣ n then (1 : ℝ) else 0) ≤ roughBlockUpper J B h n) ∧
          (∀ a b : ℕ, a ≤ b →
            let M := (∑ n ∈ Ioc a b, roughBlockUpper J B h n) -
              (((Ioc a b).filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card : ℝ)
            0 ≤ M ∧ M ≤ ((b : ℝ) - a) * K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2)) := by
  obtain ⟨C, hC, hshell⟩ := exists_finite_prime_reciprocal_shell_bound
  refine ⟨blockSieveModelErrorConstant C (1/2), block_sieve_model_error_constant_pos C (1/2), ?_⟩
  intro P z hz hP hPz
  obtain ⟨J, B, hunion, hdisj, hsub, hband⟩ := exists_dyadic_sieve_blocks_log P hP hPz
  refine ⟨J, B, hunion, hdisj, fun j hj p hp => (hband j hj p hp).2, ?_⟩
  intro h hh heven
  constructor
  · intro n
    have hw : ∀ j ∈ J, ∀ p ∈ B j, 0 ≤ (if p ∣ n then (1 : ℝ) else 0) ∧
        (if p ∣ n then (1 : ℝ) else 0) ≤ 1 := by
      intros
      split_ifs <;> norm_num
    have hc : ∀ j ∈ J, Even ((j + 1) * h) := fun j _ => heven.mul_left (j + 1)
    refine ⟨block_sieve_upper_nonneg J B _ _ hw hc, ?_⟩
    have hs := (block_sieve_sandwich J B _ _ hw hc).2
    rw [← prod_biUnion hdisj, hunion, finite_bad_event_avoidance_product] at hs
    exact hs
  · intro a b hab
    have hm := interval_block_sieve_overcount J B a b hz hC hab hh heven hdisj
      (fun j _ p hp => hP p (hsub j hp)) (fun j hj p hp => (hband j hj p hp).2) (by
        intro j hj
        exact dyadic_sieve_block_mass P (B j) (fun p => 1 / (p : ℝ)) hz j hP
          (by intros; positivity) (hsub j) (fun p hp => (hband j hj p hp).1)
          (fun p hp => (hband j hj p hp).2) (hshell P hP))
    simpa only [hunion] using hm
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_character_reproduction (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      ∀ (t : BoundedPrimitiveCharacter Q) (y : ∀ j, P j),
      upperLogCell h (Real.log (∏ j, (y j).val : ℕ)) ∈ kept →
        ‖(∑ x, (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
            primeProductIdealKernel P V Q h kept x y *
            boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t))) -
          boundedPrimitiveValue t ((∏ j, (y j).val : ℕ) : ZMod (boundedPrimitiveModulus t))‖ ≤
        (Q * Q : ℕ) * (((C / V i) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) := by
  obtain ⟨C, hC, hbnd⟩ := prime_family_log_cell_gram hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept t y hy
  let ψ : BoundedPrimitiveCharacter Q → (∀ j, P j) → ℂ := fun s x =>
    star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s)))
  let δ := (C / V i) * a ^ (-(1 : ℝ) / 32) * (1 + Real.log (Q * Q : ℕ) / Real.log a)
  have hVi := hV i
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ δ := by
    have := Real.log_nonneg hQ1
    dsimp only [δ]
    positivity
  have hunit : ∀ s x, finiteProductWeight (physicalLabelLaw (P := P) V) x ≠ 0 → ‖ψ s x‖ = 1 := by
    intro s x _
    rw [show ψ s x = star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s))) from rfl, norm_star]
    exact prime_tuple_character_norm_one P (boundedPrimitiveValue s)
      (fun j p hj => prime_above_modulus_coprime (hp j p hj).1
        (bounded_primitive_modulus_pos s) (bounded_primitive_modulus_le s) (hp j p hj).2) x
  have hraw : ∀ d ∈ kept, ∀ s u, s ≠ u →
      ‖∑ x : (∀ j, P j), if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
        (finiteProductWeight (physicalLabelLaw V) x : ℂ) * (starRingEnd ℂ) (ψ s x) * ψ u x else 0‖ ≤ δ := by
    intro d _ s u hsu
    simpa only [ψ, starRingEnd_apply, star_star] using
      hbnd Q hQ P V i hV (fun j p hj => (hp j p hj).1.pos) hmass a b hPi ha hb h hh d s u hsu
  have hrec := finite_cell_character_reproduction
    (finiteProductWeight (physicalLabelLaw (P := P) V))
    (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) kept ψ hunit hδ hξ hkept hraw t y hy
    (fun s => by
      dsimp only [ψ]
      rw [norm_star]
      exact (boundedPrimitiveValue s).norm_le_one _)
  have hc : ((Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast (Nat.sub_le (Fintype.card (BoundedPrimitiveCharacter Q)) 1).trans
      (bounded_primitive_character_card_le Q)
  have hout := hrec.trans (mul_le_mul_of_nonneg_right hc (div_nonneg hδ hξ.le))
  simpa only [primeProductIdealKernel, ψ, starRingEnd_apply, star_star, δ] using hout
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeProductRetainedCells {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (h ξ : ℝ) : Finset ℤ :=
  finiteRetainedCells (finiteProductWeight (physicalLabelLaw (P := P) V))
    (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_retained_cell_mass {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (h ξ : ℝ) {d : ℤ}
    (hd : d ∈ primeProductRetainedCells P V h ξ) :
    ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d :=
  finite_retained_cell_mass _ _ _ hd
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_interval_squarefree_prime_support (N : ℕ) :
    ∀ d ∈ (Icc 1 N).filter Squarefree,
      d.primeFactors ⊆ (Icc 1 N).filter Nat.Prime := by
  intro d hd p hp
  have hpri := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpri.one_le,
    (Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (mem_filter.mp hd).1).2⟩, hpri⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_interval_noncoprime_mass (N n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ ¬ Nat.Coprime d n),
      1 / (Nat.totient d : ℝ)) ≤
      (∑ p ∈ n.primeFactors.filter (fun p => p ≤ N), 1 / ((p : ℝ) - 1)) *
        ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 + 1 / ((p : ℝ) - 1)) := by
  have hprime : ∀ p ∈ (Icc 1 N).filter Nat.Prime, p.Prime :=
    fun p hp => (mem_filter.mp hp).2
  have hf : ((Icc 1 N).filter Nat.Prime).filter (fun p => p ∣ n) =
      n.primeFactors.filter (fun p => p ≤ N) := by
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primeFactors, hn, ne_eq, not_false_eq_true,
      and_true]
    constructor
    · rintro ⟨⟨⟨_, hpN⟩, hp⟩, hpn⟩
      exact ⟨⟨hp, hpn⟩, hpN⟩
    · rintro ⟨⟨hp, hpn⟩, hpN⟩
      exact ⟨⟨⟨hp.one_le, hpN⟩, hp⟩, hpn⟩
  have hb := totient_sieve_squarefree_noncoprime_mass
    ((Icc 1 N).filter Nat.Prime) ((Icc 1 N).filter Squarefree) hprime
    (fun d hd => (mem_filter.mp hd).2)
    (totient_sieve_interval_squarefree_prime_support N) n
  simpa only [filter_filter, hf] using hb
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthGhostEventFresh {P : Type*} (n : P → ℕ) (H : Finset P)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : BoundedGhostEvent t B s) : Prop :=
  Function.Injective (fun j => (e.2.2 j).1) ∧ ∀ j, (e.2.2 j).1 ∉ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_visit_eq_bounded_ghost_ledger_sum {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (β : P → ℝ) (η V ρ : ℝ) (H : Finset P)
    (t B : ℕ) (F : Finset P → BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    globalBirthGhostVisitRawRow (fun _ => 0) β η V ρ B H s.2.2
      (fun H' q => boundedOrderedZeroExtension (F H') s.1 q) =
      ∑ e : BoundedGhostEvent t B s,
        (boundedGhostEventWeight (physicalGhostRetention n (1 - η) ρ)
          (physicalGhostTermination n (1 - η) ρ) (physicalGhostBirth n (1 - η) ρ V)
          (unrestrictedResidueWeight (fun p => β p / V)) t B s e : ℂ) *
        (if globalBirthGhostEventFresh n H t B s e then 1 else 0) *
          F (H ∪ univ.image (fun j => (e.2.2 j).1)) (boundedGhostEventTarget t B s e) := by
  rw [global_birth_ghost_visit_eq_particle_row]
  unfold globalBirthGhostParticleRow
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro S _
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro z _
  by_cases hc : S.card + b.val ≤ B
  · by_cases hf : globalBirthGhostEventFresh n H t B s ⟨b, S, z⟩
    · have ha : Function.Injective (fun j => (z j).1) ∧
          (∀ j, (z j).1 ∉ H) ∧ S.card + b.val ≤ B := ⟨hf.1, hf.2, hc⟩
      rw [if_pos ha, if_pos hf, mul_one]
      have hq : (retainedBirthTuple s.2.2 S z).1 ≤ B := hc
      rw [boundedOrderedZeroExtension_of_le _ _ _ hq]
      simp only [boundedGhostEventWeight, if_pos hc, boundedGhostEventTarget, dif_pos hq]
      push_cast
      ring
    · have ha : ¬ (Function.Injective (fun j => (z j).1) ∧
          (∀ j, (z j).1 ∉ H) ∧ S.card + b.val ≤ B) := fun h => hf ⟨h.1, h.2.1⟩
      rw [if_neg ha, if_neg hf, mul_zero, mul_zero, zero_div, mul_zero, zero_mul]
  · have ha : ¬ (Function.Injective (fun j => (z j).1) ∧
        (∀ j, (z j).1 ∉ H) ∧ S.card + b.val ≤ B) := fun h => hc h.2.2
    rw [if_neg ha, mul_zero, mul_zero, zero_div]
    simp only [boundedGhostEventWeight, if_neg hc, Complex.ofReal_zero, zero_mul]
end
section
open Finset
open scoped Classical
section ResiduePath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations G J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (B : ℕ)
end ResiduePath
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_sieve_divisor_weights :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Finset ℕ) {z : ℝ}, 1 < z →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      ∀ h : ℕ, 1 ≤ h → Even h → ∃ lam : ℕ → ℝ,
        (∀ d, |lam d| ≤ 1) ∧
        (∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ z^(4 * (h : ℝ) + 2) ∧
          Squarefree d ∧ d ∣ ∏ p ∈ P, p) ∧
        (∀ n : ℕ, n ≠ 0 → 0 ≤ ∑ d ∈ n.divisors, lam d ∧
          (if ∀ p ∈ P, ¬p ∣ n then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, lam d) ∧
        (∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)), |lam d| / (d : ℝ)) ≤
          ∏ p ∈ P, (1 + 1 / (p : ℝ)) ∧
        ∀ a b : ℕ, a ≤ b →
          let M := (∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d) -
            (((Ioc a b).filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card : ℝ)
          0 ≤ M ∧ M ≤ ((b : ℝ) - a) * K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hblocks⟩ := exists_rough_interval_sieve_blocks
  refine ⟨K, hK, ?_⟩
  intro P z hz hP hPz h hh heven
  obtain ⟨J, B, hunion, hdisj, hsize, hcontrol⟩ := hblocks P hz hP hPz
  let cap := fun j => (j + 1) * h
  let a := blockSieveSubsetUpperCoefficient J B cap
  let D := z^(4 * (h : ℝ) + 2)
  let lam := natSieveCoefficient P D a
  have ha : ∀ S ∈ P.powerset, |a S| ≤ 1 :=
    fun S _ => abs_block_sieve_subset_upper_coefficient_le_one J B cap S
  have hlevel : ∀ S ∈ P.powerset, a S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D := by
    intro S _ hS
    have hprime : ∀ j ∈ J, ∀ p ∈ B j, p.Prime := by
      intro j hj p hp
      apply hP p
      rw [← hunion]
      exact mem_biUnion.mpr ⟨j, hj, hp⟩
    simpa only [Nat.cast_prod] using
      (block_sieve_upper_coefficient_level J B S h hz.le hdisj hprime hsize hS).2
  have heq (n : ℕ) (hn : n ≠ 0) : roughBlockUpper J B h n = ∑ d ∈ n.divisors, lam d := by
    have hexp := block_sieve_upper_expansion J B (fun p => if p ∣ n then (1 : ℝ) else 0) cap hdisj
    rw [hunion] at hexp
    exact hexp.trans (nat_sieve_polynomial_eq_sum_divisors P D a hP hlevel hn)
  have hpoint := (hcontrol h hh heven).1
  have hover := (hcontrol h hh heven).2
  refine ⟨lam, fun d => nat_sieve_coefficient_abs_le_one P D a hP ha d,
    fun d hd => nat_sieve_coefficient_support P D a hP hd, ?_,
    nat_sieve_coefficient_harmonic_bound P D a hP ha hlevel, ?_⟩
  · intro n hn
    simpa only [heq n hn] using hpoint n
  · intro a b hab
    have hsum : (∑ n ∈ Ioc a b, roughBlockUpper J B h n) =
        ∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d := by
      apply sum_congr rfl
      intro n hn
      exact heq n (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hn).1))
    have hm := hover a b hab
    dsimp only at hm ⊢
    rwa [hsum] at hm
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  (Δ D : Fin N → ℤ) (t : Fin N → ℕ) (B : ℕ)
  (source target : (g : Fin N) → Fin (t g) ↪ P g)
  (H : (g : Fin N) → Finset (P g))
  (q : (g : Fin N) → BoundedOrderedTuple (UnrestrictedResidueParticle (n g)) B)
end Joint
end
section
open scoped BigOperators Classical
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_interval_euler_product_le_log (N : ℕ) {D : ℝ}
    (hD : 1 ≤ D) (hND : (N : ℝ) ≤ D) :
    (∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 + 1 / ((p : ℝ) - 1))) ≤
      (2 * primeEulerProductUpperConstant) * Real.log (2 * D) := by
  apply finite_inverse_prime_euler_product_le_log _
    (fun _ hp => (mem_filter.mp hp).2) hD
  intro p hp
  exact (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hp).1).2).trans hND
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_squarefree_mass_le_log (N : ℕ) {D : ℝ}
    (hD : 1 ≤ D) (hND : (N : ℝ) ≤ D) :
    (∑ d ∈ (Icc 1 N).filter Squarefree, 1 / (Nat.totient d : ℝ)) ≤
      (2 * primeEulerProductUpperConstant) * Real.log (2 * D) := by
  let P := (Icc 1 N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hsub := totient_sieve_squarefree_moduli_subset P ((Icc 1 N).filter Squarefree) hP
    (fun _ hd => (mem_filter.mp hd).2) (totient_sieve_interval_squarefree_prime_support N)
  calc
    _ ≤ ∑ d ∈ (∏ p ∈ P, p).divisors, 1 / (Nat.totient d : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := totient_sieve_divisor_mass P hP
    _ ≤ _ := totient_sieve_interval_euler_product_le_log N hD hND
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_noncoprime_mass_le_log (N n : ℕ) (hn : n ≠ 0) {D : ℝ}
    (hD : 1 ≤ D) (hND : (N : ℝ) ≤ D) :
    (∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ ¬ Nat.Coprime d n),
      1 / (Nat.totient d : ℝ)) ≤
      (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) *
        ((2 * primeEulerProductUpperConstant) * Real.log (2 * D)) := by
  have hnonneg (p : ℕ) (hp : p ∈ n.primeFactors) : 0 ≤ 1 / ((p : ℝ) - 1) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    positivity
  apply (totient_sieve_interval_noncoprime_mass N n hn).trans
  apply mul_le_mul
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => hnonneg p hp)
  · exact totient_sieve_interval_euler_product_le_log N hD hND
  · apply prod_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    positivity
  · exact sum_nonneg hnonneg
end
section
open Finset
open scoped Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_visit_raw_cutoff_congr {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (B : ℕ)
    (H : Finset P) (old : Fin N → Σ p, R p)
    (F G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ)
    (hFG : ∀ H' q, q.1 ≤ B → F H' q = G H' q) :
    globalBirthGhostVisitRawRow h β η V ρ B H old F =
      globalBirthGhostVisitRawRow h β η V ρ B H old G := by
  unfold globalBirthGhostVisitRawRow
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro f _
  congr 1
  split_ifs with hq
  · exact hFG _ _ hq
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedGhostLedgerDecode {P : Type*} (n : P → ℕ) (t B : ℕ)
    (s : Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    Finset P × FiniteOrderedTuple (UnrestrictedResidueParticle n) :=
  (s.1, boundedOrderedTupleToFinite s.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostLedgerTarget {P : Type*} [DecidableEq P] (n : P → ℕ) (t B : ℕ)
    (s : Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : BoundedGhostEvent t B s.2) :
    Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B :=
  (s.1 ∪ univ.image (fun j => (e.2.2 j).1), boundedGhostEventTarget t B s.2 e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostLedgerRow {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (β : P → ℝ) (η V ρ : ℝ) (t B : ℕ)
    (F : Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (s : Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B) : ℂ :=
  ∑ e : BoundedGhostEvent t B s.2,
    (boundedGhostEventWeight (physicalGhostRetention n (1 - η) ρ)
      (physicalGhostTermination n (1 - η) ρ) (physicalGhostBirth n (1 - η) ρ V)
      (unrestrictedResidueWeight (fun p => β p / V)) t B s.2 e : ℂ) *
    (if globalBirthGhostEventFresh n s.1 t B s.2 e then 1 else 0) *
      F (boundedGhostLedgerTarget n t B s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_ledger_row_decode {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (β : P → ℝ) (η V ρ : ℝ) (t B : ℕ)
    (F : (Finset P × FiniteOrderedTuple (UnrestrictedResidueParticle n)) → ℂ)
    (s : Finset P × BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    boundedGhostLedgerRow n β η V ρ t B (F ∘ boundedGhostLedgerDecode n t B) s =
      globalBirthGhostVisitRawRow (fun _ => 0) β η V ρ B s.1 s.2.2.2
        (fun H q => F (H, q)) := by
  symm
  calc
    _ = globalBirthGhostVisitRawRow (fun _ => 0) β η V ρ B s.1 s.2.2.2
        (fun H q => boundedOrderedZeroExtension
          (fun u => F (H, boundedOrderedTupleToFinite u.2)) s.2.1 q) := by
      apply global_birth_visit_raw_cutoff_congr
      intro H q hq
      rw [boundedOrderedZeroExtension_of_le _ _ _ hq]
      rfl
    _ = _ := global_birth_visit_eq_bounded_ghost_ledger_sum n β η V ρ s.1 t B
      (fun H u => F (H, boundedOrderedTupleToFinite u.2)) s.2
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_integer_divisor_weights :
    ∃ K : ℝ, 0 < K ∧ ∀ {z : ℝ}, 1 < z → ∀ h : ℕ, 1 ≤ h → Even h →
      ∃ lam : ℕ → ℝ,
        (∀ d, |lam d| ≤ 1) ∧
        (∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ z^(4 * (h : ℝ) + 2) ∧
          Squarefree d ∧ d ∣ ∏ p ∈ primeBand 0 z, p) ∧
        (∀ n : ℕ, n ≠ 0 → 0 ≤ ∑ d ∈ n.divisors, lam d ∧
          (if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) ≤
            ∑ d ∈ n.divisors, lam d) ∧
        (∑ d ∈ blockSieveModuli (primeBand 0 z) (z^(4 * (h : ℝ) + 2)), |lam d| / (d : ℝ)) ≤
          ∏ p ∈ primeBand 0 z, (1 + 1 / (p : ℝ)) ∧
        ∀ a b : ℕ, a ≤ b →
          let M := (∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d) -
            (((Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ)
          0 ≤ M ∧ M ≤ ((b : ℝ) - a) * K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hweights⟩ := exists_rough_sieve_divisor_weights
  refine ⟨K, hK, ?_⟩
  intro z hz h hh heven
  have hz0 : 0 ≤ z := (zero_lt_one.trans hz).le
  obtain ⟨lam, habs, hsupport, hpoint, hharm, hover⟩ :=
    hweights (primeBand 0 z) hz (fun _ hp => small_prime_pool_prime hp)
      (fun _ hp => small_prime_pool_le hz0 hp) h hh heven
  refine ⟨lam, habs, hsupport, ?_, hharm, ?_⟩
  · intro n hn
    simpa only [small_prime_avoidance_iff_rough hz0 hn] using hpoint n hn
  · intro a b hab
    simpa only [interval_small_prime_avoidance_eq_rough a b hz0] using hover a b hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_integer_interval_count :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : ℕ) {z : ℝ} {h : ℕ},
      1 < z → a ≤ b → 1 ≤ h → Even h →
      |(((Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ) -
          ((b : ℝ) - a) * (∏ p ∈ primeBand 0 z, (1 - 1 / (p : ℝ)))| ≤
        ((b : ℝ) - a) * (∏ p ∈ primeBand 0 z, (1 - 1 / (p : ℝ))) * K *
          Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2) := by
  obtain ⟨K, hK, hcount⟩ := exists_rough_interval_count_bound
  refine ⟨K, hK, ?_⟩
  intro a b z h hz hab hh heven
  have hz0 : 0 ≤ z := (zero_lt_one.trans hz).le
  simpa only [interval_small_prime_avoidance_eq_rough a b hz0] using
    hcount (primeBand 0 z) a b hz hab hh heven (fun _ hp => small_prime_pool_prime hp)
      (fun _ hp => small_prime_pool_le hz0 hp)
end
section
open Finset
open scoped Classical
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
end ResiduePath
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_totient_sieve_noncoprime_mass_le :
    ∀ᶠ L : ℝ in atTop, ∀ N n : ℕ, (N : ℝ) ≤ Real.exp L → n ≠ 0 →
      (n : ℝ) ≤ 16 * Real.exp L → (∀ p ∈ n.primeFactors, L^20 ≤ (p : ℝ)) →
      (∑ d ∈ (Icc 1 N).filter (fun d => Squarefree d ∧ ¬ Nat.Coprime d n),
        1 / (Nat.totient d : ℝ)) ≤
          (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ) := by
  filter_upwards [eventually_prime_factor_inverse_sum_le_four_rpow,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.log 2)]
    with L hprime hL hlog2
  intro N n hN hn hsize hlarge
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hD : 1 ≤ Real.exp L := Real.one_le_exp hL0.le
  have hlog : Real.log (2 * Real.exp L) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp]
    linarith
  have hS : 0 ≤ ∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1) := by
    apply sum_nonneg
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    positivity
  have hconst : 0 ≤ 2 * primeEulerProductUpperConstant :=
    mul_nonneg (by norm_num) primeEulerProductUpperConstant_pos.le
  have hid : L^(-19 : ℝ) * L = L^(-18 : ℝ) := by
    calc
      _ = L^(-19 : ℝ) * L^(1 : ℝ) := by rw [Real.rpow_one]
      _ = L^((-19 : ℝ) + 1) := (Real.rpow_add hL0 _ _).symm
      _ = _ := by norm_num
  calc
    _ ≤ (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) *
        ((2 * primeEulerProductUpperConstant) * Real.log (2 * Real.exp L)) :=
      totient_sieve_noncoprime_mass_le_log N n hn hD hN
    _ ≤ (4 * L^(-19 : ℝ)) * ((2 * primeEulerProductUpperConstant) * (2 * L)) := by
      apply mul_le_mul (hprime n hn hsize hlarge)
        (mul_le_mul_of_nonneg_left hlog hconst)
      · exact mul_nonneg hconst (Real.log_nonneg (by linarith [Real.exp_pos L]))
      · positivity
    _ = (16 * primeEulerProductUpperConstant) * (L^(-19 : ℝ) * L) := by ring
    _ = _ := by rw [hid]
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  [∀ g p, NeZero (n g p)] (β : (g : Fin N) → P g → ℝ)
  (η V ρ : Fin N → ℝ) (t : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BoundedGhostJointLedgerState :=
  (g : Fin N) → Finset (P g) × BoundedOrderedState (P g) (UnrestrictedResidueParticle (n g)) (t g) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedGhostJointDecode (s : BoundedGhostJointLedgerState n t B) :
    GlobalBirthJointState (fun g p => ZMod (n g p)) :=
  fun g => boundedGhostLedgerDecode (n g) (t g) B (s g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostJointTarget (s : BoundedGhostJointLedgerState n t B)
    (e : CoupledGhostEvent t B (fun g => (s g).2)) : BoundedGhostJointLedgerState n t B :=
  fun g => boundedGhostLedgerTarget (n g) (t g) B (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostJointRow (F : BoundedGhostJointLedgerState n t B → ℂ)
    (s : BoundedGhostJointLedgerState n t B) : ℂ :=
  finTensorRow N (fun g => boundedGhostLedgerRow (n g) (β g) (η g) (V g) (ρ g) (t g) B) F s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_joint_row_decode
    (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ)
    (s : BoundedGhostJointLedgerState n t B) :
    boundedGhostJointRow n β η V ρ t B (F ∘ boundedGhostJointDecode n t B) s =
      finTensorRow N (fun g (K : GlobalBirthHistoryState (fun p => ZMod (n g p)) → ℂ)
        (u : GlobalBirthHistoryState (fun p => ZMod (n g p))) =>
          globalBirthGhostVisitRawRow (fun _ => 0) (β g) (η g) (V g) (ρ g) B u.1 u.2.2
            (fun H q => K (H, q))) F (boundedGhostJointDecode n t B s) := by
  unfold boundedGhostJointRow boundedGhostJointDecode
  apply fin_tensor_row_intertwines_on N
    (fun g => boundedGhostLedgerRow (n g) (β g) (η g) (V g) (ρ g) (t g) B)
    (fun g (K : GlobalBirthHistoryState (fun p => ZMod (n g p)) → ℂ)
      (u : GlobalBirthHistoryState (fun p => ZMod (n g p))) =>
        globalBirthGhostVisitRawRow (fun _ => 0) (β g) (η g) (V g) (ρ g) B u.1 u.2.2
          (fun H q => K (H, q)))
    (fun g => boundedGhostLedgerDecode (n g) (t g) B)
    (fun g => boundedGhostLedgerDecode (n g) (t g) B)
    (fun _ _ => True) (fun _ _ => True)
  · intro g u _ G K hGK
    have he : G = K ∘ boundedGhostLedgerDecode (n g) (t g) B :=
      funext (fun v => hGK v trivial)
    rw [he]
    exact bounded_ghost_ledger_row_decode (n g) (β g) (η g) (V g) (ρ g) (t g) B K u
  · intro u _
    rfl
  · exact fun _ => trivial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_joint_row_events (F : BoundedGhostJointLedgerState n t B → ℂ)
    (s : BoundedGhostJointLedgerState n t B) :
    boundedGhostJointRow n β η V ρ t B F s =
      ∑ e : CoupledGhostEvent t B (fun g => (s g).2),
        (∏ g, (boundedGhostEventWeight (physicalGhostRetention (n g) (1 - η g) (ρ g))
          (physicalGhostTermination (n g) (1 - η g) (ρ g))
          (physicalGhostBirth (n g) (1 - η g) (ρ g) (V g))
          (unrestrictedResidueWeight (fun p => β g p / V g)) (t g) B (s g).2 (e g) : ℂ) *
            (if globalBirthGhostEventFresh (n g) (s g).1 (t g) B (s g).2 (e g) then 1 else 0)) *
          F (boundedGhostJointTarget n t B s e) := by
  unfold boundedGhostJointRow boundedGhostLedgerRow
  rw [fin_tensor_row_events]
  rfl
end Joint
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_majorant_complex_error {ι : Type*} (T : Finset ι)
    (R : ι → Prop) [DecidablePred R] (U : ι → ℝ) (F : ι → ℂ) {B : ℝ}
    (hU : ∀ n ∈ T, (if R n then (1 : ℝ) else 0) ≤ U n)
    (hF : ∀ n ∈ T, ‖F n‖ ≤ B) :
    ‖(∑ n ∈ T.filter R, F n) - ∑ n ∈ T, (U n : ℂ) * F n‖ ≤
      B * ((∑ n ∈ T, U n) - ((T.filter R).card : ℝ)) := by
  classical
  let I : ι → ℝ := fun n => if R n then 1 else 0
  have hI : (∑ n ∈ T, I n) = ((T.filter R).card : ℝ) := by
    simp only [I, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hIF : (∑ n ∈ T, (I n : ℂ) * F n) = ∑ n ∈ T.filter R, F n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : R n <;> simp [I, hn]
  rw [← hIF, ← sum_sub_distrib]
  calc
    ‖∑ n ∈ T, ((I n : ℂ) * F n - (U n : ℂ) * F n)‖ ≤
        ∑ n ∈ T, ‖(I n : ℂ) * F n - (U n : ℂ) * F n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ T, B * (U n - I n) := by
      apply sum_le_sum
      intro n hn
      have hnonneg : 0 ≤ U n - I n := sub_nonneg.mpr (hU n hn)
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith : I n - U n ≤ 0)]
      nlinarith [hF n hn]
    _ = B * ((∑ n ∈ T, U n) - ((T.filter R).card : ℝ)) := by
      rw [← mul_sum, sum_sub_distrib, hI]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_divisor_majorant_complex_error (lam : ℕ → ℝ) {z B E : ℝ}
    (a b : ℕ) (F : ℕ → ℂ) (hB : 0 ≤ B)
    (hpoint : ∀ n : ℕ, n ≠ 0 →
      (if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) ≤
        ∑ d ∈ n.divisors, lam d)
    (hF : ∀ n ∈ Ioc a b, ‖F n‖ ≤ B)
    (hover : (∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d) -
      (((Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ) ≤ E) :
    ‖(∑ n ∈ (Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)), F n) -
        ∑ n ∈ Ioc a b, ((∑ d ∈ n.divisors, lam d : ℝ) : ℂ) * F n‖ ≤ B * E := by
  apply (finite_majorant_complex_error (Ioc a b) _ (fun n => ∑ d ∈ n.divisors, lam d)
    F ?_ hF).trans (mul_le_mul_of_nonneg_left hover hB)
  intro n hn
  exact hpoint n (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hn).1))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem floor_interval_length_le {a b : ℝ} (hb : 0 ≤ b) :
    (⌊b⌋₊ : ℝ) - ⌊a⌋₊ ≤ b - a + 1 := by
  have ha' := Nat.lt_floor_add_one a
  have hb' := Nat.floor_le hb
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_interval_rough_overcount (lam : ℕ → ℝ) {z K : ℝ} {h : ℕ}
    (hz : 1 ≤ z) (hK : 0 ≤ K)
    (hover : ∀ a b : ℕ, a ≤ b →
      let M := (∑ n ∈ Ioc a b, ∑ d ∈ n.divisors, lam d) -
        (((Ioc a b).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ))).card : ℝ)
      0 ≤ M ∧ M ≤ ((b : ℝ) - a) * K * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    let M := (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ∑ d ∈ n.divisors, lam d) -
      ((roughBand a b z).card : ℝ)
    0 ≤ M ∧ M ≤ (K + 1) * ((b - a) * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2)) := by
  have hh := hover ⌊a⌋₊ ⌊b⌋₊ (Nat.floor_mono hab)
  change 0 ≤ _ ∧ _ ≤ _ at hh
  have hset : roughBand a b z =
      (Ioc ⌊a⌋₊ ⌊b⌋₊).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, z < (p : ℝ)) := by
    rfl
  dsimp only
  rw [hset]
  refine ⟨hh.1, hh.2.trans ?_⟩
  have he0 := (Real.exp_pos (-(h : ℝ))).le
  have he1 : Real.exp (-(h : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg h))
  have hD : 1 ≤ z^(4 * (h : ℝ) + 2) := Real.one_le_rpow hz (by positivity)
  have hlen := floor_interval_length_le (a := a) (ha.trans hab)
  have hlen' := mul_le_mul_of_nonneg_right hlen (mul_nonneg hK he0)
  have hKD := mul_le_mul_of_nonneg_left (he1.trans hD) hK
  have hterm := mul_nonneg (sub_nonneg.mpr hab) he0
  nlinarith
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_weighted_principal_coprime_loss :
    ∀ᶠ L : ℝ in atTop, ∀ (T : Finset ℕ) (μ : ℕ → ℝ) (N : ℕ),
      (N : ℝ) ≤ Real.exp L → (∀ u ∈ T, 0 ≤ μ u) →
      (∀ u ∈ T, μ u ≠ 0 → u ≠ 0 ∧ (u : ℝ) ≤ 16 * Real.exp L ∧
        ∀ p ∈ u.primeFactors, L^20 ≤ (p : ℝ)) →
      (∑ d ∈ (Icc 1 N).filter Squarefree,
        |(∑ u ∈ T.filter (fun u => Nat.Coprime d u), μ u) / (Nat.totient d : ℝ) -
          (∑ u ∈ T, μ u) / (Nat.totient d : ℝ)|) ≤
        (∑ u ∈ T, μ u) * ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  filter_upwards [eventually_totient_sieve_noncoprime_mass_le] with L hL
  intro T μ N hN hμ hsupp
  apply totient_sieve_principal_replacement_bound T ((Icc 1 N).filter Squarefree) μ
    (fun u => u) hμ (∑ u ∈ T, μ u) _ rfl
  intro u hu hne
  obtain ⟨hu0, husize, hularge⟩ := hsupp u hu hne
  simpa only [filter_filter] using hL N u hN hu0 husize hularge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_principal_coprime_loss {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → ∀ r jStar N : ℕ,
      (N : ℝ) ≤ Real.exp L →
      (∑ d ∈ (Icc 1 N).filter Squarefree,
        |(∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => Nat.Coprime d u),
            candidateCoefficient c L q r jStar u) / (Nat.totient d : ℝ) -
          candidateCoefficientWindowMass c L q r jStar / (Nat.totient d : ℝ)|) ≤
        candidateCoefficientWindowMass c L q r jStar *
          ((16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by
  filter_upwards [eventually_weighted_principal_coprime_loss,
    eventually_candidate_coefficient_primeFactors_range hc (δ := (6/5 : ℝ) * c) le_rfl]
    with L hloss hprime
  intro q hq r jStar N hN
  apply hloss (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L q r jStar) N hN
    (fun u _ => candidate_coefficient_nonneg c L hq r jStar u)
  intro u hu hne
  have hwin : Real.exp L < (u : ℝ) ∧ (u : ℝ) ≤ 16 * Real.exp L := by
    simpa only [one_mul] using (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp hu
  refine ⟨Nat.ne_of_gt (Nat.cast_pos.mp ((Real.exp_pos L).trans hwin.1)), hwin.2, ?_⟩
  intro p hp
  exact (hprime q r jStar u hne p hp).1.le
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  [∀ g p, NeZero (n g p)] (β : (g : Fin N) → P g → ℝ)
  (η V ρ : Fin N → ℝ) (t : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedGhostJointFresh (s : BoundedGhostJointLedgerState n t B)
    (e : CoupledGhostEvent t B (fun g => (s g).2)) : Prop :=
  ∀ g, globalBirthGhostEventFresh (n g) (s g).1 (t g) B (s g).2 (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)] [∀ g p, NeZero (n g p)] in
theorem bounded_ghost_joint_fresh_product (s : BoundedGhostJointLedgerState n t B)
    (e : CoupledGhostEvent t B (fun g => (s g).2)) :
    (∏ g, (if globalBirthGhostEventFresh (n g) (s g).1 (t g) B (s g).2 (e g)
      then 1 else 0 : ℂ)) = if boundedGhostJointFresh n t B s e then 1 else 0 := by
  by_cases h : boundedGhostJointFresh n t B s e
  · simp only [if_pos h, if_pos (h _), prod_const_one]
  · rw [if_neg h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ g) (if_neg hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_joint_row_events_factorized
    (F : BoundedGhostJointLedgerState n t B → ℂ) (s : BoundedGhostJointLedgerState n t B) :
    boundedGhostJointRow n β η V ρ t B F s =
      ∑ e : CoupledGhostEvent t B (fun g => (s g).2),
        ((∏ g, boundedGhostEventWeight (physicalGhostRetention (n g) (1 - η g) (ρ g))
          (physicalGhostTermination (n g) (1 - η g) (ρ g))
          (physicalGhostBirth (n g) (1 - η g) (ρ g) (V g))
          (unrestrictedResidueWeight (fun p => β g p / V g)) (t g) B (s g).2 (e g) : ℝ) : ℂ) *
          (if boundedGhostJointFresh n t B s e then 1 else 0) * F (boundedGhostJointTarget n t B s e) := by
  rw [bounded_ghost_joint_row_events]
  apply sum_congr rfl
  intro e _
  rw [prod_mul_distrib, ← Complex.ofReal_prod, bounded_ghost_joint_fresh_product]
end Joint
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sieve_weight_harmonic_tsum_eq (P : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ)
    (hsupport : ∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ D ∧ d ∣ ∏ p ∈ P, p) :
    (∑' d : ℕ, |lam d| / (d : ℝ)) = ∑ d ∈ blockSieveModuli P D, |lam d| / (d : ℝ) := by
  apply tsum_eq_sum
  intro d hd
  have hzero : lam d = 0 := by
    by_contra hn
    obtain ⟨hd0, hdD, hdP⟩ := hsupport d hn
    exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, Nat.le_floor hdD⟩, hdP⟩)
  simp only [hzero, abs_zero, zero_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rough_integer_polynomial :
    ∃ K : ℝ, 0 < K ∧ ∀ {z : ℝ}, 1 < z → ∀ h : ℕ, 1 ≤ h → Even h →
      ∃ lam : ℕ → ℝ,
        (∀ d, |lam d| ≤ 1) ∧
        (∀ d, lam d ≠ 0 → 0 < d ∧ (d : ℝ) ≤ z^(4 * (h : ℝ) + 2) ∧
          Squarefree d ∧ d ∣ ∏ p ∈ primeBand 0 z, p) ∧
        (∀ n : ℕ, n ≠ 0 → 0 ≤ ∑ d ∈ n.divisors, lam d ∧
          (if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℝ) else 0) ≤
            ∑ d ∈ n.divisors, lam d) ∧
        (∑' d : ℕ, |lam d| / (d : ℝ)) ≤ K * Real.log (2 * z) ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b →
          let M := (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, ∑ d ∈ n.divisors, lam d) -
            ((roughBand a b z).card : ℝ)
          0 ≤ M ∧ M ≤ K * ((b - a) * Real.exp (-(h : ℝ)) + z^(4 * (h : ℝ) + 2)) := by
  obtain ⟨K, hK, hweights⟩ := exists_rough_integer_divisor_weights
  let C := K + primeEulerProductUpperConstant + 1
  have hC : 0 < C := by dsimp [C]; linarith [primeEulerProductUpperConstant_pos]
  refine ⟨C, hC, ?_⟩
  intro z hz h hh heven
  obtain ⟨lam, habs, hsupport, hpoint, hharm, hover⟩ := hweights hz h hh heven
  refine ⟨lam, habs, hsupport, hpoint, ?_, ?_⟩
  · rw [sieve_weight_harmonic_tsum_eq (primeBand 0 z) (z^(4 * (h : ℝ) + 2)) lam
      (fun d hd => ⟨(hsupport d hd).1, (hsupport d hd).2.1, (hsupport d hd).2.2.2⟩)]
    apply hharm.trans
    apply (finite_prime_euler_product_le_log (primeBand 0 z)
      (fun _ hp => small_prime_pool_prime hp) hz.le
      (fun _ hp => small_prime_pool_le (zero_lt_one.trans hz).le hp)).trans
    apply mul_le_mul_of_nonneg_right
    · dsimp [C]
      linarith
    · exact Real.log_nonneg (by linarith)
  · intro a b ha hab
    have hr := real_interval_rough_overcount lam hz.le hK.le hover ha hab
    dsimp only at hr ⊢
    refine ⟨hr.1, hr.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right
    · dsimp [C]
      linarith [primeEulerProductUpperConstant_pos]
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) (Real.exp_pos _).le)
        (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
end
section
open Finset
open scoped Classical
section Joint
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ)
  [∀ g p, NeZero (n g p)] (β : (g : Fin N) → P g → ℝ)
  (η V ρ : Fin N → ℝ) (t : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_visit_bounded_events (a : (g : Fin N) → P g → Bool)
    (hV : ∀ g, V g ≠ 0)
    (F : GlobalBirthJointState (fun g p => ZMod (n g p)) → ℂ)
    (s : BoundedGhostJointLedgerState n t B) :
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
        (η g) (V g) (ρ g) (hV g) B) B B F (boundedGhostJointDecode n t B s) =
      ∑ e : CoupledGhostEvent t B (fun g => (s g).2),
        (coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) (1 - η g) (ρ g))
          (fun g => physicalGhostTermination (n g) (1 - η g) (ρ g))
          (fun g => physicalGhostBirth (n g) (1 - η g) (ρ g) (V g))
          (fun g => unrestrictedResidueWeight (fun p => β g p / V g))
          t B (fun g => (s g).2) e : ℂ) *
        (if boundedGhostJointFresh n t B s e then 1 else 0) *
          F (boundedGhostJointDecode n t B (boundedGhostJointTarget n t B s e)) := by
  have hr := bounded_ghost_joint_row_decode n β η V ρ t B
    (globalBirthJointRawCutoff B F) s
  change boundedGhostJointRow n β η V ρ t B
    (globalBirthJointRawCutoff B F ∘ boundedGhostJointDecode n t B) s =
      globalBirthJointRawRow
        (fun g => GlobalBirthRawStep.visit (a := a g) (fun _ => 0) (β g)
          (η g) (V g) (ρ g) (hV g) B) B F (boundedGhostJointDecode n t B s) at hr
  unfold globalBirthJointCutRawRow
  change (if productTotalMemory (fun g => (s g).2) ≤ B
    then globalBirthJointRawRow _ B F (boundedGhostJointDecode n t B s) else 0) = _
  rw [← hr, bounded_ghost_joint_row_events_factorized]
  have hout (e : CoupledGhostEvent t B (fun g => (s g).2)) :
      globalBirthJointRawCutoff B F
        (boundedGhostJointDecode n t B (boundedGhostJointTarget n t B s e)) =
      if productTotalMemory (coupledGhostJointEventTarget t B (fun g => (s g).2) e) ≤ B
      then F (boundedGhostJointDecode n t B (boundedGhostJointTarget n t B s e)) else 0 := rfl
  simp only [Function.comp_apply, hout]
  unfold coupledGhostJointEventWeight
  by_cases hi : productTotalMemory (fun g => (s g).2) ≤ B
  · rw [if_pos hi]
    apply sum_congr rfl
    intro e _
    by_cases ho : productTotalMemory (coupledGhostJointEventTarget t B (fun g => (s g).2) e) ≤ B
    · have hb : productTotalMemory (fun g => (s g).2) ≤ B ∧
          productTotalMemory (coupledGhostJointEventTarget t B (fun g => (s g).2) e) ≤ B := ⟨hi, ho⟩
      rw [if_pos ho, if_pos hb]
    · have hb : ¬ (productTotalMemory (fun g => (s g).2) ≤ B ∧
          productTotalMemory (coupledGhostJointEventTarget t B (fun g => (s g).2) e) ≤ B) :=
        fun h => ho h.2
      rw [if_neg ho, if_neg hb]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul]
  · rw [if_neg hi]
    symm
    apply sum_eq_zero
    intro e _
    have hb : ¬ (productTotalMemory (fun g => (s g).2) ≤ B ∧
        productTotalMemory (coupledGhostJointEventTarget t B (fun g => (s g).2) e) ≤ B) :=
      fun h => hi h.1
    rw [if_neg hb]
    simp only [Complex.ofReal_zero, zero_mul]
end Joint
end
section
open Finset
open scoped Classical
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_contains {q Q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ t : BoundedPrimitiveCharacter Q, boundedPrimitiveModulus t = q ∧
      ∀ n : ℕ, boundedPrimitiveValue t (n : ZMod (boundedPrimitiveModulus t)) = χ (n : ZMod q) := by
  cases q with
  | zero => omega
  | succ k =>
    refine ⟨⟨⟨⟨k, by omega⟩, χ⟩, hχ⟩, rfl, ?_⟩
    intro n
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_inducing {q Q : ℕ} (hq : 0 < q) (hqQ : q ≤ Q)
    (χ : DirichletCharacter ℂ q) :
    ∃ t : BoundedPrimitiveCharacter Q, boundedPrimitiveModulus t ≤ q ∧
      ∀ n : ℕ, n.Coprime q →
        boundedPrimitiveValue t (n : ZMod (boundedPrimitiveModulus t)) = χ (n : ZMod q) := by
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hc : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hcq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  obtain ⟨t, ht, heval⟩ := bounded_primitive_contains hc (hcq.trans hqQ)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
  refine ⟨t, ht ▸ hcq, ?_⟩
  intro n hn
  rw [heval]
  simpa only [Int.cast_natCast] using
    χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)
end
section
open scoped BigOperators Classical ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCharacterCoefficient {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, (starRingEnd ℂ) (χ x) * f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_dual_pair_sum {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (x y : G) :
    (∑ χ : AddChar G ℂ, (starRingEnd ℂ) (χ x) * χ y) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  have ht (χ : AddChar G ℂ) : (starRingEnd ℂ) (χ x) * χ y = χ (y - x) := by
    rw [χ.map_sub_eq_div, div_eq_mul_inv, mul_comm]
    rw [← χ.inv_apply_eq_conj]
  simp_rw [ht]
  rw [AddChar.sum_apply_eq_ite]
  simp only [sub_eq_zero, eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_expansion {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (f : G → ℂ) (y : G) :
    (∑ χ : AddChar G ℂ, finiteCharacterCoefficient f χ * χ y) = f y := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f x * ∑ χ : AddChar G ℂ, (starRingEnd ℂ) (χ x) * χ y := by
      simp only [finiteCharacterCoefficient, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = f y := by
      simp_rw [finite_character_dual_pair_sum]
      simp [hN, mul_ite, mul_left_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_coefficient_as_inner {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    finiteCharacterCoefficient f χ =
      inner ℂ (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) χ)
        (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) f) := by
  rw [finite_measure_vector_inner _ (fun _ => by positivity)]
  simp only [finiteCharacterCoefficient, Complex.ofReal_inv, Complex.ofReal_natCast,
    Finset.mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_weighted_inner {G : Type*} [AddCommGroup G] [Fintype G]
    (χ ψ : AddChar G ℂ) :
    inner ℂ (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) χ)
      (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) ψ) =
      if χ = ψ then 1 else 0 := by
  rw [finite_measure_vector_inner _ (fun _ => by positivity)]
  have h := AddChar.wInner_cWeight_eq_boole χ ψ
  simpa only [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card,
    RCLike.inner_apply, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm,
    mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_coefficient_energy {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) :
    (∑ χ : AddChar G ℂ, ‖finiteCharacterCoefficient f χ‖ ^ 2) ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x, ‖f x‖ ^ 2 := by
  have hrow (χ : AddChar G ℂ) :
      (∑ ψ : AddChar G ℂ,
        ‖inner ℂ (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) χ)
          (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) ψ)‖) ≤ 1 := by
    simp only [finite_character_weighted_inner, apply_ite, norm_one, norm_zero]
    simp
  have he := finite_gram_row_analysis_sq _ (by norm_num : (0 : ℝ) ≤ 1) hrow
    (finiteMeasureVector (fun _ : G => (Fintype.card G : ℝ)⁻¹) f)
  have hμ : ∀ _x : G, 0 ≤ (Fintype.card G : ℝ)⁻¹ := fun _ => by positivity
  rw [finite_measure_vector_norm_sq _ hμ] at he
  simpa only [← finite_character_coefficient_as_inner, one_mul, Finset.mul_sum] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_character_coefficient_l1 {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∑ χ : AddChar G ℂ, ‖finiteCharacterCoefficient f χ‖) ≤
      Real.sqrt (Fintype.card G : ℝ) := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (∑ χ : AddChar G ℂ, ‖finiteCharacterCoefficient f χ‖ ^ 2) ≤ 1 := by
    apply (finite_character_coefficient_energy f).trans
    calc
      _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _x : G, (1 : ℝ) := by
        gcongr with x
        exact (pow_le_pow_left₀ (norm_nonneg _) (hf x) 2).trans_eq (one_pow 2)
      _ = 1 := by simp [hN]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun χ : AddChar G ℂ => ‖finiteCharacterCoefficient f χ‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, AddChar.card_eq] at hcs
  have hb : (∑ χ : AddChar G ℂ, ‖finiteCharacterCoefficient f χ‖) ^ 2 ≤
      (Fintype.card G : ℝ) := hcs.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (Fintype.card G) : (0 : ℝ) ≤ _))
  exact (Real.le_sqrt (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Nat.cast_nonneg _)).mpr hb
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteTwoKernelAverage {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (KA : X → X → ℂ) (KB : Y → Y → ℂ)
    (x : X) (y : Y) (F : X → Y → ℂ) : ℂ :=
  ∑ d, ∑ e, ((μ d : ℂ) * KA d x) * ((ν e : ℂ) * KB e y) * F d e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_separable {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (KA : X → X → ℂ) (KB : Y → Y → ℂ)
    (x : X) (y : Y) (f : X → ℂ) (g : Y → ℂ) :
    finiteTwoKernelAverage μ ν KA KB x y (fun d e => f d * g e) =
      (∑ d, (μ d : ℂ) * KA d x * f d) * (∑ e, (ν e : ℂ) * KB e y * g e) := by
  simp only [finiteTwoKernelAverage, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_sum {I X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset I) (μ : X → ℝ) (ν : Y → ℝ) (KA : X → X → ℂ) (KB : Y → Y → ℂ)
    (x : X) (y : Y) (F : I → X → Y → ℂ) :
    finiteTwoKernelAverage μ ν KA KB x y (∑ i ∈ s, F i) =
      ∑ i ∈ s, finiteTwoKernelAverage μ ν KA KB x y (F i) := by
  simp only [finiteTwoKernelAverage, Finset.sum_apply, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Y))]
  rw [sum_comm]
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (KA : X → X → ℂ)
  (KB : Y → Y → ℂ)
  (x : X)
  (y : Y)
include X Y sharedInstance1 sharedInstance2 μ ν KA KB x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_mul  (c : ℂ) (F : X → Y → ℂ) :
    finiteTwoKernelAverage μ ν KA KB x y (fun d e => c * F d e) =
      c * finiteTwoKernelAverage μ ν KA KB x y F := by
  simp only [finiteTwoKernelAverage, mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_sub  (F H : X → Y → ℂ) :
    finiteTwoKernelAverage μ ν KA KB x y (F - H) =
      finiteTwoKernelAverage μ ν KA KB x y F - finiteTwoKernelAverage μ ν KA KB x y H := by
  simp only [finiteTwoKernelAverage, Pi.sub_apply, mul_sub, sum_sub_distrib]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_product_reproduction_error (a b u v : ℂ) (εA εB : ℝ)
    (hεA : 0 ≤ εA) (hεB : 0 ≤ εB) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hu : ‖u - a‖ ≤ εA) (hv : ‖v - b‖ ≤ εB) :
    ‖u * v - a * b‖ ≤ εA + εB + εA * εB := by
  have hvnorm : ‖v‖ ≤ εB + 1 := by
    calc
      _ = ‖(v - b) + b‖ := by congr 1; ring
      _ ≤ ‖v - b‖ + ‖b‖ := norm_add_le _ _
      _ ≤ εB + 1 := add_le_add hv hb
  calc
    _ = ‖(u - a) * v + a * (v - b)‖ := by congr 1; ring
    _ ≤ ‖(u - a) * v‖ + ‖a * (v - b)‖ := norm_add_le _ _
    _ = ‖u - a‖ * ‖v‖ + ‖a‖ * ‖v - b‖ := by rw [norm_mul, norm_mul]
    _ ≤ εA * (εB + 1) + 1 * εB :=
      (add_le_add) (mul_le_mul hu hvnorm (norm_nonneg _) hεA)
        ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right ha hεB))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_character_error {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (KA : X → X → ℂ) (KB : Y → Y → ℂ)
    (x : X) (y : Y) (χA : X → ℂ) (χB : Y → ℂ) (εA εB : ℝ)
    (hεA : 0 ≤ εA) (hεB : 0 ≤ εB) (hχA : ‖χA x‖ ≤ 1) (hχB : ‖χB y‖ ≤ 1)
    (hA : ‖(∑ d, (μ d : ℂ) * KA d x * χA d) - χA x‖ ≤ εA)
    (hB : ‖(∑ e, (ν e : ℂ) * KB e y * χB e) - χB y‖ ≤ εB) :
    ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => χA d * χB e) - χA x * χB y‖ ≤
      εA + εB + εA * εB := by
  rw [finite_two_kernel_average_separable]
  exact complex_product_reproduction_error _ _ _ _ εA εB hεA hεB hχA hχB hA hB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_expansion_error {I X Y : Type*} [Fintype X] [Fintype Y]
    (s : Finset I) (μ : X → ℝ) (ν : Y → ℝ) (KA : X → X → ℂ) (KB : Y → Y → ℂ)
    (x : X) (y : Y) (c : I → ℂ) (χA : I → X → ℂ) (χB : I → Y → ℂ)
    (εA εB H : ℝ) (hεA : 0 ≤ εA) (hεB : 0 ≤ εB)
    (hc : ∑ i ∈ s, ‖c i‖ ≤ H)
    (hχA : ∀ i ∈ s, ‖χA i x‖ ≤ 1) (hχB : ∀ i ∈ s, ‖χB i y‖ ≤ 1)
    (hA : ∀ i ∈ s, ‖(∑ d, (μ d : ℂ) * KA d x * χA i d) - χA i x‖ ≤ εA)
    (hB : ∀ i ∈ s, ‖(∑ e, (ν e : ℂ) * KB e y * χB i e) - χB i y‖ ≤ εB) :
    ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => ∑ i ∈ s, c i * (χA i d * χB i e)) -
        ∑ i ∈ s, c i * (χA i x * χB i y)‖ ≤ H * (εA + εB + εA * εB) := by
  have hrewrite : finiteTwoKernelAverage μ ν KA KB x y
      (fun d e => ∑ i ∈ s, c i * (χA i d * χB i e)) =
      ∑ i ∈ s, c i * finiteTwoKernelAverage μ ν KA KB x y (fun d e => χA i d * χB i e) := by
    have hfun : (fun d e => ∑ i ∈ s, c i * (χA i d * χB i e)) =
        ∑ i ∈ s, fun d e => c i * (χA i d * χB i e) := by
      funext d e
      simp only [Finset.sum_apply]
    rw [hfun, finite_two_kernel_average_sum]
    simp_rw [finite_two_kernel_average_mul]
  rw [hrewrite, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ‖c i * finiteTwoKernelAverage μ ν KA KB x y (fun d e => χA i d * χB i e) -
        c i * (χA i x * χB i y)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖c i‖ * (εA + εB + εA * εB) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (finite_two_kernel_character_error μ ν KA KB x y (χA i) (χB i) εA εB hεA hεB
          (hχA i hi) (hχB i hi) (hA i hi) (hB i hi)) (norm_nonneg _)
    _ = (∑ i ∈ s, ‖c i‖) * (εA + εB + εA * εB) := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (KA : X → X → ℂ)
  (KB : Y → Y → ℂ)
  (x : X)
  (y : Y)
include X Y sharedInstance1 sharedInstance2 μ ν KA KB x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_average_norm_le  (F : X → Y → ℂ) (L RA RB : ℝ)
    (hμ : ∀ d, 0 ≤ μ d) (hν : ∀ e, 0 ≤ ν e) (hL : 0 ≤ L)
    (hA : ∑ d, μ d * ‖KA d x‖ ≤ RA) (hB : ∑ e, ν e * ‖KB e y‖ ≤ RB)
    (hF : ∀ d e, KA d x * KB e y ≠ 0 → ‖F d e‖ ≤ L) :
    ‖finiteTwoKernelAverage μ ν KA KB x y F‖ ≤ L * RA * RB := by
  have hRA : 0 ≤ RA := (sum_nonneg fun d _ => mul_nonneg (hμ d) (norm_nonneg _)).trans hA
  have hRBsum : 0 ≤ ∑ e, ν e * ‖KB e y‖ :=
    sum_nonneg fun e _ => mul_nonneg (hν e) (norm_nonneg _)
  have hterm (d : X) (e : Y) :
      ‖((μ d : ℂ) * KA d x) * ((ν e : ℂ) * KB e y) * F d e‖ ≤
        L * (μ d * ‖KA d x‖) * (ν e * ‖KB e y‖) := by
    by_cases hz : KA d x * KB e y = 0
    · rcases mul_eq_zero.mp hz with hz | hz <;> simp [hz]
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ d),
        abs_of_nonneg (hν e)]
      calc
        _ ≤ (μ d * ‖KA d x‖ * (ν e * ‖KB e y‖)) * L :=
          mul_le_mul_of_nonneg_left (hF d e hz)
            (mul_nonneg (mul_nonneg (hμ d) (norm_nonneg _)) (mul_nonneg (hν e) (norm_nonneg _)))
        _ = _ := by ring
  calc
    _ ≤ ∑ d, ∑ e, ‖((μ d : ℂ) * KA d x) * ((ν e : ℂ) * KB e y) * F d e‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d, ∑ e, L * (μ d * ‖KA d x‖) * (ν e * ‖KB e y‖) :=
      sum_le_sum fun d _ => sum_le_sum fun e _ => hterm d e
    _ = L * (∑ d, μ d * ‖KA d x‖) * (∑ e, ν e * ‖KB e y‖) := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
    _ ≤ L * RA * RB :=
      mul_le_mul (mul_le_mul_of_nonneg_left hA hL) hB hRBsum (mul_nonneg hL hRA)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_two_kernel_multiplier_replacement  (M phase : X → Y → ℂ) (L RA RB : ℝ)
    (hμ : ∀ d, 0 ≤ μ d) (hν : ∀ e, 0 ≤ ν e) (hL : 0 ≤ L)
    (hA : ∑ d, μ d * ‖KA d x‖ ≤ RA) (hB : ∑ e, ν e * ‖KB e y‖ ≤ RB)
    (hphase : ∀ d e, ‖phase d e‖ ≤ 1)
    (hM : ∀ d e, KA d x * KB e y ≠ 0 → ‖M d e - M x y‖ ≤ L) :
    ‖finiteTwoKernelAverage μ ν KA KB x y (fun d e => M d e * phase d e) -
        M x y * finiteTwoKernelAverage μ ν KA KB x y phase‖ ≤ L * RA * RB := by
  rw [← finite_two_kernel_average_mul, ← finite_two_kernel_average_sub]
  apply finite_two_kernel_average_norm_le μ ν KA KB x y _ L RA RB hμ hν hL hA hB
  intro d e hde
  change ‖M d e * phase d e - M x y * phase d e‖ ≤ L
  rw [← sub_mul, norm_mul]
  calc
    _ ≤ L * 1 := mul_le_mul (hM d e hde) (hphase d e) (norm_nonneg _) hL
    _ = L := mul_one _
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanNonemptySubsets {I : Type*} [DecidableEq I] (U : Finset I) : Finset (Finset I) :=
  U.powerset.erase ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mem_nonempty_subsets {I : Type*} [DecidableEq I] (U A : Finset I) :
    A ∈ cleanNonemptySubsets U ↔ A ≠ ∅ ∧ A ⊆ U := by
  simp [cleanNonemptySubsets]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_nonempty_subsets_mono {I : Type*} [DecidableEq I] {U V : Finset I} (hUV : U ⊆ V) :
    cleanNonemptySubsets U ⊆ cleanNonemptySubsets V := by
  intro A hA
  rw [clean_mem_nonempty_subsets] at hA ⊢
  exact ⟨hA.1, hA.2.trans hUV⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_nonempty_subset_sign_sum {I : Type*} [DecidableEq I] (U : Finset I) :
    (∑ A ∈ cleanNonemptySubsets U, (-1 : ℂ) ^ A.card) = if U = ∅ then 0 else -1 := by
  by_cases hU : U = ∅
  · simp [hU, cleanNonemptySubsets]
  · rw [if_neg hU]
    have h : (∑ A ∈ U.powerset, (-1 : ℂ) ^ A.card) = 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card_of_nonempty (nonempty_iff_ne_empty.mpr hU))
    have he := sum_erase_add U.powerset (fun A : Finset I => (-1 : ℂ) ^ A.card)
      (show (∅ : Finset I) ∈ U.powerset by simp)
    change (∑ A ∈ U.powerset.erase ∅, (-1 : ℂ) ^ A.card) = -1
    simpa only [card_empty, pow_zero, h, zero_sub] using eq_sub_of_add_eq he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_double_subset_sign_sum {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J) :
    (∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
      (-1 : ℂ) ^ (A.card + B.card)) = if U = ∅ ∨ V = ∅ then 0 else 1 := by
  simp only [pow_add, ← mul_sum, ← sum_mul, clean_nonempty_subset_sign_sum]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_signed_component_cancellation {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : ℂ) (q : Finset I → Finset J → ℂ) :
    r - (∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
        (-1 : ℂ) ^ (A.card + B.card) * q A B) =
      (if U = ∅ ∨ V = ∅ then r else 0) -
        ∑ A ∈ cleanNonemptySubsets U, ∑ B ∈ cleanNonemptySubsets V,
          (-1 : ℂ) ^ (A.card + B.card) * (q A B - r) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, clean_double_subset_sign_sum]
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanSignedComponentBlock {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) (q : Finset I → Finset J → Finset I → Finset J → ℂ) : ℂ :=
  ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
    (r S T - ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T),
      (-1 : ℂ) ^ (A.card + B.card) * q S T A B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanSignedComponentError {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) (q : Finset I → Finset J → Finset I → Finset J → ℂ) : ℂ :=
  ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
    ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T),
      (-1 : ℂ) ^ (A.card + B.card) * (q S T A B - r S T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_exceptional_component_sum {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) :
    (∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
      if U \ S = ∅ ∨ V \ T = ∅ then r S T else 0) =
      (∑ T ∈ V.powerset, r U T) + ∑ S ∈ U.powerset.erase U, r S V := by
  rw [← sum_erase_add U.powerset _ (show U ∈ U.powerset by simp)]
  have hfull : (∑ T ∈ V.powerset, if U \ U = ∅ ∨ V \ T = ∅ then r U T else 0) =
      ∑ T ∈ V.powerset, r U T := by simp
  rw [hfull, add_comm]
  congr 1
  apply sum_congr rfl
  intro S hS
  have hSU : S ⊆ U := mem_powerset.mp (mem_erase.mp hS).2
  have hne : U \ S ≠ ∅ := by
    intro h
    exact (mem_erase.mp hS).1 ((sdiff_eq_empty_iff_subset.mp h).antisymm hSU).symm
  calc
    (∑ T ∈ V.powerset, if U \ S = ∅ ∨ V \ T = ∅ then r S T else 0) =
        ∑ T ∈ V.powerset, if T = V then r S T else 0 := by
      apply sum_congr rfl
      intro T hT
      have hTV := mem_powerset.mp hT
      have he : V \ T = ∅ ↔ T = V := by
        constructor
        · intro h; exact hTV.antisymm (sdiff_eq_empty_iff_subset.mp h)
        · rintro rfl; simp
      simp only [hne, false_or, he]
    _ = r S V := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_signed_block_cancellation {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) (q : Finset I → Finset J → Finset I → Finset J → ℂ) :
    cleanSignedComponentBlock U V r q =
      ((∑ T ∈ V.powerset, r U T) + ∑ S ∈ U.powerset.erase U, r S V) -
        cleanSignedComponentError U V r q := by
  unfold cleanSignedComponentBlock cleanSignedComponentError
  calc
    _ = ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
        ((if U \ S = ∅ ∨ V \ T = ∅ then r S T else 0) -
          ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T),
            (-1 : ℂ) ^ (A.card + B.card) * (q S T A B - r S T)) := by
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro T _
      exact clean_signed_component_cancellation _ _ _ _
    _ = _ := by simp only [sum_sub_distrib]; rw [clean_exceptional_component_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_admissible_subset_count {I : Type*} [DecidableEq I] (U : Finset I) :
    (∑ S ∈ U.powerset, (cleanNonemptySubsets (U \ S)).card) ≤ 3 ^ U.card := by
  calc
    _ ≤ ∑ S ∈ U.powerset, 2 ^ (U \ S).card := by
      apply sum_le_sum
      intro S _
      exact (card_erase_le).trans_eq (card_powerset _)
    _ = 3 ^ U.card := by
      have h := prod_add (fun _ : I => (1 : ℕ)) (fun _ : I => (2 : ℕ)) U
      simpa only [prod_const, one_pow, one_mul, show (1 : ℕ) + 2 = 3 by rfl] using h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_signed_component_error_bound {I J : Type*} [DecidableEq I] [DecidableEq J] (U : Finset I) (V : Finset J)
    (r : Finset I → Finset J → ℂ) (q : Finset I → Finset J → Finset I → Finset J → ℂ)
    (ε : ℝ) (hε : 0 ≤ ε)
    (herr : ∀ S ∈ U.powerset, ∀ T ∈ V.powerset,
      ∀ A ∈ cleanNonemptySubsets (U \ S), ∀ B ∈ cleanNonemptySubsets (V \ T),
        ‖q S T A B - r S T‖ ≤ ε) :
    ‖cleanSignedComponentError U V r q‖ ≤ (3 : ℝ) ^ (U.card + V.card) * ε := by
  have hU : (∑ S ∈ U.powerset, ((cleanNonemptySubsets (U \ S)).card : ℝ)) ≤ 3 ^ U.card := by
    exact_mod_cast clean_admissible_subset_count U
  have hV : (∑ T ∈ V.powerset, ((cleanNonemptySubsets (V \ T)).card : ℝ)) ≤ 3 ^ V.card := by
    exact_mod_cast clean_admissible_subset_count V
  calc
    _ ≤ ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
        ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T),
          ‖(-1 : ℂ) ^ (A.card + B.card) * (q S T A B - r S T)‖ := by
      unfold cleanSignedComponentError
      exact (norm_sum_le _ _).trans (sum_le_sum fun S _ =>
        (norm_sum_le _ _).trans (sum_le_sum fun T _ =>
          (norm_sum_le _ _).trans (sum_le_sum fun A _ => norm_sum_le _ _)))
    _ ≤ ∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
        ∑ A ∈ cleanNonemptySubsets (U \ S), ∑ B ∈ cleanNonemptySubsets (V \ T), ε := by
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro T hT
      apply sum_le_sum
      intro A hA
      apply sum_le_sum
      intro B hB
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using herr S hS T hT A hA B hB
    _ = (∑ S ∈ U.powerset, ((cleanNonemptySubsets (U \ S)).card : ℝ)) *
        (∑ T ∈ V.powerset, ((cleanNonemptySubsets (V \ T)).card : ℝ)) * ε := by
      simp only [sum_const, nsmul_eq_mul]
      simp_rw [← mul_sum]
      rw [← sum_mul, ← sum_mul]
      ring
    _ ≤ (3 : ℝ) ^ U.card * 3 ^ V.card * ε := by
      apply mul_le_mul_of_nonneg_right _ hε
      exact mul_le_mul hU hV (sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]
end
section
open Finset
open scoped Classical
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (hμ : ∀ i x, 0 ≤ μ i x)
  (hmass : ∀ i, ∑ y, μ i y = 1)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ hμ hmass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_component_norm_le
    (U S : Finset I) (hS : S ⊆ U) (f : (∀ i, X i) → ℂ) :
    Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ S U.toList f)) ≤
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) := by
  apply Real.sqrt_le_sqrt
  exact finite_coordinate_component_energy_le μ hμ hmass U.toList (nodup_toList U) S
    (by simpa using hS) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_comparison_error_uniform
    (U V S T : Finset I) (hS : S ⊆ U) (hT : T ⊆ V)
    (f g : (∀ i, X i) → ℂ) (ε : ℝ) (hε : 0 ≤ ε) (e : ℂ)
    (he : ‖e‖ ≤ ε *
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ S U.toList f)) *
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) (finiteCoordinateComponent μ T V.toList g))) :
    ‖e‖ ≤ ε * Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) f) *
      Real.sqrt (finiteWeightedEnergy (finiteProductWeight μ) g) := by
  exact he.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (finite_probe_component_norm_le μ hμ hmass U S hS f) hε)
    (finite_probe_component_norm_le μ hμ hmass V T hT g)
    (Real.sqrt_nonneg _) (mul_nonneg hε (Real.sqrt_nonneg _)))
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_of_independent {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (i : I) (hmass : ∑ y, μ i y = 1) (h : (∀ j, X j) → ℂ)
    (hi : ∀ x y, h (Function.update x i y) = h x) :
    finiteCoordinateAverage μ i h = h := by
  funext x
  rw [finite_coordinate_average_update]
  simp_rw [hi]
  rw [← sum_mul]
  have hm : (∑ y, (μ i y : ℂ)) = 1 := by exact_mod_cast hmass
  rw [hm, one_mul]
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (hmass : ∀ i, ∑ y, μ i y = 1)
  (U S : Finset I)
  (hS : S ⊆ U)
  (i : I)
  (hiS : i ∈ S)
  (f h : (∀ j, X j) → ℂ)
  (hi : ∀ x y, h (Function.update x i y) = h x)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ hmass U S hS i hiS f h hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_component_pairing_zero_left  :
    (∑ x, (finiteProductWeight μ x : ℂ) *
      ((starRingEnd ℂ) (finiteCoordinateComponent μ S U.toList f x) * h x)) = 0 := by
  have he := finite_coordinate_average_selfadjoint μ i
    (finiteCoordinateComponent μ S U.toList f) h
  rw [finite_coordinate_component_average μ hmass S U.toList i
    (by simpa using hS hiS), if_pos hiS,
    finite_coordinate_average_of_independent μ i (hmass i) h hi] at he
  simpa only [Pi.zero_apply, map_zero, zero_mul, mul_zero, sum_const_zero] using he.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_component_pairing_zero_right  :
    (∑ x, (finiteProductWeight μ x : ℂ) *
      ((starRingEnd ℂ) (h x) * finiteCoordinateComponent μ S U.toList f x)) = 0 := by
  have he := finite_coordinate_average_selfadjoint μ i h
    (finiteCoordinateComponent μ S U.toList f)
  rw [finite_coordinate_average_of_independent μ i (hmass i) h hi,
    finite_coordinate_component_average μ hmass S U.toList i
      (by simpa using hS hiS), if_pos hiS] at he
  simpa only [Pi.zero_apply, mul_zero, sum_const_zero] using he
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanRawPairing {X : Type*} [Fintype X]
    (w : X → ℝ) (k f g : X → ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * (starRingEnd ℂ) (f x) * g x * k x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanKernelPairing {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (K : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) : ℂ :=
  ∑ x, ∑ y, (w x : ℂ) * (starRingEnd ℂ) (f x) * K x y * g y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_raw_pairing_sum_left {A X : Type*} [Fintype X]
    (s : Finset A) (w : X → ℝ) (k : X → ℂ) (F : A → X → ℂ) (g : X → ℂ) :
    cleanRawPairing w k (∑ a ∈ s, F a) g = ∑ a ∈ s, cleanRawPairing w k (F a) g := by
  simp only [cleanRawPairing, Finset.sum_apply, map_sum, mul_sum, sum_mul]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_raw_pairing_sum_right {A X : Type*} [Fintype X]
    (s : Finset A) (w : X → ℝ) (k f : X → ℂ) (H : A → X → ℂ) :
    cleanRawPairing w k f (∑ a ∈ s, H a) = ∑ a ∈ s, cleanRawPairing w k f (H a) := by
  simp only [cleanRawPairing, Finset.sum_apply, mul_sum, sum_mul]
  rw [sum_comm]
section
variable
  {A X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (s : Finset A)
  (w : X → ℝ)
include A X Y sharedInstance1 sharedInstance2 s w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_sum_left  (K : X → Y → ℂ) (F : A → X → ℂ) (g : Y → ℂ) :
    cleanKernelPairing w K (∑ a ∈ s, F a) g = ∑ a ∈ s, cleanKernelPairing w K (F a) g := by
  simp only [cleanKernelPairing, Finset.sum_apply, map_sum, mul_sum, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset Y))]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_sum_right  (K : X → Y → ℂ) (f : X → ℂ) (H : A → Y → ℂ) :
    cleanKernelPairing w K f (∑ a ∈ s, H a) = ∑ a ∈ s, cleanKernelPairing w K f (H a) := by
  simp only [cleanKernelPairing, Finset.sum_apply, mul_sum]
  simp_rw [sum_comm (s := (univ : Finset Y))]
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_sum_kernel  (K : A → X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) :
    cleanKernelPairing w (∑ a ∈ s, K a) f g = ∑ a ∈ s, cleanKernelPairing w (K a) f g := by
  simp only [cleanKernelPairing, Finset.sum_apply, mul_sum, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset Y))]
  rw [sum_comm]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_pairing_smul_kernel {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X → ℝ) (K : X → Y → ℂ) (f : X → ℂ) (g : Y → ℂ) (a : ℂ) :
    cleanKernelPairing w (a • K) f g = a * cleanKernelPairing w K f g := by
  simp only [cleanKernelPairing, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance3 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (U : Finset I)
  (f : (∀ i, X i) → ℂ)
include I sharedInstance1 X sharedInstance3 μ U f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_component_sum  :
    (∑ S ∈ U.powerset, finiteCoordinateComponent μ S U.toList f) = f := by
  simpa using finite_coordinate_component_sum μ U.toList U.nodup_toList f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_component_erase_sum  :
    (∑ S ∈ U.powerset.erase U, finiteCoordinateComponent μ S U.toList f) =
      f - finiteCoordinateComponent μ U U.toList f := by
  apply eq_sub_iff_add_eq.mpr
  rw [sum_erase_add _ _ (show U ∈ U.powerset by simp), clean_component_sum]
end
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (U V : Finset I)
  (w : (∀ i, X i) → ℝ)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ U V w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_raw_component_pairing_sum  (k f g : (∀ i, X i) → ℂ) :
    (∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
      cleanRawPairing w k (finiteCoordinateComponent μ S U.toList f)
        (finiteCoordinateComponent μ T V.toList g)) = cleanRawPairing w k f g := by
  simp_rw [← clean_raw_pairing_sum_right, clean_component_sum]
  rw [← clean_raw_pairing_sum_left, clean_component_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_kernel_component_pairing_sum  (K : (∀ i, X i) → (∀ i, X i) → ℂ)
    (f g : (∀ i, X i) → ℂ) :
    (∑ S ∈ U.powerset, ∑ T ∈ V.powerset,
      cleanKernelPairing w K (finiteCoordinateComponent μ S U.toList f)
        (finiteCoordinateComponent μ T V.toList g)) = cleanKernelPairing w K f g := by
  simp_rw [← clean_kernel_pairing_sum_right, clean_component_sum]
  rw [← clean_kernel_pairing_sum_left, clean_component_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_raw_component_exceptional_pairing  (k f g : (∀ i, X i) → ℂ) :
    (∑ T ∈ V.powerset,
      cleanRawPairing w k (finiteCoordinateComponent μ U U.toList f)
        (finiteCoordinateComponent μ T V.toList g)) +
      (∑ S ∈ U.powerset.erase U,
        cleanRawPairing w k (finiteCoordinateComponent μ S U.toList f)
          (finiteCoordinateComponent μ V V.toList g)) =
      cleanRawPairing w k (finiteCoordinateComponent μ U U.toList f) g +
        cleanRawPairing w k (f - finiteCoordinateComponent μ U U.toList f)
          (finiteCoordinateComponent μ V V.toList g) := by
  rw [← clean_raw_pairing_sum_right, clean_component_sum,
    ← clean_raw_pairing_sum_left, clean_component_erase_sum]
end
end
section
open Finset Classical
universe uJ uK uG uP uA
section
variable {J : Type uJ} {K : Type uK} {G : Type uG} {P : G → Type uP}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullPermutationMixedEvent : Option (J ⊕ K) →
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → Type _
  | none, _ => ULift.{max uA uP} (FullActiveSlotPermutations M)
  | some k, s => FullMixedMemoryEvent n S B A Δ D k s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev fullPermutationMixedEventFintype [Fintype G] [DecidableEq G]
    [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
    (k : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    Fintype (FullPermutationMixedEvent n S B A Δ D k s) := by
  cases k with
  | none => dsimp [FullPermutationMixedEvent]; infer_instance
  | some k => exact fullMixedMemoryEventFintype n S B A Δ D k s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationMixedEventTarget (k : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullPermutationMixedEvent n S B A Δ D k s →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B :=
  match k with
  | none => fun e => fullActivePermutation e.down s
  | some k => fullMixedMemoryEventTarget n S B A Δ D k s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationMixedEventWeight [Fintype G] [DecidableEq G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (k : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullPermutationMixedEvent n S B A Δ D k s → ℝ :=
  match k with
  | none => fun e => fullActivePermutationWeight M e.down
  | some k => fullMixedMemoryEventWeight n S B A Δ D ω μ q ρ V k s
end
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_div_real_bound_le_one {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (hz : ‖z‖ ≤ c) :
    ‖z / (c : ℂ)‖ ≤ 1 := by
  by_cases hzero : c = 0
  · simp [hzero]
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact (div_le_one (lt_of_le_of_ne hc (Ne.symm hzero))).mpr hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_bound_mul_div_eq {z : ℂ} {c : ℝ} (hz : ‖z‖ ≤ c) :
    (c : ℂ) * (z / (c : ℂ)) = z := by
  by_cases hzero : c = 0
  · have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm (hzero ▸ hz) (norm_nonneg _))
    simp [hzero, hz0]
  · have hc : (c : ℂ) ≠ 0 := by exact_mod_cast hzero
    exact mul_div_cancel₀ z hc
section
variable
  {K X : Type*}
  (E : K → X → Type*)
  [sharedInstance2 : ∀ k x, Fintype (E k x)]
  (target : ∀ k x, E k x → X)
  (w : ∀ k x, E k x → ℝ)
  (ks : List K)
  (phase : ∀ x, FiniteEventPath E target ks x → ℂ)
include K X E sharedInstance2 target w ks phase
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_phase_mul  (c : ℂ) (f : X → ℂ) (x : X) :
    finiteEventPathAction E target w ks (fun y p => c * phase y p) f x =
      c * finiteEventPathAction E target w ks phase f x := by
  simp only [finiteEventPathAction, mul_sum]
  apply sum_congr rfl
  intro p _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_phase_normalize  (c : ℝ)
    (hphase : ∀ x p, ‖phase x p‖ ≤ c) (f : X → ℂ) (x : X) :
    finiteEventPathAction E target w ks phase f x =
      (c : ℂ) * finiteEventPathAction E target w ks (fun y p => phase y p / (c : ℂ)) f x := by
  rw [← finite_event_path_phase_mul]
  congr 1
  funext y p
  exact (real_bound_mul_div_eq (hphase y p)).symm
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_absorb_input_permutation
    {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ) (τ : FullActiveSlotPermutations M) :
    fullActiveAverage (fun x => f (fullActivePermutation τ x)) = fullActiveAverage f := by
  funext x
  simp only [fullActiveAverage, fullActivePermutation_mul, fullActivePermutationWeight]
  exact Equiv.sum_comp (Equiv.mulRight τ)
    (fun σ => (((Fintype.card (FullActiveSlotPermutations M) : ℝ)⁻¹ : ℝ) : ℂ) *
      f (fullActivePermutation σ x))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finitePartitionEquiv {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (S : Finset I) (T : Finset J)
    (left : S ≃ T) (right : ↥(Sᶜ) ≃ ↥(Tᶜ)) : I ≃ J where
  toFun x := if hx : x ∈ S then (left ⟨x, hx⟩).val
    else (right ⟨x, mem_compl.mpr hx⟩).val
  invFun y := if hy : y ∈ T then (left.symm ⟨y, hy⟩).val
    else (right.symm ⟨y, mem_compl.mpr hy⟩).val
  left_inv x := by
    by_cases hx : x ∈ S
    · simp only [dif_pos hx]
      have hy := (left ⟨x, hx⟩).property
      rw [dif_pos hy]
      exact congrArg Subtype.val (left.symm_apply_apply ⟨x, hx⟩)
    · simp only [dif_neg hx]
      have hy := mem_compl.mp (right ⟨x, mem_compl.mpr hx⟩).property
      rw [dif_neg hy]
      exact congrArg Subtype.val (right.symm_apply_apply ⟨x, mem_compl.mpr hx⟩)
  right_inv y := by
    by_cases hy : y ∈ T
    · simp only [dif_pos hy]
      have hx := (left.symm ⟨y, hy⟩).property
      rw [dif_pos hx]
      exact congrArg Subtype.val (left.apply_symm_apply ⟨y, hy⟩)
    · simp only [dif_neg hy]
      have hx := mem_compl.mp (right.symm ⟨y, mem_compl.mpr hy⟩).property
      rw [dif_neg hx]
      exact congrArg Subtype.val (right.apply_symm_apply ⟨y, mem_compl.mpr hy⟩)
section
variable
  {I J : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype J]
  [sharedInstance3 : DecidableEq I]
  [sharedInstance4 : DecidableEq J]
  (S : Finset I)
  (T : Finset J)
  (left : S ≃ T)
  (right : ↥(Sᶜ) ≃ ↥(Tᶜ))
include I J sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 S T left right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_partition_equiv_left  (i : S) :
    finitePartitionEquiv S T left right i.val = (left i).val := by
  simp only [finitePartitionEquiv, Equiv.coe_fn_mk, dif_pos i.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_partition_equiv_right  (i : ↥(Sᶜ)) :
    finitePartitionEquiv S T left right i.val = (right i).val := by
  simp only [finitePartitionEquiv, Equiv.coe_fn_mk, dif_neg (mem_compl.mp i.property)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_partition_equiv_mem_iff  (x : I) :
    finitePartitionEquiv S T left right x ∈ T ↔ x ∈ S := by
  by_cases hx : x ∈ S
  · have he := finite_partition_equiv_left S T left right ⟨x, hx⟩
    rw [he]
    exact iff_of_true (left ⟨x, hx⟩).property hx
  · have he := finite_partition_equiv_right S T left right ⟨x, mem_compl.mpr hx⟩
    rw [he]
    exact iff_of_false (mem_compl.mp (right ⟨x, mem_compl.mpr hx⟩).property) hx
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def activeEmbeddingSizeCast {P : Type*} {t u : ℕ} (h : t = u)
    (source : Fin t ↪ P) : Fin u ↪ P := h ▸ source
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_embedding_size_cast_apply {P : Type*} {t u : ℕ}
    (h : t = u) (source : Fin t ↪ P) (i : Fin u) :
    activeEmbeddingSizeCast h source i = source (finCongr h.symm i) := by
  subst u
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_bounded_edge_events_size_cast {P : Type*}
    [Fintype P] [DecidableEq P] (n : P → ℕ) (Δ D : ℤ) {t u : ℕ} (h : t = u) (B : ℕ)
    (source target : Fin t ↪ P)
    (hsource : ∀ i, ¬ (n (source i) : ℤ) ∣ D)
    (htarget : ∀ i, ¬ (n (target i) : ℤ) ∣ D)
    (H : Finset P) (q : BoundedOrderedTuple (UnrestrictedResidueParticle n) B)
    (β : P → ℝ) (ρ V : ℝ)
    (F : Finset P → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    globalBirthEdgeRawRow source target (fun p => (Δ : ZMod (n p))) H q.2
      (globalBirthRawHitIndices (fun p => (Δ : ZMod (n p)))
        (boundedOrderedTupleToFinite q)) β ρ V B F =
    ∑ e : UnrestrictedBoundedEvent n Δ D u B (activeEmbeddingSizeCast h source, q),
      (unrestrictedBoundedEventWeight n Δ D (fun p => β p / V) ρ V u B
        (activeEmbeddingSizeCast h source, q) e : ℂ) *
      globalBirthBoundedEdgePhase n Δ D u B (activeEmbeddingSizeCast h target) H
        (activeEmbeddingSizeCast h source, q) e.1 e.2.1 e.2.2.1 e.2.2.2 *
      F (H ∪ univ.image (unrestrictedBoundedEventTarget n Δ D u B
          (activeEmbeddingSizeCast h source, q) e).1)
        (boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget n Δ D u B
          (activeEmbeddingSizeCast h source, q) e).2) := by
  subst u
  exact global_birth_edge_raw_row_bounded_events n Δ D t B source target hsource htarget H q β ρ V F
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMemoryVacuum {G : Type*} {P Z : G → Type*}
    {M : G → ℕ} {B : ℕ} (x : ProductBoundedOrderedState P Z M B) : ℂ :=
  if ∀ g, (x g).2.1.val = 0 then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullMemoryVacuum_symmetric {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} :
    ProductMemorySymmetric (fullMemoryVacuum (P := P) (Z := Z) (M := M) (B := B)) := by
  intro x g τ
  have hlen (i : G) : (productMemoryPermuteAt x g τ i).2.1.val = (x i).2.1.val := by
    by_cases hi : i = g
    · subst i
      simp [productMemoryPermuteAt]
    · simp [productMemoryPermuteAt, hi]
  simp only [fullMemoryVacuum, hlen]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullMemoryVacuum_norm_sq {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z M B) :
    ‖fullMemoryVacuum x‖ ^ 2 =
      ∏ g, (if (x g).2.1.val = 0 then (1 : ℝ) else 0) := by
  rw [Fintype.prod_ite_zero]
  by_cases h : ∀ g, (x g).2.1.val = 0
  · simp only [fullMemoryVacuum, if_pos h, norm_one, one_pow, prod_const_one]
  · simp only [fullMemoryVacuum, if_neg h, norm_zero]
    norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_empty_memory_mass {Z : Type*} [Fintype Z]
    (ν : Z → ℝ) (B : ℕ) :
    (∑ q : BoundedOrderedTuple Z B,
      boundedOrderedMemoryWeight ν q * (if q.1.val = 0 then 1 else 0)) = 1 := by
  rw [Fintype.sum_sigma, sum_eq_single (0 : Fin (B + 1))]
  · change (∑ y : Fin 0 → Z,
      ((∏ j, ν (y j)) / (Nat.factorial 0 : ℝ)) * (if 0 = 0 then 1 else 0)) = 1
    simp [Fintype.prod_empty]
  · intro N _ hN
    have hval : N.val ≠ 0 := fun h => hN (Fin.ext h)
    simp [hval]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_empty_state_mass {P Z : Type*} [Fintype P] [Fintype Z]
    (μ : P → ℝ) (ν : Z → ℝ) (M B : ℕ) :
    (∑ s : BoundedOrderedState P Z M B,
      boundedOrderedStateWeight μ ν s * (if s.2.1.val = 0 then 1 else 0)) =
      (∑ p, μ p) ^ M := by
  rw [Fintype.sum_prod_type]
  simp only [boundedOrderedStateWeight, mul_assoc, ← mul_sum, bounded_empty_memory_mass, mul_one]
  exact (Fintype.sum_pow μ M).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullMemoryVacuum_energy {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (M : G → ℕ) (B : ℕ) :
    finiteWeightedEnergy (productMemoryWeight μ ν)
      (fullMemoryVacuum (M := M) (B := B)) =
      ∏ g, (∑ p, μ g p) ^ M g := by
  unfold finiteWeightedEnergy productMemoryWeight
  simp only [fullMemoryVacuum_norm_sq, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun g (s : BoundedOrderedState (P g) (Z g) (M g) B) =>
    boundedOrderedStateWeight (μ g) (ν g) s * (if s.2.1.val = 0 then (1 : ℝ) else 0))]
  apply prod_congr rfl
  intro g _
  exact bounded_empty_state_mass (μ g) (ν g) (M g) B
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_log_factor_le (Q : ℕ) (a : ℝ) (hQ : 0 < Q)
    (ha : 1 ≤ Real.log a) :
    1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a ≤ 2 * (Q : ℝ) ^ 2 := by
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQsq : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hQcast : ((Q * Q : ℕ) : ℝ) = (Q : ℝ) ^ 2 := by push_cast; ring
  rw [hQcast]
  have hlog0 : 0 ≤ Real.log ((Q : ℝ) ^ 2) := Real.log_nonneg hQsq
  have hlog : Real.log ((Q : ℝ) ^ 2) ≤ (Q : ℝ) ^ 2 := Real.log_le_self (by positivity)
  have hdiv : Real.log ((Q : ℝ) ^ 2) / Real.log a ≤ Real.log ((Q : ℝ) ^ 2) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log a)).mpr
    exact le_mul_of_one_le_right hlog0 ha
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_kernel_reproduction_error_majorant (c C q v x L : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hL : 1 < L) (Q : ℕ) (V ξ a : ℝ)
    (hQ : 0 < Q) (hQbound : (Q : ℝ) ≤ L ^ q)
    (hV : L ^ (-v) ≤ V) (hξ : L ^ (-x) ≤ ξ) (ha : Real.exp (L ^ c) ≤ a) :
    ((Q * Q : ℕ) : ℝ) *
        (((C / V) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a)) / ξ) ≤
      (2 * C) * Real.exp (-(1 / 32 : ℝ) * L ^ c) * L ^ (4 * q + v + x) := by
  have hL0 : 0 < L := by linarith
  have hV0 : 0 < V := (Real.rpow_pos_of_pos hL0 (-v)).trans_le hV
  have hξ0 : 0 < ξ := (Real.rpow_pos_of_pos hL0 (-x)).trans_le hξ
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have halog : 1 ≤ Real.log a := by
    have hh := Real.log_le_log (Real.exp_pos (L ^ c)) ha
    rw [Real.log_exp] at hh
    exact (Real.one_le_rpow hL.le hc.le).trans hh
  have hVinv : 1 / V ≤ L ^ v := by
    calc
      _ ≤ 1 / L ^ (-v) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 (-v)) hV
      _ = _ := by rw [Real.rpow_neg hL0.le]; simp
  have hξinv : 1 / ξ ≤ L ^ x := by
    calc
      _ ≤ 1 / L ^ (-x) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 (-x)) hξ
      _ = _ := by rw [Real.rpow_neg hL0.le]; simp
  have hadecay : a ^ (-(1 : ℝ) / 32) ≤ Real.exp (-(1 / 32 : ℝ) * L ^ c) := by
    calc
      _ ≤ (Real.exp (L ^ c)) ^ (-(1 : ℝ) / 32) :=
        Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) ha (by norm_num)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  have hQsq : (Q : ℝ) ^ 2 ≤ (L ^ q) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Q) hQbound 2
  have hlogbound : 1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a ≤ 2 * (L ^ q) ^ 2 :=
    (prime_kernel_log_factor_le Q a hQ halog).trans (by linarith)
  have hlog0 : 0 ≤ 1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a := by
    have hQQ : (1 : ℝ) ≤ ((Q * Q : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ Q * Q by nlinarith)
    have hh := Real.log_nonneg hQQ
    positivity
  calc
    _ = (Q : ℝ) ^ 2 * C * (1 / V) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a) * (1 / ξ) := by
      push_cast
      ring
    _ ≤ (L ^ q) ^ 2 * C * L ^ v * Real.exp (-(1 / 32 : ℝ) * L ^ c) *
        (2 * (L ^ q) ^ 2) * L ^ x := by
      gcongr
    _ = _ := by
      rw [show 4 * q + v + x = q + q + v + q + q + x by ring]
      simp only [Real.rpow_add hL0]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_kernel_reproduction_error_small (c C q v x D : ℝ)
    (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ (Q : ℕ) (V ξ a : ℝ), 0 < Q →
      (Q : ℝ) ≤ L ^ q → L ^ (-v) ≤ V → L ^ (-x) ≤ ξ → Real.exp (L ^ c) ≤ a →
      ((Q * Q : ℕ) : ℝ) *
        (((C / V) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log ((Q * Q : ℕ) : ℝ) / Real.log a)) / ξ) ≤ L ^ (-D) := by
  filter_upwards [eventually_exp_neg_rpow_mul_rpow_le hc (by norm_num : (0 : ℝ) < 1 / 32)
      (4 * q + v + x + 1) D,
    eventually_gt_atTop (1 : ℝ), eventually_ge_atTop (2 * C)] with L hdecay hL hCL
  intro Q V ξ a hQ hQbound hV hξ ha
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ (2 * C) * Real.exp (-(1 / 32 : ℝ) * L ^ c) * L ^ (4 * q + v + x) :=
      prime_kernel_reproduction_error_majorant c C q v x L hc hC hL Q V ξ a
        hQ hQbound hV hξ ha
    _ ≤ L * Real.exp (-(1 / 32 : ℝ) * L ^ c) * L ^ (4 * q + v + x) := by
      gcongr
    _ = Real.exp (-(1 / 32 : ℝ) * L ^ c) * L ^ (4 * q + v + x + 1) := by
      rw [Real.rpow_add hL0 (4 * q + v + x) 1, Real.rpow_one]
      ring
    _ ≤ L ^ (-D) := hdecay
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_subtype_sum_eq_of_zero_off {X M : Type*} [Fintype X] [AddCommMonoid M]
    (S : X → Prop) [DecidablePred S] (F : X → M) (hF : ∀ x, ¬ S x → F x = 0) :
    (∑ x : {x // S x}, F x.val) = ∑ x, F x := by
  exact (Finset.sum_congr_set {x | S x} F (fun x => F x.val) (fun _ _ => rfl) hF).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_subtype_sum_le_of_nonneg {X : Type*} [Fintype X]
    (S : X → Prop) [DecidablePred S] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (∑ x : {x // S x}, w x.val) ≤ ∑ x, w x := by
  rw [← Finset.sum_subtype (Finset.univ.filter S) (by simp)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun x _ _ => hw x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_subtype_fiber_mass_le {X : Type*} [Fintype X]
    (S : X → Prop) [DecidablePred S] (π : X → ℕ) (μ : X → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (m : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : {x // S x} => π x.val = m), μ x.val) ≤
      ∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x := by
  simp only [Finset.sum_filter]
  exact finite_subtype_sum_le_of_nonneg S (fun x => if π x = m then μ x else 0)
    (fun x => by split_ifs; exact hμ x; exact le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_test_support_energy {X : Type*} [Fintype X]
    (μ : X → ℝ) (f : X → ℂ) :
    (∑ x : {x // f x ≠ 0}, μ x.val * ‖f x.val‖ ^ 2) =
      ∑ x, μ x * ‖f x‖ ^ 2 := by
  apply finite_subtype_sum_eq_of_zero_off (fun x => f x ≠ 0) (fun x => μ x * ‖f x‖ ^ 2)
  intro x hx
  have hf : f x = 0 := not_not.mp hx
  simp [hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_test_support_bilinear {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (f : X → ℂ) (g : Y → ℂ) (K : X → Y → ℂ) :
    (∑ x : {x // f x ≠ 0}, ∑ y : {y // g y ≠ 0},
      ((μ x.val : ℂ) * f x.val) * ((ν y.val : ℂ) * g y.val) * K x.val y.val) =
      ∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y := by
  calc
    _ = ∑ x : {x // f x ≠ 0}, ∑ y,
        ((μ x.val : ℂ) * f x.val) * ((ν y : ℂ) * g y) * K x.val y := by
      apply Finset.sum_congr rfl
      intro x _
      apply finite_subtype_sum_eq_of_zero_off (fun y => g y ≠ 0)
        (fun y => ((μ x.val : ℂ) * f x.val) * ((ν y : ℂ) * g y) * K x.val y)
      intro y hy
      have hg : g y = 0 := not_not.mp hy
      simp [hg]
    _ = _ := by
      apply finite_subtype_sum_eq_of_zero_off (fun x => f x ≠ 0)
        (fun x => ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K x y)
      intro x hx
      have hf : f x = 0 := not_not.mp hx
      simp [hf]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_log_distance_le_factor_two {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hlog : |Real.log p - Real.log q| ≤ Real.log 2) :
    q / 2 ≤ p ∧ p ≤ 2 * q := by
  have hh := abs_le.mp hlog
  have hq2 : 0 < 2 * q := mul_pos (by norm_num) hq
  have hp2 : 0 < 2 * p := mul_pos (by norm_num) hp
  have hupper : Real.log p ≤ Real.log (2 * q) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hq.ne']
    linarith
  have hlower : Real.log q ≤ Real.log (2 * p) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
    linarith
  have hu := (Real.log_le_log_iff hp hq2).mp hupper
  have hl := (Real.log_le_log_iff hq hp2).mp hlower
  constructor <;> linarith
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_component_append {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (A : Finset I) (is js : List I) (f : (∀ i, X i) → ℂ) :
    finiteCoordinateComponent μ A (is ++ js) f =
      finiteCoordinateComponent μ A is (finiteCoordinateComponent μ A js f) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, finiteCoordinateComponent, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probe_after_tail_component {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (A B : Finset I) (hAB : Disjoint A B) (f : (∀ i, X i) → ℂ) :
    finiteCoordinateComponent μ A A.toList (finiteCoordinateComponent μ ∅ B.toList f) =
      finiteCoordinateComponent μ A (A ∪ B).toList f := by
  have hinner : finiteCoordinateComponent μ A B.toList f =
      finiteCoordinateComponent μ ∅ B.toList f := by
    apply finite_coordinate_component_congr
    intro i hi
    have hiB : i ∈ B := mem_toList.mp hi
    have hiA : i ∉ A := fun hiA => disjoint_left.mp hAB hiA hiB
    simp [hiA]
  rw [← hinner, ← finite_coordinate_component_append]
  apply finite_coordinate_component_perm
  have hdis : List.Disjoint A.toList B.toList := by
    intro i hiA hiB
    exact disjoint_left.mp hAB (mem_toList.mp hiA) (mem_toList.mp hiB)
  have hn : (A.toList ++ B.toList).Nodup := A.nodup_toList.append B.nodup_toList hdis
  apply List.perm_of_nodup_nodup_toFinset_eq hn (A ∪ B).nodup_toList
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_probe_tensor_tail_energy {G : Type*} [Fintype G] [DecidableEq G]
    {I X : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)] [∀ g, Fintype (X g)]
    (μ : ∀ g, X g → ℝ) (hμ : ∀ g x, 0 ≤ μ g x) (hmass : ∀ g, ∑ x, μ g x = 1)
    (A B : ∀ g, Finset (I g)) (hAB : ∀ g, Disjoint (A g) (B g))
    (m ell : ℕ) (hm : 0 < m) (hA : ∀ g, (A g).card = m) (hB : ∀ g, (B g).card = ell)
    (s t : Finset G) (f : (∀ g, I g → X g) → ℂ) (hf : ∀ g, finiteGroupSlotSymmetric g f) :
    finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)))
      (finiteCoordinateFinsetAction (fun g v => finiteCoordinateComponent (fun _ : I g => μ g)
        ∅ (B g).toList v) t
        (finiteCoordinateFinsetAction (fun g v => finiteCoordinateComponent (fun _ : I g => μ g)
          (A g) (A g ∪ B g).toList v) s f)) ≤
      (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) *
        finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  exact (finite_tensor_averaging_energy_le μ hμ hmass B t _).trans
    (finite_symmetric_probe_tensor_uniform μ hμ hmass A B hAB m ell hm hA hB s f hf)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dvd_twice_add_one_iff_zmod (d u : ℕ) :
    d ∣ 2 * u + 1 ↔ (-2 : ZMod d) * (u : ZMod d) = 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h <;> linear_combination -h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeICharacterSum {Ω : Type*} (T : Finset Ω)
    (μ : Ω → ℂ) (value : Ω → ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : ℂ :=
  ∑ t ∈ T, μ t * χ (value t : ZMod d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeINonprincipalRemainder {Ω : Type*} (d : ℕ) (T : Finset Ω)
    (μ : Ω → ℂ) (value : Ω → ℕ) : ℂ := by
  classical
  exact ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
    χ (-2 : ZMod d) * typeICharacterSum T μ value χ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeINonprincipalNormSum {Ω : Type*} (d : ℕ) (T : Finset Ω)
    (μ : Ω → ℂ) (value : Ω → ℕ) : ℝ := by
  classical
  exact ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
    ‖typeICharacterSum T μ value χ‖
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_character_expansion {Ω : Type*} (d : ℕ) [NeZero d]
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    (d.totient : ℂ) * (∑ t ∈ T.filter (fun t => d ∣ 2 * value t + 1), μ t) =
      ∑ χ : DirichletCharacter ℂ d,
        χ (-2 : ZMod d) * typeICharacterSum T μ value χ := by
  classical
  symm
  calc
    _ = ∑ t ∈ T, μ t * ∑ χ : DirichletCharacter ℂ d,
        χ ((-2 : ZMod d) * (value t : ZMod d)) := by
      simp only [typeICharacterSum, mul_sum, map_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro χ _
      ring
    _ = ∑ t ∈ T, μ t * (if d ∣ 2 * value t + 1 then (d.totient : ℂ) else 0) := by
      apply sum_congr rfl
      intro t _
      rw [DirichletCharacter.sum_characters_eq]
      simp only [← dvd_twice_add_one_iff_zmod]
    _ = _ := by rw [sum_filter, mul_sum]; apply sum_congr rfl; intro t _; split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeI_principal_character_sum {Ω : Type*} (d : ℕ)
    (T : Finset Ω) (μ : Ω → ℂ) (value : Ω → ℕ) :
    typeICharacterSum T μ value (1 : DirichletCharacter ℂ d) =
      ∑ t ∈ T.filter (fun t => (value t).Coprime d), μ t := by
  classical
  rw [typeICharacterSum, sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases hcop : (value t).Coprime d
  · rw [if_pos hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
  · rw [if_neg hcop, MulChar.map_nonunit _ (by simpa only [ZMod.isUnit_iff_coprime] using hcop), mul_zero]
end
end Bounty
end
