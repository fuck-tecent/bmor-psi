import Conjectures.Erdos.P1057.Part035

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_pair_sieve_residues_card (m : ℕ) (hm : 0 < m) (A : Finset (ℕ × ℕ))
    (hA : ∀ v ∈ A, v.1 < m ∧ v.2 < m) (P : Finset ℕ) (B : ℕ → Finset (ℕ × ℕ))
    (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m)
    (hB : ∀ p ∈ P, ∀ v ∈ B p, v.1 < p ∧ v.2 < p) :
    (natPairSieveResidues m A P B).card = A.card * ∏ p ∈ P, (B p).card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    have heq : natPairSieveResidues m A ∅ B = A := by
      ext v
      simp only [natPairSieveResidues, prod_empty, mul_one, mem_filter,
        Finset.product_eq_sprod, mem_product, mem_range, notMem_empty, false_implies,
        forall_const, and_true]
      constructor
      · rintro ⟨⟨hv1, hv2⟩, hv⟩
        simpa only [Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2, Prod.mk.eta] using hv
      · intro hv
        obtain ⟨hv1, hv2⟩ := hA v hv
        exact ⟨⟨hv1, hv2⟩, by simpa only [Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2, Prod.mk.eta] using hv⟩
    simp only [heq, prod_empty, mul_one]
  | @insert p P hpnot ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hPm' : ∀ q ∈ P, ¬q ∣ m := fun q hq => hPm q (mem_insert_of_mem hq)
    have hB' : ∀ q ∈ P, ∀ v ∈ B q, v.1 < q ∧ v.2 < q :=
      fun q hq => hB q (mem_insert_of_mem hq)
    have hN : 0 < m * ∏ q ∈ P, q := mul_pos hm (prod_pos (fun q hq => (hP' q hq).pos))
    have hmp : m.Coprime p := (hp.coprime_iff_not_dvd.mpr (hPm p (mem_insert_self _ _))).symm
    have hprod : (∏ q ∈ P, q).Coprime p := by
      apply Nat.Coprime.prod_left
      intro q hq
      apply (Nat.coprime_primes (hP' q hq) hp).mpr
      intro heq
      exact hpnot (heq ▸ hq)
    have hcop : (m * ∏ q ∈ P, q).Coprime p := hmp.mul_left hprod
    have hcard := nat_residue_pair_crt_card (m * ∏ q ∈ P, q) p hN hp.pos hcop
      (natPairSieveResidues m A P B) (B p)
      (fun _ hv => nat_pair_sieve_residues_bounds m A P B hv)
      (hB p (mem_insert_self _ _))
    have hperiod : m * ∏ q ∈ insert p P, q = (m * ∏ q ∈ P, q) * p := by
      rw [prod_insert hpnot]
      ring
    have heq : natPairSieveResidues m A (insert p P) B =
        (Finset.product (range ((m * ∏ q ∈ P, q)*p)) (range ((m * ∏ q ∈ P, q)*p))).filter
          (fun v : ℕ × ℕ =>
            (v.1 % (m * ∏ q ∈ P, q), v.2 % (m * ∏ q ∈ P, q)) ∈ natPairSieveResidues m A P B ∧
            (v.1 % p, v.2 % p) ∈ B p) := by
      conv_lhs => unfold natPairSieveResidues
      rw [hperiod]
      apply filter_congr
      intro v _
      rw [nat_pair_sieve_residues_mod m A P B hN v]
      simp only [mem_insert, forall_eq_or_imp]
      tauto
    rw [heq, hcard, ih hP' hPm' hB', prod_insert hpnot]
    ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_local_factor_le {p : ℕ} (hp : 3 ≤ p) (rough banned : Bool) :
    1 - pairSieveDensity p rough banned ≤
      (if rough then (1 - 1/(p : ℝ))^2 else 1) *
      (if banned then (1 - 1/(p : ℝ)) else 1) * (1 + 2/(p : ℝ)^2) := by
  have hpR : (3 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hp0 : (0 : ℝ) < p := by linarith
  have ha : 0 ≤ 1 - 1/(p : ℝ) := sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith))
  have hc : (1 : ℝ) ≤ 1 + 2/(p : ℝ)^2 := le_add_of_nonneg_right (by positivity)
  cases rough <;> cases banned
  · simpa [pairSieveDensity] using hc
  · simpa using pair_sieve_banned_factor_le hp
  · rw [pair_sieve_unbanned_rough_factor p (by omega)]
    simpa using mul_le_mul_of_nonneg_left hc (sq_nonneg (1 - 1/(p : ℝ)))
  · calc
      _ ≤ (1 - 1/(p : ℝ))^3 := pair_sieve_banned_rough_factor_le hp
      _ = (1 - 1/(p : ℝ))^2 * (1 - 1/(p : ℝ)) := by ring
      _ ≤ _ := by
        simpa using mul_le_mul_of_nonneg_left hc (mul_nonneg (sq_nonneg _) ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_sieve_euler_product_le (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p)
    (rough banned : ℕ → Bool) :
    (∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))) ≤
      4 * (∏ p ∈ P.filter (fun p => rough p = true), (1 - 1/(p : ℝ)))^2 *
        (∏ p ∈ P.filter (fun p => banned p = true), (1 - 1/(p : ℝ))) := by
  let a := fun p : ℕ => 1 - 1/(p : ℝ)
  have ha : ∀ p ∈ P, 0 ≤ a p := by
    intro p hp
    have hpR : (3 : ℝ) ≤ p := Nat.cast_le.mpr (hP p hp)
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hbound : (∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))) ≤
      (∏ p ∈ P, (if rough p then (a p)^2 else 1) *
        (if banned p then a p else 1) * (1 + 2/(p : ℝ)^2)) := by
    apply prod_le_prod₀
    · intro p hp
      have hb := (pair_sieve_density_bounds (hP p hp) (rough p) (banned p)).2.1
      linarith
    · intro p hp
      exact pair_sieve_local_factor_le (hP p hp) (rough p) (banned p)
  have hr : (∏ p ∈ P, (if rough p then (a p)^2 else 1)) =
      (∏ p ∈ P.filter (fun p => rough p = true), a p)^2 := by
    rw [← prod_pow, prod_filter]
  have hb : (∏ p ∈ P, (if banned p then a p else 1)) =
      ∏ p ∈ P.filter (fun p => banned p = true), a p := by rw [prod_filter]
  rw [prod_mul_distrib, prod_mul_distrib, hr, hb] at hbound
  have hnonneg : 0 ≤ (∏ p ∈ P.filter (fun p => rough p = true), a p)^2 *
      ∏ p ∈ P.filter (fun p => banned p = true), a p :=
    mul_nonneg (sq_nonneg _) (prod_nonneg (fun p hp => ha p (mem_filter.mp hp).1))
  have hc := finite_pair_euler_correction_le_four P (fun p hp => (by decide : 2 ≤ 3).trans (hP p hp))
  exact hbound.trans ((mul_le_mul_of_nonneg_left hc hnonneg).trans_eq (by ring))
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem avoidance_factor_bounds {p : ℕ} (hp : 2 ≤ p) :
    0 < 1 - 1/(p : ℝ) ∧ 1 - 1/(p : ℝ) ≤ 1 := by
  have hpR : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp
  have hp0 : (0 : ℝ) < p := by linarith
  constructor
  · exact sub_pos.mpr ((div_lt_one hp0).mpr (by linarith))
  · exact sub_le_self _ (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inverse_avoidance_union_le (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hQ : ∀ p ∈ Q, 2 ≤ p) :
    (∏ p ∈ P ∪ Q, (1 - 1/(p : ℝ))⁻¹) ≤
      (∏ p ∈ P, (1 - 1/(p : ℝ))⁻¹) * (∏ p ∈ Q, (1 - 1/(p : ℝ))⁻¹) := by
  have h0 : 0 ≤ ∏ p ∈ P ∪ Q, (1 - 1/(p : ℝ))⁻¹ := by
    apply prod_nonneg
    intro p hp
    have hp2 := (mem_union.mp hp).elim (hP p) (hQ p)
    exact inv_nonneg.mpr (avoidance_factor_bounds hp2).1.le
  have h1 : 1 ≤ ∏ p ∈ P ∩ Q, (1 - 1/(p : ℝ))⁻¹ := by
    apply one_le_prod₀
    intro p hp
    have hb := avoidance_factor_bounds (hP p (mem_inter.mp hp).1)
    exact (one_le_inv₀ hb.1).mpr hb.2
  calc
    _ = (∏ p ∈ P ∪ Q, (1 - 1/(p : ℝ))⁻¹) * 1 := by ring
    _ ≤ (∏ p ∈ P ∪ Q, (1 - 1/(p : ℝ))⁻¹) *
        (∏ p ∈ P ∩ Q, (1 - 1/(p : ℝ))⁻¹) := mul_le_mul_of_nonneg_left h1 h0
    _ = _ := prod_union_inter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inverse_avoidance_insert_two_le (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ insert 2 P, (1 - 1/(p : ℝ))⁻¹) ≤
      2 * (∏ p ∈ P, (1 - 1/(p : ℝ))⁻¹) := by
  have h := inverse_avoidance_union_le {2} P (by simp) hP
  norm_num at h
  simpa only [one_div, prod_inv_distrib] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_avoidance_omission_bound (P Q E : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) (hQ : ∀ p ∈ Q, 2 ≤ p) (hE : ∀ p ∈ E, 2 ≤ p)
    (hcover : Q \ E ⊆ P) :
    (∏ p ∈ P, (1 - 1/(p : ℝ))) ≤
      (∏ p ∈ Q, (1 - 1/(p : ℝ))) * (∏ p ∈ E, (1 - 1/(p : ℝ))⁻¹) := by
  let a := fun p : ℕ => 1 - 1/(p : ℝ)
  have hfirst : (∏ p ∈ P, a p) ≤ ∏ p ∈ Q \ E, a p :=
    prod_le_prod_of_subset_of_le_one₀ hcover (fun p hp => (avoidance_factor_bounds (hP p hp)).1.le)
      (fun p hp _ => (avoidance_factor_bounds (hP p hp)).2)
  have hpart : (∏ p ∈ Q \ E, a p) * (∏ p ∈ Q ∩ E, a p) = ∏ p ∈ Q, a p := by
    have hset : Q \ (Q ∩ E) = Q \ E := by ext p; simp
    rw [← hset]
    exact prod_sdiff inter_subset_left
  have hnz : (∏ p ∈ Q ∩ E, a p) ≠ 0 := by
    exact ne_of_gt (prod_pos (fun p hp => (avoidance_factor_bounds (hQ p (mem_inter.mp hp).1)).1))
  have heq : (∏ p ∈ Q \ E, a p) = (∏ p ∈ Q, a p) * (∏ p ∈ Q ∩ E, (a p)⁻¹) := by
    rw [prod_inv_distrib, ← hpart, mul_assoc, mul_inv_cancel₀ hnz, mul_one]
  have hlast : (∏ p ∈ Q ∩ E, (a p)⁻¹) ≤ ∏ p ∈ E, (a p)⁻¹ := by
    apply prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    · intro p hp
      exact inv_nonneg.mpr (avoidance_factor_bounds (hE p (mem_inter.mp hp).2)).1.le
    · intro p hp _
      have hb := avoidance_factor_bounds (hE p hp)
      exact (one_le_inv₀ hb.1).mpr hb.2
  rw [heq] at hfirst
  exact hfirst.trans (mul_le_mul_of_nonneg_left hlast
    (prod_nonneg (fun p hp => (avoidance_factor_bounds (hQ p hp)).1.le)))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_asymmetric_comparison_kernel_eq_aux_sum
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (active : Finset I)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset I → Finset ℤ) (ζ Θ : ℝ)
    (A B : Finset I) (x y : ∀ i, P i) :
    primeAsymmetricComparisonKernel P V active Q h keptA keptB ζ Θ A B x y =
      if finiteSharedCompatible (active \ (A ∪ B)) x y then
        ∑ d : ∀ i : A, P i.val, ∑ e : ∀ i : B, P i.val,
          ((finiteProductWeight (physicalLabelLaw
              (P := fun i : A => P i.val) (fun i => V i.val)) d *
            finiteProductWeight (physicalLabelLaw
              (P := fun i : B => P i.val) (fun i => V i.val)) e *
            finiteFreshMass (physicalLabelLaw V) (active \ (A ∪ B)) y : ℝ) : ℂ) *
          (primeProductIdealKernel (fun i : A => P i.val) (fun i => V i.val)
              Q h (keptA A) d (finiteCoordinateRestrict A y) *
            primeProductIdealKernel (fun i : B => P i.val) (fun i => V i.val)
              Q h (keptB B) e (finiteCoordinateRestrict B x)) *
          physicalPhase ζ ((∏ i : ↥(active \ (A ∪ B)), (x i.val).val) *
            (∏ i : A, (d i).val) * (∏ i : B, (e i).val)) *
          physicalReturnPhase Θ (((∏ i : ↥(active \ (A ∪ B)), (x i.val).val) *
            (∏ i : A, (d i).val) * (∏ i : B, (e i).val) : ℕ) : ℤ)
      else 0 := by
  unfold primeAsymmetricComparisonKernel finiteAsymmetricComparisonKernel
    finiteAsymmetricKernel
  split_ifs
  · dsimp only
    rw [prime_asymmetric_value_eq_sum]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    simp only [primeTuplePhase, finiteCoordinateRestrict, Complex.ofReal_mul]
    ring
  · rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimeCoefficient
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (source target : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) : ℂ :=
  primeProductIdealKernel (fun i : A => P i.val.1) (fun i => V i.val.1)
      Q h keptA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
      (finiteCoordinateRestrict A (repeatedBigFlatEquiv P J ell target)) *
    primeProductIdealKernel (fun i : B => P i.val.1) (fun i => V i.val.1)
      Q h keptB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
      (finiteCoordinateRestrict B (repeatedBigFlatEquiv P J ell source))
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (V : G → ℝ)
  (A B : Finset (RepeatedBigFlatIndex G J ell))
  (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
  (hAB : Disjoint A B)
  (Q : ℕ)
  (h : ℝ)
  (keptA keptB : Finset ℤ)
include G sharedInstance1 sharedInstance2 J ell P V A B hU hAB Q h keptA keptB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_coefficient_split
    (source target : RepeatedBigLists P J ell)
    (a : ∀ i : A, P i.val.1) (b : ∀ i : B, P i.val.1) :
    repeatedBigPrimeCoefficient P V A B hU hAB Q h keptA keptB source target
        ((repeatedBigAuxSplitEquiv P A B hU hAB).symm (a, b)) =
      primeProductIdealKernel (fun i : A => P i.val.1) (fun i => V i.val.1)
        Q h keptA a (finiteCoordinateRestrict A (repeatedBigFlatEquiv P J ell target)) *
      primeProductIdealKernel (fun i : B => P i.val.1) (fun i => V i.val.1)
        Q h keptB b (finiteCoordinateRestrict B (repeatedBigFlatEquiv P J ell source)) := by
  simp only [repeatedBigPrimeCoefficient, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_coefficient_norm_le
    {ξ : ℝ} (hξ : 0 < ξ)
    (hkeptA : ∀ d ∈ keptA, ξ ≤ finiteCellMass
      (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.val.1) (fun i => V i.val.1)))
      (fun x => upperLogCell h (Real.log (∏ i : A, (x i).val : ℕ))) d)
    (hkeptB : ∀ d ∈ keptB, ξ ≤ finiteCellMass
      (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.val.1) (fun i => V i.val.1)))
      (fun x => upperLogCell h (Real.log (∏ i : B, (x i).val : ℕ))) d)
    (source target : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    ‖repeatedBigPrimeCoefficient P V A B hU hAB Q h keptA keptB source target aux‖ ≤
      ((Q * Q : ℕ) / ξ) ^ 2 := by
  unfold repeatedBigPrimeCoefficient
  rw [norm_mul, pow_two]
  apply mul_le_mul
    (prime_ideal_kernel_norm_le _ _ Q h keptA hξ hkeptA _ _)
    (prime_ideal_kernel_norm_le _ _ Q h keptB hξ hkeptB _ _)
    (norm_nonneg _)
  positivity
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_birth_projection
    {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (H : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullMixedLedgerPath n S B A Δ D steps (H, x))
    (a : FullMixedBirthAddress S B steps) :
    fullMixedLedgerPathBornData n S B A Δ D steps (H, x) p a =
      fullMixedPathBornData n S B A Δ D steps x
        (finiteLedgerEventPathEquiv (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D)
          (fullMixedLedgerUpdate n S B A Δ D) steps H x p) a := by
  have h := finite_ledger_event_path_occurrence (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D)
    (fullMixedLedgerUpdate n S B A Δ D) steps H x p a.1
  exact congrArg
    (fun e => fullMixedEventBornData n S B A Δ D (steps.get a.1) e.1 e.2 a.2) h
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_P_mark_product_small {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ∀ g : candidatePIndices c L, candidatePBand (c*L) g.val,
      (∏ g, ((x g).val : ℝ)) ≤ Real.exp (η*L) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_mul_rpow_log_add_le_rpow (a := (2/5 : ℝ)) (b := 1)
    (by norm_num) (by norm_num) hη (2/(5*Real.log 2)) 0] with L hL hsmall
  have hL0 : 0 ≤ L := zero_le_one.trans hL.1
  intro x
  have hpoint : ∀ g : candidatePIndices c L, ((x g).val : ℝ) ≤ Real.exp (L^(2/5 : ℝ)) :=
    fun g => ((hL.2.2.2.2.2 g.val g.property).2.2 (x g).val (x g).property).2.2
  have hexp : ((candidatePIndices c L).card : ℝ) * L^(2/5 : ℝ) ≤ η*L := by
    have h := mul_le_mul_of_nonneg_right hL.2.2.2.1 (Real.rpow_nonneg hL0 (2/5 : ℝ))
    norm_num only [add_zero, Real.rpow_one] at hsmall
    nlinarith only [h, hsmall]
  calc
    _ ≤ ∏ _g : candidatePIndices c L, Real.exp (L^(2/5 : ℝ)) :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun g _ => hpoint g)
    _ = Real.exp (((candidatePIndices c L).card : ℝ) * L^(2/5 : ℝ)) := by
      rw [← Real.exp_sum]
      simp
    _ ≤ _ := Real.exp_le_exp.mpr hexp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_micro_assignment_product_bound {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (r J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ,
      ∀ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) ≤
          Real.exp ((((12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J)+η)*L) := by
  filter_upwards [eventually_candidate_P_mark_product_small hc hη, eventually_ge_atTop (0 : ℝ)] with L hP hL
  intro jStar x
  let xQ : ∀ i, candidateMicroQSlotChoices c L r jStar J i := fun i => x (Sum.inl i)
  let xP : ∀ g : candidatePIndices c L, candidatePBand (c*L) g.val := fun g => x (Sum.inr g)
  have hQ := candidate_micro_Q_product_upper (mul_nonneg hc.le hL) r jStar J xQ
  have hp := hP xP
  have hsplit : (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) =
      (orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) xQ : ℝ) *
        (∏ g, ((xP g).val : ℝ)) := by
    simp only [orderedSlotProduct, Fintype.prod_sum_type, Nat.cast_mul, Nat.cast_prod, xQ, xP]
  rw [hsplit]
  calc
    _ ≤ Real.exp (((12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J)*L) * Real.exp (η*L) :=
      mul_le_mul hQ hp (prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_micro_assignment_size {c : ℝ} (hc : 0 < c) (r J : ℕ)
    (hJ : (12/5 : ℝ)*(r : ℝ)*c/(2 : ℝ)^J ≤ 1/25) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ,
      ∀ x : ∀ i, candidateMicroAssignmentChoices c L r jStar J i,
        (orderedSlotProduct (candidateMicroAssignmentChoices c L r jStar J) x : ℝ) ≤
          Real.exp ((1/20 : ℝ)*L) := by
  filter_upwards [eventually_candidate_micro_assignment_product_bound hc (by norm_num : (0 : ℝ)<1/100) r J,
    eventually_ge_atTop (0 : ℝ)] with L hL hpos
  intro jStar x
  apply (hL jStar x).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith) hpos
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance4 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (hmass : ∀ i, ∑ v, μ i v = 1)
  (active : Finset I)
include I sharedInstance1 sharedInstance2 X sharedInstance4 μ hmass active
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_fresh_mass_sum  (x : ∀ i, X i) :
    (∑ y, if finiteSharedCompatible active x y then finiteFreshMass μ active y else 0) = 1 := by
  let a := fun i (v : X i) => if i ∈ active then (if x i = v then (1 : ℝ) else 0) else μ i v
  have he (y : ∀ i, X i) :
      (if finiteSharedCompatible active x y then finiteFreshMass μ active y else 0) =
        ∏ i, a i (y i) := by
    by_cases hxy : finiteSharedCompatible active x y
    · rw [if_pos hxy, ← prod_mul_prod_compl active]
      have ha : (∏ i ∈ active, a i (y i)) = 1 := by
        apply prod_eq_one
        intro i hi
        simp only [a, if_pos hi, if_pos (hxy i hi)]
      rw [ha, one_mul]
      apply prod_congr rfl
      intro i hi
      simp only [a, if_neg (mem_compl.mp hi)]
    · rw [if_neg hxy]
      symm
      obtain ⟨i, hi, hne⟩ : ∃ i ∈ active, x i ≠ y i := by
        simpa only [finiteSharedCompatible, not_forall, exists_prop] using hxy
      apply prod_eq_zero (mem_univ i)
      simp only [a, if_pos hi, if_neg hne]
  simp_rw [he]
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro i _
  by_cases hi : i ∈ active
  · simp [a, hi]
  · simpa only [a, if_neg hi] using hmass i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_raw_pairing_of_invariant
    (k f g : (∀ i, X i) → ℂ)
    (hg : ∀ i ∉ active, ∀ x v, g (Function.update x i v) = g x) :
    cleanKernelPairing (finiteProductWeight μ)
        (fun x y => if finiteSharedCompatible active x y then
          (finiteFreshMass μ active y : ℂ) * k x else 0) f g =
      cleanRawPairing (finiteProductWeight μ) k f g := by
  unfold cleanKernelPairing cleanRawPairing
  apply sum_congr rfl
  intro x _
  have hrow := finite_shared_fresh_mass_sum μ hmass active x
  have hrowc : (∑ y, if finiteSharedCompatible active x y then
      (finiteFreshMass μ active y : ℂ) else 0) = 1 := by
    simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_zero, Complex.ofReal_one]
      using congrArg Complex.ofReal hrow
  calc
    _ = ((finiteProductWeight μ x : ℂ) * starRingEnd ℂ (f x) * g x * k x) *
        ∑ y, if finiteSharedCompatible active x y then (finiteFreshMass μ active y : ℂ) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      dsimp only
      by_cases hxy : finiteSharedCompatible active x y
      · have hgy : g y = g x := finite_function_eq_of_coordinate_invariance active g hg y x
          (fun i hi => (hxy i hi).symm)
        simp only [if_pos hxy, hgy]
        ring
      · simp only [if_neg hxy, mul_zero, zero_mul]
    _ = _ := by rw [hrowc, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_raw_pairing_tail_average
    (k f g : (∀ i, X i) → ℂ) :
    cleanKernelPairing (finiteProductWeight μ)
        (fun x y => if finiteSharedCompatible active x y then
          (finiteFreshMass μ active y : ℂ) * k x else 0)
        (finiteCoordinateComponent μ ∅ activeᶜ.toList f)
        (finiteCoordinateComponent μ ∅ activeᶜ.toList g) =
      cleanRawPairing (finiteProductWeight μ) k
        (finiteCoordinateComponent μ ∅ activeᶜ.toList f)
        (finiteCoordinateComponent μ ∅ activeᶜ.toList g) := by
  apply finite_shared_raw_pairing_of_invariant μ hmass
  intro i hi x v
  exact finite_component_missing_invariant μ hmass activeᶜ ∅ i
    (by simp only [sdiff_empty, mem_compl]; exact hi) g x v
end
end Bounty
end
section
namespace Bounty
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedIndexedBirthOwner
    (i : Fin (Fintype.card (FullMixedBirthAddress S B steps))) : Fin steps.length :=
  fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps i)
end Bounty
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Support
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootNormalizablePath
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : Prop :=
  physicalFiniteReturnScalar V patterns C ζ k K n L p ≠ 0 ∧
    ∃ r : PhysicalResidues P, physicalFinitePathResidueCompatible C k n r L p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalizable_return_eq_walk
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hp : physicalRootNormalizablePath V patterns C ζ k K L p) :
    physicalFiniteReturnScalar V patterns C ζ k K n L p =
      physicalBareWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) := by
  have hn := hp.1
  unfold physicalFiniteReturnScalar physicalBareReturnScalar at hn ⊢
  split_ifs at hn ⊢ with h
  · rfl
  · exact (hn rfl).elim
variable [∀ a : PhysicalPrime P, NeZero a.2.val]
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
include hP hdis
end Support
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_lift_norm_le {G R : Type*}
    [Fintype G] [DecidableEq G] [Fintype R]
    {P : G → Finset ℕ} {J ell B : ℕ} [∀ g (p : P g), NeZero p.val]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ν : ∀ g, P g → ℝ)
    (hV : ∀ g, 0 ≤ V g) (hb : ∀ g p, 0 ≤ b g p) (hν : ∀ g p, 0 ≤ ν g p)
    (A : ∀ (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)),
      (RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ) →
        RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ)
    (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ N p v, cleanWeightedNorm (repeatedBigActiveMass V b) (A N p v) ≤
      M * cleanWeightedNorm (repeatedBigActiveMass V b) v)
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    cleanWeightedNorm (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g))
        (fun g z => ν g z.1)) (cleanFullMemoryLift A f) ≤
      M * cleanWeightedNorm (productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g))
        (fun g z => ν g z.1)) f := by
  have hw (source : RepeatedBigLists P J ell) : 0 ≤ repeatedBigActiveMass V b source :=
    prod_nonneg fun g _ => prod_nonneg fun j _ =>
      tiltedPhysicalBirthLaw_nonneg V g (b g) (hV g) (hb g) (source g j)
  have he (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
      (v : RepeatedBigLists P J ell → (R × FixedOrderedResidues p) → ℂ) :
      0 ≤ ∑ source, repeatedBigActiveMass V b source * ∑ r, ‖v source r‖ ^ 2 :=
    sum_nonneg fun source _ => mul_nonneg (hw source) (sum_nonneg fun r _ => sq_nonneg _)
  have hfiber (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) :
      (∑ source, repeatedBigActiveMass V b source *
        ∑ r, ‖A N p (cleanFullMemorySlice f N p) source r‖ ^ 2) ≤
      M ^ 2 * ∑ source, repeatedBigActiveMass V b source *
        ∑ r, ‖cleanFullMemorySlice f N p source r‖ ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (hA N p (cleanFullMemorySlice f N p)) 2
    simpa only [mul_pow, cleanWeightedNorm, Real.sq_sqrt (he N p _)] using h
  have hfull :
      (∑ x : CleanFullMemoryState P J ell B,
        productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g))
          (fun g z => ν g z.1) x * ∑ r, ‖cleanFullMemoryLift A f x r‖ ^ 2) ≤
      M ^ 2 * ∑ x : CleanFullMemoryState P J ell B,
        productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g))
          (fun g z => ν g z.1) x * ∑ r, ‖f x r‖ ^ 2 := by
    rw [clean_full_memory_tilted_residue_energy, clean_full_memory_tilted_residue_energy]
    change (∑ N : G → Fin (B + 1),
      ∑ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
        cleanMemoryLabelWeight ν N p *
          ∑ source : RepeatedBigLists P J ell, repeatedBigActiveMass V b source *
            ∑ r : R × FixedOrderedResidues p,
              ‖cleanFullMemorySlice (cleanFullMemoryLift A f) N p source r‖ ^ 2) ≤
      M ^ 2 * ∑ N : G → Fin (B + 1),
        ∑ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
          cleanMemoryLabelWeight ν N p *
            ∑ source : RepeatedBigLists P J ell, repeatedBigActiveMass V b source *
              ∑ r : R × FixedOrderedResidues p, ‖cleanFullMemorySlice f N p source r‖ ^ 2
    simp only [clean_full_memory_lift_slice]
    calc
      _ ≤ ∑ N : G → Fin (B + 1),
          ∑ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
            cleanMemoryLabelWeight ν N p * (M ^ 2 *
              ∑ source, repeatedBigActiveMass V b source *
                ∑ r, ‖cleanFullMemorySlice f N p source r‖ ^ 2) := by
        apply sum_le_sum
        intro N _
        apply sum_le_sum
        intro p _
        exact mul_le_mul_of_nonneg_left (hfiber N p) (cleanMemoryLabelWeight_nonneg ν hν N p)
      _ = _ := by
        simp only [mul_sum, mul_left_comm]
  have h := Real.sqrt_le_sqrt hfull
  simpa only [cleanWeightedNorm, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_projected_damped_norm_le {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell B : ℕ}
    [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g (p : Pb g), NeZero p.val]
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (ν : ∀ g, Pb g → ℝ)
    (hV : ∀ g, 0 ≤ Vb g) (hb : ∀ g p, 0 ≤ b g p) (hν : ∀ g p, 0 ≤ ν g p)
    (C : I → G → Finset (Fin J)) (ζ θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℤ)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J) (M : ℝ) (hM : 0 ≤ M)
    (hcore : ∀ (N : G → Fin (B + 1))
      (p : FixedOrderedMemoryLabels Pb (fun g => (N g).val))
      (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ),
      cleanWeightedNorm (repeatedBigActiveMass Vb b) (cleanActiveMap repeatedBigSymmetrizeLinear
        (cleanHybridPatternCoreAction Vb b C ζ θ k p K d
          (cleanActiveMap repeatedBigSymmetrizeLinear f))) ≤
            M * cleanWeightedNorm (repeatedBigActiveMass Vb b) f)
    (f : CleanFullMemoryState Pb J ell B → PhysicalResidues Ps → ℂ) :
    cleanWeightedNorm (productMemoryWeight (fun g => tiltedPhysicalBirthLaw Vb g (b g))
        (fun g z => ν g z.1))
      (cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction Vb b C ζ θ ρ k K d
        (cleanFullMemoryActiveMap f))) ≤
      M * cleanWeightedNorm (productMemoryWeight (fun g => tiltedPhysicalBirthLaw Vb g (b g))
        (fun g z => ν g z.1)) f := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  rw [clean_full_memory_projected_damped_lift]
  apply clean_full_memory_lift_norm_le (R := PhysicalResidues Ps) Vb b ν hV hb hν
    (fun (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels Pb (fun g => (N g).val)) v =>
      cleanActiveMap repeatedBigSymmetrizeLinear
        (cleanHybridPatternDampedAction Vb b C ζ θ ρ k (fun _ => B) p K d
          (cleanActiveMap repeatedBigSymmetrizeLinear v))) M hM _ f
  intro N p v
  have hw (source : RepeatedBigLists Pb J ell) : 0 ≤ repeatedBigActiveMass Vb b source :=
    prod_nonneg fun g _ => prod_nonneg fun j _ =>
      tiltedPhysicalBirthLaw_nonneg Vb g (b g) (hV g) (hb g) (source g j)
  exact clean_hybrid_projected_damped_norm_le Vb b C ζ θ ρ hρ0 hρ1 k
    (fun _ => B) p K d repeatedBigSymmetrizeLinear (repeatedBigActiveMass Vb b) hw
      M hM (hcore N p) v
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def smallPrimeDivisorsSupported (z : ℝ) (n d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∣ n → p ∣ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroQMajorant (c L : ℝ) (r jStar J : ℕ) (z : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ x : ∀ i, candidateMicroQSlotChoices c L r jStar J i,
    if orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x ∣ n ∧
      smallPrimeDivisorsSupported z n (orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x)
    then 1/(r.factorial : ℝ)^(candidateMicroQIndices c L J).card else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_le_micro_majorant {c L z : ℝ} (hcL : 0 ≤ c*L)
    (r jStar J : ℕ) (hJ : J ≤ jStar)
    (hz : ∀ j ∈ candidateMacroQIndices c L J, ∀ p ∈ candidateQBand (c*L) j, z < (p : ℝ))
    (n : ℕ) : candidateQWeight c L r jStar n ≤ candidateMicroQMajorant c L r jStar J z n := by
  classical
  rw [candidateQWeight, ordered_slot_weight_equiv _ (candidateQSlotSplit c L r J),
    candidate_Q_choices_split c L r jStar J hJ, candidate_Q_normalization_split]
  unfold candidateMicroQMajorant
  apply ordered_slot_split_majorant _ _ (by positivity)
    (candidate_micro_Q_product_pos c L r jStar J) (candidate_macro_Q_weight_le_one hcL r J)
  intro x y hxy p hp hpz hpn
  rw [← hxy] at hpn
  exact (hp.dvd_mul.mp hpn).resolve_right (candidate_macro_Q_no_small_prime hz y hp hpz)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMicroQFreeMajorant (c L : ℝ) (r jStar J : ℕ)
    (z : ℝ) (P : Finset ℕ) (u : ℕ) : ℝ := by
  classical
  exact ∑ x : ∀ i, candidateMicroQSlotChoices c L r jStar J i,
    if orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x ∣ u ∧
      (∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∉ P →
        p ∣ u → p ∣ orderedSlotProduct (candidateMicroQSlotChoices c L r jStar J) x)
    then 1/(r.factorial : ℝ)^(candidateMicroQIndices c L J).card else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_free_weight_le_micro_majorant {c L z : ℝ} (hcL : 0 ≤ c*L)
    (r jStar J : ℕ) (hJ : J ≤ jStar)
    (hz : ∀ j ∈ candidateMacroQIndices c L J, ∀ p ∈ candidateQBand (c*L) j, z < (p : ℝ))
    (P : Finset ℕ) (u : ℕ) :
    candidateQWeight c L r jStar (primePoolFreePart P u) ≤
      candidateMicroQFreeMajorant c L r jStar J z P u := by
  classical
  refine (candidate_Q_weight_le_micro_majorant hcL r jStar J hJ hz _).trans ?_
  unfold candidateMicroQMajorant candidateMicroQFreeMajorant
  apply sum_le_sum
  intro x _
  split_ifs with h h'
  · exact le_rfl
  · exfalso
    apply h'
    refine ⟨h.1.trans (Nat.div_dvd_of_dvd (primePoolPart_dvd P u)), ?_⟩
    intro p hp hpz hpP hpu
    exact h.2 p hp hpz ((prime_dvd_primePoolFreePart_iff hp hpP).mpr hpu)
  · positivity
  · exact le_rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_macro_Q_band_above {c L θ : ℝ} (hc : 0 ≤ c) (hL : 0 < L)
    (J : ℕ) (hθ : θ < 2*c/(2 : ℝ)^J) :
    ∀ j ∈ candidateMacroQIndices c L J, ∀ p ∈ candidateQBand (c*L) j,
      Real.exp (θ*L) < (p : ℝ) := by
  intro j hj p hp
  have hjJ : j < J := (mem_filter.mp hj).2
  have hpL := ((mem_dyadicPrimeBand_iff (c*L) 1 (6/5) j p).mp hp).2.1
  have hpow : (2 : ℝ)^(j+1) ≤ 2^J := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hjJ)
  have hdiv : 2*c/(2 : ℝ)^J ≤ c/(2 : ℝ)^j := by
    calc
      _ ≤ 2*c/(2 : ℝ)^(j+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = _ := by rw [pow_succ]; field_simp
  have hexp : θ*L < (c*L)/(2 : ℝ)^j := by
    calc
      θ*L < (c/(2 : ℝ)^j)*L := mul_lt_mul_of_pos_right (hθ.trans_le hdiv) hL
      _ = _ := by ring
  apply lt_trans (Real.exp_lt_exp.mpr hexp)
  simpa only [one_mul] using hpL
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primeAssignmentCondition (P : Finset ℕ) (z : ℝ) (u d : ℕ) : Prop :=
  d ∣ u ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → p ∉ P → p ∣ u → p ∣ d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeAssignmentTerm (P : Finset ℕ) (q z normalization : ℝ) (u d : ℕ) : ℝ := by
  classical
  exact if primeAssignmentCondition P z u d then
    q^(((P \ d.primeFactors).filter (fun p => p ∣ u)).card) / normalization else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_assignment_term_nonneg (P : Finset ℕ) {q : ℝ} (hq : 0 ≤ q)
    (z : ℝ) {normalization : ℝ} (hN : 0 ≤ normalization) (u d : ℕ) :
    0 ≤ primeAssignmentTerm P q z normalization u d := by
  unfold primeAssignmentTerm
  split_ifs <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem free_mark_unmarked_set {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g)
    {d : ℕ} (hd : d ≠ 0) (hfree : Disjoint d.primeFactors (univ.biUnion P)) (u : ℕ) :
    (((univ.biUnion P) \ (d * orderedSlotProduct P x).primeFactors).filter (fun p => p ∣ u)) =
      unmarkedDivisorSet P x u := by
  classical
  rw [Nat.primeFactors_mul hd (chosen_mark_product_ne_zero P hprime x),
    chosen_mark_product_primeFactors P hprime hdisj x]
  ext p
  simp only [mem_filter, mem_sdiff, mem_union, unmarkedDivisorSet]
  have hf : p ∈ univ.biUnion P → p ∉ d.primeFactors := fun hp hd => disjoint_left.mp hfree hd hp
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem free_mark_assignment_term {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdisj : Pairwise (fun g h => Disjoint (P g) (P h))) (x : ∀ g, P g)
    {d : ℕ} (hd : d ≠ 0) (hfree : Disjoint d.primeFactors (univ.biUnion P))
    {q α β : ℝ} (hq : 0 ≤ q) (hα : 0 ≤ α) (hβ : 0 ≤ β) (z : ℝ) (u : ℕ)
    [Decidable (primeAssignmentCondition (univ.biUnion P) z u d)] :
    (if primeAssignmentCondition (univ.biUnion P) z u d then 1/α else 0) *
      (if ∀ g, (x g).val ∣ u then q^(unmarkedDivisorSet P x u).card / β else 0) ≤
        primeAssignmentTerm (univ.biUnion P) q z (α*β) u (d * orderedSlotProduct P x) := by
  classical
  by_cases hc : primeAssignmentCondition (univ.biUnion P) z u d
  · rw [if_pos hc]
    by_cases hx : ∀ g, (x g).val ∣ u
    · rw [if_pos hx]
      have hcop : d.Coprime (orderedSlotProduct P x) :=
        (Nat.disjoint_primeFactors hd (chosen_mark_product_ne_zero P hprime x)).mp
          (hfree.mono (subset_refl _) (chosen_mark_product_support P hprime hdisj x))
      have hcond : primeAssignmentCondition (univ.biUnion P) z u (d * orderedSlotProduct P x) := by
        refine ⟨hcop.mul_dvd_of_dvd_of_dvd hc.1 (chosen_mark_product_dvd P hprime hdisj x u hx), ?_⟩
        intro p hp hpz hpP hpu
        exact (hc.2 p hp hpz hpP hpu).trans (dvd_mul_right _ _)
      rw [primeAssignmentTerm, if_pos hcond, free_mark_unmarked_set P hprime hdisj x hd hfree u]
      apply le_of_eq
      ring
    · rw [if_neg hx, mul_zero]
      exact prime_assignment_term_nonneg _ hq z (mul_nonneg hα hβ) u _
  · rw [if_neg hc, zero_mul]
    exact prime_assignment_term_nonneg _ hq z (mul_nonneg hα hβ) u _
end Bounty
end
section
open Finset Classical
namespace Bounty
section Tilted
variable {G : Type*} {P : G → Finset ℕ} (V : G → ℝ) (g : G) (baseline : P g → ℝ)
    {P₀ : ℝ} (p : P g)
    (ρ : ℝ) (t B : ℕ)
    (s : BoundedOrderedState (P g)
      (UnrestrictedResidueParticle (fun p : P g => p.val)) t B)
end Tilted
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (j : J) (H : (g : Fin N) → Finset (P g))
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_birth_avoids_iff :
    FullMixedLocalBirthAvoids n S B A Δ D H (some (.inl j)) s e ↔
      ∀ g i, ((e.down g).2.2 i).1 ∉ H g := by
  constructor
  · intro h g i
    let a : Fin B := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ (e.down g).1.isLt)⟩
    exact h ⟨g, a⟩ ⟨g, ((e.down g).2.2 i).1⟩
      (full_mixed_ghost_local_label n S B A Δ D j s e g a i.isLt)
  · rintro h ⟨g, i⟩ z hz
    obtain ⟨hi, rfl⟩ := full_mixed_ghost_local_label_some n S B A Δ D j s e g i z hz
    exact h g ⟨i.val, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_birth_distinct_iff :
    FullMixedLocalBirthDistinct n S B A Δ D (some (.inl j)) s e ↔
      ∀ g, Function.Injective (fun i => ((e.down g).2.2 i).1) := by
  constructor
  · intro h g i k hik
    let a : Fin B := ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ (e.down g).1.isLt)⟩
    let b : Fin B := ⟨k.val, lt_of_lt_of_le k.isLt (Nat.le_of_lt_succ (e.down g).1.isLt)⟩
    have ha := full_mixed_ghost_local_label n S B A Δ D j s e g a i.isLt
    have hb := full_mixed_ghost_local_label n S B A Δ D j s e g b k.isLt
    have hab := h ⟨g, a⟩ ⟨g, b⟩ ⟨g, ((e.down g).2.2 i).1⟩ ha (by simpa only [hik] using hb)
    exact Fin.ext (congrArg (fun c => c.2.val) hab)
  · rintro h ⟨g, i⟩ ⟨k, l⟩ z hi hl
    obtain ⟨hi', rfl⟩ := full_mixed_ghost_local_label_some n S B A Δ D j s e g i z hi
    obtain ⟨hl', hz⟩ := full_mixed_ghost_local_label_some n S B A Δ D j s e k l _ hl
    have hgk : g = k := congrArg Sigma.fst hz
    subst k
    have hp : ((e.down g).2.2 ⟨i.val, hi'⟩).1 = ((e.down g).2.2 ⟨l.val, hl'⟩).1 := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hz
    have heq : i.val = l.val :=
      congrArg (fun u : Fin (e.down g).1.val => u.val) (h g hp)
    have hil : i = l := Fin.ext heq
    subst l
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_joint_fresh_birth_iff :
    boundedGhostJointFresh n M B (fun g => (H g, s g)) e.down ↔
      FullMixedLocalBirthAvoids n S B A Δ D H (some (.inl j)) s e ∧
        FullMixedLocalBirthDistinct n S B A Δ D (some (.inl j)) s e := by
  rw [full_mixed_ghost_birth_avoids_iff, full_mixed_ghost_birth_distinct_iff]
  change (∀ g, Function.Injective (fun i => ((e.down g).2.2 i).1) ∧
    ∀ i, ((e.down g).2.2 i).1 ∉ H g) ↔ _
  constructor
  · exact fun h => ⟨fun g => (h g).2, fun g => (h g).1⟩
  · exact fun h g => ⟨h.2 g, h.1 g⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ghost_freshness_phase_birth_mask :
    fullMixedGhostFreshnessPhase n S B A Δ D j (fun g => (H g, s g)) e =
      if FullMixedLocalBirthAvoids n S B A Δ D H (some (.inl j)) s e ∧
        FullMixedLocalBirthDistinct n S B A Δ D (some (.inl j)) s e then 1 else 0 := by
  unfold fullMixedGhostFreshnessPhase
  rw [bounded_ghost_joint_fresh_birth_iff n S B A Δ D j H s e]
  split_ifs <;> rfl
end Full
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (k : K) (H : (g : Fin N) → Finset (P g))
  (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_birth_avoids_iff :
    FullMixedLocalBirthAvoids n S B A Δ D H (some (.inr k)) s e ↔
      ∀ g i, (e.2 g).2.2.2 i ∉ H g := by
  constructor
  · intro h g i
    exact h ⟨g, i.val⟩ ⟨g, (e.2 g).2.2.2 i⟩
      (full_mixed_edge_local_label n S B A Δ D k s e g i.val i.property)
  · rintro h ⟨g, i⟩ z hz
    obtain ⟨hi, rfl⟩ := full_mixed_edge_local_label_some n S B A Δ D k s e g i z hz
    exact h g ⟨i, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_edge_birth_distinct_iff :
    FullMixedLocalBirthDistinct n S B A Δ D (some (.inr k)) s e ↔
      ∀ g, Function.Injective (e.2 g).2.2.2 := by
  constructor
  · intro h g i l hil
    have hi := full_mixed_edge_local_label n S B A Δ D k s e g i.val i.property
    have hl := full_mixed_edge_local_label n S B A Δ D k s e g l.val l.property
    have he := h ⟨g, i.val⟩ ⟨g, l.val⟩ ⟨g, (e.2 g).2.2.2 i⟩ hi (by simpa only [hil] using hl)
    exact Subtype.ext (Fin.ext (congrArg (fun c => c.2.val) he))
  · rintro h ⟨g, i⟩ ⟨l, m⟩ z hi hm
    obtain ⟨hi', rfl⟩ := full_mixed_edge_local_label_some n S B A Δ D k s e g i z hi
    obtain ⟨hm', hz⟩ := full_mixed_edge_local_label_some n S B A Δ D k s e l m _ hm
    have hgl : g = l := congrArg Sigma.fst hz
    subst l
    have hp : (e.2 g).2.2.2 ⟨i, hi'⟩ = (e.2 g).2.2.2 ⟨m, hm'⟩ := by
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hz
    have him : i = m := congrArg Subtype.val (h g hp)
    subst m
    rfl
end Full
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Type*}
  [sharedInstance4 : ∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ)
  [sharedInstance6 : ∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ)
  (μ : ∀ g, P g → ℝ)
  (ρ : ℝ)
  (V : G → ℝ)
  (t : G → ℕ)
  (B : ℕ)
include G sharedInstance1 sharedInstance2 P sharedInstance4 n sharedInstance6 Δ D μ ρ V t B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_joint_clean_event_sum
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ e : UnrestrictedJointEvent n Δ D t B s,
      (unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e : ℂ) *
        (if ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅ then 1 else 0) *
        f (unrestrictedJointEventTarget n Δ D t B s e)) =
      if productTotalMemory s ≤ B then
        (∏ g, (unrestrictedBoundedCleanFactor (n g) (Δ g) ρ (s g) : ℂ)) *
          ∑ target : (∀ g, Fin (t g) → P g),
            (∏ g, (∏ j, μ g (target g j) : ℝ) : ℂ) *
              f (fun g => unrestrictedBoundedCleanTarget (n g) (Δ g) (s g) (target g))
      else 0 := by
  have h := unrestricted_product_clean_event_sum n Δ D μ ρ V t B f hf s
  calc
    _ = if productTotalMemory s ≤ B then
        (∑ e : UnrestrictedJointEvent n Δ D t B s,
          (∏ g, (if (e g).1 = ∅ ∧ (e g).2.1 = ∅ then
            unrestrictedBoundedEventWeight (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (s g) (e g)
            else 0 : ℝ) : ℂ) * f (unrestrictedJointEventTarget n Δ D t B s e))
        else 0 := by
      by_cases hs : productTotalMemory s ≤ B
      · rw [if_pos hs]
        apply sum_congr rfl
        intro e _
        rw [← Complex.ofReal_prod, Fintype.prod_ite_zero]
        by_cases he : ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅
        · rw [if_pos he, if_pos he,
            unrestricted_joint_clean_event_weight n Δ D μ ρ V t B s e he, if_pos hs]
          simp only [mul_one, Complex.ofReal_prod]
        · rw [if_neg he, if_neg he]
          simp
      · rw [if_neg hs]
        apply sum_eq_zero
        intro e _
        simp [unrestrictedJointCutoffEventWeight, hs]
    _ = _ := by rw [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_joint_clean_event_phase_sum  (θ : (∀ g, Fin (t g) → P g) → ℂ)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ e : UnrestrictedJointEvent n Δ D t B s,
      (unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e : ℂ) *
        (if ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅ then
          θ (fun g => (unrestrictedJointEventTarget n Δ D t B s e g).1) else 0) *
        f (unrestrictedJointEventTarget n Δ D t B s e)) =
      if productTotalMemory s ≤ B then
        (∏ g, (unrestrictedBoundedCleanFactor (n g) (Δ g) ρ (s g) : ℂ)) *
          ∑ target : (∀ g, Fin (t g) → P g),
            (∏ g, (∏ j, μ g (target g j) : ℝ) : ℂ) * θ target *
              f (fun g => unrestrictedBoundedCleanTarget (n g) (Δ g) (s g) (target g))
      else 0 := by
  have h := unrestricted_joint_clean_event_sum n Δ D μ ρ V t B
    (fun y => θ (fun g => (y g).1) * f y) (productMemorySymmetric_mul_active θ f hf) s
  calc
    _ = ∑ e : UnrestrictedJointEvent n Δ D t B s,
      (unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e : ℂ) *
        (if ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅ then 1 else 0) *
        (θ (fun g => (unrestrictedJointEventTarget n Δ D t B s e g).1) *
          f (unrestrictedJointEventTarget n Δ D t B s e)) := by
      apply sum_congr rfl
      intro e _
      split_ifs <;> simp [mul_assoc]
    _ = _ := by
      simp only [mul_assoc] at h ⊢
      refine h.trans ?_
      split_ifs
      · congr 1
      · rfl
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_reassemble_clean_target {G : Type*}
    {P : G → Finset ℕ} {J ell B : ℕ} (C : G → Finset (Fin J))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) (Δ : ℤ)
    (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) :
    (productActiveMemorySplit (cleanFullSharedSlots C) B).symm
      ((productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).1,
       fun g => unrestrictedBoundedCleanTarget (fun q : P g => q.val) (-Δ)
         ((productActiveMemorySplit (cleanFullSharedSlots C) B
           (cleanFullMemoryState N p source r)).2 g) (fresh g)) =
      cleanFullMemoryState N p (repeatedBigFill C source (cleanFullFreshEquiv P C fresh))
        (fixedOrderedResidueTranslate p r Δ) := by
  have htarget : (fun g => unrestrictedBoundedCleanTarget (fun q : P g => q.val) (-Δ)
      ((productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).2 g) (fresh g)) =
      (fun g => (fresh g, (⟨N g, fun j =>
        ⟨p g j, fixedOrderedResidueTranslate p r Δ g j⟩⟩ :
          BoundedOrderedTuple (UnrestrictedResidueParticle (fun q : P g => q.val)) B))) := by
    funext g
    exact unrestricted_bounded_clean_target_fixed_memory N p r g Δ _ _
  rw [htarget]
  exact cleanFullMemoryState_reassemble_fill C N p source
    (fixedOrderedResidueTranslate p r Δ) fresh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_clean_factor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ} (C : G → Finset (Fin J))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) (Δ : ℤ) (ρ : ℝ) :
    (∏ g, unrestrictedBoundedCleanFactor (fun q : P g => q.val) (-Δ) ρ
      ((productActiveMemorySplit (cleanFullSharedSlots C) B
        (cleanFullMemoryState N p source r)).2 g)) =
      cleanHybridMemoryFactor ρ (fun _ => B) p r Δ := by
  unfold cleanHybridMemoryFactor
  apply prod_congr rfl
  intro g _
  rw [if_pos (Nat.le_of_lt_succ (N g).isLt)]
  unfold unrestrictedBoundedCleanFactor
  have htarget := unrestricted_bounded_clean_target_fixed_memory N p r g Δ
    ((productActiveMemorySplit (cleanFullSharedSlots C) B
      (cleanFullMemoryState N p source r)).2 g).1
    ((productActiveMemorySplit (cleanFullSharedSlots C) B
      (cleanFullMemoryState N p source r)).2 g).1
  change unrestrictedBoundedCleanTarget (fun q : P g => q.val) (-Δ)
    ((productActiveMemorySplit (cleanFullSharedSlots C) B
      (cleanFullMemoryState N p source r)).2 g)
    ((productActiveMemorySplit (cleanFullSharedSlots C) B
      (cleanFullMemoryState N p source r)).2 g).1 = _ at htarget
  rw [htarget]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_fresh_kernel_row {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ) (N : G → Fin (B + 1))
    (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (r : FixedOrderedResidues p) (d : PhysicalSharedLists Ps J)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (source : RepeatedBigLists P J ell)
    (f : CleanFullMemoryState P J ell B → ℂ) :
    let Δ := cleanHybridStep k C source aux d
    (physicalAuxMass V C aux : ℂ) *
      (∏ g, (unrestrictedBoundedCleanFactor (fun q : P g => q.val) (-Δ) ρ
        ((productActiveMemorySplit (cleanFullSharedSlots C) B
          (cleanFullMemoryState N p source r)).2 g) : ℂ)) *
      (∑ fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g,
        ((∏ g, ∏ i, tiltedPhysicalBirthLaw V g (b g) (fresh g i) : ℝ) : ℂ) *
          (if repeatedBigAuxAvoids C aux source ∧
              repeatedBigAuxAvoids C aux (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) then
            K source (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) aux *
              physicalPhase ζ (repeatedBigD C source aux) * physicalReturnPhase θ Δ *
                physicalPhase ζ (physicalSharedProduct d) else 0) *
          f ((productActiveMemorySplit (cleanFullSharedSlots C) B).symm
            ((productActiveMemorySplit (cleanFullSharedSlots C) B
              (cleanFullMemoryState N p source r)).1,
             fun g => unrestrictedBoundedCleanTarget (fun q : P g => q.val) (-Δ)
               ((productActiveMemorySplit (cleanFullSharedSlots C) B
                 (cleanFullMemoryState N p source r)).2 g) (fresh g)))) =
      ∑ target : RepeatedBigLists P J ell,
        (cleanHybridBetweenKernel V b C ζ θ ρ k (fun _ => B) p r K d aux source target *
          physicalPhase ζ (physicalSharedProduct d)) *
            f (cleanFullMemoryState N p target (fixedOrderedResidueTranslate p r Δ)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Δ
  simp_rw [cleanFullMemoryState_reassemble_clean_target]
  rw [← Complex.ofReal_prod, cleanFullMemoryState_clean_factor]
  let F : RepeatedBigFresh P C ell → ℂ := fun fresh =>
    (if repeatedBigAuxAvoids C aux source ∧
        repeatedBigAuxAvoids C aux (repeatedBigFill C source fresh) then
      K source (repeatedBigFill C source fresh) aux *
        physicalPhase ζ (repeatedBigD C source aux) * physicalReturnPhase θ Δ *
          physicalPhase ζ (physicalSharedProduct d) else 0) *
      f (cleanFullMemoryState N p (repeatedBigFill C source fresh)
        (fixedOrderedResidueTranslate p r Δ))
  have hfresh := clean_full_fresh_weighted_sum V b C F
  simp only [F, ← mul_assoc] at hfresh
  erw [hfresh]
  have hrow := repeated_big_kernel_row V b C ζ K aux source
    (fun target => physicalReturnPhase θ Δ *
      (cleanHybridMemoryFactor ρ (fun _ => B) p r Δ : ℂ) *
      physicalPhase ζ (physicalSharedProduct d) *
      f (cleanFullMemoryState N p target (fixedOrderedResidueTranslate p r Δ)))
  calc
    _ = ∑ fresh : RepeatedBigFresh P C ell,
        if repeatedBigAuxAvoids C aux source ∧
            repeatedBigAuxAvoids C aux (repeatedBigFill C source fresh) then
          ((physicalAuxMass V C aux * repeatedBigFreshMass V b C fresh : ℝ) : ℂ) *
            K source (repeatedBigFill C source fresh) aux *
            physicalPhase ζ (repeatedBigD C source aux) *
            (physicalReturnPhase θ Δ * (cleanHybridMemoryFactor ρ (fun _ => B) p r Δ : ℂ) *
              physicalPhase ζ (physicalSharedProduct d) *
              f (cleanFullMemoryState N p (repeatedBigFill C source fresh)
                (fixedOrderedResidueTranslate p r Δ))) else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro fresh _
      split_ifs <;> simp only [Complex.ofReal_mul, mul_zero, zero_mul]
      ring
    _ = _ := hrow
    _ = _ := by
      apply sum_congr rfl
      intro target _
      dsimp only [cleanHybridBetweenKernel, Δ]
      ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ) (Δ D : ℤ)
    (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2))
    (i : {j : Fin t // j ∉ promotions}) (p : P)
    (F : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℝ)
end Edge
section Ghost
variable {P : Type*} [Fintype P] [DecidableEq P] (n : P → ℕ) [∀ p, NeZero (n p)]
    (μ : P → ℝ) (q ρ V : ℝ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (b : Fin (B + 1)) (retained : Finset (Fin s.2.1.val)) (i : Fin b.val) (p : P)
    (F : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℝ)
end Ghost
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*}
    [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s)
    (i : FullActiveEdgeSampleIndex n S B A Δ D s sk) (p : P i.1)
    (F : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℝ)
end Edge
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCleanUnsharedEquiv {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) :
    ↥((physicalFullSharedIndices (ell := ell) (C g))ᶜ) ≃
      ↥((cleanFullSharedSlots (ell := ell) C g)ᶜ) where
  toFun i := ⟨cleanPhysicalSlotChange C g i.val, mem_compl.mpr (by
    rw [clean_physical_slot_change_shared]
    exact mem_compl.mp i.property)⟩
  invFun j := ⟨(cleanPhysicalSlotChange C g).symm j.val, mem_compl.mpr (by
    have h := clean_physical_slot_change_shared C g ((cleanPhysicalSlotChange C g).symm j.val)
    rw [Equiv.apply_symm_apply] at h
    exact mt h.mpr (mem_compl.mp j.property))⟩
  left_inv i := Subtype.ext ((cleanPhysicalSlotChange C g).symm_apply_apply i.val)
  right_inv j := Subtype.ext ((cleanPhysicalSlotChange C g).apply_symm_apply j.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCleanFreshIndex {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) :
    Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) ≃
      Fin ((cleanFullSharedSlots (ell := ell) C g)ᶜ.card) :=
  ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.equivFin.symm.trans
    (physicalCleanUnsharedEquiv C g)).trans (cleanFullSharedSlots C g)ᶜ.equivFin
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCleanFreshEquiv {G : Type*} (P : G → Type*) {J ell : ℕ}
    (C : G → Finset (Fin J)) :
    (∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g) ≃
      (∀ g, Fin ((cleanFullSharedSlots (ell := ell) C g)ᶜ.card) → P g) :=
  Equiv.piCongrRight (fun g => Equiv.arrowCongr (physicalCleanFreshIndex C g) (Equiv.refl (P g)))
section
variable
  {G : Type*}
  (P : G → Type*)
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (fresh : ∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g)
  (g : G)
include G P J ell C fresh g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalCleanFreshEquiv_apply_index  (i : Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card)) :
    physicalCleanFreshEquiv P C fresh g (physicalCleanFreshIndex C g i) = fresh g i := by
  change fresh g ((physicalCleanFreshIndex C g).symm (physicalCleanFreshIndex C g i)) = _
  rw [Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalCleanFreshEquiv_apply_subtype  (i : ↥((physicalFullSharedIndices (ell := ell) (C g))ᶜ)) :
    physicalCleanFreshEquiv P C fresh g
      ((cleanFullSharedSlots C g)ᶜ.equivFin (physicalCleanUnsharedEquiv C g i)) =
        fresh g ((physicalFullSharedIndices (C g))ᶜ.equivFin i) := by
  have h := physicalCleanFreshEquiv_apply_index P C fresh g
    ((physicalFullSharedIndices (C g))ᶜ.equivFin i)
  simpa only [physicalCleanFreshIndex, Equiv.trans_apply, Equiv.symm_apply_apply] using h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalCleanFreshEquiv_weight {G : Type*} [Fintype G]
    (P : G → Type*) {J ell : ℕ} (C : G → Finset (Fin J)) (μ : ∀ g, P g → ℝ)
    (fresh : ∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g) :
    (∏ g, ∏ j, μ g (physicalCleanFreshEquiv P C fresh g j)) =
      ∏ g, ∏ i, μ g (fresh g i) := by
  apply prod_congr rfl
  intro g _
  exact Equiv.prod_comp (physicalCleanFreshIndex C g).symm (fun i => μ g (fresh g i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_clean_reassemble_fresh {G : Type*} {P Z : G → Type*}
    {J ell B : ℕ} (C : G → Finset (Fin J))
    (x : ProductBoundedOrderedState P Z (fun _ => J + ell) B)
    (q : ∀ g, BoundedOrderedTuple (Z g) B)
    (fresh : ∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g) :
    (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B).symm
      ((productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1,
       fun g => (fresh g, q g)) =
      fullActivePermutation (cleanPhysicalSlotChange C)
        ((productActiveMemorySplit (cleanFullSharedSlots C) B).symm
          ((productActiveMemorySplit (cleanFullSharedSlots C) B x).1,
           fun g => (physicalCleanFreshEquiv P C fresh g, q g))) := by
  funext g
  apply Prod.ext
  · funext i
    change (if hi : i ∈ physicalFullSharedIndices (ell := ell) (C g) then
      (x g).1 (cleanPhysicalSlotChange C g
        (((physicalFullSharedIndices (C g)).equivFin.symm
          ((physicalFullSharedIndices (C g)).equivFin ⟨i, hi⟩)).val))
      else fresh g ((physicalFullSharedIndices (C g))ᶜ.equivFin ⟨i, mem_compl.mpr hi⟩)) =
      (if hc : cleanPhysicalSlotChange C g i ∈ cleanFullSharedSlots C g then
        (x g).1 (((cleanFullSharedSlots C g).equivFin.symm
          ((cleanFullSharedSlots C g).equivFin ⟨cleanPhysicalSlotChange C g i, hc⟩)).val)
      else physicalCleanFreshEquiv P C fresh g
        ((cleanFullSharedSlots C g)ᶜ.equivFin
          ⟨cleanPhysicalSlotChange C g i, mem_compl.mpr hc⟩))
    have hshared := clean_physical_slot_change_shared C g i
    by_cases hi : i ∈ physicalFullSharedIndices (ell := ell) (C g)
    · have hc := hshared.mpr hi
      simp only [dif_pos hi, dif_pos hc, Equiv.symm_apply_apply]
    · have hc : cleanPhysicalSlotChange C g i ∉ cleanFullSharedSlots C g := mt hshared.mp hi
      rw [dif_neg hi, dif_neg hc]
      exact (physicalCleanFreshEquiv_apply_subtype P C fresh g ⟨i, mem_compl.mpr hi⟩).symm
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_clean_fresh_weighted_sum {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Type*) [∀ g, Fintype (P g)] {J ell : ℕ}
    (C : G → Finset (Fin J)) (μ : ∀ g, P g → ℝ)
    (F : (∀ g, Fin ((cleanFullSharedSlots (ell := ell) C g)ᶜ.card) → P g) → ℂ) :
    (∑ fresh : ∀ g, Fin ((physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → P g,
      ((∏ g, ∏ i, μ g (fresh g i) : ℝ) : ℂ) * F (physicalCleanFreshEquiv P C fresh)) =
      ∑ fresh : ∀ g, Fin ((cleanFullSharedSlots (ell := ell) C g)ᶜ.card) → P g,
        ((∏ g, ∏ j, μ g (fresh g j) : ℝ) : ℂ) * F fresh := by
  have h := (physicalCleanFreshEquiv P C).sum_comp
    (fun fresh => ((∏ g, ∏ j, μ g (fresh g j) : ℝ) : ℂ) * F fresh)
  simpa only [physicalCleanFreshEquiv_weight] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_physical_shared_D_reencode {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J))
    (x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B)
    (aux : PhysicalAuxLabels P C) :
    physicalFullSharedD C
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1 aux =
      cleanFullSharedD C
        (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux := by
  unfold physicalFullSharedD cleanFullSharedD
  apply prod_congr rfl
  intro g _
  congr 1
  let S := physicalFullSharedIndices (ell := ell) (C g)
  let T := cleanFullSharedSlots (ell := ell) C g
  let τ := cleanPhysicalSlotChange (ell := ell) C g
  let e : ↥S ≃ ↥T :=
    { toFun := fun i => ⟨τ i.val, (clean_physical_slot_change_shared C g i.val).mpr i.property⟩
      invFun := fun j => ⟨τ.symm j.val, by
        apply (clean_physical_slot_change_shared C g (τ.symm j.val)).mp
        change τ (τ.symm j.val) ∈ T
        rw [Equiv.apply_symm_apply]
        exact j.property⟩
      left_inv := fun i => Subtype.ext (Equiv.symm_apply_apply τ i.val)
      right_inv := fun j => Subtype.ext (Equiv.apply_symm_apply τ j.val) }
  change (∏ i : Fin S.card, ((x g).1 (τ (S.equivFin.symm i).val)).val) =
    ∏ j : Fin T.card, ((x g).1 (T.equivFin.symm j).val).val
  calc
    _ = ∏ i : S, ((x g).1 (τ i.val)).val :=
      Equiv.prod_comp S.equivFin.symm (fun i => ((x g).1 (τ i.val)).val)
    _ = ∏ j : T, ((x g).1 j.val).val :=
      Equiv.prod_comp e (fun j => ((x g).1 j.val).val)
    _ = _ := (Equiv.prod_comp T.equivFin.symm (fun j => ((x g).1 j.val).val)).symm
end Bounty
end
section
open Classical
namespace Bounty
section Coordinates
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullMixedEventBirthCoordinate : (tag : Option (J ⊕ K)) →
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullPermutationMixedEvent n S B A Δ D tag s → Type _
  | none, _, _ => PEmpty
  | some (.inl _), _, e => (g : Fin N) × Fin (e.down g).1.val
  | some (.inr k), _, e =>
      (g : Fin N) × {i : Fin (S k g)ᶜ.card // i ∉ (e.2 g).2.1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedBirthCoordinateEquiv (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s) :
    FullMixedEventBirthCoordinate n S B A Δ D tag s e ≃
      {a : FullMixedLocalBirthAddress S B tag //
        fullMixedEventBirthPerformed n S B A Δ D tag s e a} := by
  cases tag with
  | none =>
    exact { toFun := fun i => PEmpty.elim i
            invFun := fun a => Fin.elim0 a.val.2
            left_inv := fun i => PEmpty.elim i
            right_inv := fun a => Fin.elim0 a.val.2 }
  | some tag =>
    cases tag with
    | inl j =>
      refine {
        toFun := fun i => ⟨⟨i.1, ⟨i.2.val,
          lt_of_lt_of_le i.2.isLt (Nat.le_of_lt_succ (e.down i.1).1.isLt)⟩⟩,
          (full_mixed_ghost_birth_performed_iff n S B A Δ D j s e _ _).mpr i.2.isLt⟩
        invFun := fun a => ⟨a.val.1, ⟨a.val.2.val,
          (full_mixed_ghost_birth_performed_iff n S B A Δ D j s e _ _).mp a.property⟩⟩
        left_inv := ?_
        right_inv := ?_ }
      · intro i; rfl
      · intro a; rfl
    | inr k =>
      refine {
        toFun := fun i => ⟨⟨i.1, i.2.val⟩,
          (full_mixed_edge_birth_performed_iff (J := J) n S B A Δ D k s e _ _).mpr i.2.property⟩
        invFun := fun a => ⟨a.val.1, ⟨a.val.2,
          (full_mixed_edge_birth_performed_iff (J := J) n S B A Δ D k s e _ _).mp a.property⟩⟩
        left_inv := ?_
        right_inv := ?_ }
      · intro i; rfl
      · intro a; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedBirthCoordinateData : (tag : Option (J ⊕ K)) →
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    (e : FullPermutationMixedEvent n S B A Δ D tag s) →
    FullMixedEventBirthCoordinate n S B A Δ D tag s e → FullMixedBornData n
  | none, _, _, i => PEmpty.elim i
  | some (.inl _), _, e, i => .inl ⟨i.1, (e.down i.1).2.2 i.2⟩
  | some (.inr _), _, e, i => .inr ⟨i.1, (e.2 i.1).2.2.2 i.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_birth_coordinate_data (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (i : FullMixedEventBirthCoordinate n S B A Δ D tag s e) :
    fullMixedEventBornData n S B A Δ D tag s e
      (fullMixedBirthCoordinateEquiv n S B A Δ D tag s e i).val =
      some (fullMixedBirthCoordinateData n S B A Δ D tag s e i) := by
  cases tag with
  | none => exact PEmpty.elim i
  | some tag =>
    cases tag with
    | inl j => exact full_mixed_ghost_born_data n S B A Δ D j s e _ _ i.2.isLt
    | inr k => exact full_mixed_edge_born_data n S B A Δ D k s e _ _ i.2.property
end Coordinates
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_empty_initial_ledger_covers
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (C : Fin N → Finset (Fin J)) (L : PhysicalMarkLists P J ell) :
    let x := physicalFullMemoryState C L (fun g => fullEmptyBoundedMemory
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    FullMixedLedgerCovers (fun g (p : ↥(P g)) => p.val) B (fullActiveInitialLedger x, x) := by
  intro x g
  constructor
  · intro i
    exact mem_image_of_mem _ (mem_univ i)
  · intro i
    exact Fin.elim0 i
end Bounty
end
section
namespace Bounty
section Paths
variable {I K X O : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (phase : ∀ k x, E k x → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_map_local_phase (tag : I → K) (steps : List I)
    (x : X) (p : FiniteEventPath (fun i => E (tag i)) (fun i => target (tag i)) steps x) :
    finiteEventLocalPhase (fun i => E (tag i)) (fun i => target (tag i))
      (fun i => phase (tag i)) steps x p =
    finiteEventLocalPhase E target phase (steps.map tag) x
      (finiteEventPathMapEquiv E target tag steps x p) := by
  induction steps generalizing x with
  | nil => rfl
  | cons i steps ih =>
    rcases p with ⟨e, p⟩
    exact congrArg (phase (tag i) x e * ·) (ih (target (tag i) x e) p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_recorded_path_phase_factor (observe : ∀ k x, E k x → O)
    (steps : List K) (initial : X → List O) (F : List O → X → ℂ)
    (x : X) (p : FiniteEventPath E target steps x) :
    finiteRecordedPathPhase E target phase observe steps initial F x p =
      finiteEventLocalPhase E target phase steps x p *
        F (initial x ++ finiteEventPathObservations E target observe steps x p)
          (finiteEventPathTerminal E target steps x p) := by
  unfold finiteRecordedPathPhase
  rw [finite_ledger_event_local_phase]
  rw [Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_recorded_schedule_phase_factor (tag : ℕ → K)
    (observe : ∀ i x, E (tag i) x → O) (steps : ℕ) (initial : X → List O)
    (F : List O → X → ℂ) (x : X)
    (p : FiniteEventPath E target ((List.range steps).map tag) x) :
    finiteRecordedSchedulePhase E target phase tag observe steps initial F x p =
      finiteEventLocalPhase E target phase ((List.range steps).map tag) x p *
        F (initial x ++ finiteEventPathObservations (fun i => E (tag i))
          (fun i => target (tag i)) observe (List.range steps) x
            ((finiteEventPathMapEquiv E target tag (List.range steps) x).symm p))
          (finiteEventPathTerminal E target ((List.range steps).map tag) x p) := by
  unfold finiteRecordedSchedulePhase
  rw [finite_recorded_path_phase_factor, finite_event_path_map_local_phase,
    finite_event_path_map_terminal, Equiv.apply_symm_apply]
end Paths
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_finset_card_le_diameter (S : Finset ℕ) (N : ℕ)
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≤ j+N) : S.card ≤ N+1 := by
  classical
  by_cases hs : S.Nonempty
  · let lo := S.min' hs
    have hsub : S ⊆ Icc lo (lo+N) := by
      intro i hi
      exact mem_Icc.mpr ⟨S.min'_le i hi, hS i hi lo (S.min'_mem hs)⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  · simp only [not_nonempty_iff_eq_empty.mp hs, card_empty]
    omega
section
variable
  (S : Finset (ℕ × ℕ))
  {L : ℝ}
  (hS : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2 ∧ Real.exp L ≤ ((v.1*v.2 : ℕ) : ℝ) ∧
      ((v.1*v.2 : ℕ) : ℝ) ≤ 33*Real.exp L)
include S L hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_fiber_card_le  (i : ℕ) :
    ((dyadicPairIndices S).filter (fun k => k.1 = i)).card ≤ 9 := by
  let T := (dyadicPairIndices S).filter (fun k => k.1 = i)
  have hinj : Set.InjOn Prod.snd (↑T : Set (ℕ × ℕ)) := by
    intro k hk l hl he
    have hk1 := (mem_filter.mp hk).2
    have hl1 := (mem_filter.mp hl).2
    exact Prod.ext (hk1.trans hl1.symm) he
  have hcard : (T.image Prod.snd).card = T.card := card_image_of_injOn hinj
  rw [← hcard]
  apply nat_finset_card_le_diameter _ 8
  intro k hk l hl
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hk
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hl
  obtain ⟨hpS, hp1⟩ := mem_filter.mp hp
  obtain ⟨hqS, hq1⟩ := mem_filter.mp hq
  exact dyadic_pair_second_diameter S hS hpS hqS (hp1.trans hq1.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_indices_card_le  :
    (dyadicPairIndices S).card ≤ 9 * (dyadicNatIndices (S.image Prod.fst)).card := by
  have hImage : (dyadicPairIndices S).image Prod.fst = dyadicNatIndices (S.image Prod.fst) := by
    simp only [dyadicPairIndices, dyadicNatIndices, Finset.image_image, Function.comp_def]
  calc
    _ = ∑ i ∈ (dyadicPairIndices S).image Prod.fst,
        ((dyadicPairIndices S).filter (fun k => k.1 = i)).card := card_eq_sum_card_image _ _
    _ ≤ ∑ _i ∈ (dyadicPairIndices S).image Prod.fst, 9 :=
      sum_le_sum (fun i _ => dyadic_pair_fiber_card_le S hS i)
    _ = _ := by simp only [sum_const, smul_eq_mul, hImage]; omega
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_balanced_pair_count (S : Finset (ℕ × ℕ)) {κ L : ℝ}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hS : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2 ∧
      Real.exp (((1/2 : ℝ)-2*κ)*L) ≤ (v.1 : ℝ) ∧
      (v.1 : ℝ) ≤ Real.exp (((1/2 : ℝ)+2*κ)*L) ∧
      Real.exp L ≤ ((v.1*v.2 : ℕ) : ℝ) ∧ ((v.1*v.2 : ℕ) : ℝ) ≤ 33*Real.exp L) :
    ((dyadicPairIndices S).card : ℝ) ≤ (36/Real.log 2+18)*(κ*L+1) := by
  have hc := dyadic_pair_indices_card_le S (fun v hv =>
    ⟨(hS v hv).1, (hS v hv).2.1, (hS v hv).2.2.2.2⟩)
  have hspan : ((1/2 : ℝ)-2*κ)*L ≤ ((1/2 : ℝ)+2*κ)*L := by nlinarith
  have hfirst := dyadic_indices_card_window (S.image Prod.fst) hspan (by
    intro n hn
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hn
    exact ⟨(hS v hv).1, (hS v hv).2.2.1, (hS v hv).2.2.2.1⟩)
  have hcR : ((dyadicPairIndices S).card : ℝ) ≤
      9*((dyadicNatIndices (S.image Prod.fst)).card : ℝ) := by exact_mod_cast hc
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 9*((((1/2 : ℝ)+2*κ)*L-((1/2 : ℝ)-2*κ)*L)/Real.log 2+2) =
      (36/Real.log 2)*(κ*L)+18 := by ring
  have hfinal : (36/Real.log 2)*(κ*L)+18 ≤ (36/Real.log 2+18)*(κ*L+1) := by
    have : 0 ≤ 36/Real.log 2 := by positivity
    nlinarith
  exact (hcR.trans (mul_le_mul_of_nonneg_left hfirst (by norm_num))).trans ((le_of_eq he).trans hfinal)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_index_interval {n k : ℕ} (hn : 0 < n) (hk : n.log2 = k) :
    n ∈ Ioc (2^k-1) (2^(k+1)-1) := by
  have h := (Nat.log2_eq_iff hn.ne').mp hk
  have hp : 0 < 2^k := by positivity
  apply mem_Ioc.mpr
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_index_side_length (k : ℕ) :
    ((2^(k+1)-1 : ℕ) : ℝ) - ((2^k-1 : ℕ) : ℝ) = (2 : ℝ)^k := by
  have h1 : 1 ≤ (2 : ℕ)^k := Nat.succ_le_of_lt (by positivity)
  have h2 : 1 ≤ (2 : ℕ)^(k+1) := Nat.succ_le_of_lt (by positivity)
  rw [Nat.cast_sub h1, Nat.cast_sub h2]
  push_cast
  rw [pow_succ]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_bucket_rectangle (S : Finset (ℕ × ℕ))
    (hS : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2) (k : ℕ × ℕ)
    {v : ℕ × ℕ} (hv : v ∈ dyadicPairBucket S k) :
    v.1 ∈ Ioc (2^k.1-1) (2^(k.1+1)-1) ∧ v.2 ∈ Ioc (2^k.2-1) (2^(k.2+1)-1) := by
  obtain ⟨hvS, hk⟩ := mem_filter.mp hv
  exact ⟨dyadic_index_interval (hS v hvS).1 (congrArg Prod.fst hk),
    dyadic_index_interval (hS v hvS).2 (congrArg Prod.snd hk)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_bucket_scales (S : Finset (ℕ × ℕ))
    (hS : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2) {k : ℕ × ℕ}
    (hk : k ∈ dyadicPairIndices S) :
    ∃ v ∈ S, (2 : ℝ)^k.1 ≤ (v.1 : ℝ) ∧ (2 : ℝ)^k.2 ≤ (v.2 : ℝ) ∧
      (2 : ℝ)^k.1 * (2 : ℝ)^k.2 ≤ ((v.1*v.2 : ℕ) : ℝ) := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
  have hm := ((Nat.log2_eq_iff (hS v hv).1.ne').mp rfl).1
  have hn := ((Nat.log2_eq_iff (hS v hv).2.ne').mp rfl).1
  have hmR : (2 : ℝ)^v.1.log2 ≤ v.1 := by exact_mod_cast hm
  have hnR : (2 : ℝ)^v.2.log2 ≤ v.2 := by exact_mod_cast hn
  refine ⟨v, hv, hmR, hnR, ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul hmR hnR (by positivity) (by positivity)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def productLengthLyapunov {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} (v : ℝ)
    (s : ProductBoundedOrderedState P Z M B) : ℝ :=
  ∏ g, v ^ (s g).2.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_nonneg {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (s : ProductBoundedOrderedState P Z M B) : 0 ≤ productLengthLyapunov v s :=
  prod_nonneg fun _ _ => pow_nonneg hv _
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P Z : G → Type*}
  {M : G → ℕ}
include G sharedInstance1 P Z M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_eq_total  {B : ℕ} (v : ℝ)
    (s : ProductBoundedOrderedState P Z M B) :
    productLengthLyapunov v s = v ^ productTotalMemory s :=
  prod_pow_eq_pow_sum univ (fun g => (s g).2.1.val) v
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_split  (S : ∀ g, Finset (Fin (M g))) (B : ℕ) (v : ℝ)
    (s : ProductBoundedOrderedState P Z M B) :
    productLengthLyapunov v ((productActiveMemorySplit S B s).2) = productLengthLyapunov v s := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_reassemble  (S : ∀ g, Finset (Fin (M g))) (B : ℕ) (v : ℝ)
    (c : SharedActiveLabels P S)
    (s : ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B) :
    productLengthLyapunov v ((productActiveMemorySplit S B).symm (c, s)) =
      productLengthLyapunov v s := rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_gated_row_le {G : Type*} [Fintype G] [DecidableEq G]
    {E : G → Type*} [∀ g, Fintype (E g)]
    (w L : ∀ g, E g → ℝ) (hL : ∀ g e, 0 ≤ L g e) (R : G → ℝ)
    (hrow : ∀ g, ∑ e, |w g e| * L g e ≤ R g) (allowed : (∀ g, E g) → Prop)
    [DecidablePred allowed] :
    (∑ e : ∀ g, E g, |if allowed e then ∏ g, w g (e g) else 0| * ∏ g, L g (e g)) ≤
      ∏ g, R g := by
  calc
    _ ≤ ∑ e : ∀ g, E g, ∏ g, |w g (e g)| * L g (e g) := by
      apply sum_le_sum
      intro e _
      by_cases h : allowed e
      · simp only [if_pos h, abs_prod, prod_mul_distrib, le_refl]
      · simp only [if_neg h, abs_zero, zero_mul]
        exact prod_nonneg fun g _ => mul_nonneg (abs_nonneg _) (hL g _)
    _ = ∏ g, ∑ e, |w g e| * L g e := (Fintype.prod_sum (fun g e => |w g e| * L g e)).symm
    _ ≤ _ := prod_le_prod₀ (fun g _ => sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (hL g e))
      (fun g _ => hrow g)
end Bounty
end
section
namespace Bounty
section Schedule
variable {X O : Type*} (E : ℕ → X → Type*) (target : ∀ i x, E i x → X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem event_sigma_transport_fst {i j : ℕ} (h : i = j)
    (u : Σ y, E i y) :
    (cast (congrArg (fun z => Σ y, E z y) h) u).1 = u.1 := by
  subst j
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem event_sigma_transport_apply {Y : Type*} (F : ∀ i x, E i x → Y)
    {i j : ℕ} (h : i = j) (u : Σ y, E i y) :
    F j (cast (congrArg (fun z => Σ y, E z y) h) u).1
      (cast (congrArg (fun z => Σ y, E z y) h) u).2 = F i u.1 u.2 := by
  subst j
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteScheduleOccurrence (m : ℕ) (x : X)
    (p : FiniteEventPath E target (List.range m) x) (i : Fin m) : Σ y, E i.val y :=
  let a : Fin (List.range m).length := ⟨i.val, by simpa only [List.length_range] using i.isLt⟩
  cast (congrArg (fun z => Σ y, E z y)
    (show (List.range m).get a = i.val by simp only [List.get_eq_getElem, List.getElem_range, a]))
    (finiteEventPathOccurrence E target (List.range m) x p a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_occurrence_fst (m : ℕ) (x : X)
    (p : FiniteEventPath E target (List.range m) x) (i : Fin m) :
    (finiteScheduleOccurrence E target m x p i).1 =
      (finiteEventPathOccurrence E target (List.range m) x p
        ⟨i.val, by simpa only [List.length_range] using i.isLt⟩).1 :=
  event_sigma_transport_fst E (by simp only [List.get_eq_getElem, List.getElem_range]) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_occurrence_apply {Y : Type*} (F : ∀ i x, E i x → Y)
    (m : ℕ) (x : X) (p : FiniteEventPath E target (List.range m) x) (i : Fin m) :
    F i.val (finiteScheduleOccurrence E target m x p i).1
      (finiteScheduleOccurrence E target m x p i).2 =
      F ((List.range m).get ⟨i.val, by simpa only [List.length_range] using i.isLt⟩)
        (finiteEventPathOccurrence E target (List.range m) x p
          ⟨i.val, by simpa only [List.length_range] using i.isLt⟩).1
        (finiteEventPathOccurrence E target (List.range m) x p
          ⟨i.val, by simpa only [List.length_range] using i.isLt⟩).2 :=
  event_sigma_transport_apply E F (by simp only [List.get_eq_getElem, List.getElem_range]) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_supported_invariant
    (phase : ∀ i x, E i x → ℂ) (Q : X → Prop)
    (hstep : ∀ i x e, Q x → phase i x e ≠ 0 → Q (target i x e))
    (m : ℕ) (x : X) (p : FiniteEventPath E target (List.range m) x)
    (hx : Q x) (hp : finiteEventLocalPhase E target phase (List.range m) x p ≠ 0)
    (i : Fin m) :
    Q (finiteScheduleOccurrence E target m x p i).1 ∧
      Q (target i.val (finiteScheduleOccurrence E target m x p i).1
        (finiteScheduleOccurrence E target m x p i).2) := by
  have h := finite_event_local_phase_supported_invariant E target phase Q hstep
    (List.range m) x p hx hp ⟨i.val, by simpa only [List.length_range] using i.isLt⟩
  constructor
  · exact (congrArg Q (finite_schedule_occurrence_fst E target m x p i)).mpr h.1
  · exact (congrArg Q (finite_schedule_occurrence_apply E target target m x p i)).mpr h.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_source_after
    (m : ℕ) (x : X) (p : FiniteEventPath E target (List.range m) x)
    (i : ℕ) (hi : i + 1 < m) :
    (finiteScheduleOccurrence E target m x p ⟨i + 1, hi⟩).1 =
      target i (finiteScheduleOccurrence E target m x p ⟨i, by omega⟩).1
        (finiteScheduleOccurrence E target m x p ⟨i, by omega⟩).2 := by
  have h := finite_event_occurrence_source_after E target (List.range m) x p i
    (by simpa only [List.length_range] using hi)
  exact (finite_schedule_occurrence_fst E target m x p ⟨i + 1, hi⟩).trans
    (h.trans (finite_schedule_occurrence_apply E target target m x p ⟨i, by omega⟩).symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_schedule_observations_get
    (observe : ∀ i x, E i x → O)
    (m : ℕ) (x : X) (p : FiniteEventPath E target (List.range m) x) (i : Fin m) :
    (finiteEventPathObservations E target observe (List.range m) x p).get
      ⟨i.val, by rw [finite_event_path_observations_length, List.length_range]; exact i.isLt⟩ =
      observe i.val (finiteScheduleOccurrence E target m x p i).1
        (finiteScheduleOccurrence E target m x p i).2 := by
  have h := finite_event_observations_get E target observe (List.range m) x p i.val
    (by simpa only [List.length_range] using i.isLt)
  exact h.trans (finite_schedule_occurrence_apply E target observe m x p i).symm
end Schedule
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_fresh_allowed {P : Type*}
    (F : Finset P) (n : P → ℕ) (Δ D : ℤ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s)
    (he : e.1 = ∅ ∧ e.2.1 = ∅) :
    (∀ i, (unrestrictedBoundedEventTarget n Δ D t B s e).1 i ∉ F) ↔
      ∀ i, e.2.2.2 i ∉ F := by
  rcases e with ⟨stores, promotions, select, fresh⟩
  rcases he with ⟨hs, hp⟩
  dsimp only at hs hp
  subst stores
  subst promotions
  have hs := unrestricted_clean_promotion_unique (unrestrictedResidueEligible n Δ D s.2.2) select
  subst select
  have hlen := unrestricted_clean_output_length s.1 s.2.2 (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) (unrestrictedResidueEligible n Δ D s.2.2)
  have hb : (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) ∅ ∅
      (unrestrictedCleanPromotion t (unrestrictedResidueEligible n Δ D s.2.2))).1 ≤ B := by
    rw [hlen]
    exact Nat.le_of_lt_succ s.2.1.isLt
  unfold unrestrictedBoundedEventTarget
  rw [dif_pos hb]
  simp only [unrestrictedEdgeTarget, unrestrictedTargetLabels, Finset.notMem_empty, dite_false]
  constructor
  · intro h i
    exact h i.val
  · intro h i
    exact h ⟨i, Finset.notMem_empty i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_initial_birth_allowed_event_target {G : Type*}
    {P : G → Finset ℕ} {J ell B : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (Δ D : G → ℤ) (source : RepeatedBigLists P J ell)
    (s : ProductBoundedOrderedState (fun g => ↥(P g))
      (fun g => UnrestrictedResidueParticle (fun q : P g => q.val))
      (fun g => (cleanFullSharedSlots (ell := ell) C g)ᶜ.card) B)
    (e : UnrestrictedJointEvent (fun g (q : P g) => q.val) Δ D
      (fun g => (cleanFullSharedSlots (ell := ell) C g)ᶜ.card) B s)
    (he : ∀ g, (e g).1 = ∅ ∧ (e g).2.1 = ∅) :
    cleanInitialBirthAllowed F C
      (repeatedBigFill C source (cleanFullFreshEquiv P C
        (fun g => (unrestrictedJointEventTarget (fun g (q : P g) => q.val) Δ D
          (fun g => (cleanFullSharedSlots (ell := ell) C g)ᶜ.card) B s e g).1))) ↔
      ∀ g i, (e g).2.2.2 i ∉ F g := by
  rw [clean_initial_birth_allowed_fill]
  exact forall_congr' fun g => unrestricted_clean_fresh_allowed (F g) (fun q : P g => q.val)
    (Δ g) (D g) _ B (s g) (e g) (he g)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigFreshHits {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (target : RepeatedBigLists P J ell) : Prop :=
  ∃ g, ∃ s : {s : PhysicalSlots J ell // repeatedBigUnshared C g s}, target g s.val ∈ F g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigInitialForbiddenProbability {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (F : ∀ g, Finset (P g)) (Pmin : ℝ) : ℝ :=
  ∑ g, ((ell + (C g).card : ℕ) : ℝ) * (F g).card / (V g * Pmin)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeatedBigInitialForbiddenProbability_nonneg {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (F : ∀ g, Finset (P g)) {Pmin : ℝ} (hV : ∀ g, 0 ≤ V g) (hPmin : 0 ≤ Pmin) :
    0 ≤ repeatedBigInitialForbiddenProbability (ell := ell) V C F Pmin := by
  unfold repeatedBigInitialForbiddenProbability
  exact sum_nonneg fun g _ => div_nonneg (by positivity) (mul_nonneg (hV g) hPmin)
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (F : ∀ g, Finset (P g))
  (C : G → Finset (Fin J))
include G P J ell F C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_fresh_hits_iff_not_allowed  (target : RepeatedBigLists P J ell) :
    repeatedBigFreshHits F C target ↔ ¬ cleanInitialBirthAllowed F C target := by
  constructor
  · rintro ⟨g, s, hs⟩ h
    exact h g s.val s.property hs
  · intro h
    by_contra hn
    apply h
    intro g s hs hf
    exact hn ⟨g, ⟨s, hs⟩, hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_fresh_hits_fill
    (source : RepeatedBigLists P J ell) (fresh : RepeatedBigFresh P C ell) :
    repeatedBigFreshHits F C (repeatedBigFill C source fresh) ↔ ∃ g s, fresh g s ∈ F g := by
  simp only [repeatedBigFreshHits, repeated_big_fill_unshared]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_unshared_type_card {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) :
    Fintype.card {s : PhysicalSlots J ell // repeatedBigUnshared C g s} = ell + (C g).card := by
  have he : {s : PhysicalSlots J ell // repeatedBigUnshared C g s} ≃
      ↥(physicalUnsharedSlots (ell := ell) (C g)) :=
    Equiv.subtypeEquivRight (repeated_big_unshared_iff_physical C g)
  rw [Fintype.card_congr he, Fintype.card_coe, physical_unshared_slots_card]
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : G → Finset (Fin J))
  (F : ∀ g, Finset (P g))
  (hV : ∀ g, 0 < V g)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  {Pmin : ℝ}
  (hPmin : 0 < Pmin)
  (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
include G sharedInstance1 P J ell V C F hV hMass Pmin hPmin hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_initial_forbidden_fresh_mass_le  :
    (∑ fresh : RepeatedBigFresh P C ell,
      repeatedBigFreshMass V (fun _ _ => 1) C fresh *
        (if ∃ g s, fresh g s ∈ F g then 1 else 0)) ≤
      ∑ g, ((ell + (C g).card : ℕ) : ℝ) * (F g).card / (V g * Pmin) := by
  have h := finite_product_forbidden_hits_mass_le
    (A := fun g => {s : PhysicalSlots J ell // repeatedBigUnshared C g s})
    (fun g => physicalLabelLaw V g)
    (physical_label_law_nonneg V (fun g => (hV g).le))
    (fun g => physical_label_law_sum V g (hV g) (hMass g)) F
    (fun g => 1 / (V g * Pmin))
    (fun g p => physical_label_law_atom_le V g (hV g) hPmin p (hp g p))
  simp only [repeated_big_unshared_type_card, mul_one_div] at h
  simp only [repeatedBigFreshMass, tiltedPhysicalBirthLaw, div_one]
  convert h using 1
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro f _
    split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_initial_forbidden_target_mass_le
    (source : RepeatedBigLists P J ell) :
    (∑ target : RepeatedBigLists P J ell,
      if repeatedBigSharedCompatible C source target then
        repeatedBigTargetMass V (fun _ _ => 1) C target *
          (if repeatedBigFreshHits F C target then 1 else 0) else 0) ≤
      ∑ g, ((ell + (C g).card : ℕ) : ℝ) * (F g).card / (V g * Pmin) := by
  rw [← repeated_big_target_sum C source]
  simp_rw [repeated_big_fill_mass, repeated_big_fresh_hits_fill]
  exact repeated_big_initial_forbidden_fresh_mass_le V C F hV hMass hPmin hp
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_initial_forbidden_probability_le {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell m : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (F : ∀ g, Finset (P g)) {v Pmin : ℝ} (hv : 0 < v) (hPmin : 0 < Pmin)
    (hV : ∀ g, v ≤ V g) (hC : ∀ g, (C g).card ≤ m)
    (hF : ∀ g, (F g).card ≤ J + ell) :
    repeatedBigInitialForbiddenProbability (ell := ell) V C F Pmin ≤
      (Fintype.card G : ℝ) * ((ell + m : ℕ) : ℝ) * ((J + ell : ℕ) : ℝ) / (v * Pmin) := by
  unfold repeatedBigInitialForbiddenProbability
  calc
    _ ≤ ∑ _g : G, ((ell + m : ℕ) : ℝ) * ((J + ell : ℕ) : ℝ) / (v * Pmin) := by
      apply sum_le_sum
      intro g _
      apply div_le_div₀ (by positivity)
      · apply mul_le_mul
        · exact_mod_cast Nat.add_le_add_left (hC g) ell
        · exact_mod_cast hF g
        · positivity
        · positivity
      · exact mul_pos hv hPmin
      · exact mul_le_mul_of_nonneg_right (hV g) hPmin.le
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labeled_anchored_forest_sum_le_equiv {I : Type*} [Fintype I] [DecidableEq I]
    (Z : I → Type*) [∀ i, Fintype (Z i)]
    {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : Fin n ≃ I)
    (label : ∀ i, Z i → α) (w : ∀ i, Z i → ℝ)
    (code : BirthForestCode n) (anchor : Fin n → Option α)
    (M ε : I → ℝ) (hM : ∀ i, 0 ≤ M i) (hε : ∀ i, 0 ≤ ε i)
    (hw : ∀ i z, 0 ≤ w i z) (hsum : ∀ i, ∑ z, w i z ≤ M i)
    (hatom : ∀ i a, finiteLabelMass (label i) (w i) a ≤ ε i) :
    (∑ f : ∀ i, Z i,
      if birthForestEqualValues code (fun j => label (e j) (f (e j))) ∧
          birthLabelsAnchored anchor (fun j => label (e j) (f (e j))) then
        ∏ i, w i (f i) else 0) ≤
      ∏ j, match code j with
        | some _ => ε (e j)
        | none => match anchor j with | none => M (e j) | some _ => ε (e j) := by
  rw [← (Equiv.piCongrLeft Z e).sum_comp]
  have hp (f : ∀ j, Z (e j)) :
      (∏ i, w i ((Equiv.piCongrLeft Z e) f i)) = ∏ j, w (e j) (f j) := by
    rw [← e.prod_comp]
    simp only [Equiv.piCongrLeft_apply_apply]
  simp_rw [Equiv.piCongrLeft_apply_apply, hp]
  exact labeled_anchored_birth_forest_sum_le (fun j => Z (e j))
    (fun j => label (e j)) (fun j => w (e j)) code anchor (M ∘ e) (ε ∘ e)
    (fun j => hM (e j)) (fun j => hε (e j)) (fun j => hw (e j))
    (fun j => hsum (e j)) (fun j => hatom (e j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labeled_anchored_forest_continuation_le {I : Type*} [Fintype I] [DecidableEq I]
    (Z : I → Type*) [∀ i, Fintype (Z i)]
    {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} (e : Fin n ≃ I)
    (label : ∀ i, Z i → α) (w : ∀ i, Z i → ℝ)
    (code : BirthForestCode n) (anchor : Fin n → Option α)
    (M ε : I → ℝ) (hM : ∀ i, 0 ≤ M i) (hε : ∀ i, 0 ≤ ε i)
    (hw : ∀ i z, 0 ≤ w i z) (hsum : ∀ i, ∑ z, w i z ≤ M i)
    (hatom : ∀ i a, finiteLabelMass (label i) (w i) a ≤ ε i)
    (F : (∀ i, Z i) → ℝ) (K H : ℝ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hF : ∀ f, F f ≤ H) :
    (∑ f : ∀ i, Z i,
      if birthForestEqualValues code (fun j => label (e j) (f (e j))) ∧
          birthLabelsAnchored anchor (fun j => label (e j) (f (e j))) then
        (K * ∏ i, w i (f i)) * F f else 0) ≤
      K * H * ∏ j, match code j with
        | some _ => ε (e j)
        | none => match anchor j with | none => M (e j) | some _ => ε (e j) := by
  calc
    _ ≤ K * H * (∑ f : ∀ i, Z i,
        if birthForestEqualValues code (fun j => label (e j) (f (e j))) ∧
            birthLabelsAnchored anchor (fun j => label (e j) (f (e j))) then
          ∏ i, w i (f i) else 0) := by
      rw [mul_sum]
      apply sum_le_sum
      intro f _
      split_ifs
      · calc
          _ ≤ (K * ∏ i, w i (f i)) * H :=
            mul_le_mul_of_nonneg_left (hF f) (mul_nonneg hK (prod_nonneg fun i _ => hw i (f i)))
          _ = _ := by ring
      · simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (labeled_anchored_forest_sum_le_equiv Z e label w code anchor M ε hM hε hw hsum hatom)
      (mul_nonneg hK hH)
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def restrictedBirthCode {N m : ℕ} (embed : Fin m → Fin N)
    (code : BirthForestCode N) : BirthForestCode m := fun j =>
  match code (embed j) with
  | none => none
  | some p =>
    if h : ∃ k : Fin j.val,
        embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p then
      some (Classical.choose h)
    else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def restrictedBirthAnchors {N m : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (code : BirthForestCode N) (values : Fin N → α) : Fin m → Option α := fun j =>
  match code (embed j) with
  | none => none
  | some p =>
    if ∃ k : Fin j.val,
        embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p then
      none
    else some (values (birthForestParentEmbedding (embed j) p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_birth_parent_not_in_range {N m : ℕ} (embed : Fin m → Fin N)
    (hmono : StrictMono embed) (j : Fin m) (p : Fin (embed j).val)
    (h : ¬ ∃ k : Fin j.val,
      embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p) :
    birthForestParentEmbedding (embed j) p ∉ Set.range embed := by
  rintro ⟨k, hk⟩
  have hkj : k < j := hmono.lt_iff_lt.mp (by rw [hk]; exact p.isLt)
  exact h ⟨⟨k.val, hkj⟩, hk⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_birth_forest_iff {N m : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (code : BirthForestCode N) (values : Fin N → α) :
    (∀ j p, code (embed j) = some p →
      values (embed j) = values (birthForestParentEmbedding (embed j) p)) ↔
    birthForestEqualValues (restrictedBirthCode embed code) (values ∘ embed) ∧
      birthLabelsAnchored (restrictedBirthAnchors embed code values) (values ∘ embed) := by
  constructor
  · intro h
    constructor
    · intro j k hk
      cases hc : code (embed j) with
      | none => simp [restrictedBirthCode, hc] at hk
      | some p =>
        by_cases he : ∃ r : Fin j.val,
            embed (birthForestParentEmbedding j r) = birthForestParentEmbedding (embed j) p
        · have hk' : Classical.choose he = k := by
            simpa only [restrictedBirthCode, hc, dif_pos he, Option.some.injEq] using hk
          change values (embed j) = values (embed (birthForestParentEmbedding j k))
          rw [← hk', Classical.choose_spec he]
          exact h j p hc
        · simp only [restrictedBirthCode, hc, dif_neg he] at hk
          cases hk
    · intro j a ha
      cases hc : code (embed j) with
      | none => simp [restrictedBirthAnchors, hc] at ha
      | some p =>
        by_cases he : ∃ r : Fin j.val,
            embed (birthForestParentEmbedding j r) = birthForestParentEmbedding (embed j) p
        · simp only [restrictedBirthAnchors, hc, if_pos he] at ha
          cases ha
        · have ha' : values (birthForestParentEmbedding (embed j) p) = a := by
            simpa only [restrictedBirthAnchors, hc, if_neg he, Option.some.injEq] using ha
          exact (h j p hc).trans ha'
  · rintro ⟨hi, ha⟩ j p hp
    by_cases he : ∃ r : Fin j.val,
        embed (birthForestParentEmbedding j r) = birthForestParentEmbedding (embed j) p
    · have hk : restrictedBirthCode embed code j = some (Classical.choose he) := by
        simp only [restrictedBirthCode, hp, dif_pos he]
      have hv := hi j (Classical.choose he) hk
      change values (embed j) = values (embed (birthForestParentEmbedding j (Classical.choose he))) at hv
      rwa [Classical.choose_spec he] at hv
    · apply ha j (values (birthForestParentEmbedding (embed j) p))
      simp only [restrictedBirthAnchors, hp, if_neg he]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Joint
variable {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (Δ D : G → ℤ)
    (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B)
    (τ : ∀ g, Equiv.Perm (Fin (s g).2.1.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def jointEdgeMemoryReindex : UnrestrictedJointEvent n Δ D t B s ≃
    UnrestrictedJointEvent n Δ D t B (productMemoryReindex s τ) :=
  Equiv.piCongrRight fun g => boundedEdgeMemoryReindex (n g) (Δ g) (D g) (s g) (τ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_edge_reindex_test (e : UnrestrictedJointEvent n Δ D t B s)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    f (unrestrictedJointEventTarget n Δ D t B (productMemoryReindex s τ)
      (jointEdgeMemoryReindex n Δ D t B s τ e)) =
      f (unrestrictedJointEventTarget n Δ D t B s e) := by
  apply product_memory_test_congr f hf
  intro g h hh
  exact bounded_edge_reindex_test (n g) (Δ g) (D g) (s g) (τ g) (e g) h hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] [DecidableEq G] in
theorem joint_edge_reindex_active (e : UnrestrictedJointEvent n Δ D t B s) (g : G) :
    (unrestrictedJointEventTarget n Δ D t B (productMemoryReindex s τ)
      (jointEdgeMemoryReindex n Δ D t B s τ e) g).1 =
      (unrestrictedJointEventTarget n Δ D t B s e g).1 :=
  bounded_edge_reindex_active (n g) (Δ g) (D g) (s g) (τ g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem joint_edge_reindex_total (e : UnrestrictedJointEvent n Δ D t B s) :
    productTotalMemory (unrestrictedJointEventTarget n Δ D t B (productMemoryReindex s τ)
      (jointEdgeMemoryReindex n Δ D t B s τ e)) =
      productTotalMemory (unrestrictedJointEventTarget n Δ D t B s e) := by
  apply sum_congr rfl
  intro g _
  exact congrArg Fin.val (bounded_edge_reindex_length (n g) (Δ g) (D g) (s g) (τ g) (e g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem joint_edge_reindex_weight (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (e : UnrestrictedJointEvent n Δ D t B s) :
    unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B (productMemoryReindex s τ)
      (jointEdgeMemoryReindex n Δ D t B s τ e) =
      unrestrictedJointCutoffEventWeight n Δ D μ ρ V t B s e := by
  unfold unrestrictedJointCutoffEventWeight
  rw [joint_edge_reindex_total]
  have hs : productTotalMemory (productMemoryReindex s τ) = productTotalMemory s := rfl
  rw [hs]
  split_ifs
  · apply prod_congr rfl
    intro g _
    exact bounded_edge_reindex_weight (n g) (Δ g) (D g) (s g) (τ g) (e g) (μ g) ρ (V g)
  · rfl
end Joint
end Bounty
end
section
open Finset
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_joint_adjacent_normalized_eq_capped_moving :
    ((∏ g, ∏ s : PhysicalSlots J ell, β g (L 0 g s) / V g : ℝ) : ℂ) *
      physicalJointAdjacentRawHistory C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap =
    (ghostPhaseCappedMovingDampedHistory
      (fun p : PhysicalPrime P => fun j => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
      (fun p => physicalResidueAbsoluteHit a p.1 p.2)
      (fun p j => η p.1 (globalBirthFiniteIndex n j))
      (fun p => β p.1 p.2) (fun p => V p.1) (fun p _ => ρ p.1)
      (fun _ => cap) (fun _ => cap) n : ℂ) := by
  rw [physical_joint_adjacent_normalized_history_trace]
  simp only [ghost_phase_run_initial_eq_tilted]
  have hc := global_birth_joint_initial_trace_output_only
    (fun i g => physicalGroupBareAtomicActivity L g i)
    (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap)
    (fun _ => cap) (fun g p => β g p / V g)
    (fun z => ((∏ g, ∏ p, ghostPhaseTerminal (physicalGroupPhaseActivity (L (Fin.last n)) g p)
      (z g p) : ℝ) : ℂ)) (2 * n + 1)
  simp only [physical_group_bare_atomic_activity_initial, finiteChronologicalPrefix] at hc
  rw [hc]
  let f := fun z : (p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val) =>
    ∏ p, ghostPhaseRunInitial (physicalGroupPhaseActivity (L 0) p.1 p.2) (β p.1 p.2) (V p.1) (z p)
  let q := fun z : (p : PhysicalPrime P) → GhostPhaseState (ZMod p.2.val) =>
    ∏ p, ghostPhaseTerminal (physicalGroupPhaseActivity (L (Fin.last n)) p.1 p.2) (z p)
  have he := complex_trace_eq_real_alternating_equiv
    (globalBirthFlattenEquiv (P := fun g : Fin N => ↥(P g)) (R := fun g p => ZMod p.val))
    (physicalJointCappedVisitKernel L β η ρ cap)
    (physicalJointCappedMovingEdgeKernel L a β V ρ cap)
    (fun i => globalBirthJointKernel
      (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap i) cap)
    f q n (fun i hi z w => physical_joint_adjacent_kernel_to_real
      C aux k L a σ τ hstep hcompat hlist hP hdis hk β η V ρ hV cap i hi z w)
  have h0 (g : Fin N) : globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) 0 =
      physicalGroupPhaseActivity (L 0) g :=
    global_birth_finite_activity_at (physicalGroupBareFiniteActivity L g) (0 : Fin (n + 1))
  have hn (g : Fin N) : globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) n =
      physicalGroupPhaseActivity (L (Fin.last n)) g :=
    global_birth_finite_activity_at (physicalGroupBareFiniteActivity L g) (Fin.last n)
  calc
    _ = (finiteAlternatingPairing (physicalJointCappedVisitKernel L β η ρ cap)
        (physicalJointCappedMovingEdgeKernel L a β V ρ cap) f q n : ℂ) := by
      simpa only [f, q, Fintype.prod_sigma, globalBirthFlattenEquiv, Equiv.coe_fn_mk,
        ghost_phase_run_initial_eq_tilted] using he
    _ = _ := by
      congr 1
      unfold ghostPhaseCappedMovingDampedHistory
      change finiteAlternatingPairing (physicalJointCappedVisitKernel L β η ρ cap)
        (physicalJointCappedMovingEdgeKernel L a β V ρ cap) _ _ n =
        finiteAlternatingPairing (physicalJointCappedVisitKernel L β η ρ cap)
          (physicalJointCappedMovingEdgeKernel L a β V ρ cap) _ _ n
      dsimp only [f, q]
      simp only [h0, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_joint_adjacent_normalized_eq_capped_absolute (hρ : ∀ g, ρ g ≠ 0) :
    ((∏ g, ∏ s : PhysicalSlots J ell, β g (L 0 g s) / V g : ℝ) : ℂ) *
      physicalJointAdjacentRawHistory C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap =
    (ghostPhaseCappedHistory
      (fun p : PhysicalPrime P => fun j => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
      (fun p => physicalResidueAbsoluteHit a p.1 p.2)
      (fun p j => η p.1 (globalBirthFiniteIndex n j))
      (fun p => β p.1 p.2) (fun p => V p.1) (fun _ => cap) (fun _ => cap) n : ℂ) := by
  rw [physical_joint_adjacent_normalized_eq_capped_moving C aux k L a σ τ hstep hcompat hlist hP hdis hk β η V ρ hV cap]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (ghost_phase_capped_moving_history_eq_undamped
      (fun p : PhysicalPrime P => fun j => globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
      (fun p => physicalResidueAbsoluteHit a p.1 p.2)
      (fun p j => η p.1 (globalBirthFiniteIndex n j))
      (fun p => β p.1 p.2) (fun p => V p.1) (fun p _ => ρ p.1)
      (fun _ => cap) (fun _ => cap) (fun p _ => hρ p.1) n)
end ResiduePath
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_rough_band_cofactor_identity {M : Type*} [AddCommMonoid M]
    {U V z : ℝ} (hU : 1 ≤ U) (hV : 0 ≤ V) (hz : 0 ≤ z) (w : ℕ → M) :
    (∑ n ∈ roughBand U V z, w n) = (∑ p ∈ primeBand (max U z) V, w p)+
      ∑ m ∈ roughBand 1 V z,
        ∑ p ∈ (primeBand z (m.minFac : ℝ)).filter
          (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V), w (p*m) := by
  classical
  have hU0 : 0 ≤ U := by linarith
  have hSlo : ∀ n ∈ roughBand U V z, 2 ≤ n := by
    intro n hn
    have hlo := Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hn).1).1
    have hn1 : (1 : ℝ) < n := hU.trans_lt hlo
    exact_mod_cast hn1
  have hShi : ∀ n ∈ roughBand U V z, n ≤ ⌊V⌋₊ := fun n hn => (mem_Ioc.mp (mem_filter.mp hn).1).2
  have hrough : ∀ n ∈ roughBand U V z, ∀ p ∈ n.primeFactors, z < (p : ℝ) :=
    fun n hn => (mem_filter.mp hn).2
  have h := weighted_buchstab_identity (roughBand U V z) ⌊V⌋₊ w hz hSlo hShi hrough
  have hP : primeBand z (⌊V⌋₊ : ℝ) = primeBand z V := by simp only [primeBand, Nat.floor_natCast]
  rw [prime_part_of_rough_band hU0 hV, hP] at h
  rw [h]
  congr 1
  calc
    _ = ∑ p ∈ primeBand z V, ∑ m ∈ roughBand 1 V z,
        if p ≤ m.minFac ∧ U < ((p*m : ℕ) : ℝ) ∧ ((p*m : ℕ) : ℝ) ≤ V then w (p*m) else 0 := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hpp, hpz, _⟩ := (mem_primeBand_iff hz hV p).mp hp
      rw [buchstab_cofactors_as_rough_band hU hV hpp hpz, sum_filter]
    _ = ∑ m ∈ roughBand 1 V z, ∑ p ∈ primeBand z V,
        if p ≤ m.minFac ∧ U < ((p*m : ℕ) : ℝ) ∧ ((p*m : ℕ) : ℝ) ≤ V then w (p*m) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro m hm
      have hmV : (m : ℝ) ≤ V :=
        (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hm).1).2).trans (Nat.floor_le hV)
      have hfacV : (m.minFac : ℝ) ≤ V :=
        (Nat.cast_le.mpr (Nat.minFac_le (roughBand_pos hm))).trans hmV
      have hset : (primeBand z V).filter
          (fun p : ℕ => p ≤ m.minFac ∧ U < ((p*m : ℕ) : ℝ) ∧ ((p*m : ℕ) : ℝ) ≤ V) =
          ((primeBand z V).filter (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V)).filter
            (fun p => p ≤ m.minFac) := by
        ext p
        simp only [mem_filter, Nat.cast_mul, mul_comm (p : ℝ) (m : ℝ)]
        tauto
      rw [← sum_filter, hset, primeBand_product_filter_prefix hz hV m.minFac, min_eq_right hfacV]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_ghost_series_term_le (ℓ ε v : ℝ) (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    (hv : 0 ≤ v) (b d : ℕ) (hd : d ≤ b) :
    ε ^ d * ℓ ^ (b - d) * v ^ b / (b.factorial : ℝ) ≤
      (ε * v) ^ d * ((ℓ * v) ^ (b - d) / ((b - d).factorial : ℝ)) := by
  have hvpow : v ^ b = v ^ d * v ^ (b - d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have hfac : ((b - d).factorial : ℝ) ≤ (b.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le b d)
  calc
    _ = (ε * v) ^ d * ((ℓ * v) ^ (b - d) / (b.factorial : ℝ)) := by
      rw [hvpow, mul_pow, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hℓ hv) _)
        (by positivity) hfac) (pow_nonneg (mul_nonneg hε hv) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_ghost_series_le (ℓ ε v : ℝ) (hℓ : 0 ≤ ℓ) (hε : 0 ≤ ε)
    (hv : 0 ≤ v) (B d : ℕ) :
    (∑ b ∈ range (B + 1), if d ≤ b then
      ε ^ d * ℓ ^ (b - d) * v ^ b / (b.factorial : ℝ) else 0) ≤
      (ε * v) ^ d * Real.exp (ℓ * v) := by
  have hs : (range (B + 1)).filter (fun b => d ≤ b) = Ico d (B + 1) := by
    ext b
    simp only [mem_filter, mem_range, mem_Ico]
    tauto
  calc
    _ ≤ ∑ b ∈ range (B + 1), if d ≤ b then
        (ε * v) ^ d * ((ℓ * v) ^ (b - d) / ((b - d).factorial : ℝ)) else 0 := by
      apply sum_le_sum
      intro b _
      split_ifs with h
      · exact marked_ghost_series_term_le ℓ ε v hℓ hε hv b d h
      · exact le_rfl
    _ = (ε * v) ^ d * ∑ b ∈ Ico d (B + 1),
        (ℓ * v) ^ (b - d) / ((b - d).factorial : ℝ) := by
      rw [← sum_filter, hs, mul_sum]
    _ = (ε * v) ^ d * ∑ b ∈ range (B + 1 - d), (ℓ * v) ^ b / (b.factorial : ℝ) := by
      rw [sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg (mul_nonneg hℓ hv) _) (pow_nonneg (mul_nonneg hε hv) _)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_marked_choice_row_le {P : Type*}
    (n : P → ℕ) (Δ D : ℤ) (ρ V v ℓ ε : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hV : 0 ≤ V) (hv : 0 < v)
    (hℓ : 0 ≤ ℓ) (hℓ2 : ℓ ≤ 2) (hε : 0 ≤ ε)
    (t B d : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t)) :
    (∑ e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2),
      if d ≤ t - promotions.card then
        |unrestrictedBoundedSkeletonMass n Δ D ρ V t B s stores promotions e| *
          v ^ unrestrictedSkeletonOutputCount n Δ D t B s ⟨stores, promotions, e⟩ *
          ε ^ d * ℓ ^ (t - promotions.card - d) else 0) ≤
      ε ^ d * v ^ s.2.1.val * unrestrictedEdgeChoiceCost ρ v V 2
        (unrestrictedResidueEligible n Δ D s.2.2).card t promotions.card stores.card := by
  have hcost := unrestrictedEdgeChoiceCost_nonneg hρ0 hv.le hV (by norm_num : (0 : ℝ) ≤ 2)
    (unrestrictedResidueEligible n Δ D s.2.2).card t promotions.card stores.card
  by_cases hd : d ≤ t - promotions.card
  · simp only [hd, if_true]
    have hpow : ℓ ^ (t - promotions.card - d) ≤ (2 : ℝ) ^ (t - promotions.card) :=
      (pow_le_pow_left₀ hℓ hℓ2 _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    calc
      _ ≤ ∑ _e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2),
          ((ρ ^ ((unrestrictedResidueEligible n Δ D s.2.2).card - promotions.card) /
            V ^ promotions.card) * (v ^ s.2.1.val * (v ^ stores.card / v ^ promotions.card))) *
              ε ^ d * (2 : ℝ) ^ (t - promotions.card) := by
        apply sum_le_sum
        intro e _
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right
            (unrestricted_bounded_skeleton_length_cost n Δ D ρ V v hρ0 hρ1 hV hv t B s
              ⟨stores, promotions, e⟩) (pow_nonneg hε _)
        · exact hpow
        · exact pow_nonneg hℓ _
        · positivity
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, promotionChoice_card, Fintype.card_coe]
        unfold unrestrictedEdgeChoiceCost
        ring
  · simp only [hd, if_false, sum_const_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg hε _) (pow_nonneg hv.le _)) hcost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_marked_length_row_le {P : Type*}
    (n : P → ℕ) (Δ D : ℤ) (ρ V v vmin ℓ ε : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin) (hV : vmin ≤ V)
    (hℓ : 0 ≤ ℓ) (hℓ2 : ℓ ≤ 2) (hε : 0 ≤ ε)
    (t B T d : ℕ) (ht : t ≤ T) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    (∑ sk : UnrestrictedLocalEdgeSkeleton n Δ D t B s,
      if d ≤ t - sk.2.1.card then
        |unrestrictedBoundedSkeletonMass n Δ D ρ V t B s sk.1 sk.2.1 sk.2.2| *
          v ^ unrestrictedSkeletonOutputCount n Δ D t B s sk *
          ε ^ d * ℓ ^ (t - sk.2.1.card - d) else 0) ≤
      ε ^ d * v ^ s.2.1.val * unrestrictedEdgeRowBound ρ v vmin T := by
  calc
    _ ≤ ε ^ d * v ^ s.2.1.val * unrestrictedEdgeRowCost ρ v V 2 t
        (fun _ _ => (unrestrictedResidueEligible n Δ D s.2.2).card) := by
      simp only [Fintype.sum_sigma, unrestrictedEdgeRowCost, mul_sum]
      apply sum_le_sum
      intro stores _
      apply sum_le_sum
      intro promotions _
      exact unrestricted_marked_choice_row_le n Δ D ρ V v ℓ ε hρ0.le hρ1.le
        (hvmin.trans_le hV).le (zero_lt_one.trans hv) hℓ hℓ2 hε t B d s stores promotions
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (unrestricted_edge_row_cost_le hρ0 hρ1 hv hvmin hV (by norm_num : (0 : ℝ) ≤ 2) le_rfl
        T t ht (fun _ _ => (unrestrictedResidueEligible n Δ D s.2.2).card))
      (mul_nonneg (pow_nonneg hε _) (pow_nonneg (zero_lt_one.trans hv).le _))
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
end
