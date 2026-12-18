import Conjectures.Erdos.P1057.Part023

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_numeric_error_le {L a q x tau v T P xi : ℝ}
    (s m J ell Q : ℕ) (hL : 1 ≤ L) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hx : 0 ≤ x) (htau : 0 ≤ tau) (hv : 0 < v) (hP : 0 < P)
    (hs : (s : ℝ) ≤ a * Real.log L) (hQ : (Q : ℝ) ≤ L ^ q)
    (hxi : L ^ (-x) ≤ xi) (hT0 : 0 ≤ T) (hT : T ≤ L ^ tau) :
    repeatedBigNumericError s m J ell Q xi T P v ≤
      repeatedBigNumericErrorConstant m J ell a v *
        L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x + tau + 1) / P := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hxi0 : 0 < xi := lt_of_lt_of_le (Real.rpow_pos_of_pos hL0 _) hxi
  have hsL : (s : ℝ) ≤ a * L := hs.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) ha)
  have htwo := repeated_big_log_count_pow_le (L := L) (a := a) (b := 2) m s hL0
    (by norm_num) hs
  have hQ2 : ((Q * Q : ℕ) : ℝ) ≤ L ^ (2 * q) := by
    push_cast
    calc
      (Q : ℝ) * Q ≤ L ^ q * L ^ q := mul_le_mul hQ hQ (Nat.cast_nonneg _) (by positivity)
      _ = L ^ (2 * q) := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hratio : ((Q * Q : ℕ) : ℝ) / xi ≤ L ^ (2 * q + x) := by
    calc
      _ ≤ L ^ (2 * q) / L ^ (-x) := div_le_div₀ (by positivity) hQ2
        (Real.rpow_pos_of_pos hL0 _) hxi
      _ = _ := by rw [← Real.rpow_sub hL0]; congr 1; ring
  have hB : (((Q * Q : ℕ) : ℝ) / xi) ^ 2 ≤ L ^ (4 * q + 2 * x) := by
    calc
      _ ≤ (L ^ (2 * q + x)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity) hratio 2
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; congr 1; ring
  have hgamma : 0 ≤ (m : ℝ) * a * Real.log 2 + 4 * q + 2 * x := by
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hcoeff : 1 + (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / xi) ^ 2 ≤
      2 * L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x) := by
    have hp := mul_le_mul htwo hB (sq_nonneg _) (Real.rpow_nonneg hL0.le _)
    rw [← Real.rpow_add hL0, ← add_assoc] at hp
    have hone := Real.one_le_rpow hL hgamma
    nlinarith
  have hLtau : L ≤ L ^ (tau + 1) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL
      (show (1 : ℝ) ≤ tau + 1 by linarith)
  have hdensity : (((2 * s * (ell + m) : ℕ) : ℝ) * T) ≤
      (2 * a * ((ell + m : ℕ) : ℝ)) * L ^ (tau + 1) := by
    have hh := mul_le_mul hsL hT hT0 (by positivity : 0 ≤ a * L)
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 2 * ((ell + m : ℕ) : ℝ) by positivity)
    rw [Real.rpow_add hL0, Real.rpow_one]
    push_cast at hh' ⊢
    ring_nf at hh' ⊢
    exact hh'
  have hcollision : (s : ℝ) * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / v ≤
      (a * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / v) * L ^ (tau + 1) := by
    have hh := hsL.trans (mul_le_mul_of_nonneg_left hLtau ha)
    have hh' := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (m : ℝ) * (2 * ((J + ell : ℕ) : ℝ)))) hv.le
    ring_nf at hh' ⊢
    exact hh'
  unfold repeatedBigNumericError repeatedBigNumericErrorConstant
  have hsum : (((2 * s * (ell + m) : ℕ) : ℝ) * T / P) +
      (s : ℝ) * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / (v * P) ≤
      (2 * a * ((ell + m : ℕ) : ℝ) +
        a * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / v) * L ^ (tau + 1) / P := by
    have hh := div_le_div_of_nonneg_right (add_le_add hdensity hcollision) hP.le
    ring_nf at hh ⊢
    exact hh
  calc
    _ ≤ (2 * L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x)) *
        ((2 * a * ((ell + m : ℕ) : ℝ) +
          a * ((m : ℝ) * (2 * ((J + ell : ℕ) : ℝ))) / v) * L ^ (tau + 1) / P) :=
      mul_le_mul hcoeff hsum (by positivity) (by positivity)
    _ = _ := by
      rw [show L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x + tau + 1) =
        L ^ ((m : ℝ) * a * Real.log 2 + 4 * q + 2 * x) * L ^ (tau + 1) by
          rw [← Real.rpow_add hL0]; congr 1; ring]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_numeric_error_small (m J ell : ℕ)
    {a q x tau v c : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (hx : 0 ≤ x)
    (htau : 0 ≤ tau) (hv : 0 < v) (hc : 0 < c) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (s Q : ℕ) (xi T P : ℝ),
      (s : ℝ) ≤ a * Real.log L → (Q : ℝ) ≤ L ^ q →
      L ^ (-x) ≤ xi → 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ P →
      repeatedBigNumericError s m J ell Q xi T P v ≤ L ^ (-E) := by
  let K := repeatedBigNumericErrorConstant m J ell a v
  let d := (m : ℝ) * a * Real.log 2 + 4 * q + 2 * x + tau + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop K,
    eventually_exp_neg_rpow_mul_rpow_le hc (show (0 : ℝ) < 1 by norm_num) (d + 1) E]
    with L hL hKL hdecay
  intro s Q xi T P hs hQ hxi hT0 hT hP
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hP0 : 0 < P := lt_of_lt_of_le (Real.exp_pos _) hP
  have hbase := repeated_big_numeric_error_le s m J ell Q hL ha hq hx htau hv hP0
    hs hQ hxi hT0 hT
  change repeatedBigNumericError s m J ell Q xi T P v ≤ K * L ^ d / P at hbase
  calc
    _ ≤ K * L ^ d / P := hbase
    _ ≤ L * L ^ d / Real.exp (L ^ c) := div_le_div₀
      (mul_nonneg hL0.le (Real.rpow_nonneg hL0.le _))
      (mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg hL0.le _))
      (Real.exp_pos _) hP
    _ = Real.exp (-1 * L ^ c) * L ^ (d + 1) := by
      rw [show L ^ (d + 1) = L ^ d * L by rw [Real.rpow_add hL0, Real.rpow_one]]
      simp only [neg_mul, one_mul, Real.exp_neg]
      ring
    _ ≤ _ := hdecay
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_positive_block_bound {L theta beta a D E : ℝ}
    (m s r t n : ℕ) (hL : 3 ≤ L) (htheta : 0 < theta) (htheta1 : theta ≤ 1)
    (hr : beta * Real.log L ≤ (r : ℝ)) (ht : beta * Real.log L ≤ (t : ℝ))
    (hs : (s : ℝ) ≤ a * Real.log L) (hn : n ≤ m * s)
    (hgap : beta * Real.log theta / 2 ≤ -(E + 1))
    (hD : (m : ℝ) * a * Real.log 3 + E + 1 ≤ D) :
    Real.sqrt (theta ^ r) + Real.sqrt (theta ^ t) + (3 : ℝ) ^ n * L ^ (-D) ≤
      L ^ (-E) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hr' := repeated_big_sqrt_probe_le hL1 htheta htheta1 hr hgap
  have ht' := repeated_big_sqrt_probe_le hL1 htheta htheta1 ht hgap
  have hn' : (3 : ℝ) ^ n * L ^ (-D) ≤ L ^ (-(E + 1)) := by
    calc
      _ ≤ (3 : ℝ) ^ (m * s) * L ^ (-D) := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn) (Real.rpow_nonneg hL0.le _)
      _ ≤ L ^ ((m : ℝ) * a * Real.log 3) * L ^ (-D) := mul_le_mul_of_nonneg_right
        (repeated_big_log_count_pow_le m s hL0 (by norm_num) hs)
        (Real.rpow_nonneg hL0.le _)
      _ = L ^ ((m : ℝ) * a * Real.log 3 - D) := by rw [← Real.rpow_add hL0]; rfl
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hlast : 3 * L ^ (-(E + 1)) ≤ L ^ (-E) := by
    rw [show -(E + 1) = -E - 1 by ring, Real.rpow_sub hL0, Real.rpow_one,
      ← mul_div_assoc]
    apply (div_le_iff₀ hL0).mpr
    nlinarith [Real.rpow_pos_of_pos hL0 (-E)]
  linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanResidueWeightMap {X R : Type*} (w : R → ℝ)
    (f : X → R → ℂ) (x : X) (r : R) : ℂ := (w r : ℂ) * f x r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_map_residue_weight {X R : Type*}
    (Proj : (X → ℂ) →ₗ[ℂ] (X → ℂ)) (w : R → ℝ) (f : X → R → ℂ) :
    cleanActiveMap Proj (cleanResidueWeightMap w f) =
      cleanResidueWeightMap w (cleanActiveMap Proj f) := by
  funext x r
  change Proj ((w r : ℂ) • fun y => f y r) x = _
  rw [map_smul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridPatternDampedAction {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ) (B : G → ℕ) (p : FixedOrderedMemoryLabels Pb N)
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ)
    (source : RepeatedBigLists Pb J ell) (r : PhysicalResidues Ps × FixedOrderedResidues p) : ℂ :=
  ∑ i, ∑ aux, ∑ target,
    (cleanHybridBetweenKernel Vb b (C i) ζ θ ρ k B p r.2 (K i) d aux source target *
      physicalPhase ζ (physicalSharedProduct d)) *
    f target (physicalTranslateResidues r.1 (cleanHybridStep k (C i) source aux d),
      fixedOrderedResidueTranslate p r.2 (cleanHybridStep k (C i) source aux d))
section
variable
  {I S G : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype S]
  [sharedInstance3 : Fintype G]
  {Ps : S → Finset ℕ}
  {Pb : G → Finset ℕ}
  {J ell : ℕ}
  {N : G → ℕ}
  (Vb : G → ℝ)
  (b : ∀ g, Pb g → ℝ)
  (C : I → G → Finset (Fin J))
  (ζ θ ρ : ℝ)
  (k : ℤ)
  (B : G → ℕ)
  (p : FixedOrderedMemoryLabels Pb N)
  (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
  (d : PhysicalSharedLists Ps J)
include I S G sharedInstance1 sharedInstance2 sharedInstance3 Ps Pb J ell N Vb b C ζ θ ρ k B p K d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_pattern_damped_factorization
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanHybridPatternDampedAction Vb b C ζ θ ρ k B p K d f =
      cleanResidueWeightMap (fun r => cleanMemoryInputWeight ρ p r.2)
        (cleanHybridPatternCoreAction Vb b C ζ θ k p K d
          (cleanResidueWeightMap (fun r => cleanMemoryOutputWeight ρ B p r.2) f)) := by
  funext source r
  simp only [cleanHybridPatternDampedAction, cleanHybridPatternCoreAction,
    cleanHybridCoreAction, cleanResidueWeightMap, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro aux _
  apply sum_congr rfl
  intro target _
  simp only [cleanHybridBetweenKernel, cleanHybridCoreCoefficient,
    clean_hybrid_memory_factor_split, Complex.ofReal_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_projected_damped_factorization
    (Proj : (RepeatedBigLists Pb J ell → ℂ) →ₗ[ℂ] (RepeatedBigLists Pb J ell → ℂ))
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanActiveMap Proj (cleanHybridPatternDampedAction Vb b C ζ θ ρ k B p K d
      (cleanActiveMap Proj f)) =
      cleanResidueWeightMap (fun r => cleanMemoryInputWeight ρ p r.2)
        (cleanActiveMap Proj (cleanHybridPatternCoreAction Vb b C ζ θ k p K d
          (cleanActiveMap Proj
            (cleanResidueWeightMap (fun r => cleanMemoryOutputWeight ρ B p r.2) f)))) := by
  rw [clean_hybrid_pattern_damped_factorization, clean_active_map_residue_weight,
    clean_active_map_residue_weight]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_residue_weight_norm_le {X R : Type*} [Fintype X] [Fintype R]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (w : R → ℝ)
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∀ r, w r ≤ 1) (f : X → R → ℂ) :
    cleanWeightedNorm μ (cleanResidueWeightMap w f) ≤ cleanWeightedNorm μ f := by
  apply Real.sqrt_le_sqrt
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  apply sum_le_sum
  intro r _
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    ‖cleanResidueWeightMap w f x r‖ = w r * ‖f x r‖ := by
      simp only [cleanResidueWeightMap, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hw0 r)]
    _ ≤ 1 * ‖f x r‖ := mul_le_mul_of_nonneg_right (hw1 r) (norm_nonneg _)
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_projected_damped_norm_le {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (k : ℤ)
    (B : G → ℕ) (p : FixedOrderedMemoryLabels Pb N)
    [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g j, NeZero (p g j).val]
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (Proj : (RepeatedBigLists Pb J ell → ℂ) →ₗ[ℂ] (RepeatedBigLists Pb J ell → ℂ))
    (w : RepeatedBigLists Pb J ell → ℝ) (hw : ∀ x, 0 ≤ w x)
    (M : ℝ) (hM : 0 ≤ M)
    (hcore : ∀ f, cleanWeightedNorm w (cleanActiveMap Proj
      (cleanHybridPatternCoreAction Vb b C ζ θ k p K d (cleanActiveMap Proj f))) ≤
        M * cleanWeightedNorm w f)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanWeightedNorm w (cleanActiveMap Proj
      (cleanHybridPatternDampedAction Vb b C ζ θ ρ k B p K d (cleanActiveMap Proj f))) ≤
        M * cleanWeightedNorm w f := by
  rw [clean_hybrid_projected_damped_factorization]
  exact (clean_residue_weight_norm_le w hw (fun r : PhysicalResidues Ps × FixedOrderedResidues p => cleanMemoryInputWeight ρ p r.2)
    (fun r => clean_memory_input_weight_nonneg hρ0 p r.2)
    (fun r => clean_memory_input_weight_le_one hρ0 hρ1 p r.2) _).trans
      ((hcore _).trans (mul_le_mul_of_nonneg_left
        (clean_residue_weight_norm_le w hw (fun r : PhysicalResidues Ps × FixedOrderedResidues p => cleanMemoryOutputWeight ρ B p r.2)
          (fun r => clean_memory_output_weight_nonneg hρ0 B p r.2)
          (fun r => clean_memory_output_weight_le_one hρ0 hρ1 B p r.2) f) hM))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CleanFullMemoryState {G : Type*} (P : G → Finset ℕ) (J ell B : ℕ) :=
  ProductBoundedOrderedState (fun g => ↥(P g)) (fun g => UnrestrictedResidueParticle (fun p : P g => p.val))
    (fun _ => J + ell) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CleanFullMemoryCoordinates {G : Type*} (P : G → Finset ℕ) (J ell B : ℕ) :=
  Σ N : G → Fin (B + 1), Σ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
    RepeatedBigLists P J ell × FixedOrderedResidues p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanFullMemoryState {G : Type*} {P : G → Finset ℕ} {J ell B : ℕ}
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    CleanFullMemoryState P J ell B :=
  fun g => (fun j => source g (finSumFinEquiv.symm j),
    ⟨N g, fun j => ⟨p g j, r g j⟩⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanFullMemoryEquiv {G : Type*} (P : G → Finset ℕ) (J ell B : ℕ) :
    CleanFullMemoryState P J ell B ≃ CleanFullMemoryCoordinates P J ell B where
  toFun x := ⟨fun g => (x g).2.1, fun g j => ((x g).2.2 j).1,
    (fun g j => (x g).1 (finSumFinEquiv j)), fun g j => ((x g).2.2 j).2⟩
  invFun x := cleanFullMemoryState x.1 x.2.1 x.2.2.1 x.2.2.2
  left_inv x := by
    funext g
    apply Prod.ext
    · funext j
      simp only [cleanFullMemoryState, Equiv.apply_symm_apply]
    · rfl
  right_inv x := by
    rcases x with ⟨N, p, source, r⟩
    simp only [cleanFullMemoryState, Equiv.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryEquiv_symm_apply {G : Type*} (P : G → Finset ℕ) (J ell B : ℕ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    (cleanFullMemoryEquiv P J ell B).symm ⟨N, p, source, r⟩ =
      cleanFullMemoryState N p source r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_total_memory {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ}
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    productTotalMemory (cleanFullMemoryState N p source r) = ∑ g, (N g).val := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanMemoryLabelWeight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {B : ℕ} (ν : ∀ g, P g → ℝ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) : ℝ :=
  ∏ g, (∏ j, ν g (p g j)) / ((N g).val.factorial : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanFullMemoryState_weight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell B : ℕ} (μ ν : ∀ g, P g → ℝ)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    productMemoryWeight μ (fun g z => ν g z.1) (cleanFullMemoryState N p source r) =
      (∏ g, ∏ s, μ g (source g s)) * cleanMemoryLabelWeight ν N p := by
  unfold productMemoryWeight boundedOrderedStateWeight boundedOrderedMemoryWeight
    cleanFullMemoryState cleanMemoryLabelWeight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  congr 1
  exact Equiv.prod_comp finSumFinEquiv.symm (fun s => μ g (source g s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_sum {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell B : ℕ} [∀ g (p : P g), NeZero p.val]
    (μ ν : ∀ g, P g → ℝ) (F : CleanFullMemoryState P J ell B → ℝ) :
    (∑ x : CleanFullMemoryState P J ell B,
      productMemoryWeight μ (fun g z => ν g z.1) x * F x) =
      ∑ N : G → Fin (B + 1),
        ∑ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
          cleanMemoryLabelWeight ν N p *
            ∑ source : RepeatedBigLists P J ell, (∏ g, ∏ s, μ g (source g s)) *
              ∑ r : FixedOrderedResidues p, F (cleanFullMemoryState N p source r) := by
  rw [← (cleanFullMemoryEquiv P J ell B).symm.sum_comp
    (fun x => productMemoryWeight μ (fun g z => ν g z.1) x * F x)]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro N _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro source _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro r _
  rw [cleanFullMemoryEquiv_symm_apply, cleanFullMemoryState_weight]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cleanMemoryLabelWeight_nonneg {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {B : ℕ} (ν : ∀ g, P g → ℝ)
    (hν : ∀ g p, 0 ≤ ν g p)
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) :
    0 ≤ cleanMemoryLabelWeight ν N p :=
  prod_nonneg fun g _ => div_nonneg (prod_nonneg fun j _ => hν g (p g j))
    (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_tilted_residue_energy {G R : Type*}
    [Fintype G] [DecidableEq G] [Fintype R]
    {P : G → Finset ℕ} {J ell B : ℕ} [∀ g (p : P g), NeZero p.val]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (ν : ∀ g, P g → ℝ)
    (f : CleanFullMemoryState P J ell B → R → ℂ) :
    (∑ x : CleanFullMemoryState P J ell B,
      productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g))
        (fun g z => ν g z.1) x * ∑ r : R, ‖f x r‖ ^ 2) =
      ∑ N : G → Fin (B + 1),
        ∑ p : FixedOrderedMemoryLabels P (fun g => (N g).val),
          cleanMemoryLabelWeight ν N p *
            ∑ source : RepeatedBigLists P J ell, repeatedBigActiveMass V b source *
              ∑ r : R × FixedOrderedResidues p,
                ‖f (cleanFullMemoryState N p source r.2) r.1‖ ^ 2 := by
  rw [clean_full_memory_sum]
  apply sum_congr rfl
  intro N _
  apply sum_congr rfl
  intro p _
  congr 1
  apply sum_congr rfl
  intro source _
  congr 1
  rw [Fintype.sum_prod_type, sum_comm]
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {I J : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype J]
  [sharedInstance3 : DecidableEq I]
  [sharedInstance4 : DecidableEq J]
include I J sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_sum_test_equiv
    (choices : J → Finset ℕ) (e : I ≃ J) (F : ℕ → ℝ) :
    (∑ x : ∀ j, choices j, F (orderedSlotProduct choices x)) =
      ∑ y : ∀ i, choices (e i), F (orderedSlotProduct (fun i => choices (e i)) y) := by
  classical
  apply Fintype.sum_equiv (Equiv.piCongrLeft (fun j => choices j) e).symm
  intro x
  congr 1
  exact (e.prod_comp (fun j => (x j).val)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_weight_equiv  (choices : J → Finset ℕ) (e : I ≃ J)
    (normalization : ℝ) (n : ℕ) :
    orderedSlotWeight choices normalization n =
      orderedSlotWeight (fun i => choices (e i)) normalization n := by
  classical
  unfold orderedSlotWeight
  convert ordered_slot_sum_test_equiv choices e
    (fun d => if d = n then 1/normalization else 0) using 1
  all_goals apply Finset.sum_congr (by ext; simp); intro x _; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_sum_test_sum
    (A : I → Finset ℕ) (B : J → Finset ℕ) (F : ℕ → ℝ) :
    (∑ x : ∀ i : I ⊕ J, ↥(Sum.elim A B i), F (orderedSlotProduct (Sum.elim A B) x)) =
      ∑ a : ∀ i, A i, ∑ b : ∀ j, B j,
        F (orderedSlotProduct A a * orderedSlotProduct B b) := by
  classical
  let f : (∀ i, A i) × (∀ j, B j) → ℝ := fun y =>
    F (orderedSlotProduct A y.1 * orderedSlotProduct B y.2)
  calc
    _ = ∑ y, f y := by
      apply Fintype.sum_equiv (Equiv.sumPiEquivProdPi (fun i : I ⊕ J => ↥(Sum.elim A B i)))
      intro x
      congr 1
      exact Fintype.prod_sum_type (fun i => (x i).val)
    _ = _ := Fintype.sum_prod_type f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_weight_sum_split
    (A : I → Finset ℕ) (B : J → Finset ℕ) (normalization : ℝ) (n : ℕ) :
    orderedSlotWeight (Sum.elim A B) normalization n =
      ∑ a : ∀ i, A i, ∑ b : ∀ j, B j,
        if orderedSlotProduct A a * orderedSlotProduct B b = n then 1/normalization else 0 := by
  classical
  unfold orderedSlotWeight
  convert ordered_slot_sum_test_sum A B (fun d => if d = n then 1/normalization else 0) using 1
  apply Finset.sum_congr (by ext; simp)
  intro x _
  rfl
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_factor_choice_sum {G : Type*} (P : G → Finset ℕ) (g : G)
    (q V : ℝ) (n : ℤ) :
    markedDivisorFactor q V (physicalOmega P g n) 1 =
      ∑ p : P g, if (p.val : ℤ) ∣ n then q^(physicalOmega P g n - 1)/V else 0 := by
  classical
  rw [sum_coe_sort (P g) (fun p : ℕ => if (p : ℤ) ∣ n then q^(physicalOmega P g n - 1)/V else 0)]
  rw [← sum_filter]
  simp only [sum_const, nsmul_eq_mul]
  unfold markedDivisorFactor physicalOmega physicalDivisorPool
  simp only [Nat.descFactorial_one, pow_one]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_marked_weight_choice_sum {G : Type*} [DecidableEq G] (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (n : ℤ) :
    markedDivisorWeight groups P q V (fun _ => 1) n =
      ∑ x : ∀ g : groups, P g.val,
        ∏ g : groups, if ((x g).val : ℤ) ∣ n then q^(physicalOmega P g.val n - 1)/V g.val else 0 := by
  classical
  unfold markedDivisorWeight
  rw [← prod_coe_sort groups]
  simp_rw [one_marked_factor_choice_sum]
  exact Fintype.prod_sum _
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
namespace Bounty
open Finset Classical
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostSkeletonAbsMass {P Z : Type*} (A D : Z → ℝ)
    (t B : ℕ) (s : BoundedOrderedState P Z t B) (b : Fin (B + 1))
    (retained : Finset (Fin s.2.1.val)) : ℝ :=
  if retained.card + b.val ≤ B then
    |((∏ j ∈ retained, A (s.2.2 j)) * (∏ j ∈ univ \ retained, D (s.2.2 j))) /
      (b.val.factorial : ℝ)| else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_skeleton_abs_mass_nonneg {P Z : Type*} (A D : Z → ℝ)
    (t B : ℕ) (s : BoundedOrderedState P Z t B) (b : Fin (B + 1))
    (retained : Finset (Fin s.2.1.val)) :
    0 ≤ boundedGhostSkeletonAbsMass A D t B s b retained := by
  unfold boundedGhostSkeletonAbsMass
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_event_abs_factor {P Z : Type*} (A D C ν : Z → ℝ)
    (hν : ∀ z, 0 ≤ ν z) (t B : ℕ) (s : BoundedOrderedState P Z t B)
    (b : Fin (B + 1)) (retained : Finset (Fin s.2.1.val)) (births : Fin b.val → Z) :
    |boundedGhostEventWeight A D C ν t B s ⟨b, retained, births⟩| =
      boundedGhostSkeletonAbsMass A D t B s b retained *
        ∏ j, |C (births j)| * ν (births j) := by
  have hp : |∏ j, C (births j) * ν (births j)| =
      ∏ j, |C (births j)| * ν (births j) := by
    rw [abs_prod]
    apply prod_congr rfl
    intro j _
    rw [abs_mul, abs_of_nonneg (hν _)]
  unfold boundedGhostEventWeight boundedGhostSkeletonAbsMass
  dsimp only
  split_ifs
  · rw [abs_div, abs_mul, hp, abs_div]
    ring
  · simp only [abs_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedSkeletonMass {P : Type*} (n : P → ℕ)
    (Δ D : ℤ) (ρ V : ℝ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2)) : ℝ :=
  if unrestrictedResidueStorageAllowed n D s.1 stores ∧
      (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) stores promotions e).1 ≤ B then
    (ρ ^ orderedPredicateCount ⟨s.2.1.val, s.2.2⟩ unrestrictedResidueHit *
      ρ ^ orderedPredicateCount (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) stores promotions e) unrestrictedResidueHit) /
          V ^ promotions.card else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_skeleton_mass_nonneg {P : Type*} (n : P → ℕ)
    (Δ D : ℤ) (ρ V : ℝ) (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2)) :
    0 ≤ unrestrictedBoundedSkeletonMass n Δ D ρ V t B s stores promotions e := by
  unfold unrestrictedBoundedSkeletonMass
  split_ifs
  · exact div_nonneg (mul_nonneg (pow_nonneg hρ _) (pow_nonneg hρ _)) (pow_nonneg hV _)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_event_fresh_factor {P : Type*} (n : P → ℕ)
    (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2))
    (fresh : UnrestrictedFreshLabels P promotions) :
    unrestrictedBoundedEventWeight n Δ D μ ρ V t B s ⟨stores, promotions, e, fresh⟩ =
      unrestrictedBoundedSkeletonMass n Δ D ρ V t B s stores promotions e *
        unrestrictedFreshWeight μ promotions fresh := by
  unfold unrestrictedBoundedEventWeight unrestrictedEdgeEventMass unrestrictedBoundedSkeletonMass
  dsimp only
  split_ifs
  · rfl
  · exact (zero_mul _).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_bounded_edge_phase_factor {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (target : Fin t → P) (H : Finset P)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) :
    globalBirthBoundedEdgePhase n Δ D t B target H s e.1 e.2.1 e.2.2.1 e.2.2.2 =
      (if ∀ i, e.2.2.2 i ∉ H then 1 else 0) *
        globalBirthBoundedEdgePhase n Δ D t B target ∅ s e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [globalBirthBoundedEdgePhase, notMem_empty]
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fresh_injective_of_target {P Z : Type*} {N t : ℕ}
    (old : Fin N → Z) (label : Z → P) (promotions : Finset (Fin t))
    {eligible : Finset (Fin N)} (e : promotions ↪ ↥eligible)
    (fresh : UnrestrictedFreshLabels P promotions) (target : Fin t → P)
    (hinj : Function.Injective target)
    (htarget : unrestrictedEdgeTarget old label promotions e fresh = target) :
    Function.Injective fresh := by
  intro i j hij
  apply Subtype.ext
  apply hinj
  have hi : unrestrictedEdgeTarget old label promotions e fresh i.val = fresh i := by
    simp only [unrestrictedEdgeTarget, unrestrictedTargetLabels, dif_neg i.property]
  have hj : unrestrictedEdgeTarget old label promotions e fresh j.val = fresh j := by
    simp only [unrestrictedEdgeTarget, unrestrictedTargetLabels, dif_neg j.property]
  rw [htarget] at hi hj
  exact hi.trans (hij.trans hj.symm)
section Full
variable {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
  (target : (g : Fin N) → Fin (S g)ᶜ.card → P g)
  (H : (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullActiveEdgeEvent n S B A Δ D x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_ledger_phase_factor :
    fullEdgeLedgerPhase n S B A Δ D target H x e =
      (if ∀ g i, (e.2 g).2.2.2 i ∉ H g then 1 else 0) *
        fullEdgeLedgerPhase n S B A Δ D target (fun _ => ∅) x e := by
  unfold fullEdgeLedgerPhase
  trans (∏ g, if ∀ i, (e.2 g).2.2.2 i ∉ H g then (1 : ℂ) else 0) *
    (∏ g, globalBirthBoundedEdgePhase (n g)
      (Δ (productActiveMemorySplit S B x).1 e.1 g)
      (D (productActiveMemorySplit S B x).1 e.1 g) (S g)ᶜ.card B (target g) ∅
      ((productActiveMemorySplit S B x).2 g)
      (e.2 g).1 (e.2 g).2.1 (e.2 g).2.2.1 (e.2 g).2.2.2)
  · rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro g _
    exact global_birth_bounded_edge_phase_factor _ _ _ _ _ _ _ _ (e.2 g)
  congr 1
  by_cases h : ∀ g i, (e.2 g).2.2.2 i ∉ H g
  · rw [if_pos h]
    calc
      _ = ∏ _g : Fin N, (1 : ℂ) := prod_congr rfl (fun g _ => if_pos (h g))
      _ = 1 := prod_const_one
  · rw [if_neg h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ g) (if_neg hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_ledger_phase_target_of_nonzero
    (hphase : fullEdgeLedgerPhase n S B A Δ D target H x e ≠ 0) (g : Fin N) :
    unrestrictedEdgeTarget ((productActiveMemorySplit S B x).2 g).2.2 Sigma.fst
      (e.2 g).2.1 (e.2 g).2.2.1 (e.2 g).2.2.2 = target g := by
  by_contra h
  apply hphase
  apply prod_eq_zero (mem_univ g)
  simp only [globalBirthBoundedEdgePhase, h, false_and, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_edge_ledger_phase_fresh_injective
    (hphase : fullEdgeLedgerPhase n S B A Δ D target H x e ≠ 0)
    (htarget : ∀ g, Function.Injective (target g)) (g : Fin N) :
    Function.Injective (e.2 g).2.2.2 :=
  unrestricted_fresh_injective_of_target _ _ _ _ _ _ (htarget g)
    (full_edge_ledger_phase_target_of_nonzero n S B A Δ D target H x e hphase g)
end Full
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_prefix_congr {X R : Type*} [Fintype X] [Semiring R]
    (K H : ℕ → X → X → R) (f g : X → R) (n : ℕ)
    (hK : ∀ j < n, ∀ x y, K j x y = H j x y) (hf : ∀ x, f x = g x) (x : X) :
    finitePathAction K f n x = finitePathAction H g n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih =>
    simp only [finitePathAction]
    apply sum_congr rfl
    intro y hy
    rw [hK n (by omega) x y, ih (fun j hj => hK j (by omega)) y]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemoryPermuteAt_active {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (x : ProductBoundedOrderedState P Z t B) (g : G)
    (τ : Equiv.Perm (Fin (x g).2.1.val)) :
    (fun h => (productMemoryPermuteAt x g τ h).1) = (fun h => (x h).1) := by
  funext h
  by_cases hh : h = g
  · subst h
    simp only [productMemoryPermuteAt, Function.update_self]
  · simp only [productMemoryPermuteAt, Function.update_of_ne hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productMemorySymmetric_mul_active {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} {K : Type*} [Mul K]
    (a : (∀ g, Fin (t g) → P g) → K)
    (f : ProductBoundedOrderedState P Z t B → K) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (fun x => a (fun g => (x g).1) * f x) := by
  intro x g τ
  change a (fun h => (productMemoryPermuteAt x g τ h).1) *
    f (productMemoryPermuteAt x g τ) = a (fun h => (x h).1) * f x
  rw [productMemoryPermuteAt_active, hf x g τ]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedBoundedCleanTarget {P : Type*} (n : P → ℕ) (Δ : ℤ) {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) (target : Fin t → P) :
    BoundedOrderedState P (UnrestrictedResidueParticle n) t B :=
  (target, ⟨s.2.1, unrestrictedResidueTransport n Δ ∘ s.2.2⟩)
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  (n : P → ℕ)
  (Δ D : ℤ)
  (μ : P → ℝ)
  (ρ V : ℝ)
  (t B : ℕ)
  (θ : (Fin t → P) → ℂ)
  (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
  (hf : BoundedOrderedSymmetric f)
  (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
include P sharedInstance1 n Δ D μ ρ V t B θ f hf s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_operator_clean  :
    unrestrictedBoundedOperator n Δ D μ ρ V t B
      (fun s stores promotions e fresh => if stores = ∅ ∧ promotions = ∅ then
        θ (unrestrictedEdgeTarget s.2.2 Sigma.fst promotions e fresh) else 0) f s =
      ((ρ ^ orderedPredicateCount (boundedOrderedTupleToFinite s.2) unrestrictedResidueHit *
        ρ ^ orderedPredicateCount
          (boundedOrderedTupleToFinite (unrestrictedBoundedCleanTarget n Δ s s.1).2)
            unrestrictedResidueHit : ℝ) : ℂ) *
        ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) * θ target *
          f (unrestrictedBoundedCleanTarget n Δ s target) := by
  unfold unrestrictedBoundedOperator unrestrictedBoundedAction
  rw [unrestricted_residue_edge_action_clean n Δ D s.1 s.2.2 μ ρ V B θ
    (boundedOrderedZeroExtension f) ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf)]
  rw [if_pos (Nat.le_of_lt_succ s.2.1.isLt)]
  congr 1
  apply sum_congr rfl
  intro target ht
  congr 1
  exact boundedOrderedZeroExtension_apply f (unrestrictedBoundedCleanTarget n Δ s target)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_clean_event_sum  :
    (∑ e : UnrestrictedBoundedEvent n Δ D t B s,
      (unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e : ℂ) *
        (if e.1 = ∅ ∧ e.2.1 = ∅ then
          θ (unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2) else 0) *
        f (unrestrictedBoundedEventTarget n Δ D t B s e)) =
      ((ρ ^ orderedPredicateCount (boundedOrderedTupleToFinite s.2) unrestrictedResidueHit *
        ρ ^ orderedPredicateCount
          (boundedOrderedTupleToFinite (unrestrictedBoundedCleanTarget n Δ s s.1).2)
            unrestrictedResidueHit : ℝ) : ℂ) *
        ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) * θ target *
          f (unrestrictedBoundedCleanTarget n Δ s target) := by
  exact (unrestricted_bounded_operator_eq_event_sum n Δ D μ ρ V t B
    (fun s stores promotions e fresh => if stores = ∅ ∧ promotions = ∅ then
      θ (unrestrictedEdgeTarget s.2.2 Sigma.fst promotions e fresh) else 0) f s).symm.trans
    (unrestricted_bounded_operator_clean n Δ D μ ρ V t B θ f hf s)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_clean_target_fixed_memory {G : Type*}
    {P : G → Finset ℕ} {t B : ℕ} (N : G → Fin (B + 1))
    (p : FixedOrderedMemoryLabels P (fun g => (N g).val)) (r : FixedOrderedResidues p)
    (g : G) (Δ : ℤ) (source target : Fin t → P g) :
    unrestrictedBoundedCleanTarget (fun q : P g => q.val) (-Δ)
      (source, ⟨N g, fun j => ⟨p g j, r g j⟩⟩) target =
      (target, ⟨N g, fun j => ⟨p g j, fixedOrderedResidueTranslate p r Δ g j⟩⟩) := by
  apply congrArg (fun q : Fin (N g).val → UnrestrictedResidueParticle (fun q : P g => q.val) =>
    (target, (⟨N g, q⟩ : BoundedOrderedTuple _ B)))
  funext j
  exact (fixed_ordered_residue_memory_transport_apply p r Δ g j).symm
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CoupledGhostSkeleton {G : Type*} {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) :=
  ∀ g, Fin (B + 1) × Finset (Fin (s g).2.1.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CoupledGhostSampleIndex {G : Type*} {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s) :=
  (g : G) × Fin (sk g).1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CoupledGhostSamples {G : Type*} {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (sk : CoupledGhostSkeleton t B s) :=
  (i : CoupledGhostSampleIndex t B s sk) → Z i.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostSkeletonEquiv {G : Type*} {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) :
    CoupledGhostEvent t B s ≃ (sk : CoupledGhostSkeleton t B s) × CoupledGhostSamples t B s sk where
  toFun e := ⟨fun g => ⟨(e g).1, (e g).2.1⟩, fun i => (e i.1).2.2 i.2⟩
  invFun v g := ⟨(v.1 g).1, (v.1 g).2, fun i => v.2 ⟨g, i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev UnrestrictedLocalEdgeSkeleton {P : Type*} (n : P → ℕ) (Δ D : ℤ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :=
  (_stores : Finset (Fin t)) × (promotions : Finset (Fin t)) ×
    (promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullActiveEdgeSkeleton {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  (a : A (productActiveMemorySplit S B s).1) ×
    ∀ g, UnrestrictedLocalEdgeSkeleton (n g)
      (Δ (productActiveMemorySplit S B s).1 a g) (D (productActiveMemorySplit S B s).1 a g)
      (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullActiveEdgeSampleIndex {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s) :=
  (g : G) × {i : Fin (S g)ᶜ.card // i ∉ (sk.2 g).2.1}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullActiveEdgeSamples {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s) :=
  (i : FullActiveEdgeSampleIndex n S B A Δ D s sk) → P i.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveEdgeSkeletonEquiv {G : Type*} {P : G → Type*}
    (n : ∀ g, P g → ℕ) {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullActiveEdgeEvent n S B A Δ D s ≃
      (sk : FullActiveEdgeSkeleton n S B A Δ D s) × FullActiveEdgeSamples n S B A Δ D s sk where
  toFun e := by
    refine ⟨⟨e.1, ?_⟩, ?_⟩
    · intro g
      exact ⟨(e.2 g).1, (e.2 g).2.1, (e.2 g).2.2.1⟩
    · intro i
      exact (e.2 i.1).2.2.2 i.2
  invFun v := by
    rcases v with ⟨⟨a, sk⟩, fresh⟩
    exact ⟨a, fun g => ⟨(sk g).1, (sk g).2.1, (sk g).2.2, fun i => fresh ⟨g, i⟩⟩⟩
  left_inv e := by
    rcases e with ⟨a, e⟩
    rfl
  right_inv v := by
    rcases v with ⟨⟨a, sk⟩, fresh⟩
    rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev boundedGhostMemoryPermute {P Z : Type*} {t B : ℕ}
    (s : BoundedOrderedState P Z t B) (τ : Equiv.Perm (Fin s.2.1.val)) :
    BoundedOrderedState P Z t B := (s.1, ⟨s.2.1, s.2.2 ∘ τ⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostEventPermEquiv {P Z : Type*} {t B : ℕ}
    (s : BoundedOrderedState P Z t B) (τ : Equiv.Perm (Fin s.2.1.val)) :
    BoundedGhostEvent t B s ≃ BoundedGhostEvent t B (boundedGhostMemoryPermute s τ) :=
  Equiv.sigmaCongrRight fun _ =>
    Equiv.prodCongr (Equiv.finsetCongr τ.symm) (Equiv.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventPermEquiv_apply {P Z : Type*} {t B : ℕ}
    (s : BoundedOrderedState P Z t B) (τ : Equiv.Perm (Fin s.2.1.val))
    (e : BoundedGhostEvent t B s) :
    boundedGhostEventPermEquiv s τ e =
      ⟨e.1, e.2.1.map τ.symm.toEmbedding, e.2.2⟩ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_event_perm_weight {P Z : Type*} {t B : ℕ}
    (A D C ν : Z → ℝ) (s : BoundedOrderedState P Z t B)
    (τ : Equiv.Perm (Fin s.2.1.val)) (e : BoundedGhostEvent t B s) :
    boundedGhostEventWeight A D C ν t B (boundedGhostMemoryPermute s τ)
        (boundedGhostEventPermEquiv s τ e) = boundedGhostEventWeight A D C ν t B s e := by
  rcases e with ⟨b, retained, births⟩
  rw [boundedGhostEventPermEquiv_apply]
  have hcomp : univ \ retained.map τ.symm.toEmbedding =
      (univ \ retained).map τ.symm.toEmbedding := by
    rw [Finset.map_sdiff]
    simp
  simp only [boundedGhostEventWeight, boundedGhostMemoryPermute, card_map,
    hcomp, prod_map, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_event_perm_test {P Z : Type*} [Fintype Z] [DecidableEq Z]
    {t B : ℕ} (s : BoundedOrderedState P Z t B)
    (τ : Equiv.Perm (Fin s.2.1.val)) (e : BoundedGhostEvent t B s)
    (f : BoundedOrderedState P Z t B → ℂ) (hf : BoundedOrderedSymmetric f) :
    f (boundedGhostEventTarget t B (boundedGhostMemoryPermute s τ)
        (boundedGhostEventPermEquiv s τ e)) = f (boundedGhostEventTarget t B s e) := by
  rw [boundedGhostEventPermEquiv_apply]
  rcases e with ⟨b, retained, births⟩
  have hocc : orderedTupleOccupancy
      (retainedBirthTuple (s.2.2 ∘ τ) (retained.map τ.symm.toEmbedding) births) =
      orderedTupleOccupancy (retainedBirthTuple s.2.2 retained births) := by
    simp only [retained_birth_tuple_occupancy, retainedTupleOccupancy, sum_map,
      Function.comp_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  have hext := symmetric_tuple_equal_on_occupancy (boundedOrderedZeroExtension f s.1)
    ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf s.1) _ _ hocc
  by_cases h : retained.card + b.val ≤ B
  · simpa [boundedGhostEventTarget, boundedGhostMemoryPermute,
      boundedOrderedZeroExtension, retainedBirthTuple, h] using hext
  · simpa [boundedGhostEventTarget, boundedGhostMemoryPermute,
      retainedBirthTuple, h] using hf s.1 s.2.1 s.2.2 τ
end Bounty
end
section
open Finset Classical
namespace Bounty
section Integral
variable {K : Type u} {X : Type v} (E : K → X → Type w)
    [∀ k x, Fintype (E k x)] (target : ∀ k x, E k x → X)
    (weight : ∀ k x, E k x → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteEventPathIntegral (steps : List K) (x : X)
    (F : FiniteEventPath E target steps x → ℝ) : ℝ :=
  let _ := finiteEventPathFintype E target steps x
  ∑ p, finiteEventPathWeight E target weight steps x p * F p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_integral_nil (x : X)
    (F : FiniteEventPath E target [] x → ℝ) :
    finiteEventPathIntegral E target weight [] x F = F PUnit.unit := by
  change (∑ p : PUnit.{w + 1}, 1 * F p) = F PUnit.unit
  simpa only [one_mul] using Fintype.sum_subsingleton (fun p : PUnit.{w + 1} => 1 * F p) PUnit.unit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_integral_cons (k : K) (steps : List K) (x : X)
    (F : FiniteEventPath E target (k :: steps) x → ℝ) :
    finiteEventPathIntegral E target weight (k :: steps) x F =
      ∑ e : E k x, weight k x e * finiteEventPathIntegral E target weight steps
        (target k x e) (fun p => F ⟨e, p⟩) := by
  let _ : ∀ e : E k x, Fintype (FiniteEventPath E target steps (target k x e)) :=
    fun e => finiteEventPathFintype E target steps (target k x e)
  change (∑ p : (e : E k x) × FiniteEventPath E target steps (target k x e),
    (weight k x p.1 * finiteEventPathWeight E target weight steps _ p.2) * F p) = _
  rw [Fintype.sum_sigma]
  simp only [finiteEventPathIntegral, mul_sum, mul_assoc]
end Integral
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_length_row_le_raw {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V v : ℝ)
    (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (hv : 0 ≤ v) (hμ : ∀ p, 0 ≤ μ p)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    (∑ e : UnrestrictedBoundedEvent n Δ D t B s,
      |unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e| *
        v ^ (unrestrictedBoundedEventTarget n Δ D t B s e).2.1.val) ≤
      unrestrictedEdgeRowMass s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V v
        (unrestrictedResidueEligible n Δ D s.2.2) := by
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type,
    unrestrictedEdgeRowMass, unrestrictedEdgeChoiceRowMass]
  apply sum_le_sum
  intro stores _
  apply sum_le_sum
  intro promotions _
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro fresh _
  rw [abs_of_nonneg (unrestrictedBoundedEventWeight_nonneg n Δ D μ hρ hV hμ t B s _)]
  by_cases h : unrestrictedResidueStorageAllowed n D s.1 stores ∧
      (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) stores promotions e).1 ≤ B
  · simp [unrestrictedBoundedEventWeight, unrestrictedBoundedEventTarget, h.1, h.2]
  · simp only [unrestrictedBoundedEventWeight, h, if_false, zero_mul]
    exact mul_nonneg (unrestrictedEdgeEventMass_nonneg _ _ _ _ _ μ hρ hV hμ _ _ _ _)
      (pow_nonneg hv _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_length_row_le {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) {ρ V v vmin : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : vmin ≤ V) (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    (∑ e : UnrestrictedBoundedEvent n Δ D t B s,
      |unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e| *
        v ^ (unrestrictedBoundedEventTarget n Δ D t B s e).2.1.val) ≤
      v ^ s.2.1.val * unrestrictedEdgeRowBound ρ v vmin T := by
  exact (unrestricted_bounded_length_row_le_raw n Δ D μ ρ V v hρ0.le
    (hvmin.trans_le hV).le (zero_lt_one.trans hv).le hμ t B s).trans
      (unrestricted_edge_row_mass_le s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ hρ0 hρ1 hv hvmin hV hμ hmass
        (unrestrictedResidueEligible n Δ D s.2.2)
        (unrestrictedResidueEligible_translated_hit n Δ D s.2.2) T ht)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_nonneg_pair_coefficient_bound {ι : Type*} (F : Finset ι)
    (A f g : ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ v ∈ F, 0 ≤ A v) (hf : ∀ v ∈ F, f v ≤ K)
    (hg0 : ∀ v ∈ F, 0 ≤ g v) (hg : ∀ v ∈ F, g v ≤ K) :
    (∑ v ∈ F, A v*f v*g v) ≤ K^2*(∑ v ∈ F, A v) := by
  calc
    _ ≤ ∑ v ∈ F, A v*K^2 := by
      apply sum_le_sum
      intro v hv
      have hfg : f v*g v ≤ K*K := mul_le_mul (hf v hv) (hg v hv) (hg0 v hv) hK
      simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left hfg (hA v hv)
    _ = _ := by rw [← sum_mul]; ring
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_forbidden_hits_mass_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (F : Finset P) (a0 : ℝ) (hatom : ∀ p, μ p ≤ a0) :
    (∑ f : A → P, cleanAuxiliaryWeight μ f * (if ∃ a, f a ∈ F then 1 else 0)) ≤
      (Fintype.card A : ℝ) * F.card * a0 := by
  classical
  have he (f : A → P) : (∃ a, f a ∈ F) ↔ ∃ a, ∃ p : F, f a = p.val := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ⟨f a, ha⟩, rfl⟩
    · rintro ⟨a, p, hp⟩
      exact ⟨a, hp ▸ p.property⟩
  simp_rw [he]
  simpa only [Fintype.card_coe] using
    clean_auxiliary_hits_mass_le (A := A) μ hμ0 hμ (fun p : F => p.val) a0 hatom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_normalized_product_marginal {G : Type*} [Fintype G] [DecidableEq G]
    {X : G → Type*} [∀ g, Fintype (X g)]
    (w : ∀ g, X g → ℝ) (hw : ∀ g, ∑ x, w g x = 1) (g : G) (F : X g → ℝ) :
    (∑ x : ∀ g, X g, (∏ i, w i (x i)) * F (x g)) = ∑ x : X g, w g x * F x := by
  let factors (i : G) (x : X i) : ℝ := w i x * (if h : i = g then F (h ▸ x) else 1)
  have hprod (x : ∀ g, X g) : (∏ i, w i (x i)) * F (x g) = ∏ i, factors i (x i) := by
    simp only [factors, prod_mul_distrib]
    congr 1
    rw [prod_eq_single g]
    · simp
    · intro i _ hig
      simp only [dif_neg hig]
    · simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum factors, prod_eq_single g]
  · simp only [factors, ↓reduceDIte]
  · intro i _ hig
    simpa only [factors, dif_neg hig, mul_one] using hw i
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_forbidden_hits_mass_le {G : Type*} [Fintype G] [DecidableEq G]
    {A P : G → Type*} [∀ g, Fintype (A g)] [∀ g, DecidableEq (A g)]
    [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (hμ0 : ∀ g p, 0 ≤ μ g p) (hμ : ∀ g, ∑ p, μ g p = 1)
    (F : ∀ g, Finset (P g)) (a0 : G → ℝ) (hatom : ∀ g p, μ g p ≤ a0 g) :
    (∑ f : ∀ g, A g → P g, (∏ g, ∏ a, μ g (f g a)) *
      (if ∃ g a, f g a ∈ F g then 1 else 0)) ≤
      ∑ g, (Fintype.card (A g) : ℝ) * (F g).card * a0 g := by
  classical
  have hgroup (g : G) : (∑ f : A g → P g, ∏ a, μ g (f a)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hμ, prod_const_one]
  calc
    _ ≤ ∑ g, ∑ f : ∀ g, A g → P g, (∏ g, ∏ a, μ g (f g a)) *
        (if ∃ a, f g a ∈ F g then 1 else 0) :=
by
      rw [sum_comm]
      apply sum_le_sum
      intro f _
      have hn : 0 ≤ ∏ g, ∏ a, μ g (f g a) :=
        prod_nonneg (fun g _ => prod_nonneg (fun a _ => hμ0 g (f g a)))
      have hnn : ∀ i ∈ (univ : Finset G),
          0 ≤ (∏ g, ∏ a, μ g (f g a)) * (if ∃ a, f i a ∈ F i then 1 else 0) := by
        intro i _
        exact mul_nonneg hn (by split_ifs <;> norm_num)
      by_cases he : ∃ g a, f g a ∈ F g
      · obtain ⟨g, a, ha⟩ := he
        rw [if_pos ⟨g, a, ha⟩, mul_one]
        have hs := single_le_sum hnn (mem_univ g)
        rw [if_pos ⟨a, ha⟩, mul_one] at hs
        exact hs
      · rw [if_neg he, mul_zero]
        exact sum_nonneg hnn
    _ = ∑ g, ∑ f : A g → P g, (∏ a, μ g (f a)) *
        (if ∃ a, f a ∈ F g then 1 else 0) := by
      apply sum_congr rfl
      intro g _
      have hm := finite_normalized_product_marginal (X := fun g => A g → P g) (fun g f => ∏ a, μ g (f a)) hgroup g
        (fun f => if ∃ a, f a ∈ F g then 1 else 0)
      convert hm using 1
    _ ≤ _ := by
      apply sum_le_sum
      intro g _
      have hh := finite_forbidden_hits_mass_le (A := A g)
        (μ g) (hμ0 g) (hμ g) (F g) (a0 g) (hatom g)
      convert hh using 1 <;> rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_compatible_mass_balance {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (x y : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V (fun _ _ => 1) x *
      (if repeatedBigSharedCompatible C x y then repeatedBigTargetMass V (fun _ _ => 1) C y else 0) =
    repeatedBigActiveMass V (fun _ _ => 1) y *
      (if repeatedBigSharedCompatible C y x then repeatedBigTargetMass V (fun _ _ => 1) C x else 0) := by
  by_cases h : repeatedBigSharedCompatible C x y
  · rw [if_pos h, if_pos (repeated_big_shared_compatible_symm C h)]
    exact repeated_big_active_target_mass_balance V (fun _ _ => 1) C h
  · have hr : ¬repeatedBigSharedCompatible C y x := fun hh => h (repeated_big_shared_compatible_symm C hh)
    simp only [if_neg h, if_neg hr, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_rare_transition_norm {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (E : RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (hE : ∀ x y, ‖E x y‖ ≤ B * (if repeatedBigSharedCompatible C x y then
      repeatedBigTargetMass V (fun _ _ => 1) C y else 0))
    (Q : RepeatedBigLists P J ell → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : ∀ x, (∑ y, (if repeatedBigSharedCompatible C x y then
      repeatedBigTargetMass V (fun _ _ => 1) C y else 0) * (if Q y then 1 else 0)) ≤ δ)
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (fun x => ∑ y, (if Q y then E x y else 0) * f y) ≤
      (B * Real.sqrt δ) * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  let m := fun x y : RepeatedBigLists P J ell => if repeatedBigSharedCompatible C x y then
    repeatedBigTargetMass V (fun _ _ => 1) C y else 0
  let w : RepeatedBigLists P J ell → ℝ := repeatedBigActiveMass V (fun _ _ => 1)
  have hw (x) : 0 ≤ w x := repeated_big_untilted_active_mass_nonneg V (fun g => (hV g).le) x
  have hm (x y) : 0 ≤ m x y := by
    dsimp only [m]
    split_ifs
    · exact repeated_big_untilted_target_mass_nonneg V (fun g => (hV g).le) C y
    · exact le_rfl
  have hb (x y) : ‖if Q y then E x y else 0‖ ≤ B * m x y := by
    split_ifs
    · exact hE x y
    · simpa only [norm_zero] using mul_nonneg hB (hm x y)
  have hr (x) : ∑ y, ‖if Q y then E x y else 0‖ ≤ B * δ := by
    calc
      _ ≤ ∑ y, B * (m x y * (if Q y then 1 else 0)) := by
        apply sum_le_sum
        intro y _
        by_cases h : Q y
        · simpa only [if_pos h, mul_one] using hE x y
        · simp only [if_neg h, norm_zero, mul_zero, le_refl]
      _ = B * ∑ y, m x y * (if Q y then 1 else 0) := (mul_sum _ _ _).symm
      _ ≤ B * δ := mul_le_mul_of_nonneg_left (hQ x) hB
  have hc (y) : ∑ x, w x * ‖if Q y then E x y else 0‖ ≤ B * w y := by
    calc
      _ ≤ ∑ x, w x * (B * m x y) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x y) (hw x)
      _ = ∑ x, B * (w y * m y x) := by
        apply sum_congr rfl
        intro x _
        calc
          _ = B * (w x * m x y) := by ring
          _ = _ := congrArg (fun z : ℝ => B * z) (repeated_big_compatible_mass_balance V C x y)
      _ = B * w y := by
        simp only [← mul_assoc, ← mul_sum, m,
          repeated_big_untilted_compatible_target_mass_sum V C hV hMass y, mul_one]
  have h := finite_weighted_schur_transition_norm univ w (fun _ => 1)
    (fun x y => if Q y then E x y else 0) (fun x _ => hw x) (fun _ _ => zero_lt_one)
    (mul_nonneg hB hδ) hB
    (fun x _ => by simpa only [mul_one] using hr x)
    (fun y _ => by simpa only [mul_one] using hc y) f
  have hs : Real.sqrt (B * δ * B) = B * Real.sqrt δ := by
    rw [show B * δ * B = B ^ 2 * δ by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB]
  simpa only [hs, cleanActiveNorm, w] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_unbanned_transition_norm_le {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (_hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (x y : RepeatedBigLists P J ell) :
    ‖∑ a, repeatedBigUnbannedKernel V (fun _ _ => 1) C ζ K a x y‖ ≤
      B * (if repeatedBigSharedCompatible C x y then
        repeatedBigTargetMass V (fun _ _ => 1) C y else 0) := by
  by_cases h : repeatedBigSharedCompatible C x y
  · rw [if_pos h]
    calc
      _ ≤ ∑ a, ‖repeatedBigUnbannedKernel V (fun _ _ => 1) C ζ K a x y‖ := norm_sum_le _ _
      _ ≤ ∑ a, physicalAuxMass V C a * B * repeatedBigTargetMass V (fun _ _ => 1) C y := by
        apply sum_le_sum
        intro a _
        have ha := physical_aux_mass_nonneg V C (fun g => (hV g).le) a
        have ht := repeated_big_untilted_target_mass_nonneg V (fun g => (hV g).le) C y
        simp only [repeatedBigUnbannedKernel, if_pos h, norm_mul, physical_phase_norm,
          mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg ht]
        calc
          _ ≤ (physicalAuxMass V C a * repeatedBigTargetMass V (fun _ _ => 1) C y) * B :=
            mul_le_mul_of_nonneg_left (hK x y a) (mul_nonneg ha ht)
          _ = _ := by ring
      _ = _ := by rw [← sum_mul, ← sum_mul, physical_aux_mass_sum V C hV hMass, one_mul]
  · simp only [repeatedBigUnbannedKernel, if_neg h, sum_const_zero, norm_zero, mul_zero, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_unbanned_target_mask_norm {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (Q : RepeatedBigLists P J ell → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (hQ : ∀ x, (∑ y, (if repeatedBigSharedCompatible C x y then
      repeatedBigTargetMass V (fun _ _ => 1) C y else 0) * (if Q y then 1 else 0)) ≤ δ)
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigUnbannedRowAction V C ζ (fun x y a => if Q y then K x y a else 0) f) ≤
      (B * Real.sqrt δ) * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  have h := repeated_big_rare_transition_norm V C hV hMass
    (fun x y => ∑ a, repeatedBigUnbannedKernel V (fun _ _ => 1) C ζ K a x y)
    B hB (repeated_big_unbanned_transition_norm_le V C hV hMass ζ K B hB hK) Q δ hδ hQ f
  have he : repeatedBigUnbannedRowAction V C ζ (fun x y a => if Q y then K x y a else 0) f =
      (fun x => ∑ y, (if Q y then ∑ a, repeatedBigUnbannedKernel V (fun _ _ => 1) C ζ K a x y else 0) * f y) := by
    funext x
    apply sum_congr rfl
    intro y _
    by_cases hy : Q y <;> simp [repeatedBigUnbannedKernel, hy]
  rw [he]
  exact h
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_walk_scalar_zero_iff {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) :
    physicalMemoryWalkScalar V patterns C ζ K a L edges = 0 ↔
      physicalBareWalkScalar V patterns C ζ K a L edges = 0 := by
  rw [physical_memory_walk_scalar_factor]
  have hn : (∏ j ∈ range edges, physicalCompletionMass V (C (a j).2.2.1.val) ell : ℝ) ≠ 0 :=
    ne_of_gt (prod_pos (fun j _ => physical_completion_mass_pos V _ ell hV))
  have hn' : ((∏ j ∈ range edges, physicalCompletionMass V (C (a j).2.2.1.val) ell : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hn
  exact (mul_eq_zero_iff_left hn').symm
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_sum_Ioc_interval_by_parts (f g : ℕ → ℂ) {m n : ℕ} (hmn : m < n) :
    (∑ i ∈ Ioc m n, f i*g i) =
      f n*(∑ j ∈ Ioc m n, g j)-
      ∑ i ∈ Ioc m (n-1), (f (i+1)-f i)*(∑ j ∈ Ioc m i, g j) := by
  let h := fun j => if m < j then g j else 0
  have hpref (k : ℕ) : (∑ j ∈ range (k+1), h j) = ∑ j ∈ Ioc m k, g j := by
    dsimp only [h]
    rw [← sum_filter]
    apply sum_congr
    · ext j
      simp only [mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc, and_comm]
    · intro j _
      rfl
  have hh := sum_Ioc_by_parts f h hmn
  simp only [smul_eq_mul, hpref, Ioc_self, sum_empty, mul_zero, sub_zero] at hh
  convert hh using 1
  apply sum_congr rfl
  intro i hi
  simp only [h, if_pos (mem_Ioc.mp hi).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_complex_sum_Ioc_le_of_interval_prefix (f g : ℕ → ℂ) {m n : ℕ}
    (hmn : m < n) {B : ℝ}
    (hprefix : ∀ i ∈ Icc m n, ‖∑ j ∈ Ioc m i, g j‖ ≤ B) :
    ‖∑ i ∈ Ioc m n, f i*g i‖ ≤
      (‖f n‖+∑ i ∈ Ioc m (n-1), ‖f (i+1)-f i‖)*B := by
  rw [complex_sum_Ioc_interval_by_parts f g hmn]
  calc
    _ ≤ ‖f n*(∑ j ∈ Ioc m n, g j)‖+
        ‖∑ i ∈ Ioc m (n-1), (f (i+1)-f i)*(∑ j ∈ Ioc m i, g j)‖ := norm_sub_le _ _
    _ ≤ ‖f n‖*B+∑ i ∈ Ioc m (n-1), ‖f (i+1)-f i‖*B := by
      apply add_le_add
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hprefix n (mem_Icc.mpr ⟨hmn.le, le_rfl⟩)) (norm_nonneg _)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (hprefix i (mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le, (mem_Ioc.mp hi).2.trans (Nat.sub_le _ _)⟩))
          (norm_nonneg _)
    _ = _ := by rw [← sum_mul, add_mul]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicMellinWeight (v t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((v*Real.log t : ℝ) : ℂ)) / (t : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_exp_imaginary_difference (x y : ℝ) :
    ‖Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ))‖ ≤ |x-y| := by
  have heq : Complex.exp (Complex.I*(x : ℂ))-Complex.exp (Complex.I*(y : ℂ)) =
      Complex.exp (Complex.I*(y : ℂ))*(Complex.exp (Complex.I*((x-y : ℝ) : ℂ))-1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_harmonic_mellin_weight (v : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖harmonicMellinWeight v t‖ = 1/t := by
  simp only [harmonicMellinWeight, norm_div, Complex.norm_exp_I_mul_ofReal,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_weight_variation {v s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ‖harmonicMellinWeight v t-harmonicMellinWeight v s‖ ≤
      (1+|v|)*(t-s)/(s*t) := by
  have ht : 0 < t := hs.trans_le hst
  have hlog0 : 0 ≤ Real.log t-Real.log s := sub_nonneg.mpr (Real.log_le_log hs hst)
  have hlog : Real.log t-Real.log s ≤ (t-s)/s := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at h
    convert h using 1
    field_simp
  let et := Complex.exp (Complex.I*((v*Real.log t : ℝ) : ℂ))
  let es := Complex.exp (Complex.I*((v*Real.log s : ℝ) : ℂ))
  have hphase : ‖et-es‖ ≤ |v| *(Real.log t-Real.log s) := by
    have h := norm_exp_imaginary_difference (v*Real.log t) (v*Real.log s)
    rw [← mul_sub, abs_mul, abs_of_nonneg hlog0] at h
    exact h
  have heq : harmonicMellinWeight v t-harmonicMellinWeight v s =
      (et-es)/(t : ℂ)+es*((1/t-1/s : ℝ) : ℂ) := by
    dsimp [harmonicMellinWeight, et, es]
    push_cast
    ring
  have hinv : |1/t-1/s| = (t-s)/(s*t) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hs hst))]
    field_simp
    ring
  calc
    _ ≤ ‖(et-es)/(t : ℂ)‖+‖es*((1/t-1/s : ℝ) : ℂ)‖ := by
      rw [heq]
      exact norm_add_le _ _
    _ = ‖et-es‖/t+(t-s)/(s*t) := by
      rw [norm_div, norm_mul]
      simp only [es, Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, one_mul, hinv]
    _ ≤ (|v| *((t-s)/s))/t+(t-s)/(s*t) := by
      exact add_le_add (div_le_div_of_nonneg_right
        (hphase.trans (mul_le_mul_of_nonneg_left hlog (abs_nonneg v))) ht.le) le_rfl
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mellin_weight_variation_lower_scale {v s t Y : ℝ}
    (hY : 0 < Y) (hYs : Y ≤ s) (hst : s ≤ t) :
    ‖harmonicMellinWeight v t-harmonicMellinWeight v s‖ ≤
      (1+|v|)*(t-s)/Y^2 := by
  have hs : 0 < s := hY.trans_le hYs
  apply (harmonic_mellin_weight_variation hs hst).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  calc
    Y^2 = Y*Y := pow_two Y
    _ ≤ s*t := mul_le_mul hYs (hYs.trans hst) hY.le hs.le
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birthForestCausalMass_le_coordinate_costs {n : ℕ} {α : Type*} [Fintype α]
    (code : BirthForestCode n) (w : BirthForestCausalWeights n α)
    (M ε : Fin n → ℝ) (hM : ∀ i, 0 ≤ M i) (hε : ∀ i, 0 ≤ ε i)
    (hw : ∀ i h a, 0 ≤ w i h a)
    (hsum : ∀ i h, ∑ a, w i h a ≤ M i) (hatom : ∀ i h a, w i h a ≤ ε i) :
    birthForestCausalMass code w ≤ ∏ i, match code i with | none => M i | some _ => ε i := by
  induction n with
  | zero => simp [birthForestCausalMass, birthForestCausalAssignmentMass, birthForestAssignmentMass, Fintype.prod_empty]
  | succ n ih =>
    have hprev := ih (birthForestCodeInit code) (fun i => w i.castSucc)
      (fun i => M i.castSucc) (fun i => ε i.castSucc) (fun i => hM i.castSucc)
      (fun i => hε i.castSucc) (fun i h a => hw i.castSucc h a)
      (fun i h => hsum i.castSucc h) (fun i h a => hatom i.castSucc h a)
    rw [birthForestCausalMass_last, Fin.prod_univ_castSucc]
    cases hc : code (Fin.last n) with
    | none =>
      calc
        _ ≤ ∑ f : Fin n → α,
            birthForestCausalAssignmentMass (birthForestCodeInit code) (fun i => w i.castSucc) f * M (Fin.last n) := by
          apply sum_le_sum
          intro f _
          exact mul_le_mul_of_nonneg_left (hsum _ _)
            (birthForestCausalAssignmentMass_nonneg _ _ (fun i h a => hw i.castSucc h a) f)
        _ = birthForestCausalMass (birthForestCodeInit code) (fun i => w i.castSucc) * M (Fin.last n) :=
          (sum_mul _ _ _).symm
        _ ≤ _ := by
          apply le_trans (mul_le_mul_of_nonneg_right hprev (hM (Fin.last n)))
          apply le_of_eq
          congr 1
          apply prod_congr rfl
          intro i _
          unfold birthForestCodeInit
          cases code i.castSucc <;> rfl
    | some p =>
      calc
        _ ≤ ∑ f : Fin n → α,
            birthForestCausalAssignmentMass (birthForestCodeInit code) (fun i => w i.castSucc) f * ε (Fin.last n) := by
          apply sum_le_sum
          intro f _
          exact mul_le_mul_of_nonneg_left (hatom _ _ _)
            (birthForestCausalAssignmentMass_nonneg _ _ (fun i h a => hw i.castSucc h a) f)
        _ = birthForestCausalMass (birthForestCodeInit code) (fun i => w i.castSucc) * ε (Fin.last n) :=
          (sum_mul _ _ _).symm
        _ ≤ _ := by
          apply le_trans (mul_le_mul_of_nonneg_right hprev (hε (Fin.last n)))
          apply le_of_eq
          congr 1
          apply prod_congr rfl
          intro i _
          unfold birthForestCodeInit
          cases code i.castSucc <;> rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteExternalFiberAverage {C R Y : Type*} {A : C → Type*}
    [∀ c, Fintype (A c)] (ω : ∀ c, A c → ℝ)
    (T : ∀ c, A c → (Y → ℂ) → Y → ℂ) (τ : ∀ c, A c → R ≃ R)
    (f : C → Y → R → ℂ) (c : C) (y : Y) (r : R) : ℂ :=
  ∑ a, (ω c a : ℂ) * T c a (fun z => f c z (τ c a r)) y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_aimeBeyond_fiber_average_energy_le {C R Y : Type*}
    [Fintype R] [Fintype Y] {A : C → Type*} [∀ c, Fintype (A c)]
    (μ : Y → ℝ) (hμ : ∀ y, 0 ≤ μ y)
    (ω : ∀ c, A c → ℝ) (hω : ∀ c a, 0 ≤ ω c a)
    (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    (T : ∀ c, A c → (Y → ℂ) → Y → ℂ) (τ : ∀ c, A c → R ≃ R)
    (f : C → Y → R → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ c a r, finiteWeightedEnergy μ (T c a (fun z => f c z r)) ≤
      L * finiteWeightedEnergy μ (fun z => f c z r)) (c : C) :
    (∑ r, finiteWeightedEnergy μ (fun y => finiteExternalFiberAverage ω T τ f c y r)) ≤
      L * ∑ r, finiteWeightedEnergy μ (fun y => f c y r) := by
  calc
    _ ≤ ∑ r, ∑ a, ω c a * finiteWeightedEnergy μ
        (T c a (fun z => f c z (τ c a r))) := by
      apply sum_le_sum
      intro r _
      exact finite_subprobability_average_energy_le (ω c) μ (hω c) (hωmass c) hμ _
    _ ≤ ∑ r, ∑ a, ω c a * (L * finiteWeightedEnergy μ (fun z => f c z (τ c a r))) := by
      apply sum_le_sum
      intro r _
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hT c a (τ c a r)) (hω c a)
    _ = (∑ a, ω c a) * (L * ∑ r, finiteWeightedEnergy μ (fun y => f c y r)) := by
      rw [sum_comm]
      simp only [← mul_sum]
      rw [sum_mul]
      apply sum_congr rfl
      intro a _
      rw [Equiv.sum_comp (τ c a) (fun r => finiteWeightedEnergy μ (fun z => f c z r))]
    _ ≤ 1 * (L * ∑ r, finiteWeightedEnergy μ (fun y => f c y r)) := by
      apply mul_le_mul_of_nonneg_right (hωmass c)
      exact mul_nonneg hL (sum_nonneg fun r _ =>
        sum_nonneg fun y _ => mul_nonneg (hμ y) (sq_nonneg _))
    _ = _ := one_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def equivExternalFiberAverage {X C Y R : Type*} {A : C → Type*}
    [∀ c, Fintype (A c)] (e : X ≃ C × Y) (ω : ∀ c, A c → ℝ)
    (T : ∀ c, A c → (Y → ℂ) → Y → ℂ) (τ : ∀ c, A c → R ≃ R)
    (f : X → R → ℂ) (x : X) (r : R) : ℂ :=
  finiteExternalFiberAverage ω T τ (fun c y r => f (e.symm (c, y)) r) (e x).1 (e x).2 r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equiv_aimeBeyond_fiber_average_energy_le {X C Y R : Type*}
    [Fintype X] [Fintype C] [Fintype Y] [Fintype R]
    {A : C → Type*} [∀ c, Fintype (A c)]
    (e : X ≃ C × Y) (W : X → ℝ) (κ : C → ℝ) (μ : Y → ℝ)
    (hW : ∀ c y, W (e.symm (c, y)) = κ c * μ y)
    (hκ : ∀ c, 0 ≤ κ c) (hμ : ∀ y, 0 ≤ μ y)
    (ω : ∀ c, A c → ℝ) (hω : ∀ c a, 0 ≤ ω c a)
    (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    (T : ∀ c, A c → (Y → ℂ) → Y → ℂ) (τ : ∀ c, A c → R ≃ R)
    (f : X → R → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hT : ∀ c a r, finiteWeightedEnergy μ (T c a (fun y => f (e.symm (c, y)) r)) ≤
      L * finiteWeightedEnergy μ (fun y => f (e.symm (c, y)) r)) :
    (∑ r, finiteWeightedEnergy W (fun x => equivExternalFiberAverage e ω T τ f x r)) ≤
      L * ∑ r, finiteWeightedEnergy W (fun x => f x r) := by
  simp_rw [finite_energy_equiv_fibers e W κ μ hW]
  unfold finiteFiberEnergy equivFiberSlice
  dsimp only [equivExternalFiberAverage]
  simp only [Equiv.apply_symm_apply]
  rw [sum_comm, sum_comm (f := fun r c => κ c * finiteWeightedEnergy μ (fun y => f (e.symm (c,y)) r))]
  simp only [← mul_sum]
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  calc
    _ ≤ κ c * (L * ∑ r, finiteWeightedEnergy μ (fun y => f (e.symm (c,y)) r)) :=
      mul_le_mul_of_nonneg_left
        (finite_aimeBeyond_fiber_average_energy_le μ hμ ω hω hωmass T τ _ hL hT c) (hκ c)
    _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_weighted_energy_of_scaled_norm {X : Type*} [Fintype X]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (H : ℝ) (hH : 0 ≤ H) (K : ℝ)
    (f output majorant : X → ℂ)
    (hdom : ∀ x, ‖output x‖ ≤ ‖(H : ℂ) * majorant x‖)
    (hbase : finiteWeightedEnergy w majorant ≤ K * finiteWeightedEnergy w f) :
    finiteWeightedEnergy w output ≤ H ^ 2 * K * finiteWeightedEnergy w f := by
  calc
    _ ≤ finiteWeightedEnergy w (fun x => (H : ℂ) * majorant x) :=
      finiteWeightedEnergy_le_of_norm_le w hw _ _ hdom
    _ = H ^ 2 * finiteWeightedEnergy w majorant := by
      rw [finiteWeightedEnergy_const_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hbase (sq_nonneg H)).trans_eq (by ring)
section
variable {G : Type*} [Fintype G] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ)
  (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations G J ell)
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
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupAdjacentFiniteStep (i : ℕ) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareAtomicActivity L g i) (physicalGroupBareAtomicActivity L g (i + 1)) :=
  physicalGroupBareFiniteStep C aux k L a σ τ hlist hP hdis
    hcompat
    g hk β η V ρ hV cap i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_adjacent_finite_visit_row (j : Fin (n + 1))
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupAdjacentFiniteStep C aux k L a σ τ hcompat hlist hP hdis
        g hk β η V ρ hV cap (2 * j.val)) F H q =
    globalBirthGhostVisitRawRow (fun _ => 0) β (η j) V ρ cap H q.2 F :=
  physical_group_bare_finite_visit_row C aux k L a σ τ hlist hP hdis
    hcompat
    g hk β η V ρ hV cap j F H q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_group_adjacent_finite_edge_row (j : Fin n)
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupAdjacentFiniteStep C aux k L a σ τ hcompat hlist hP hdis
        g hk β η V ρ hV cap (2 * j.val + 1)) F H q =
    globalBirthEdgeRawRow
      (physicalGroupUnsharedEmbedding (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) g)
      (physicalGroupUnsharedEmbedding (C j) (physicalPermuteLabels (τ j) (L j.succ)) g)
      (physicalGroupPhaseDelta (a j.castSucc) (a j.succ) g) H q.2
      (globalBirthRawHitIndices (physicalGroupPhaseDelta (a j.castSucc) (a j.succ) g) q)
      β ρ V cap F := by
  unfold physicalGroupAdjacentFiniteStep
  rw [physical_group_bare_finite_edge_row, physical_group_permuted_bare_raw_edge_row, ← hstep j]
variable [∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_target_avoids_active {P : Type*} [DecidableEq P]
    {R : P → Type*} {m t : ℕ} (active H : Finset P)
    (old : Fin m → Σ p, R p) (target : Fin t → P)
    (hborn : active ⊆ H) (hinactive : ∀ j, (old j).1 ∉ active)
    (eligible : Finset (Fin m)) (promotions : Finset (Fin t))
    (e : promotions ↪ eligible) (fresh : UnrestrictedFreshLabels P promotions)
    (hv : unrestrictedEdgeTarget old Sigma.fst promotions e fresh = target ∧
      ∀ s, fresh s ∉ H) :
    ∀ s, target s ∉ active := by
  intro s hs
  have he := congrFun hv.1 s
  by_cases hp : s ∈ promotions
  · have ho : (old (e ⟨s, hp⟩).val).1 = target s := by
      simpa only [unrestrictedEdgeTarget, unrestrictedTargetLabels, dif_pos hp] using he
    exact hinactive _ (ho ▸ hs)
  · have hf : fresh ⟨s, hp⟩ = target s := by
      simpa only [unrestrictedEdgeTarget, unrestrictedTargetLabels, dif_neg hp] using he
    exact hv.2 ⟨s, hp⟩ (hborn (hf ▸ hs))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_edge_raw_zero_of_active_target {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*} [∀ p, AddGroup (R p)]
    {m t : ℕ} (source target : Fin t ↪ P) (delta : (p : P) → R p)
    (active H : Finset P) (old : Fin m → Σ p, R p)
    (hborn : active ⊆ H) (hinactive : ∀ j, (old j).1 ∉ active)
    (htarget : ∃ s, target s ∈ active)
    (eligible : Finset (Fin m)) (β : P → ℝ) (ρ V : ℝ) (cap : ℕ)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ) :
    globalBirthEdgeRawRow source target delta H old eligible β ρ V cap G = 0 := by
  unfold globalBirthEdgeRawRow unrestrictedEdgeAction
  apply sum_eq_zero
  intro stores _
  apply sum_eq_zero
  intro promotions _
  apply sum_eq_zero
  intro e _
  apply sum_eq_zero
  intro fresh _
  have hn : ¬ (unrestrictedEdgeTarget old Sigma.fst promotions e fresh = target ∧
      ∀ s, fresh s ∉ H) := by
    intro hv
    obtain ⟨s, hs⟩ := htarget
    exact global_birth_target_avoids_active active H old target hborn hinactive
      eligible promotions e fresh hv s hs
  simp only [if_neg hn, mul_zero, zero_mul]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_zero_at (n : ℕ) {S T : Fin n → Type*}
    (row : (g : Fin n) → (T g → ℂ) → S g → ℂ)
    (s : (g : Fin n) → S g)
    (hzero : ∀ g, row g (fun _ => 0) (s g) = 0)
    (g : Fin n) (hkill : ∀ F, row g F (s g) = 0)
    (F : ((g : Fin n) → T g) → ℂ) :
    finTensorRow n row F s = 0 := by
  induction n with
  | zero => exact Fin.elim0 g
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) g hkill
    · intro hk
      exact hk _
    · intro hk
      change row 0 (fun t => finTensorRow n (fun j => row j.succ)
        (fun u => F (Fin.cons t u)) (Fin.tail s)) (s 0) = 0
      have hz (t : T 0) : finTensorRow n (fun j => row j.succ)
          (fun u => F (Fin.cons t u)) (Fin.tail s) = 0 :=
        ih _ _ (fun j => hzero j.succ) j hk _
      simp only [hz]
      exact hzero 0
section
variable
  {S : ℕ → Type*}
  (row : (i : ℕ) → (S (i + 1) → ℂ) → S i → ℂ)
  (Q : (i : ℕ) → S i → Prop)
  (n : ℕ)
  (hrow : ∀ i < n, ∀ F G, (∀ t, Q (i + 1) t → F t = G t) →
      ∀ s, Q i s → row i F s = row i G s)
include S row Q n hrow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_supported_congr
    (F G : S n → ℂ) (hFG : ∀ t, Q n t → F t = G t)
    (s : S 0) (hs : Q 0 s) :
    finiteRowComposition row n F s = finiteRowComposition row n G s := by
  induction n with
  | zero => exact hFG s hs
  | succ n ih =>
    exact ih (fun i hi => hrow i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      _ _ (hrow n (Nat.lt_succ_self n) F G hFG)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_supported_zero
    (hzero : ∀ i < n, ∀ s, Q i s → row i (fun _ => 0) s = 0)
    (s : S 0) (hs : Q 0 s) :
    finiteRowComposition row n (fun _ => 0) s = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change finiteRowComposition row n (row n (fun _ => 0)) s = 0
    rw [finite_row_composition_supported_congr row Q n
      (fun i hi => hrow i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      _ (fun _ => 0) (hzero n (Nat.lt_succ_self n)) s hs]
    exact ih (fun i hi => hrow i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      (fun i hi => hzero i (Nat.lt_trans hi (Nat.lt_succ_self n)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_supported_zero_at
    (hzero : ∀ i < n, ∀ s, Q i s → row i (fun _ => 0) s = 0)
    (i : ℕ) (hi : i < n) (hkill : ∀ F s, Q i s → row i F s = 0)
    (F : S n → ℂ) (s : S 0) (hs : Q 0 s) :
    finiteRowComposition row n F s = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hin : i < n
    · exact ih (fun j hj => hrow j (Nat.lt_trans hj (Nat.lt_succ_self n)))
        (fun j hj => hzero j (Nat.lt_trans hj (Nat.lt_succ_self n))) hin (row n F)
    · have he : i = n := by omega
      subst i
      change finiteRowComposition row n (row n F) s = 0
      rw [finite_row_composition_supported_congr row Q n
        (fun j hj => hrow j (Nat.lt_trans hj (Nat.lt_succ_self n)))
        _ (fun _ => 0) (hkill F) s hs]
      exact finite_row_composition_supported_zero row Q n
        (fun j hj => hrow j (Nat.lt_trans hj (Nat.lt_succ_self n)))
        (fun j hj => hzero j (Nat.lt_trans hj (Nat.lt_succ_self n))) s hs
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_cut_raw_row_congr
    {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    {R : (g : Fin N) → P g → Type*} [∀ g p, AddGroup (R g p)]
    [∀ g p, Fintype (R g p)] [∀ g p, DecidableEq (R g p)]
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : ℕ)
    (F G : GlobalBirthJointState R → ℂ)
    (hFG : ∀ s, GlobalBirthJointCoherent b s → F s = G s)
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent a s) :
    globalBirthJointCutRawRow step inputCap outputCap F s =
      globalBirthJointCutRawRow step inputCap outputCap G s := by
  unfold globalBirthJointCutRawRow globalBirthJointRawCutoff
  split_ifs
  · unfold globalBirthJointRawRow
    apply fin_tensor_row_intertwines_on N _ _ (fun _ x => x) (fun _ x => x)
      (fun g t => GlobalBirthMemoryCoherent (ghostPhaseActivitySupport (a g)) t.1 t.2)
      (fun g t => GlobalBirthMemoryCoherent (ghostPhaseActivitySupport (b g)) t.1 t.2)
    · intro g t ht K L hKL
      exact global_birth_raw_step_row_congr (step g) t.1 t.2 ht _ _
        (fun H q hq _ => hKL (H, q) hq)
    · intro t ht
      unfold globalBirthJointRawCutoff
      split_ifs
      · exact hFG t ht
      · rfl
    · exact hs
  · rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_active_edge_zero {R : Type*} [Fintype R] [DecidableEq R]
    (hTarget hSource : R) (β : ℝ) (hne : hSource ≠ hTarget)
    (z w : GhostPhaseState R) :
    ghostPhaseEdge true true hTarget hSource β z w = 0 := by
  cases z with
  | none =>
    cases w with
    | none => rw [ghost_phase_edge_active_active, if_neg hne]
    | some w => simp [ghostPhaseEdge, ghostPhaseScatter]
  | some z => simp [ghostPhaseEdge, ghostPhaseGather]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_pairing_zero_of_edge {X : Type*} [Fintype X]
    (G E : ℕ → X → X → ℝ) (f q : X → ℝ) (n j : ℕ)
    (hj : j < n) (hE : ∀ z w, E j z w = 0) :
    finiteAlternatingPairing G E f q n = 0 := by
  unfold finiteAlternatingPairing
  rw [← finite_chronological_trace_expansion]
  apply sum_eq_zero
  intro x _
  have hz : (∏ i : Fin (2 * n + 1),
      finiteAlternatingKernel G E i.val (x i.succ) (x i.castSucc)) = 0 := by
    apply prod_eq_zero (i := (⟨2 * j + 1, by omega⟩ : Fin (2 * n + 1))) (mem_univ _)
    exact (congrFun (congrFun (finite_alternating_kernel_odd G E j) _) _).trans (hE _ _)
  simp only [finiteChronologicalPrefix, hz, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_history_zero_of_adjacent_hits
    {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
    [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    (a : I → ℕ → Bool) (h : (p : I) → ℕ → R p) (η : I → ℕ → ℝ)
    (β V : I → ℝ) (visitCap edgeCap : ℕ → ℕ) (n : ℕ)
    (j : ℕ) (hj : j < n) (p : I) (ha : a p j = true) (hb : a p (j + 1) = true)
    (hne : h p j ≠ h p (j + 1)) :
    ghostPhaseCappedHistory a h η β V visitCap edgeCap n = 0 := by
  apply finite_alternating_pairing_zero_of_edge _ _ _ _ n j hj
  intro z w
  unfold ghostPhaseCappedEdge
  split_ifs
  · apply prod_eq_zero (i := p) (mem_univ p)
    dsimp only
    simp only [ha, hb, ghost_phase_active_edge_zero _ _ _ hne, mul_zero]
  · rfl
end Bounty
end
section
namespace Bounty.Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  refine ⟨log 4 + 6 + E₁, ?_, ?_⟩
  · have hlog : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
    linarith [E₁.nonneg]
  · intro x hx
    rw [abs_le]
    constructor
    · have hlog : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
      linarith [E₁p.ge hx]
    · linarith [E₁p.le hx, E₁.nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
  rw [isLittleO_one_iff]
  convert tendsto_log_atTop.inv_tendsto_atTop using 1
  ext
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) :=
  E₂p.bound.trans_isLittleO inv_log_eq_o_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev primeLogCorrection (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prime_log_correction_bound (n : ℕ) :
    |primeLogCorrection n| ≤ 2 / n ^ 2 := by
  unfold primeLogCorrection
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prime_log_correction_summable : Summable primeLogCorrection := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) prime_log_correction_bound (Summable.const_div (by simp) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_log_correction_zero : primeLogCorrection 0 = 0 := by
  simp [primeLogCorrection]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_log_correction_tendsto :
    Tendsto (fun x : ℝ => ∑ n ∈ Ioc 0 ⌊x⌋₊, primeLogCorrection n)
      atTop (nhds (∑' n, primeLogCorrection n)) := by
  have h := prime_log_correction_summable.hasSum.tendsto_sum_nat.comp
    ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  convert h using 1
  ext x
  simp only [Function.comp_apply]
  rw [Nat.range_succ_eq_Icc_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le _),
    prime_log_correction_zero, zero_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeProductLimitConstant : ℝ :=
  exp ((∑' n, primeLogCorrection n) - M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_limit_constant_pos : 0 < primeProductLimitConstant :=
  exp_pos _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_prime_product_eq_exp {x : ℝ} (hx : 1 < x) :
    log x * (∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      exp ((∑ n ∈ Ioc 0 ⌊x⌋₊, primeLogCorrection n) - M - E₂p x) := by
  have hcorr : (∑ n ∈ Ioc 0 ⌊x⌋₊, primeLogCorrection n) =
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, log (1 - 1 / (p : ℝ))) +
      ∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ) := by
    rw [← sum_add_distrib, sum_filter]
  have he : ((∑ n ∈ Ioc 0 ⌊x⌋₊, primeLogCorrection n) - M - E₂p x) =
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, log (1 - 1 / (p : ℝ))) +
      log (log x) := by
    rw [hcorr]
    unfold E₂p
    ring
  rw [he, exp_add, exp_sum, exp_log (log_pos hx)]
  have hp : (∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, exp (log (1 - 1 / (p : ℝ)))) =
      ∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
    apply prod_congr rfl
    intro p hp
    apply exp_log
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
  rw [hp, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_prime_product_tendsto :
    Tendsto (fun x : ℝ => log x *
      ∏ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      atTop (nhds primeProductLimitConstant) := by
  have hE : Tendsto E₂p atTop (nhds 0) :=
    (isLittleO_one_iff ℝ).mp E₂p.bound'
  have h := ((prime_log_correction_tendsto.sub_const M).sub hE).rexp
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (logarithmic_prime_product_eq_exp hx).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_reciprocal_error_tendsto :
    Tendsto (fun x : ℝ =>
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) - log (log x))
      atTop (nhds M) := by
  have h : Tendsto E₂p atTop (nhds 0) := (isLittleO_one_iff ℝ).mp E₂p.bound'
  have ht := h.add_const M
  simpa only [E₂p, sub_add_cancel, zero_add] using ht
end Bounty.Mertens
namespace Bounty
open Real Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_prime_avoidance_product_tendsto :
    Tendsto (fun x : ℝ => log x * ∏ p ∈ primeBand 0 x, (1 - 1 / (p : ℝ)))
      atTop (nhds Mertens.primeProductLimitConstant) := by
  simpa only [primeBand, Nat.floor_zero] using Mertens.logarithmic_prime_product_tendsto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_avoidance_product_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L * ∏ p ∈ primeBand 0 (exp (b*L)), (1 - 1 / (p : ℝ)))
      atTop (nhds (Mertens.primeProductLimitConstant / b)) := by
  have he : Tendsto (fun L : ℝ => exp (b*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  have h := (logarithmic_prime_avoidance_product_tendsto.comp he).div_const b
  convert h using 1
  ext L
  simp only [Function.comp_apply, log_exp]
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_harmonic_eq_prefix_sub {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) :
    primeBandHarmonic A B = primeBandHarmonic 0 B - primeBandHarmonic 0 A := by
  classical
  have hB := hA.trans hAB
  have hs : primeBand 0 A ⊆ primeBand 0 B := by
    intro p hp
    obtain ⟨hp, h0, hpa⟩ := (mem_primeBand_iff (by norm_num) hA p).mp hp
    exact (mem_primeBand_iff (by norm_num) hB p).mpr ⟨hp, h0, hpa.trans hAB⟩
  have hd : primeBand 0 B \ primeBand 0 A = primeBand A B := by
    apply Finset.ext
    intro p
    rw [Finset.mem_sdiff]
    simp only [ mem_primeBand_iff (by norm_num : (0:ℝ) ≤ 0) hB,
      mem_primeBand_iff (by norm_num : (0:ℝ) ≤ 0) hA, mem_primeBand_iff hA hB]
    constructor
    · rintro ⟨⟨hp, h0, hpB⟩, hn⟩
      exact ⟨hp, lt_of_not_ge (fun hle => hn ⟨hp, h0, hle⟩), hpB⟩
    · rintro ⟨hp, hpA, hpB⟩
      exact ⟨⟨hp, hA.trans_lt hpA, hpB⟩, fun hn => (not_le_of_gt hpA) hn.2.2⟩
  unfold primeBandHarmonic
  rw [← hd]
  exact (eq_sub_iff_add_eq).mpr (sum_sdiff hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_band_harmonic_tendsto {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L : ℝ => primeBandHarmonic (exp (a*L)) (exp (b*L)))
      atTop (nhds (log (b/a))) := by
  have hb := ha.trans_le hab
  have hexp (c : ℝ) (hc : 0 < c) : Tendsto (fun L : ℝ => exp (c*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  have hA := Mertens.prime_reciprocal_error_tendsto.comp (hexp a ha)
  have hB := Mertens.prime_reciprocal_error_tendsto.comp (hexp b hb)
  have h := (hB.sub hA).add_const (log (b/a))
  simp only [sub_self, zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply]
  rw [prime_band_harmonic_eq_prefix_sub (exp_pos _).le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hL.le))]
  simp only [primeBandHarmonic, primeBand, Nat.floor_zero, log_exp,
    log_mul hb.ne' hL.ne', log_mul ha.ne' hL.ne', log_div hb.ne' ha.ne']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_band_predecessor_reciprocal_error {A B : ℝ}
    (hA : 2 ≤ A) (hAB : A ≤ B) :
    0 ≤ (∑ p ∈ primeBand A B, 1 / ((p : ℝ)-1)) - primeBandHarmonic A B ∧
    (∑ p ∈ primeBand A B, 1 / ((p : ℝ)-1)) - primeBandHarmonic A B ≤
      (2/A) * primeBandHarmonic A B := by
  have hA0 : 0 < A := by linarith
  have hB0 : 0 ≤ B := hA0.le.trans hAB
  have hpwise : ∀ p ∈ primeBand A B,
      0 ≤ 1/((p : ℝ)-1)-1/(p : ℝ) ∧
      1/((p : ℝ)-1)-1/(p : ℝ) ≤ (2/A)*(1/(p : ℝ)) := by
    intro p hp
    obtain ⟨_, hAp, _⟩ := (mem_primeBand_iff hA0.le hB0 p).mp hp
    have hp0 : (0 : ℝ) < p := hA0.trans hAp
    have hp1 : (0 : ℝ) < (p : ℝ)-1 := by linarith
    have he : 1/((p : ℝ)-1)-1/(p : ℝ) = (1/((p : ℝ)-1))*(1/(p : ℝ)) := by
      field_simp
      ring
    have hrec : 1/((p : ℝ)-1) ≤ 2/A := by
      apply (div_le_div_iff₀ hp1 hA0).mpr
      linarith
    rw [he]
    exact ⟨mul_nonneg (by positivity) (by positivity),
      mul_le_mul_of_nonneg_right hrec (by positivity)⟩
  unfold primeBandHarmonic
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun p hp => (hpwise p hp).1)
  · calc
      _ ≤ ∑ p ∈ primeBand A B, (2/A)*(1/(p : ℝ)) :=
        sum_le_sum (fun p hp => (hpwise p hp).2)
      _ = _ := (mul_sum ..).symm
end Bounty
end
end
