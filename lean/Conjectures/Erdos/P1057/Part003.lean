import Conjectures.Erdos.P1057.Part002

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_cutoff {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (J ell : ℕ) (I : Finset ℤ) (x : PhysicalState P J ell) :
    x ∈ physicalCutoff P J ell I ↔ x.1 ∈ I := by
  classical
  unfold physicalCutoff
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_permutation {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (J ell : ℕ) (I : Finset ℤ) (σ : PhysicalPermutations G J ell) (x : PhysicalState P J ell) :
    physicalPermutationEquiv σ x ∈ physicalCutoff P J ell I ↔ x ∈ physicalCutoff P J ell I := by
  rw [mem_physical_cutoff, mem_physical_cutoff, physical_permutation_position]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_permutation_sum {G : Type*} [Fintype G] (P : G → Finset ℕ)
    (J ell : ℕ) (I : Finset ℤ) (σ : PhysicalPermutations G J ell)
    (f : PhysicalState P J ell → ℂ) :
    (∑ x ∈ physicalCutoff P J ell I, f (physicalPermutationEquiv σ x)) =
      ∑ x ∈ physicalCutoff P J ell I, f x := by
  apply sum_equiv (physicalPermutationEquiv σ)
  · intro x
    exact (physical_cutoff_permutation P J ell I σ x).symm
  · intro x _
    rfl
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAbsolutePattern {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (q ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (x y : PhysicalState P J ell) : ℝ :=
  ∑ aux : PhysicalAuxLabels P C, ‖physicalEdgeCoeff V C q ζ k K aux x y‖
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : G → Finset (Fin J))
  (q ζ : ℝ)
  (k : ℤ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
  (x y : PhysicalState P J ell)
include G sharedInstance1 sharedInstance2 P J ell V C q ζ k K x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_absolute_pattern_nonneg  : 0 ≤ physicalAbsolutePattern V C q ζ k K x y :=
  sum_nonneg (fun _ _ => norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pattern_norm_le_absolute  :
    ‖physicalPatternKernel V C q ζ k K x y‖ ≤ physicalAbsolutePattern V C q ζ k K x y :=
  norm_sum_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_absolute_pattern_reverse  :
    physicalAbsolutePattern V C q (-ζ) (-k) (fun a b f => (starRingEnd ℂ) (K b a f)) y x =
      physicalAbsolutePattern V C q ζ k K x y := by
  unfold physicalAbsolutePattern
  simp only [physical_edge_reverse, RCLike.norm_conj]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_absolute_pattern_row_le {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    {q A B : ℝ} (ζ : ℝ) (k : ℤ) (hV : ∀ g, 0 < V g) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (x : PhysicalState P J ell) (rows : Finset (PhysicalState P J ell)) (hB : 0 ≤ B)
    (hK : ∀ aux y, y ∈ rows → ‖K x.2.val y.2.val aux‖ ≤ B)
    (hA : ∀ aux, (Nat.card (PhysicalCompatibleTargets C x aux k) : ℝ) * physicalCompletionMass V C ell *
      physicalDamping P J ell q (physicalNextPosition C x aux k) ≤ A) :
    (∑ y ∈ rows, physicalAbsolutePattern V C q ζ k K x y) ≤ A * B := by
  classical
  unfold physicalAbsolutePattern
  rw [sum_comm]
  calc
    _ ≤ ∑ aux : PhysicalAuxLabels P C, physicalAuxMass V C aux * A * B :=
      sum_le_sum (fun aux _ => physical_edge_norm_row_le V C ζ k hV hq0 hq1 K aux x rows hB (hK aux) (hA aux))
    _ = (∑ aux : PhysicalAuxLabels P C, physicalAuxMass V C aux) * A * B := by rw [sum_mul, sum_mul]
    _ = A * B := by rw [physical_aux_mass_sum V C hV hMass, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_absolute_pattern_row_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] (P : G → Finset ℕ)
      (J : ℕ) (V : G → ℝ) (C : G → Finset (Fin J)),
      (∀ g, v ≤ V g) → (∀ g, (C g).card ≤ m) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      ∀ (ζ : ℝ) (k : ℤ)
        (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
        (B : ℝ), 0 ≤ B → (∀ a b aux, ‖K a b aux‖ ≤ B) →
        ∀ (x : PhysicalState P J ell) (rows : Finset (PhysicalState P J ell)),
        (∑ y ∈ rows, physicalAbsolutePattern V C q ζ k K x y) ≤ A^(Fintype.card G) * B := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_compatible_target_mass_bound hq0 hq1 hv ell m
  refine ⟨A, hA, ?_⟩
  intro G _ _ P J V C hV hC hMass ζ k K B hB hK x rows
  exact physical_absolute_pattern_row_le V C ζ k (fun g => hv.trans_le (hV g)) hq0 hq1.le hMass K x rows hB
    (fun aux y _ => hK x.2.val y.2.val aux) (fun aux => hbound G P J V C hV hC x aux k)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAverageMass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (M : PhysicalState P J ell → PhysicalState P J ell → ℝ)
    (x y : PhysicalState P J ell) : ℝ :=
  (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
    ∑ σ : PhysicalPermutations G J ell, (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
      ∑ τ : PhysicalPermutations G J ell, M (physicalPermutationEquiv σ x) (physicalPermutationEquiv τ y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_average_mass_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (M : PhysicalState P J ell → PhysicalState P J ell → ℝ)
    (hM : ∀ x y, 0 ≤ M x y) (x y : PhysicalState P J ell) :
    0 ≤ physicalAverageMass M x y := by
  unfold physicalAverageMass
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (sum_nonneg (fun σ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sum_nonneg (fun τ _ => hM _ _))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_average_mass_cast {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (M : PhysicalState P J ell → PhysicalState P J ell → ℝ)
    (x y : PhysicalState P J ell) :
    (physicalAverageMass M x y : ℂ) = physicalSymmetricKernel (fun a b => (M a b : ℂ)) x y := by
  simp only [physicalAverageMass, physicalSymmetricKernel, physicalSymmetrize,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_inv, Complex.ofReal_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_uniform_average_norm_le {A : Type*} [Fintype A]
    (K : A → ℂ) (M : A → ℝ) (hKM : ∀ a, ‖K a‖ ≤ M a) :
    ‖(Fintype.card A : ℂ)⁻¹ * ∑ a, K a‖ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ a, M a := by
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun a _ => hKM a)))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_symmetric_kernel_norm_le_mass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (K : PhysicalState P J ell → PhysicalState P J ell → ℂ)
    (M : PhysicalState P J ell → PhysicalState P J ell → ℝ)
    (hKM : ∀ x y, ‖K x y‖ ≤ M x y) (x y : PhysicalState P J ell) :
    ‖physicalSymmetricKernel K x y‖ ≤ physicalAverageMass M x y := by
  apply finite_uniform_average_norm_le
  intro σ
  apply finite_uniform_average_norm_le
  intro τ
  exact hKM _ _
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (M : PhysicalState P J ell → PhysicalState P J ell → ℝ)
include G sharedInstance1 sharedInstance2 P J ell M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_average_mass_transpose
    (x y : PhysicalState P J ell) :
    physicalAverageMass (fun a b => M b a) x y = physicalAverageMass M y x := by
  apply Complex.ofReal_injective
  rw [physical_average_mass_cast, physical_average_mass_cast, physical_symmetric_kernel_transpose]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_average_mass_row_bound
    (hM : ∀ x y, 0 ≤ M x y) {A : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ x rows, (∑ y ∈ rows, M x y) ≤ A)
    (x : PhysicalState P J ell) (rows : Finset (PhysicalState P J ell)) :
    (∑ y ∈ rows, physicalAverageMass M x y) ≤ A := by
  have hr : ∀ x rows, (∑ y ∈ rows, ‖(M x y : ℂ)‖) ≤ A := by
    intro x rows
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hM _ _)] using hrow x rows
  have hh := physical_symmetric_kernel_row_bound (fun x y => (M x y : ℂ)) hA hr x rows
  simpa only [← physical_average_mass_cast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (physical_average_mass_nonneg M hM _ _)] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_average_mass_column_bound
    (hM : ∀ x y, 0 ≤ M x y) {A : ℝ} (hA : 0 ≤ A)
    (hcol : ∀ y rows, (∑ x ∈ rows, M x y) ≤ A)
    (y : PhysicalState P J ell) (rows : Finset (PhysicalState P J ell)) :
    (∑ x ∈ rows, physicalAverageMass M x y) ≤ A := by
  have hh := physical_average_mass_row_bound (fun a b => M b a) (fun a b => hM b a) hA hcol y rows
  simpa only [physical_average_mass_transpose] using hh
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAbsoluteOperator {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell) : ℝ :=
  physicalAverageMass (fun a b => ∑ i ∈ patterns, physicalAbsolutePattern V (C i) q (ζ i) (k i) (K i) a b) x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_operator_norm_le_absolute {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell) :
    ‖physicalSymmetricKernel (fun a b =>
      ∑ i ∈ patterns, physicalPatternKernel V (C i) q (ζ i) (k i) (K i) a b) x y‖ ≤
      physicalAbsoluteOperator V patterns C q ζ k K x y := by
  apply physical_symmetric_kernel_norm_le_mass
  intro a b
  exact (norm_sum_le _ _).trans (sum_le_sum (fun i _ =>
    physical_pattern_norm_le_absolute V (C i) q (ζ i) (k i) (K i) a b))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_absolute_operator_bounds {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] (P : G → Finset ℕ)
      (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      ∀ (I : Type) (patterns : Finset I) (C : I → G → Finset (Fin J))
        (ζ : I → ℝ) (k : I → ℤ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
        (B : I → ℝ),
        (∀ i ∈ patterns, ∀ g, (C i g).card ≤ m) →
        (∀ i ∈ patterns, 0 ≤ B i) →
        (∀ i ∈ patterns, ∀ a b aux, ‖K i a b aux‖ ≤ B i) →
        ∀ (x : PhysicalState P J ell) (rows : Finset (PhysicalState P J ell)),
        (∑ y ∈ rows, physicalAbsoluteOperator V patterns C q ζ k K x y) ≤
          (∑ i ∈ patterns, B i) * A^(Fintype.card G) ∧
        (∑ y ∈ rows, physicalAbsoluteOperator V patterns C q ζ k K y x) ≤
          (∑ i ∈ patterns, B i) * A^(Fintype.card G) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_absolute_pattern_row_bound hq0 hq1 hv ell m
  refine ⟨A, hA, ?_⟩
  intro G _ _ P J V hV hMass I patterns C ζ k K B hC hB hK x rows
  classical
  let W := fun a b => ∑ i ∈ patterns, physicalAbsolutePattern V (C i) q (ζ i) (k i) (K i) a b
  have hW : ∀ a b, 0 ≤ W a b := fun a b => sum_nonneg (fun i _ =>
    physical_absolute_pattern_nonneg V (C i) q (ζ i) (k i) (K i) a b)
  have hnonneg : 0 ≤ (∑ i ∈ patterns, B i) * A^(Fintype.card G) :=
    mul_nonneg (sum_nonneg hB) (pow_nonneg (zero_le_one.trans hA) _)
  have hrow : ∀ a s, (∑ b ∈ s, W a b) ≤ (∑ i ∈ patterns, B i) * A^(Fintype.card G) := by
    intro a s
    unfold W
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ patterns, A^(Fintype.card G) * B i := sum_le_sum (fun i hi =>
        hbound G P J V (C i) hV (hC i hi) hMass (ζ i) (k i) (K i) (B i) (hB i hi) (hK i hi) a s)
      _ = _ := by rw [← mul_sum, mul_comm]
  have hcol : ∀ b s, (∑ a ∈ s, W a b) ≤ (∑ i ∈ patterns, B i) * A^(Fintype.card G) := by
    intro b s
    unfold W
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ patterns, A^(Fintype.card G) * B i := by
        apply sum_le_sum
        intro i hi
        have hKi : ∀ a b aux, ‖(starRingEnd ℂ) (K i b a aux)‖ ≤ B i := by
          intro a b aux
          rw [RCLike.norm_conj]
          exact hK i hi b a aux
        have hh := hbound G P J V (C i) hV (hC i hi) hMass (-(ζ i)) (-(k i))
          (fun a b aux => (starRingEnd ℂ) (K i b a aux)) (B i) (hB i hi) hKi b s
        simpa only [physical_absolute_pattern_reverse] using hh
      _ = _ := by rw [← mul_sum, mul_comm]
  exact ⟨physical_average_mass_row_bound W hW hnonneg hrow x rows,
    physical_average_mass_column_bound W hW hnonneg hcol x rows⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDMax {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (C : G → Finset (Fin J)) : ℕ :=
  univ.sup (fun a : PhysicalMarkLists P J ell × PhysicalAuxLabels P C => physicalD C a.1 a.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_le_max {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C) :
    physicalD C labels aux ≤ physicalDMax P J ell C := by
  exact le_sup (f := fun a : PhysicalMarkLists P J ell × PhysicalAuxLabels P C => physicalD C a.1 a.2)
    (mem_univ (labels, aux))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalStepBound {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (C : G → Finset (Fin J)) (k : ℤ) : ℕ :=
  k.natAbs * physicalDMax P J ell C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_admissible_displacement {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) {x y : PhysicalState P J ell}
    (h : physicalAdmissible C aux k x y) :
    (y.1 - x.1).natAbs ≤ physicalStepBound P J ell C k := by
  have he : y.1 - x.1 = k * (physicalD C x.2.val aux : ℕ) := by rw [h.2.2.2]; ring
  rw [he, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (physical_D_le_max P J ell C x.2.val aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_step_bound_neg {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (C : G → Finset (Fin J)) (k : ℤ) :
    physicalStepBound P J ell C (-k) = physicalStepBound P J ell C k := by
  simp only [physicalStepBound, Int.natAbs_neg]
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : G → Finset (Fin J))
  (q ζ : ℝ)
  (k : ℤ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
include G sharedInstance1 sharedInstance2 P J ell V C q ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_edge_zero_of_far
    (aux : PhysicalAuxLabels P C) (x y : PhysicalState P J ell)
    (hfar : physicalStepBound P J ell C k < (y.1 - x.1).natAbs) :
    physicalEdgeCoeff V C q ζ k K aux x y = 0 := by
  classical
  have hnot : ¬ physicalAdmissible C aux k x y := fun h =>
    (not_lt_of_ge (physical_admissible_displacement C aux k h)) hfar
  simp only [physicalEdgeCoeff, if_neg hnot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_absolute_pattern_zero_of_far
    (x y : PhysicalState P J ell)
    (hfar : physicalStepBound P J ell C k < (y.1 - x.1).natAbs) :
    physicalAbsolutePattern V C q ζ k K x y = 0 := by
  unfold physicalAbsolutePattern
  apply sum_eq_zero
  intro aux _
  rw [physical_edge_zero_of_far V C q ζ k K aux x y hfar, norm_zero]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOperatorStepBound {G I : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (k : I → ℤ) : ℕ :=
  patterns.sup (fun i => physicalStepBound P J ell (C i) (k i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_operator_step_bound_neg {G I : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (J ell : ℕ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (k : I → ℤ) :
    physicalOperatorStepBound P J ell patterns C (fun i => -(k i)) =
      physicalOperatorStepBound P J ell patterns C k := by
  simp only [physicalOperatorStepBound, physical_step_bound_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_absolute_operator_zero_of_far {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell)
    (hfar : physicalOperatorStepBound P J ell patterns C k < (y.1 - x.1).natAbs) :
    physicalAbsoluteOperator V patterns C q ζ k K x y = 0 := by
  classical
  have hzero : ∀ σ τ : PhysicalPermutations G J ell,
      (∑ i ∈ patterns, physicalAbsolutePattern V (C i) q (ζ i) (k i) (K i)
        (physicalPermutationEquiv σ x) (physicalPermutationEquiv τ y)) = 0 := by
    intro σ τ
    apply sum_eq_zero
    intro i hi
    apply physical_absolute_pattern_zero_of_far
    change physicalStepBound P J ell (C i) (k i) < (y.1 - x.1).natAbs
    exact (le_sup (f := fun i => physicalStepBound P J ell (C i) (k i)) hi).trans_lt hfar
  simp only [physicalAbsoluteOperator, physicalAverageMass, hzero, sum_const_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_operator_zero_of_far {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell)
    (hfar : physicalOperatorStepBound P J ell patterns C k < (y.1 - x.1).natAbs) :
    physicalSymmetricKernel (fun a b =>
      ∑ i ∈ patterns, physicalPatternKernel V (C i) q (ζ i) (k i) (K i) a b) x y = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have hh := physical_operator_norm_le_absolute V patterns C q ζ k K x y
  rwa [physical_absolute_operator_zero_of_far V patterns C q ζ k K x y hfar] at hh
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_walk_displacement {p : ℕ → ℤ} {N b : ℕ}
    (hstep : ∀ j < N, (p (j + 1) - p j).natAbs ≤ b) :
    ∀ j ≤ N, (p j - p 0).natAbs ≤ j * b := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have hjN : j < N := by omega
    have hh := ih (by omega)
    calc
      (p (j + 1) - p 0).natAbs = ((p (j + 1) - p j) + (p j - p 0)).natAbs := by congr 1; ring
      _ ≤ (p (j + 1) - p j).natAbs + (p j - p 0).natAbs := Int.natAbs_add_le _ _
      _ ≤ b + j * b := Nat.add_le_add (hstep j hjN) hh
      _ = (j + 1) * b := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def reachablePositions (I : Finset ℤ) (R : ℕ) : Finset ℤ :=
  I.biUnion (fun n => Icc (n - (R : ℤ)) (n + (R : ℤ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_reachable_positions {I : Finset ℤ} {R : ℕ} {n r : ℤ}
    (hr : r ∈ I) (hd : (n - r).natAbs ≤ R) : n ∈ reachablePositions I R := by
  have hh : ((n - r).natAbs : ℤ) ≤ (R : ℤ) := by exact_mod_cast hd
  rw [Int.natCast_natAbs] at hh
  have habs := abs_le.mp hh
  exact mem_biUnion.mpr ⟨r, hr, mem_Icc.mpr ⟨by omega, by omega⟩⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finitePathAction {X R : Type*} [Fintype X] [Semiring R]
    (K : ℕ → X → X → R) (terminal : X → R) : ℕ → X → R
  | 0, x => terminal x
  | n + 1, x => ∑ y, K n x y * finitePathAction K terminal n y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def labeledPathTerm {A X R : Type*} [Mul R]
    (K : ℕ → A → X → X → R) (terminal : X → R) :
    (n : ℕ) → X → (Fin n → A × X) → R
  | 0, x, _ => terminal x
  | n + 1, x, p => K n (p 0).1 x (p 0).2 * labeledPathTerm K terminal n (p 0).2 (Fin.tail p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_labeled_path_expansion {A X R : Type*} [Fintype A] [Fintype X] [Semiring R]
    (K : ℕ → A → X → X → R) (terminal : X → R) (n : ℕ) (x : X) :
    (∑ p : Fin n → A × X, labeledPathTerm K terminal n x p) =
      finitePathAction (fun j a b => ∑ label, K j label a b) terminal n x := by
  classical
  induction n generalizing x with
  | zero => simp [labeledPathTerm, finitePathAction]
  | succ n ih =>
    calc
      _ = ∑ z : A × X, ∑ p : Fin n → A × X,
          K n z.1 x z.2 * labeledPathTerm K terminal n z.2 p := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A × X))
          (fun p => labeledPathTerm K terminal (n + 1) x p), Fintype.sum_prod_type]
        rfl
      _ = ∑ z : A × X, K n z.1 x z.2 *
          finitePathAction (fun j a b => ∑ label, K j label a b) terminal n z.2 := by
        apply sum_congr rfl
        intro z _
        rw [← mul_sum, ih]
      _ = _ := by
        rw [Fintype.sum_prod_type, sum_comm]
        simp only [finitePathAction, sum_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_labeled_path_term {A X : Type*}
    (K : ℕ → A → X → X → ℂ) (terminal : X → ℂ) (n : ℕ)
    (x : X) (p : Fin n → A × X) :
    ‖labeledPathTerm K terminal n x p‖ =
      labeledPathTerm (fun j a x y => ‖K j a x y‖) (fun y => ‖terminal y‖) n x p := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [labeledPathTerm, norm_mul, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_finite_path_action_eq_mass {X : Type*} [Fintype X]
    (K : ℕ → X → X → ℝ) (terminal : X → ℝ) (n : ℕ) (x : X) :
    finitePathAction K terminal n x = finitePathMass univ K terminal n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [finitePathAction, finitePathMass, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absolute_labeled_path_expansion {A X : Type*} [Fintype A] [Fintype X]
    (K : ℕ → A → X → X → ℂ) (terminal : X → ℂ) (n : ℕ) (x : X) :
    (∑ p : Fin n → A × X, ‖labeledPathTerm K terminal n x p‖) =
      finitePathMass univ (fun j a b => ∑ label, ‖K j label a b‖)
        (fun y => ‖terminal y‖) n x := by
  simp only [norm_labeled_path_term]
  rw [finite_labeled_path_expansion, real_finite_path_action_eq_mass]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem absolute_labeled_path_bound {A X : Type*} [Fintype A] [Fintype X]
    (K : ℕ → A → X → X → ℂ) (terminal : X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ j x, (∑ y, ∑ label, ‖K j label x y‖) ≤ B)
    (ht : ∀ x, ‖terminal x‖ ≤ 1) (n : ℕ) (x : X) :
    (∑ p : Fin n → A × X, ‖labeledPathTerm K terminal n x p‖) ≤ B^n := by
  rw [absolute_labeled_path_expansion]
  exact finite_path_mass_le_pow univ _ _ hB
    (fun _ _ _ _ _ => sum_nonneg (fun _ _ => norm_nonneg _))
    (fun j x _ => hrow j x) (fun x _ => ht x) n x (mem_univ x)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalEdgeLabels {G I : Type*} (P : G → Finset ℕ) (J ell : ℕ)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) :=
  PhysicalPermutations G J ell × PhysicalPermutations G J ell ×
    (Σ i : patterns, PhysicalAuxLabels P (C i.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_edge_labels_sum {G I R : Type*} [Fintype G] [DecidableEq G] [AddCommMonoid R]
    {P : G → Finset ℕ} {J ell : ℕ} (patterns : Finset I) (C : I → G → Finset (Fin J))
    (F : PhysicalPermutations G J ell → PhysicalPermutations G J ell →
      (i : I) → PhysicalAuxLabels P (C i) → R) :
    (∑ a : PhysicalEdgeLabels P J ell patterns C, F a.1 a.2.1 a.2.2.1.val a.2.2.2) =
      ∑ σ : PhysicalPermutations G J ell, ∑ τ : PhysicalPermutations G J ell,
        ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i), F σ τ i aux := by
  classical
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  exact sum_coe_sort patterns (fun i => ∑ aux : PhysicalAuxLabels P (C i), F σ τ i aux)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalLabeledCoeff {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (x y : PhysicalState P J ell) : ℂ :=
  (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    physicalEdgeCoeff V (C a.2.2.1.val) q (ζ a.2.2.1.val) (k a.2.2.1.val) (K a.2.2.1.val)
      a.2.2.2 (physicalPermutationEquiv a.1 x) (physicalPermutationEquiv a.2.1 y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_labeled_coefficient_sum {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell) :
    (∑ a : PhysicalEdgeLabels P J ell patterns C, physicalLabeledCoeff V patterns C q ζ k K a x y) =
      physicalSymmetricKernel (fun b c => ∑ i ∈ patterns,
        physicalPatternKernel V (C i) q (ζ i) (k i) (K i) b c) x y := by
  classical
  unfold physicalLabeledCoeff
  rw [physical_edge_labels_sum patterns C (fun σ τ i aux =>
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      physicalEdgeCoeff V (C i) q (ζ i) (k i) (K i) aux
        (physicalPermutationEquiv σ x) (physicalPermutationEquiv τ y)),
    physical_symmetric_kernel_double_sum]
  simp only [← mul_sum, physicalPatternKernel]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_labeled_coefficient_abs_sum {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell) :
    (∑ a : PhysicalEdgeLabels P J ell patterns C, ‖physicalLabeledCoeff V patterns C q ζ k K a x y‖) =
      physicalAbsoluteOperator V patterns C q ζ k K x y := by
  classical
  unfold physicalLabeledCoeff
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  rw [physical_edge_labels_sum patterns C (fun σ τ i aux =>
    (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
      (Fintype.card (PhysicalPermutations G J ell) : ℝ)⁻¹ *
      ‖physicalEdgeCoeff V (C i) q (ζ i) (k i) (K i) aux
        (physicalPermutationEquiv σ x) (physicalPermutationEquiv τ y)‖)]
  unfold physicalAbsoluteOperator physicalAverageMass physicalAbsolutePattern
  simp only [← mul_sum, mul_assoc]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem averaged_absolute_labeled_path_bound {A X : Type*} [Fintype A] [Fintype X]
    (K : ℕ → A → X → X → ℂ) (terminal : X → X → ℂ) (μ : X → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ j x, (∑ y, ∑ label, ‖K j label x y‖) ≤ B)
    (ht : ∀ x y, ‖terminal x y‖ ≤ 1) (hμ : ∀ x, 0 ≤ μ x)
    (hmass : (∑ x, μ x) ≤ 1) (n : ℕ) :
    (∑ x, μ x * ∑ p : Fin n → A × X, ‖labeledPathTerm K (terminal x) n x p‖) ≤ B^n := by
  calc
    _ ≤ ∑ x, μ x * B^n := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (absolute_labeled_path_bound K (terminal x) hB hrow (ht x) n x) (hμ x))
    _ = (∑ x, μ x) * B^n := by rw [sum_mul]
    _ ≤ 1 * B^n := mul_le_mul_of_nonneg_right hmass (pow_nonneg hB n)
    _ = B^n := one_mul _
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_pattern_weight_power_bound {L A B C D : ℝ} {s : ℕ}
    (hL : 0 < L) (hA : 1 ≤ A) (hs : (s : ℝ) ≤ D * Real.log L)
    (hB : B ≤ L^C) : B * A^s ≤ L^(C + D * Real.log A) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hprod : A^s ≤ L^(D * Real.log A) := by
    simpa only [prod_const, card_range] using
      group_product_bound_of_log_card (range s) (fun _ => A) hA hL
        (fun _ _ => hA0) (fun _ _ => le_rfl) (by simpa only [card_range] using hs)
  calc
    _ ≤ L^C * A^s := mul_le_mul_of_nonneg_right hB (pow_nonneg hA0 s)
    _ ≤ L^C * L^(D * Real.log A) := mul_le_mul_of_nonneg_left hprod (Real.rpow_nonneg hL.le C)
    _ = _ := (Real.rpow_add hL _ _).symm
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupMarkEmbedding {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) : PhysicalSlots J ell ↪ ℕ :=
  (labels g).trans ⟨Subtype.val, Subtype.val_injective⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupMarks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) : Finset ℕ :=
  univ.map (physicalGroupMarkEmbedding labels g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_group_marks {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) (p : ℕ) :
    p ∈ physicalGroupMarks labels g ↔ ∃ s, (labels g s).val = p := by
  simp only [physicalGroupMarks, mem_map, mem_univ, true_and]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_card {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) :
    (physicalGroupMarks labels g).card = J + ell := by
  simp only [physicalGroupMarks, card_map, card_univ, Fintype.card_sum, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_subset {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) (g : G) : physicalGroupMarks labels g ⊆ P g := by
  intro p hp
  obtain ⟨s, rfl⟩ := (mem_physical_group_marks labels g p).mp hp
  exact (labels g s).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_divisor_subset {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (n : ℤ) (labels : PhysicalMarksAt P J ell n) (g : G) :
    physicalGroupMarks labels.val g ⊆ physicalDivisorPool P g n := by
  intro p hp
  obtain ⟨s, rfl⟩ := (mem_physical_group_marks labels.val g p).mp hp
  exact mem_filter.mpr ⟨(labels.val g s).property, labels.property g s⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unmarked_divisor_count {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (n : ℤ) (labels : PhysicalMarksAt P J ell n) (g : G) :
    ((P g \ physicalGroupMarks labels.val g).filter (fun p : ℕ => (p : ℤ) ∣ n)).card =
      physicalOmega P g n - (J + ell) := by
  have he : (P g \ physicalGroupMarks labels.val g).filter (fun p : ℕ => (p : ℤ) ∣ n) =
      physicalDivisorPool P g n \ physicalGroupMarks labels.val g := by
    ext p
    simp only [mem_filter, mem_sdiff, physicalDivisorPool]
    tauto
  rw [he, card_sdiff_of_subset (physical_group_marks_divisor_subset n labels g), physical_group_marks_card]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_damping_as_unmarked {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (n : ℤ) (labels : PhysicalMarksAt P J ell n) (g : G) {q : ℝ} (hq : 0 ≤ q) :
    q^(((physicalOmega P g n - (J + ell) : ℕ) : ℝ) / 2) =
      (Real.sqrt q)^((P g \ physicalGroupMarks labels.val g).filter (fun p : ℕ => (p : ℤ) ∣ n)).card := by
  rw [physical_unmarked_divisor_count n labels g, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_damping_as_unmarked {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (n : ℤ) (labels : PhysicalMarksAt P J ell n)
    {q : ℝ} (hq : 0 ≤ q) :
    physicalDamping P J ell q n = ∏ g,
      (Real.sqrt q)^((P g \ physicalGroupMarks labels.val g).filter (fun p : ℕ => (p : ℤ) ∣ n)).card := by
  unfold physicalDamping
  apply prod_congr rfl
  intro g _
  exact physical_group_damping_as_unmarked n labels g hq
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem embedding_weight_bound {S P : Type*} [Fintype S] [Fintype P]
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ f : S ↪ P, ∏ s, w (f s)) ≤ (∑ p, w p)^(Fintype.card S) := by
  classical
  let e : (S ↪ P) ↪ (S → P) := ⟨fun f => f, fun _ _ h => Function.Embedding.ext (fun s => congrFun h s)⟩
  calc
    _ = ∑ f ∈ univ.map e, ∏ s, w (f s) := by rw [sum_map]; rfl
    _ ≤ ∑ f : S → P, ∏ s, w (f s) :=
      sum_le_univ_sum_of_nonneg (fun f => prod_nonneg (fun s _ => hw (f s)))
    _ = ∏ _s : S, ∑ p, w p := (Fintype.prod_sum (fun (_s : S) p => w p)).symm
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_embedding_weight_bound {S P : Type*} [Fintype S] [Fintype P]
    (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) {V : ℝ} (hV : 0 < V) (hsum : ∑ p, w p = V) :
    (∑ f : S ↪ P, (∏ s, w (f s)) / V^(Fintype.card S)) ≤ 1 := by
  rw [← sum_div, div_le_one (pow_pos hV _)]
  simpa only [hsum] using embedding_weight_bound (S := S) w hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkPriorMass {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (labels : PhysicalMarkLists P J ell) : ℝ :=
  ∏ g, (∏ s, 1 / ((labels g s).val : ℝ)) / (V g)^(J + ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_prior_total_mass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) :
    (∑ labels : PhysicalMarkLists P J ell, physicalMarkPriorMass V labels) ≤ 1 := by
  classical
  have he : (∑ labels : PhysicalMarkLists P J ell, physicalMarkPriorMass V labels) =
      ∏ g, ∑ f : PhysicalSlots J ell ↪ ↥(P g), (∏ s, 1 / ((f s).val : ℝ)) / (V g)^(J + ell) :=
    (Fintype.prod_sum (fun g (f : PhysicalSlots J ell ↪ ↥(P g)) =>
      (∏ s, 1 / ((f s).val : ℝ)) / (V g)^(J + ell))).symm
  rw [he]
  apply prod_le_one₀
  · intro g _
    exact sum_nonneg (fun f _ => div_nonneg (prod_nonneg (fun s _ => by positivity)) (pow_nonneg (hV g).le _))
  · intro g _
    have hs : (∑ p : P g, 1 / (p.val : ℝ)) = V g := by
      rw [sum_coe_sort (P g) (fun p : ℕ => 1 / (p : ℝ))]
      exact hMass g
    have hh := normalized_embedding_weight_bound (S := PhysicalSlots J ell)
      (fun p : P g => 1 / (p.val : ℝ)) (fun _ => by positivity) (hV g) hs
    simpa only [Fintype.card_sum, Fintype.card_fin] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_prior_factor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (labels : PhysicalMarkLists P J ell) :
    physicalMarkPriorMass V labels = physicalStateMass V J ell *
      ∏ g, ∏ s, 1 / ((labels g s).val : ℝ) := by
  unfold physicalMarkPriorMass physicalStateMass
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalPrime {G : Type*} (P : G → Finset ℕ) := Σ g, ↥(P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem NeZeroReindexAux.seed {N M : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : Bounty.PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M) :
    let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
      fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : Bounty.PhysicalPrime P).2.val)
    True := True.intro
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMarkInjection {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) : (Σ _g : G, PhysicalSlots J ell) ↪ PhysicalPrime P :=
  Function.Embedding.sigmaMap (Function.Embedding.refl G) labels
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMarkedPrimes {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell) : Finset (PhysicalPrime P) :=
  univ.map (physicalMarkInjection labels)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_marked_primes {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) (p : PhysicalPrime P) :
    p ∈ physicalMarkedPrimes labels ↔ p.2.val ∈ physicalGroupMarks labels p.1 := by
  rcases p with ⟨g, p⟩
  rw [mem_physical_group_marks]
  constructor
  · intro hp
    obtain ⟨⟨h, s⟩, _, he⟩ := mem_map.mp hp
    change (⟨h, labels h s⟩ : PhysicalPrime P) = ⟨g, p⟩ at he
    have hg : h = g := congrArg Sigma.fst he
    cases hg
    exact ⟨s, congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩
  · rintro ⟨s, hs⟩
    apply mem_map.mpr
    refine ⟨⟨g, s⟩, mem_univ _, ?_⟩
    change (⟨g, labels g s⟩ : PhysicalPrime P) = ⟨g, p⟩
    exact congrArg (Sigma.mk g) (Subtype.ext hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_primes_card {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) :
    (physicalMarkedPrimes labels).card = (J + ell) * Fintype.card G := by
  simp only [physicalMarkedPrimes, card_map, card_univ, Fintype.card_sigma,
    Fintype.card_sum, Fintype.card_fin, sum_const, card_univ, nsmul_eq_mul]
  change Fintype.card G * (J + ell) = (J + ell) * Fintype.card G
  exact Nat.mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_divisibility_iff {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) (n : ℤ) :
    (∀ p ∈ physicalMarkedPrimes labels, (p.2.val : ℤ) ∣ n) ↔
      ∀ g s, ((labels g s).val : ℤ) ∣ n := by
  constructor
  · intro h g s
    apply h ⟨g, labels g s⟩
    rw [mem_physical_marked_primes, mem_physical_group_marks]
    exact ⟨s, rfl⟩
  · intro h p hp
    obtain ⟨s, hs⟩ := (mem_physical_group_marks labels p.1 p.2.val).mp
      ((mem_physical_marked_primes labels p).mp hp)
    rw [← hs]
    exact h p.1 s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_value_injective {G : Type*} {P : G → Finset ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h))) :
    Function.Injective (fun p : PhysicalPrime P => p.2.val) := by
  rintro ⟨g, p⟩ ⟨h, q⟩ hpq
  change p.val = q.val at hpq
  have hg : g = h := by
    by_contra hne
    apply (Finset.disjoint_left.mp (hP hne)) p.property
    rw [hpq]
    exact q.property
  cases hg
  exact congrArg (Sigma.mk g) (Subtype.ext hpq)
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unmarked_damping_product {T : Type*} [DecidableEq T]
    (pool marked : Finset T) (hit : T → Prop) [DecidablePred hit] (q : ℝ) :
    (∏ p ∈ pool, if p ∈ marked then (1 : ℝ) else if hit p then q else 1) =
      q^((pool \ marked).filter hit).card := by
  have he : ∀ p, (if p ∈ marked then (1 : ℝ) else if hit p then q else 1) =
      if p ∉ marked ∧ hit p then q else 1 := by
    intro p
    by_cases hm : p ∈ marked <;> by_cases hh : hit p <;> simp only [hm, hh, if_true, if_false, not_true_eq_false, not_false_eq_true, false_and, true_and]
  have hf : pool.filter (fun p => p ∉ marked ∧ hit p) = (pool \ marked).filter hit := by
    ext p
    simp only [mem_filter, mem_sdiff]
    tauto
  simp only [he, prod_ite, prod_const, one_pow, mul_one, hf]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_count_damping_as_pool {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (n : ℤ) (labels : PhysicalMarksAt P J ell n) (q : ℝ) :
    (∏ g, q^(physicalOmega P g n - (J + ell))) =
      q^((univ \ physicalMarkedPrimes labels.val).filter
        (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ n)).card := by
  classical
  rw [← unmarked_damping_product]
  rw [Fintype.prod_sigma]
  apply prod_congr rfl
  intro g _
  simp only [mem_physical_marked_primes]
  rw [prod_coe_sort (P g) (fun p : ℕ => if p ∈ physicalGroupMarks labels.val g then (1 : ℝ)
    else if (p : ℤ) ∣ n then q else 1), unmarked_damping_product,
    physical_unmarked_divisor_count n labels g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisibility_indicator_product {T : Type*} (S : Finset T)
    (hit : T → Prop) [DecidablePred hit] :
    (∏ p ∈ S, if hit p then (1 : ℝ) else 0) = if ∀ p ∈ S, hit p then 1 else 0 := by
  classical
  by_cases h : ∀ p ∈ S, hit p
  · rw [if_pos h]
    exact prod_eq_one (fun p hp => if_pos (h p hp))
  · rw [if_neg h]
    push Not at h
    obtain ⟨p, hp, hn⟩ := h
    exact prod_eq_zero hp (if_neg hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalVertexWeight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) (q : ℝ) (n : ℤ) : ℝ :=
  if ∀ g s, ((labels g s).val : ℤ) ∣ n then
    ∏ g, q^(physicalOmega P g n - (J + ell)) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_factor {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) (q : ℝ) (n : ℤ) :
    physicalVertexWeight labels q n =
      (∏ p ∈ physicalMarkedPrimes labels, if (p.2.val : ℤ) ∣ n then (1 : ℝ) else 0) *
        q^((univ \ physicalMarkedPrimes labels).filter
          (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ n)).card := by
  classical
  rw [finite_divisibility_indicator_product]
  simp only [physical_marked_divisibility_iff]
  unfold physicalVertexWeight
  by_cases h : ∀ g s, ((labels g s).val : ℤ) ∣ n
  · simp only [if_pos h, one_mul]
    exact physical_count_damping_as_pool n ⟨labels, h⟩ q
  · simp only [if_neg h, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_endpoint {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (n : ℤ) (labels : PhysicalMarksAt P J ell n)
    {q : ℝ} (hq : 0 ≤ q) :
    physicalVertexWeight labels.val (Real.sqrt q) n = physicalDamping P J ell q n := by
  rw [physicalVertexWeight, if_pos labels.property, physical_damping_as_unmarked n labels hq]
  apply prod_congr rfl
  intro g _
  rw [physical_unmarked_divisor_count n labels g]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_mul {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) (q r : ℝ) (n : ℤ) :
    physicalVertexWeight labels q n * physicalVertexWeight labels r n =
      physicalVertexWeight labels (q * r) n := by
  unfold physicalVertexWeight
  by_cases h : ∀ g s, ((labels g s).val : ℤ) ∣ n
  · simp only [if_pos h]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro g _
    exact (mul_pow q r _).symm
  · simp only [if_neg h, mul_zero]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pool_coprime {G : Type*} {P : G → Finset ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) :
    Pairwise (fun p q : PhysicalPrime P => Nat.Coprime p.2.val q.2.val) := by
  intro p q hpq
  exact (Nat.coprime_primes (hprime p.1 p.2.val p.2.property)
    (hprime q.1 q.2.val q.2.property)).mpr ((physical_prime_value_injective hP).ne hpq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_harmonic_sum {G : Type*} [Fintype G]
    (P : G → Finset ℕ) :
    (∑ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) = ∑ g, ∑ p ∈ P g, 1 / (p : ℝ) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro g _
  exact sum_coe_sort (P g) (fun p : ℕ => 1 / (p : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_harmonic_bound {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {V : ℝ} (hV : ∀ g, (∑ p ∈ P g, 1 / (p : ℝ)) ≤ V) :
    (∑ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) ≤ Fintype.card G * V := by
  rw [physical_prime_harmonic_sum]
  calc
    _ ≤ ∑ _g : G, V := sum_le_sum (fun g _ => hV g)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_probability_product {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) :
    (∏ p ∈ physicalMarkedPrimes labels, 1 / (p.2.val : ℝ)) =
      ∏ g, ∏ s, 1 / ((labels g s).val : ℝ) := by
  rw [physicalMarkedPrimes, prod_map, Fintype.prod_sigma]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_prior_tagged_factor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (labels : PhysicalMarkLists P J ell) :
    physicalMarkPriorMass V labels = physicalStateMass V J ell *
      ∏ p ∈ physicalMarkedPrimes labels, 1 / (p.2.val : ℝ) := by
  rw [physical_mark_prior_factor, physical_marked_probability_product]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_path_factorization {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : ℕ → PhysicalMarkLists P J ell)
    (visits : Finset ℕ) (offset : ℕ → ℤ) (q : ℕ → ℝ) (n : ℤ) :
    (∏ j ∈ visits, physicalVertexWeight (labels j) (q j) (n + offset j)) =
      ∏ p : PhysicalPrime P, activeResidueWeight visits
        (visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
        (fun j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) (n : ZMod p.2.val) := by
  classical
  simp only [physical_vertex_weight_factor]
  exact physical_path_divisibility_factorization (fun p : PhysicalPrime P => p.2.val)
    univ visits (fun j => physicalMarkedPrimes (labels j)) offset q n (fun _ _ => subset_univ _)
end
section
open Filter Finset
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_vertex_replacement {a c d C V E γ : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (had : a + d < 1)
    (hC : 0 < C) (hV : 0 < V) (hE : 0 ≤ E) (hγ : 0 < γ) (J ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (labels : ℕ → PhysicalMarkLists P J ell) (offset : ℕ → ℤ) (q : ℕ → ℝ) (N : ℕ) (z : ℤ),
      let n := 2 * Nat.ceil (L^a)
      let visits := range (n + 1)
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      (Fintype.card G : ℝ) ≤ C * Real.log L →
      (∀ g, (∑ p ∈ P g, 1 / (p : ℝ)) ≤ V) →
      (∀ g p, p ∈ P g → Real.exp (L^c) ≤ (p : ℝ)) →
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (L^d)) →
      (∀ j ∈ visits, 0 ≤ q j ∧ q j ≤ 1) → 0 < N → γ * L ≤ Real.log (N : ℝ) →
      |((∑ k ∈ Ico z (z + N), ∏ j ∈ visits,
          physicalVertexWeight (labels j) (q j) (k + offset j)) / (N : ℝ)) -
        poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ visits
          (fun p => visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
          (fun p j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j)| ≤
        Real.exp (-E * n * Real.log L) *
          poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ visits
            (fun p => visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
            (fun p j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) := by
  filter_upwards [eventually_grouped_path_replacement ha hc hd had hC hV hE hγ (J + ell)] with L hL
  intro G _ _ P _ labels offset q N z
  dsimp only
  intro hdis hprime hs hH hmin hmax hq hN hNb
  have hcop : ((univ : Finset (PhysicalPrime P)) : Set (PhysicalPrime P)).Pairwise
      (fun p r => Nat.Coprime p.2.val r.2.val) := by
    intro p _ r _ hne
    exact physical_prime_pool_coprime hdis hprime hne
  have he := hL (PhysicalPrime P) (fun p => p.2.val) univ (Fintype.card G)
    (fun j => physicalMarkedPrimes (labels j)) offset q N z hcop
    (physical_prime_value_injective hdis).injOn hs (physical_prime_harmonic_bound P hH)
    (fun p _ => hmin p.1 p.2.val p.2.property) (fun p _ => hmax p.1 p.2.val p.2.property)
    (fun _ _ => subset_univ _) (fun j _ => by rw [physical_marked_primes_card]) hq hN hNb
  simpa only [← physical_vertex_weight_factor] using he
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjacent_endpoint_product (d : ℕ → ℝ) (N : ℕ) :
    (∏ j ∈ range (N + 1), d j * d (j + 1)) =
      d 0 * d (N + 1) * ∏ j ∈ range N, (d (j + 1))^2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, ih, prod_range_succ]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_endpoint_square {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell)
    {q : ℝ} (hq : 0 ≤ q) (n : ℤ) :
    (physicalVertexWeight labels (Real.sqrt q) n)^2 = physicalVertexWeight labels q n := by
  rw [pow_two, physical_vertex_weight_mul, Real.mul_self_sqrt hq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_edge_endpoint_product {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : ℕ → PhysicalMarkLists P J ell)
    (position : ℕ → ℤ) {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (∏ j ∈ range (N + 1),
      physicalVertexWeight (labels j) (Real.sqrt q) (position j) *
        physicalVertexWeight (labels (j + 1)) (Real.sqrt q) (position (j + 1))) =
      physicalVertexWeight (labels 0) (Real.sqrt q) (position 0) *
        physicalVertexWeight (labels (N + 1)) (Real.sqrt q) (position (N + 1)) *
        ∏ j ∈ range N, physicalVertexWeight (labels (j + 1)) q (position (j + 1)) := by
  rw [adjacent_endpoint_product]
  simp only [physical_vertex_endpoint_square _ hq]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_marked_residue_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)] (marked : Finset ι) :
    (∑ r : ∀ i, ZMod (m i), ∏ i,
      (if i ∈ marked then (if r i = 0 then (1 : ℝ) else 0) else 1) / (m i : ℝ)) =
      ∏ i ∈ marked, 1 / (m i : ℝ) := by
  classical
  have he : (∑ r : ∀ i, ZMod (m i), ∏ i,
      (if i ∈ marked then (if r i = 0 then (1 : ℝ) else 0) else 1) / (m i : ℝ)) =
      ∏ i, ∑ a : ZMod (m i), (if i ∈ marked then (if a = 0 then (1 : ℝ) else 0) else 1) / (m i : ℝ) :=
    (Fintype.prod_sum (fun i (a : ZMod (m i)) =>
      (if i ∈ marked then (if a = 0 then (1 : ℝ) else 0) else 1) / (m i : ℝ))).symm
  rw [he]
  have hlocal : ∀ i, (∑ a : ZMod (m i),
      (if i ∈ marked then (if a = 0 then (1 : ℝ) else 0) else 1) / (m i : ℝ)) =
      if i ∈ marked then 1 / (m i : ℝ) else 1 := by
    intro i
    have hm : (m i : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (m i)
    by_cases hi : i ∈ marked
    · simp only [if_pos hi]
      rw [← sum_div]
      simp
    · simp [hi, ZMod.card, hm]
  simp only [hlocal, prod_ite_mem, univ_inter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_initial_residue_mass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (labels : PhysicalMarkLists P J ell) :
    physicalStateMass V J ell *
      (∑ r : ∀ p : PhysicalPrime P, ZMod p.2.val, ∏ p : PhysicalPrime P,
        (if p ∈ physicalMarkedPrimes labels then (if r p = 0 then (1 : ℝ) else 0) else 1) / (p.2.val : ℝ)) =
      physicalMarkPriorMass V labels := by
  rw [uniform_marked_residue_probability, ← physical_mark_prior_tagged_factor]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_initial_residue_total_mass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) :
    (∑ labels : PhysicalMarkLists P J ell, physicalStateMass V J ell *
      (∑ r : ∀ p : PhysicalPrime P, ZMod p.2.val, ∏ p : PhysicalPrime P,
        (if p ∈ physicalMarkedPrimes labels then (if r p = 0 then (1 : ℝ) else 0) else 1) / (p.2.val : ℝ))) ≤ 1 := by
  simp only [physical_initial_residue_mass]
  exact physical_mark_prior_total_mass V hV hMass
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalEndpointSchedule (q : ℝ) (edges j : ℕ) : ℝ :=
  if j = 0 ∨ j = edges then Real.sqrt q else q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_schedule_unit {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (edges j : ℕ) :
    0 ≤ physicalEndpointSchedule q edges j ∧ physicalEndpointSchedule q edges j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hq1
  unfold physicalEndpointSchedule
  split_ifs
  · exact ⟨Real.sqrt_nonneg q, hs⟩
  · exact ⟨hq0, hq1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem range_product_endpoints (f : ℕ → ℝ) (N : ℕ) :
    (∏ j ∈ range (N + 2), f j) = f 0 * f (N + 1) * ∏ j ∈ range N, f (j + 1) := by
  rw [prod_range_succ, prod_range_succ']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_schedule_product {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (labels : ℕ → PhysicalMarkLists P J ell)
    (position : ℕ → ℤ) {q : ℝ} (hq : 0 ≤ q) (N : ℕ) :
    (∏ j ∈ range (N + 1),
      physicalVertexWeight (labels j) (Real.sqrt q) (position j) *
        physicalVertexWeight (labels (j + 1)) (Real.sqrt q) (position (j + 1))) =
      ∏ j ∈ range (N + 2), physicalVertexWeight (labels j)
        (physicalEndpointSchedule q (N + 1) j) (position j) := by
  rw [physical_edge_endpoint_product labels position hq N, range_product_endpoints]
  have h0 : physicalEndpointSchedule q (N + 1) 0 = Real.sqrt q := by simp [physicalEndpointSchedule]
  have hlast : physicalEndpointSchedule q (N + 1) (N + 1) = Real.sqrt q := by simp [physicalEndpointSchedule]
  rw [h0, hlast]
  congr 1
  apply prod_congr rfl
  intro j hj
  have hjN : j < N := mem_range.mp hj
  have hne0 : j + 1 ≠ 0 := by omega
  have hnelast : j + 1 ≠ N + 1 := by omega
  simp only [physicalEndpointSchedule, hne0, hnelast, or_self, if_false]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalListAdmissible {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (L R : PhysicalMarkLists P J ell) : Prop :=
  physicalSharedCompatible C L R ∧ physicalAuxAvoids C aux L ∧ physicalAuxAvoids C aux R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_admissible_split {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) (x y : PhysicalState P J ell) :
    physicalAdmissible C aux k x y ↔
      physicalListAdmissible C aux x.2.val y.2.val ∧ y.1 = x.1 + k * (physicalD C x.2.val aux : ℕ) := by
  unfold physicalAdmissible physicalListAdmissible
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBarePatternScalar {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell) : ℂ := by
  classical
  exact if physicalListAdmissible C aux L R then
    ((physicalAuxMass V C aux * physicalCompletionMass V C ell : ℝ) : ℂ) * K L R aux *
      physicalPhase ζ (physicalD C L aux) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_edge_scalar_factor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J)) (q ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (x y : PhysicalState P J ell) :
    physicalEdgeCoeff V C q ζ k K aux x y =
      if y.1 = x.1 + k * (physicalD C x.2.val aux : ℕ) then
        physicalBarePatternScalar V C ζ K aux x.2.val y.2.val *
          ((physicalDamping P J ell q x.1 * physicalDamping P J ell q y.1 : ℝ) : ℂ) else 0 := by
  classical
  by_cases hs : physicalListAdmissible C aux x.2.val y.2.val
  · by_cases ht : y.1 = x.1 + k * (physicalD C x.2.val aux : ℕ)
    · have ha := (physical_admissible_split C aux k x y).mpr ⟨hs, ht⟩
      simp only [physicalEdgeCoeff, physicalBarePatternScalar, if_pos hs, if_pos ht, if_pos ha]
      push_cast
      ring
    · have ha : ¬ physicalAdmissible C aux k x y := fun h => ht ((physical_admissible_split C aux k x y).mp h).2
      simp only [physicalEdgeCoeff, if_neg ha, if_neg ht]
  · have ha : ¬ physicalAdmissible C aux k x y := fun h => hs ((physical_admissible_split C aux k x y).mp h).1
    simp only [physicalEdgeCoeff, physicalBarePatternScalar, if_neg ha, if_neg hs, zero_mul, ite_self]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPermuteLabels {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (σ : PhysicalPermutations G J ell) (L : PhysicalMarkLists P J ell) : PhysicalMarkLists P J ell :=
  fun g => (σ g).toEmbedding.trans (L g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareStep {G I : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I} (C : I → G → Finset (Fin J)) (k : I → ℤ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L : PhysicalMarkLists P J ell) : ℤ :=
  k a.2.2.1.val * (physicalD (C a.2.2.1.val) (physicalPermuteLabels a.1 L) a.2.2.2 : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareLabeledScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) : ℂ :=
  (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      physicalBarePatternScalar V (C a.2.2.1.val) (ζ a.2.2.1.val) (K a.2.2.1.val) a.2.2.2
        (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R)
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
include G I sharedInstance1 sharedInstance2 P J ell V patterns C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_labeled_vertex_factor  {q : ℝ} (hq : 0 ≤ q) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (x y : PhysicalState P J ell) :
    physicalLabeledCoeff V patterns C q ζ k K a x y =
      if y.1 = x.1 + physicalBareStep C k a x.2.val then
        physicalBareLabeledScalar V patterns C ζ K a x.2.val y.2.val *
          ((physicalVertexWeight x.2.val (Real.sqrt q) x.1 *
            physicalVertexWeight y.2.val (Real.sqrt q) y.1 : ℝ) : ℂ) else 0 := by
  unfold physicalLabeledCoeff
  rw [physical_edge_scalar_factor, mul_ite, mul_zero]
  change (if y.1 = x.1 + physicalBareStep C k a x.2.val then
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      (physicalBarePatternScalar V (C a.2.2.1.val) (ζ a.2.2.1.val) (K a.2.2.1.val)
        a.2.2.2 (physicalPermuteLabels a.1 x.2.val) (physicalPermuteLabels a.2.1 y.2.val) *
          ((physicalDamping P J ell q x.1 * physicalDamping P J ell q y.1 : ℝ) : ℂ))
    else 0) = _
  rw [physical_vertex_weight_endpoint x.1 x.2 hq, physical_vertex_weight_endpoint y.1 y.2 hq]
  unfold physicalBareLabeledScalar
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_scalar_zero_of_incompatible  (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell)
    (h : ¬ physicalListAdmissible (C a.2.2.1.val) a.2.2.2
      (physicalPermuteLabels a.1 L) (physicalPermuteLabels a.2.1 R)) :
    physicalBareLabeledScalar V patterns C ζ K a L R = 0 := by
  simp only [physicalBareLabeledScalar, physicalBarePatternScalar, if_neg h, mul_zero]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareOffset {G I : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => physicalBareOffset C k a L edges j + physicalBareStep C (k (edges - 1 - j)) (a j) (L j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_step_bound {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (k : I → ℤ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L : PhysicalMarkLists P J ell) :
    (physicalBareStep C k a L).natAbs ≤ physicalOperatorStepBound P J ell patterns C k := by
  unfold physicalBareStep
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (physical_D_le_max P J ell (C a.2.2.1.val)
    (physicalPermuteLabels a.1 L) a.2.2.2)).trans
    (le_sup (f := fun i => physicalStepBound P J ell (C i) (k i)) a.2.2.1.property)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareWalkScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) : ℂ :=
  ∏ j ∈ range edges, physicalBareLabeledScalar V patterns C (ζ (edges - 1 - j))
    (K (edges - 1 - j)) (a j) (L j) (L (j + 1))
end
section
open Finset Classical
section
variable
  {G R : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  [sharedInstance3 : AddCommMonoid R]
  (P : G → Finset ℕ)
  (J ell : ℕ)
include G R sharedInstance1 sharedInstance2 sharedInstance3 P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_sum  (positions : Finset ℤ)
    (f : PhysicalState P J ell → R) :
    (∑ x ∈ physicalCutoff P J ell positions, f x) =
      ∑ n ∈ positions, ∑ L : PhysicalMarksAt P J ell n, f ⟨n, L⟩ := by
  classical
  let _ := physicalCutoffFintype P J ell positions
  unfold physicalCutoff
  rw [sum_map]
  change (∑ x : {x : PhysicalState P J ell // x.1 ∈ positions}, f x.val) = _
  rw [← Equiv.sum_comp (physicalCutoffEquiv P J ell positions).symm (fun x => f x.val),
    Fintype.sum_sigma]
  exact sum_coe_sort positions (fun n => ∑ L : PhysicalMarksAt P J ell n, f ⟨n, L⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_sum_at  (positions : Finset ℤ) (m : ℤ)
    (f : PhysicalMarkLists P J ell → R) :
    (∑ x ∈ physicalCutoff P J ell positions, if x.1 = m then f x.2.val else 0) =
      if m ∈ positions then ∑ L : PhysicalMarksAt P J ell m, f L.val else 0 := by
  classical
  rw [physical_cutoff_sum]
  have he : ∀ n : ℤ, (∑ L : PhysicalMarksAt P J ell n, if n = m then f L.val else 0) =
      if n = m then ∑ L : PhysicalMarksAt P J ell m, f L.val else 0 := by
    intro n
    by_cases h : n = m
    · subst n
      simp
    · simp [h]
  simp only [he]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marks_sum_all  (n : ℤ)
    (f : PhysicalMarkLists P J ell → R)
    (hzero : ∀ L, ¬ (∀ g s, ((L g s).val : ℤ) ∣ n) → f L = 0) :
    (∑ L : PhysicalMarksAt P J ell n, f L.val) = ∑ L : PhysicalMarkLists P J ell, f L := by
  exact (sum_congr_set {L : PhysicalMarkLists P J ell | ∀ g s, ((L g s).val : ℤ) ∣ n}
    f (fun L => f L.val) (fun _ _ => rfl) hzero).symm
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_labeled_row_as_marks {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (x : PhysicalState P J ell)
    (positions : Finset ℤ) (f : ℤ → PhysicalMarkLists P J ell → ℂ) :
    (∑ y ∈ physicalCutoff P J ell positions,
      physicalLabeledCoeff V patterns C q ζ k K a x y * f y.1 y.2.val) =
      if x.1 + physicalBareStep C k a x.2.val ∈ positions then
        ∑ R : PhysicalMarkLists P J ell,
          physicalBareLabeledScalar V patterns C ζ K a x.2.val R *
            ((physicalVertexWeight x.2.val (Real.sqrt q) x.1 *
              physicalVertexWeight R (Real.sqrt q) (x.1 + physicalBareStep C k a x.2.val) : ℝ) : ℂ) *
            f (x.1 + physicalBareStep C k a x.2.val) R
      else 0 := by
  let m := x.1 + physicalBareStep C k a x.2.val
  let F : PhysicalMarkLists P J ell → ℂ := fun R =>
    physicalBareLabeledScalar V patterns C ζ K a x.2.val R *
      ((physicalVertexWeight x.2.val (Real.sqrt q) x.1 *
        physicalVertexWeight R (Real.sqrt q) m : ℝ) : ℂ) * f m R
  have he : ∀ y : PhysicalState P J ell,
      physicalLabeledCoeff V patterns C q ζ k K a x y * f y.1 y.2.val =
        if y.1 = m then F y.2.val else 0 := by
    intro y
    rw [physical_labeled_vertex_factor V patterns C hq]
    change (if y.1 = m then _ else _) * _ = _
    rcases y with ⟨n, L⟩
    change (if n = m then _ else _) * _ = if n = m then _ else _
    by_cases h : n = m
    · subst n
      simp only [if_true]
      rfl
    · simp only [if_neg h, zero_mul]
  simp only [he]
  rw [physical_cutoff_sum_at]
  change (if m ∈ positions then ∑ L : PhysicalMarksAt P J ell m, F L.val else 0) =
    if m ∈ positions then ∑ L : PhysicalMarkLists P J ell, F L else 0
  congr 1
  apply physical_marks_sum_all P J ell m F
  intro L h
  simp only [F, physicalVertexWeight, if_neg h, mul_zero, Complex.ofReal_zero, zero_mul]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCutoffAction {X R : Type*} [Semiring R]
    (rows : Finset X) (K : ℕ → X → X → R) (terminal : X → R) : ℕ → X → R
  | 0, x => terminal x
  | r + 1, x => ∑ y ∈ rows, K r x y * finiteCutoffAction rows K terminal r y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cutoff_action_eq_finite {X R : Type*} [Semiring R]
    (rows : Finset X) (K : ℕ → X → X → R) (terminal : X → R) (r : ℕ) (x : rows) :
    finiteCutoffAction rows K terminal r x.val =
      finitePathAction (fun j (a b : rows) => K j a.val b.val)
        (fun a : rows => terminal a.val) r x := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [finiteCutoffAction, finitePathAction, ← sum_coe_sort]
    apply sum_congr rfl
    intro y _
    rw [ih y]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareAction {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) :
    ℕ → ℤ → PhysicalMarkLists P J ell → ℂ
  | 0, n, L => terminal n L
  | r + 1, n, L => ∑ a : PhysicalEdgeLabels P J ell patterns C,
      if n + physicalBareStep C (k r) a L ∈ positions then
        ∑ R : PhysicalMarkLists P J ell,
          physicalBareLabeledScalar V patterns C (ζ r) (K r) a L R *
            ((physicalVertexWeight L (Real.sqrt q) n *
              physicalVertexWeight R (Real.sqrt q) (n + physicalBareStep C (k r) a L) : ℝ) : ℂ) *
            physicalBareAction V patterns C q ζ k K positions terminal r
              (n + physicalBareStep C (k r) a L) R
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cutoff_action_eq_bare {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (terminal : ℤ → PhysicalMarkLists P J ell → ℂ)
    (r : ℕ) (x : PhysicalState P J ell) :
    finiteCutoffAction (physicalCutoff P J ell positions)
      (fun j a b => ∑ label : PhysicalEdgeLabels P J ell patterns C,
        physicalLabeledCoeff V patterns C q (ζ j) (k j) (K j) label a b)
      (fun a => terminal a.1 a.2.val) r x =
        physicalBareAction V patterns C q ζ k K positions terminal r x.1 x.2.val := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [finiteCutoffAction, physicalBareAction]
    simp only [sum_mul, ih]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    exact physical_labeled_row_as_marks V patterns C hq (ζ r) (k r) (K r) a x positions
      (physicalBareAction V patterns C q ζ k K positions terminal r)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def translatedPathAction {A M R : Type*} [Fintype A] [Fintype M] [Semiring R]
    (step : ℕ → A → M → ℤ) (E : ℕ → A → ℤ → M → M → R)
    (terminal : ℤ → M → R) : ℕ → ℤ → M → R
  | 0, n, L => terminal n L
  | r + 1, n, L => ∑ a, ∑ R, E r a n L R *
      translatedPathAction step E terminal r (n + step r a L) R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def translatedPathTerm {A M R : Type*} [Mul R]
    (step : ℕ → A → M → ℤ) (E : ℕ → A → ℤ → M → M → R)
    (terminal : ℤ → M → R) : (r : ℕ) → ℤ → M → (Fin r → A × M) → R
  | 0, n, L, _ => terminal n L
  | r + 1, n, L, p => E r (p 0).1 n L (p 0).2 *
      translatedPathTerm step E terminal r (n + step r (p 0).1 L) (p 0).2 (Fin.tail p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_path_expansion {A M R : Type*} [Fintype A] [Fintype M] [Semiring R]
    (step : ℕ → A → M → ℤ) (E : ℕ → A → ℤ → M → M → R)
    (terminal : ℤ → M → R) (r : ℕ) (n : ℤ) (L : M) :
    (∑ p : Fin r → A × M, translatedPathTerm step E terminal r n L p) =
      translatedPathAction step E terminal r n L := by
  classical
  induction r generalizing n L with
  | zero => simp [translatedPathTerm, translatedPathAction]
  | succ r ih =>
    calc
      _ = ∑ z : A × M, ∑ p : Fin r → A × M,
          E r z.1 n L z.2 * translatedPathTerm step E terminal r (n + step r z.1 L) z.2 p := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r + 1) => A × M))
          (fun p => translatedPathTerm step E terminal (r + 1) n L p), Fintype.sum_prod_type]
        rfl
      _ = ∑ z : A × M, E r z.1 n L z.2 *
          translatedPathAction step E terminal r (n + step r z.1 L) z.2 := by
        apply sum_congr rfl
        intro z _
        rw [← mul_sum, ih]
      _ = _ := by rw [Fintype.sum_prod_type]; rfl
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareKernel {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (n : ℤ) (L R : PhysicalMarkLists P J ell) : ℂ :=
  physicalBareLabeledScalar V patterns C ζ K a L R *
    ((physicalVertexWeight L (Real.sqrt q) n *
      physicalVertexWeight R (Real.sqrt q) (n + physicalBareStep C k a L) : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareFreeAction {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) : ℕ → ℤ → PhysicalMarkLists P J ell → ℂ :=
  translatedPathAction (fun r => physicalBareStep C (k r))
    (fun r => physicalBareKernel V patterns C q (ζ r) (k r) (K r)) terminal
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  (q : ℝ)
  (ζ : ℕ → I → ℝ)
  (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
include G I sharedInstance1 sharedInstance2 P J ell V patterns C q ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_action_remove_cutoff
    (positions : Finset ℤ) (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) (r b : ℕ)
    (hbound : ∀ j < r, physicalOperatorStepBound P J ell patterns C (k j) ≤ b)
    (n : ℤ) (L : PhysicalMarkLists P J ell)
    (hsafe : ∀ m : ℤ, (m - n).natAbs ≤ r * b → m ∈ positions) :
    physicalBareAction V patterns C q ζ k K positions terminal r n L =
      physicalBareFreeAction V patterns C q ζ k K terminal r n L := by
  induction r generalizing n L with
  | zero => rfl
  | succ r ih =>
    change _ = translatedPathAction _ _ _ (r + 1) n L
    rw [physicalBareAction, translatedPathAction]
    apply sum_congr rfl
    intro a _
    have hs : (physicalBareStep C (k r) a L).natAbs ≤ b :=
      (physical_bare_step_bound C (k r) a L).trans (hbound r (by omega))
    have hm : n + physicalBareStep C (k r) a L ∈ positions := by
      apply hsafe
      simpa only [add_sub_cancel_left] using hs.trans (Nat.le_mul_of_pos_left b (by omega))
    rw [if_pos hm]
    apply sum_congr rfl
    intro R _
    change _ * physicalBareAction V patterns C q ζ k K positions terminal r _ R =
      _ * physicalBareFreeAction V patterns C q ζ k K terminal r _ R
    congr 1
    apply ih (fun j hj => hbound j (by omega))
    intro m hmn
    apply hsafe
    calc
      (m - n).natAbs = ((m - (n + physicalBareStep C (k r) a L)) +
          physicalBareStep C (k r) a L).natAbs := by congr 1; ring
      _ ≤ (m - (n + physicalBareStep C (k r) a L)).natAbs +
          (physicalBareStep C (k r) a L).natAbs := Int.natAbs_add_le _ _
      _ ≤ r * b + b := Nat.add_le_add hmn hs
      _ = (r + 1) * b := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_action_reachable
    (starts : Finset ℤ) (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) (r b : ℕ)
    (hbound : ∀ j < r, physicalOperatorStepBound P J ell patterns C (k j) ≤ b)
    (n : ℤ) (L : PhysicalMarkLists P J ell) (hn : n ∈ starts) :
    physicalBareAction V patterns C q ζ k K (reachablePositions starts (r * b)) terminal r n L =
      physicalBareFreeAction V patterns C q ζ k K terminal r n L := by
  apply physical_bare_action_remove_cutoff V patterns C q ζ k K _ terminal r b hbound n L
  intro m hm
  exact mem_reachable_positions hn hm
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_position_step {G I : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges j : ℕ) (n : ℤ) :
    n + physicalBareOffset C k a L edges j +
      physicalBareStep C (k (edges - 1 - j)) (a j) (L j) =
        n + physicalBareOffset C k a L edges (j + 1) := by
  rw [physicalBareOffset]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_path_factor {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (N : ℕ) (n : ℤ) :
    (∏ j ∈ range (N + 1), physicalBareKernel V patterns C q (ζ (N - j)) (k (N - j))
      (K (N - j)) (a j) (n + physicalBareOffset C k a L (N + 1) j) (L j) (L (j + 1))) =
      physicalBareWalkScalar V patterns C ζ K a L (N + 1) *
        ((∏ j ∈ range (N + 2), physicalVertexWeight (L j)
          (physicalEndpointSchedule q (N + 1) j)
          (n + physicalBareOffset C k a L (N + 1) j) : ℝ) : ℂ) := by
  have he : ∀ j, n + physicalBareOffset C k a L (N + 1) j +
      physicalBareStep C (k (N - j)) (a j) (L j) =
        n + physicalBareOffset C k a L (N + 1) (j + 1) := by
    intro j
    exact physical_bare_position_step C k a L (N + 1) j n
  simp only [physicalBareKernel, he]
  rw [prod_mul_distrib, ← Complex.ofReal_prod, physical_endpoint_schedule_product L
    (fun j => n + physicalBareOffset C k a L (N + 1) j) hq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_return_iff {G I : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (k : ℕ → I → ℤ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) (n : ℤ) :
    n + physicalBareOffset C k a L edges edges = n ↔ physicalBareOffset C k a L edges edges = 0 := by
  omega
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_path_term_product {A M R : Type*} [CommMonoid R]
    (step : ℕ → A → M → ℤ) (E : ℕ → A → ℤ → M → M → R)
    (terminal : ℤ → M → R) (edges : ℕ) (a : ℕ → A) (L : ℕ → M) (position : ℕ → ℤ)
    (hstep : ∀ j < edges, position (j + 1) = position j + step (edges - 1 - j) (a j) (L j)) :
    translatedPathTerm step E terminal edges (position 0) (L 0)
      (fun j : Fin edges => (a j.val, L (j.val + 1))) =
        (∏ j ∈ range edges, E (edges - 1 - j) (a j) (position j) (L j) (L (j + 1))) *
          terminal (position edges) (L edges) := by
  induction edges generalizing a L position with
  | zero => simp [translatedPathTerm]
  | succ edges ih =>
    have htime : ∀ j, edges + 1 - 1 - (j + 1) = edges - 1 - j := by omega
    have ht : ∀ j < edges, position (j + 1 + 1) = position (j + 1) +
        step (edges - 1 - j) (a (j + 1)) (L (j + 1)) := by
      intro j hj
      simpa only [htime] using hstep (j + 1) (by omega)
    have hi := ih (fun j => a (j + 1)) (fun j => L (j + 1)) (fun j => position (j + 1)) ht
    have hfirst : position 1 = position 0 + step edges (a 0) (L 0) := by
      simpa only [Nat.add_sub_cancel, Nat.sub_zero] using hstep 0 (by omega)
    rw [translatedPathTerm]
    change E edges (a 0) (position 0) (L 0) (L 1) *
      translatedPathTerm step E terminal edges (position 0 + step edges (a 0) (L 0)) (L 1)
        (fun j : Fin edges => (a (j.val + 1), L (j.val + 1 + 1))) = _
    rw [← hfirst, hi, prod_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_sub, Nat.add_comm]
    ac_rfl
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finitePathLabels {A M : Type*} {r : ℕ} (p : Fin (r + 1) → A × M) (j : ℕ) : A :=
  if h : j < r + 1 then (p ⟨j, h⟩).1 else (p 0).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finitePathMarks {A M : Type*} {r : ℕ} (L : M) (p : Fin r → A × M) : ℕ → M
  | 0 => L
  | j + 1 => if h : j < r then (p ⟨j, h⟩).2 else L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_sequences {A M : Type*} {r : ℕ} (L : M) (p : Fin (r + 1) → A × M) :
    (fun j : Fin (r + 1) => (finitePathLabels p j.val, finitePathMarks L p (j.val + 1))) = p := by
  funext j
  simp only [finitePathLabels, finitePathMarks, dif_pos j.isLt]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_path_expansion {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) (r : ℕ) (n : ℤ) (L : PhysicalMarkLists P J ell) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∑ p : Fin r → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
      translatedPathTerm (fun j => physicalBareStep C (k j))
        (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j)) terminal r n L p) =
      physicalBareFreeAction V patterns C q ζ k K terminal r n L := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  exact translated_path_expansion _ _ _ r n L
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  {q : ℝ}
  (hq : 0 ≤ q)
  (ζ : ℕ → I → ℝ)
  (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
include G I sharedInstance1 sharedInstance2 P J ell V patterns C q hq ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reachable_action_eq_free
    (starts : Finset ℤ) (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) (r b : ℕ)
    (hbound : ∀ j < r, physicalOperatorStepBound P J ell patterns C (k j) ≤ b)
    (x : PhysicalState P J ell) (hx : x.1 ∈ starts) :
    finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts (r * b)))
      (fun j a b => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
        physicalPatternKernel V (C i) q (ζ j i) (k j i) (K j i) s t) a b)
      (fun a => terminal a.1 a.2.val) r x =
        physicalBareFreeAction V patterns C q ζ k K terminal r x.1 x.2.val := by
  have h := physical_cutoff_action_eq_bare V patterns C hq ζ k K
    (reachablePositions starts (r * b)) terminal r x
  simp only [physical_labeled_coefficient_sum] at h
  rw [h]
  exact physical_bare_action_reachable V patterns C q ζ k K starts terminal r b hbound x.1 x.2.val hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_path_term_factor
    (terminal : ℤ → PhysicalMarkLists P J ell → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (N : ℕ) (n : ℤ) :
    translatedPathTerm (fun j => physicalBareStep C (k j))
      (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j)) terminal (N + 1) n (L 0)
      (fun j : Fin (N + 1) => (a j.val, L (j.val + 1))) =
        physicalBareWalkScalar V patterns C ζ K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (n + physicalBareOffset C k a L (N + 1) j) : ℝ) : ℂ) *
          terminal (n + physicalBareOffset C k a L (N + 1) (N + 1)) (L (N + 1)) := by
  have hpos : ∀ j < N + 1, n + physicalBareOffset C k a L (N + 1) (j + 1) =
      (n + physicalBareOffset C k a L (N + 1) j) +
        physicalBareStep C (k (N + 1 - 1 - j)) (a j) (L j) := by
    intro j _
    exact (physical_bare_position_step C k a L (N + 1) j n).symm
  have ht := translated_path_term_product (fun j => physicalBareStep C (k j))
    (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j)) terminal (N + 1) a L
    (fun j => n + physicalBareOffset C k a L (N + 1) j) hpos
  have hzero : n + physicalBareOffset C k a L (N + 1) 0 = n := by simp only [physicalBareOffset, add_zero]
  rw [hzero] at ht
  simp only [Nat.add_sub_cancel] at ht
  rw [ht, physical_bare_path_factor V patterns C hq ζ k K a L N n]
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareReturnScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) : ℂ :=
  if physicalBareOffset C k a L edges edges = 0 then
    physicalBareWalkScalar V patterns C ζ K a L edges else 0
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  {q : ℝ}
  (hq : 0 ≤ q)
  (ζ : ℕ → I → ℝ)
  (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
include G I sharedInstance1 sharedInstance2 P J ell V patterns C q hq ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_return_path_factor
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (N : ℕ) (n : ℤ) :
    translatedPathTerm (fun j => physicalBareStep C (k j))
      (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j))
      (fun m _ => if m = n then 1 else 0) (N + 1) n (L 0)
      (fun j : Fin (N + 1) => (a j.val, L (j.val + 1))) =
        physicalBareReturnScalar V patterns C ζ k K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (n + physicalBareOffset C k a L (N + 1) j) : ℝ) : ℂ) := by
  rw [physical_free_path_term_factor V patterns C hq ζ k K]
  simp only [physical_bare_return_iff, physicalBareReturnScalar]
  split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_return_finite_path_factor
    (N : ℕ) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) (n : ℤ) :
    let a := finitePathLabels p
    let L := finitePathMarks L₀ p
    translatedPathTerm (fun j => physicalBareStep C (k j))
      (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j))
      (fun m _ => if m = n then 1 else 0) (N + 1) n L₀ p =
        physicalBareReturnScalar V patterns C ζ k K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (n + physicalBareOffset C k a L (N + 1) j) : ℝ) : ℂ) := by
  have h := physical_return_path_factor V patterns C hq ζ k K
    (finitePathLabels p) (finitePathMarks L₀ p) N n
  rw [finite_path_sequences] at h
  exact h
end
end
section
open Finset Classical
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
include G I sharedInstance1 sharedInstance2 P J ell V patterns C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_action_zero_of_invalid  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (terminal : ℤ → PhysicalMarkLists P J ell → ℂ) (r : ℕ) (n : ℤ)
    (L : PhysicalMarkLists P J ell) (h : ¬ ∀ g s, ((L g s).val : ℤ) ∣ n) :
    physicalBareFreeAction V patterns C q ζ k K terminal (r + 1) n L = 0 := by
  unfold physicalBareFreeAction
  rw [translatedPathAction]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro R _
  simp only [physicalBareKernel, physicalVertexWeight, if_neg h,
    zero_mul, Complex.ofReal_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_initial_return_sum_eq_free  {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (starts : Finset ℤ) (r b : ℕ)
    (hbound : ∀ j < r + 1, physicalOperatorStepBound P J ell patterns C (k j) ≤ b)
    (n : ℤ) (hn : n ∈ starts) :
    (∑ L : PhysicalMarksAt P J ell n,
      finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts ((r + 1) * b)))
        (fun j a b => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
          physicalPatternKernel V (C i) q (ζ j i) (k j i) (K j i) s t) a b)
        (fun a => if a.1 = n then 1 else 0) (r + 1) ⟨n, L⟩) =
      ∑ L : PhysicalMarkLists P J ell, physicalBareFreeAction V patterns C q ζ k K
        (fun m _ => if m = n then 1 else 0) (r + 1) n L := by
  calc
    _ = ∑ L : PhysicalMarksAt P J ell n, physicalBareFreeAction V patterns C q ζ k K
        (fun m _ => if m = n then 1 else 0) (r + 1) n L.val := by
      apply sum_congr rfl
      intro L _
      exact physical_reachable_action_eq_free V patterns C hq ζ k K starts
        (fun m _ => if m = n then 1 else 0) (r + 1) b hbound ⟨n, L⟩ hn
    _ = _ := by
      apply physical_marks_sum_all P J ell n
      intro L h
      exact physical_free_action_zero_of_invalid V patterns C q ζ k K _ r n L h
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFiniteReturnScalar {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℂ :=
  physicalBareReturnScalar V patterns C ζ k K (finitePathLabels p) (finitePathMarks L p) (r + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFiniteVertexProduct {G I : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) (n : ℤ) : ℝ :=
  ∏ j ∈ range (r + 2), physicalVertexWeight (finitePathMarks L p j)
    (physicalEndpointSchedule q (r + 1) j)
    (n + physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (r + 1) j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_return_factor_sum {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (r : ℕ) (n : ℤ) (L : PhysicalMarkLists P J ell) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    physicalBareFreeAction V patterns C q ζ k K
      (fun m _ => if m = n then 1 else 0) (r + 1) n L =
      ∑ p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        physicalFiniteReturnScalar V patterns C ζ k K r L p *
          (physicalFiniteVertexProduct C q k r L p n : ℂ) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  rw [← physical_free_path_expansion]
  apply sum_congr rfl
  intro p _
  exact physical_return_finite_path_factor V patterns C hq ζ k K r L p n
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_average_finite_sum {A X : Type*} (roots : Finset X) (terms : Finset A)
    (c : A → ℂ) (w : A → X → ℝ) (denominator : ℝ) :
    ((∑ n ∈ roots, ∑ a ∈ terms, c a * (w a n : ℂ)) / (denominator : ℂ)) =
      ∑ a ∈ terms, c a * (((∑ n ∈ roots, w a n) / denominator : ℝ) : ℂ) := by
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro a _
  simp only [Complex.ofReal_div, Complex.ofReal_sum]
  rw [← mul_sum, mul_div_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMoment {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (starts : Finset ℤ) (r b : ℕ) : ℂ :=
  (physicalStateMass V J ell : ℂ) *
    (∑ n ∈ starts, ∑ L : PhysicalMarksAt P J ell n,
      finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts ((r + 1) * b)))
        (fun j a b => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
          physicalPatternKernel V (C i) q (ζ j i) (k j i) (K j i) s t) a b)
        (fun a => if a.1 = n then 1 else 0) (r + 1) ⟨n, L⟩) / (starts.card : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_moment_as_vertex_averages {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (starts : Finset ℤ) (r b : ℕ)
    (hbound : ∀ j < r + 1, physicalOperatorStepBound P J ell patterns C (k j) ≤ b) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    physicalRootMoment V patterns C q ζ k K starts r b =
      (physicalStateMass V J ell : ℂ) *
        ∑ L : PhysicalMarkLists P J ell,
          ∑ p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
            physicalFiniteReturnScalar V patterns C ζ k K r L p *
              (((∑ n ∈ starts, physicalFiniteVertexProduct C q k r L p n) /
                (starts.card : ℝ) : ℝ) : ℂ) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  unfold physicalRootMoment
  rw [mul_div_assoc]
  congr 1
  have he : (∑ n ∈ starts, ∑ L : PhysicalMarksAt P J ell n,
      finiteCutoffAction (physicalCutoff P J ell (reachablePositions starts ((r + 1) * b)))
        (fun j a b => physicalSymmetricKernel (fun s t => ∑ i ∈ patterns,
          physicalPatternKernel V (C i) q (ζ j i) (k j i) (K j i) s t) a b)
        (fun a => if a.1 = n then 1 else 0) (r + 1) ⟨n, L⟩) =
      ∑ n ∈ starts, ∑ L : PhysicalMarkLists P J ell,
        ∑ p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
          physicalFiniteReturnScalar V patterns C ζ k K r L p *
            (physicalFiniteVertexProduct C q k r L p n : ℂ) := by
    apply sum_congr rfl
    intro n hn
    rw [physical_initial_return_sum_eq_free V patterns C hq ζ k K starts r b hbound n hn]
    apply sum_congr rfl
    intro L _
    exact physical_free_return_factor_sum V patterns C hq ζ k K r n L
  rw [he, sum_comm, sum_div]
  apply sum_congr rfl
  intro L _
  exact complex_average_finite_sum starts univ (physicalFiniteReturnScalar V patterns C ζ k K r L)
    (physicalFiniteVertexProduct C q k r L) (starts.card : ℝ)
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFiniteVertexExpectation {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℝ :=
  poolPathResidueExpectation (fun v : PhysicalPrime P => v.2.val) univ (range (r + 2))
    (fun v => (range (r + 2)).filter (fun j => v ∈ physicalMarkedPrimes (finitePathMarks L p j)))
    (fun v j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
      (r + 1) j : ZMod v.2.val))
    (fun j => 1 - physicalEndpointSchedule q (r + 1) j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootResidueModel {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (r : ℕ) : ℂ := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  exact (physicalStateMass V J ell : ℂ) *
    ∑ L : PhysicalMarkLists P J ell,
      ∑ p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        physicalFiniteReturnScalar V patterns C ζ k K r L p *
          (physicalFiniteVertexExpectation C q k r L p : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_double_path_error_bound {A B : Type*} [Fintype A] [Fintype B]
    (c : A → B → ℂ) (actual expected : A → B → ℝ) (ε : ℝ)
    (h : ∀ a b, |actual a b - expected a b| ≤ ε * expected a b) :
    ‖(∑ a, ∑ b, c a b * (actual a b : ℂ)) - ∑ a, ∑ b, c a b * (expected a b : ℂ)‖ ≤
      ε * ∑ a, ∑ b, ‖c a b‖ * expected a b := by
  simpa only [Fintype.sum_prod_type] using complex_path_error_bound (univ : Finset (A × B))
    (fun p => c p.1 p.2) (fun p => actual p.1 p.2) (fun p => expected p.1 p.2) ε
    (fun p _ => h p.1 p.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_replacement_error {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (starts : Finset ℤ) (r b : ℕ)
    (hbound : ∀ j < r + 1, physicalOperatorStepBound P J ell patterns C (k j) ≤ b) (ε : ℝ)
    (herror : ∀ (L : PhysicalMarkLists P J ell)
      (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell),
      |(∑ n ∈ starts, physicalFiniteVertexProduct C q k r L p n) / (starts.card : ℝ) -
        physicalFiniteVertexExpectation C q k r L p| ≤ ε * physicalFiniteVertexExpectation C q k r L p) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    ‖physicalRootMoment V patterns C q ζ k K starts r b -
      physicalRootResidueModel V patterns C q ζ k K r‖ ≤
      ε * (physicalStateMass V J ell *
        ∑ L : PhysicalMarkLists P J ell,
          ∑ p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
            ‖physicalFiniteReturnScalar V patterns C ζ k K r L p‖ *
              physicalFiniteVertexExpectation C q k r L p) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  rw [physical_root_moment_as_vertex_averages V patterns C hq ζ k K starts r b hbound]
  unfold physicalRootResidueModel
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (physical_state_mass_pos V hV J ell).le]
  have h := complex_double_path_error_bound (physicalFiniteReturnScalar V patterns C ζ k K r)
    (fun L p => (∑ n ∈ starts, physicalFiniteVertexProduct C q k r L p n) / (starts.card : ℝ))
    (physicalFiniteVertexExpectation C q k r) ε herror
  exact (mul_le_mul_of_nonneg_left h (physical_state_mass_pos V hV J ell).le).trans_eq (by ring)
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_finite_vertex_replacement {a c d C V E γ : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (had : a + d < 1)
    (hC : 0 < C) (hV : 0 < V) (hE : 0 ≤ E) (hγ : 0 < γ) (J ell : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (I : Type) (patterns : Finset I) (pattern : I → G → Finset (Fin J))
      (k : ℕ → I → ℤ) (r : ℕ), r + 1 = 2 * Nat.ceil (T^a) →
      ∀ (L : PhysicalMarkLists P J ell)
        (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns pattern × PhysicalMarkLists P J ell)
        (q : ℝ) (N : ℕ) (z : ℤ),
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      (Fintype.card G : ℝ) ≤ C * Real.log T →
      (∀ g, (∑ p ∈ P g, 1 / (p : ℝ)) ≤ V) →
      (∀ g p, p ∈ P g → Real.exp (T^c) ≤ (p : ℝ)) →
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (T^d)) →
      0 ≤ q → q ≤ 1 → 0 < N → γ * T ≤ Real.log (N : ℝ) →
      |(∑ n ∈ Ico z (z + N), physicalFiniteVertexProduct pattern q k r L p n) / (N : ℝ) -
        physicalFiniteVertexExpectation pattern q k r L p| ≤
        Real.exp (-E * (r + 1) * Real.log T) * physicalFiniteVertexExpectation pattern q k r L p := by
  filter_upwards [eventually_physical_vertex_replacement ha hc hd had hC hV hE hγ J ell] with T hT
  intro G _ _ P _ I patterns pattern k r hlen L p q N z hdis hprime hs hH hmin hmax hq0 hq1 hN hNb
  have hh := hT G P (finitePathMarks L p)
    (physicalBareOffset pattern k (finitePathLabels p) (finitePathMarks L p) (r + 1))
    (physicalEndpointSchedule q (r + 1)) N z
  dsimp only at hh
  rw [← hlen] at hh
  simpa only [physicalFiniteVertexProduct, physicalFiniteVertexExpectation, Nat.cast_add, Nat.cast_one] using
    hh hdis hprime hs hH hmin hmax
      (fun j _ => physical_endpoint_schedule_unit hq0 hq1 (r + 1) j) hN hNb
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_not_dvd_int_of_natAbs_lt {p : ℕ} {k : ℤ}
    (hkpos : 0 < k.natAbs) (hklt : k.natAbs < p) : ¬ (p : ℤ) ∣ k := by
  intro h
  exact (not_le_of_gt hklt) (Nat.le_of_dvd hkpos (Int.natCast_dvd.mp h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_prime_dvd_dilation_of_dvd_endpoints {p D : ℕ} {n k : ℤ}
    (hp : Nat.Prime p) (hk : ¬ (p : ℤ) ∣ k)
    (hn : (p : ℤ) ∣ n) (htarget : (p : ℤ) ∣ n + k * (D : ℤ)) : p ∣ D := by
  have hproduct : (p : ℤ) ∣ k * (D : ℤ) := by
    simpa only [add_sub_cancel_left] using dvd_sub htarget hn
  exact Int.natCast_dvd_natCast.mp
    (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hproduct).resolve_left hk)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (aux : PhysicalAuxLabels P C)
  (k : ℤ)
  {x y : PhysicalState P J ell}
  (hadm : physicalAdmissible C aux k x y)
include G sharedInstance1 P J ell C aux k x y hadm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_common_mark_dvd_D_of_prime
    (g h : G) (s t : PhysicalSlots J ell)
    (heq : (x.2.val g s).val = (y.2.val h t).val)
    (hp : Nat.Prime (x.2.val g s).val)
    (hk : ¬ ((x.2.val g s).val : ℤ) ∣ k) :
    (x.2.val g s).val ∣ physicalD C x.2.val aux := by
  apply nat_prime_dvd_dilation_of_dvd_endpoints hp hk (x.2.property g s)
  rw [← hadm.2.2.2, heq]
  exact y.2.property h t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_common_mark_dvd_D
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (g h : G) (s t : PhysicalSlots J ell)
    (heq : (x.2.val g s).val = (y.2.val h t).val)
    (hk : ¬ ((x.2.val g s).val : ℤ) ∣ k) :
    (x.2.val g s).val ∣ physicalD C x.2.val aux :=
  physical_common_mark_dvd_D_of_prime C aux k hadm g h s t heq
    (hP g _ (x.2.val g s).property) hk
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mem_shared_slots_iff {J ell : ℕ} (C : Finset (Fin J))
    (s : PhysicalSlots J ell) :
    s ∈ physicalSharedSlots C ↔ ∃ j : Fin J, j ∉ C ∧ s = Sum.inl j := by
  simp only [physicalSharedSlots, mem_map, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, he.symm⟩
  · rintro ⟨j, hj, he⟩
    exact ⟨j, hj, he.symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_dvd_D_iff {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ physicalD C labels aux ↔
      (∃ g j, j ∉ C g ∧ p = (labels g (Sum.inl j)).val) ∨
      (∃ (g : G) (j : C g), p = (aux g j).val) := by
  classical
  constructor
  · intro hd
    obtain ⟨g, _, hg⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    rcases hp.dvd_mul.mp hg with hs | ha
    · obtain ⟨j, hj, hjp⟩ := (hp.prime.dvd_finsetProd_iff _).mp hs
      exact Or.inl ⟨g, j, (mem_sdiff.mp hj).2,
        ((Nat.dvd_prime (hP g _ (labels g (Sum.inl j)).property)).mp hjp).resolve_left
          hp.ne_one⟩
    · obtain ⟨j, _, hjp⟩ := (hp.prime.dvd_finsetProd_iff _).mp ha
      exact Or.inr ⟨g, j,
        ((Nat.dvd_prime (hP g _ (aux g j).property)).mp hjp).resolve_left hp.ne_one⟩
  · rintro (⟨g, j, hj, rfl⟩ | ⟨g, j, rfl⟩)
    · exact physical_shared_label_dvd_D C labels aux g j hj
    · apply dvd_trans _ (dvd_prod_of_mem (fun g => physicalGroupD C labels aux g) (mem_univ g))
      exact dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun j : C g => (aux g j).val) (mem_univ j)) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_value_eq_group {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (src tgt : PhysicalMarkLists P J ell)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    {g h : G} {s t : PhysicalSlots J ell}
    (he : (src g s).val = (tgt h t).val) : g = h := by
  by_contra hne
  apply disjoint_left.mp (hdis hne) (src g s).property
  rw [he]
  exact (tgt h t).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_dvd_D_iff_shared {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (havoid : physicalAuxAvoids C aux labels) (g : G) (s : PhysicalSlots J ell) :
    (labels g s).val ∣ physicalD C labels aux ↔ s ∈ physicalSharedSlots (C g) := by
  classical
  rw [physical_mem_shared_slots_iff]
  constructor
  · intro hd
    rcases (physical_prime_dvd_D_iff C labels aux hP
      (hP g _ (labels g s).property)).mp hd with ⟨h, j, hj, he⟩ | ⟨h, j, he⟩
    · have hgh : g = h := physical_mark_value_eq_group labels labels hdis he
      subst h
      exact ⟨j, hj, (labels g).injective (Subtype.ext he)⟩
    · exact False.elim (((physical_aux_avoids_global_iff C aux labels hdis).mp havoid)
        h j g s he.symm)
  · rintro ⟨j, hj, rfl⟩
    exact physical_shared_label_dvd_D C labels aux g j hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_common_mark_shared {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) {x y : PhysicalState P J ell}
    (hadm : physicalAdmissible C aux k x y)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g h : G) (s t : PhysicalSlots J ell)
    (he : (x.2.val g s).val = (y.2.val h t).val)
    (hk : ¬ ((x.2.val g s).val : ℤ) ∣ k) :
    g = h ∧ s = t ∧ s ∈ physicalSharedSlots (C g) := by
  have hd := physical_common_mark_dvd_D C aux k hadm hP g h s t he hk
  have hs := (physical_mark_dvd_D_iff_shared C x.2.val aux hP hdis hadm.2.1 g s).mp hd
  have hgh : g = h := physical_mark_value_eq_group x.2.val y.2.val hdis he
  subst h
  obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
  have hcopy := hadm.1 g j hj
  have hst : Sum.inl j = t := (y.2.val g).injective (by rw [← hcopy]; exact Subtype.ext he)
  exact ⟨rfl, hst, hs⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_mark_not_dvd_D {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (havoid : physicalAuxAvoids C aux labels) (g : G) (s : PhysicalSlots J ell)
    (hs : s ∈ physicalUnsharedSlots (C g)) :
    ¬ (labels g s).val ∣ physicalD C labels aux := by
  intro hd
  exact (mem_compl.mp hs)
    ((physical_mark_dvd_D_iff_shared C labels aux hP hdis havoid g s).mp hd)
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSharedPrimes {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) : Finset (PhysicalPrime P) :=
  (univ.filter (fun a : Σ _g : G, PhysicalSlots J ell =>
    a.2 ∈ physicalSharedSlots (C a.1))).map (physicalMarkInjection labels)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_shared_primes {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (p : PhysicalPrime P) :
    p ∈ physicalSharedPrimes C labels ↔
      ∃ s, s ∈ physicalSharedSlots (C p.1) ∧ (labels p.1 s).val = p.2.val := by
  rcases p with ⟨g, p⟩
  constructor
  · intro hp
    obtain ⟨⟨h, s⟩, hs, he⟩ := mem_map.mp hp
    change (⟨h, labels h s⟩ : PhysicalPrime P) = ⟨g, p⟩ at he
    have hg : h = g := congrArg Sigma.fst he
    cases hg
    exact ⟨s, (mem_filter.mp hs).2,
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩
  · rintro ⟨s, hs, he⟩
    apply mem_map.mpr
    refine ⟨⟨g, s⟩, mem_filter.mpr ⟨mem_univ _, hs⟩, ?_⟩
    change (⟨g, labels g s⟩ : PhysicalPrime P) = ⟨g, p⟩
    exact congrArg (Sigma.mk g) (Subtype.ext he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_primes_subset_marked {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) :
    physicalSharedPrimes C labels ⊆ physicalMarkedPrimes labels := by
  intro p hp
  obtain ⟨s, _, he⟩ := (mem_physical_shared_primes C labels p).mp hp
  rw [mem_physical_marked_primes, mem_physical_group_marks]
  exact ⟨s, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_primes_eq_of_compatible {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    {src tgt : PhysicalMarkLists P J ell}
    (hshared : physicalSharedCompatible C src tgt) :
    physicalSharedPrimes C src = physicalSharedPrimes C tgt := by
  have forward : ∀ (a b : PhysicalMarkLists P J ell),
      physicalSharedCompatible C a b →
      physicalSharedPrimes C a ⊆ physicalSharedPrimes C b := by
    intro a b hab p hp
    obtain ⟨s, hs, he⟩ := (mem_physical_shared_primes C a p).mp hp
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C p.1) s).mp hs
    apply (mem_physical_shared_primes C b p).mpr
    exact ⟨Sum.inl j, hs, (congrArg Subtype.val (hab p.1 j hj)).symm.trans he⟩
  exact Subset.antisymm (forward src tgt hshared)
    (forward tgt src (physical_shared_compatible_symm C hshared))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupSharedPrimes {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (g : G) : Finset ℕ :=
  (physicalSharedSlots (C g)).map (physicalGroupMarkEmbedding labels g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_physical_group_shared_primes {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (g : G) (p : ℕ) :
    p ∈ physicalGroupSharedPrimes C labels g ↔
      ∃ s, s ∈ physicalSharedSlots (C g) ∧ (labels g s).val = p := by
  simp only [physicalGroupSharedPrimes, mem_map]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_shared_primes_card {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (labels : PhysicalMarkLists P J ell) (g : G) :
    (physicalGroupSharedPrimes C labels g).card = J - (C g).card := by
  simp only [physicalGroupSharedPrimes, card_map, physical_shared_slots_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_inter_eq_shared {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) {x y : PhysicalState P J ell}
    (hadm : physicalAdmissible C aux k x y)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
    (hk : ∀ s, ¬ ((x.2.val g s).val : ℤ) ∣ k) :
    physicalGroupMarks x.2.val g ∩ physicalGroupMarks y.2.val g =
      physicalGroupSharedPrimes C x.2.val g := by
  ext p
  rw [mem_inter, mem_physical_group_marks, mem_physical_group_marks,
    mem_physical_group_shared_primes]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hcommon := physical_common_mark_shared C aux k hadm hP hdis
      g g s t (hs.trans ht.symm) (hk s)
    exact ⟨s, hcommon.2.2, hs⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
    exact ⟨⟨Sum.inl j, he⟩,
      ⟨Sum.inl j, (congrArg Subtype.val (hadm.1 g j hj)).symm.trans he⟩⟩
end
end Bounty
end
