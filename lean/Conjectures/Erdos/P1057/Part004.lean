import Conjectures.Erdos.P1057.Part003

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_new_marks_card {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) {x y : PhysicalState P J ell}
    (hadm : physicalAdmissible C aux k x y)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
    (hk : ∀ s, ¬ ((x.2.val g s).val : ℤ) ∣ k) :
    (physicalGroupMarks y.2.val g \ physicalGroupMarks x.2.val g).card =
      ell + (C g).card := by
  rw [card_sdiff, physical_group_marks_inter_eq_shared C aux k hadm hP hdis g hk,
    physical_group_marks_card, physical_group_shared_primes_card]
  have hc : (C g).card ≤ J := by
    simpa only [Fintype.card_fin] using card_le_univ (C g)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_marks_permute {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ}
    (σ : PhysicalPermutations G J ell) (labels : PhysicalMarkLists P J ell) (g : G) :
    physicalGroupMarks (physicalPermuteLabels σ labels) g = physicalGroupMarks labels g := by
  ext p
  rw [mem_physical_group_marks, mem_physical_group_marks]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨σ g s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨(σ g).symm s, ?_⟩
    simpa only [physicalPermuteLabels, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using hs
end
section
open Finset
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (aux : PhysicalAuxLabels P C)
  (k : ℤ)
  (L R : PhysicalMarkLists P J ell)
  (hlist : physicalListAdmissible C aux L R)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
include G sharedInstance1 P J ell C aux k L R hlist hP hdis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_common_mark_shared
    (g : G) (s t : PhysicalSlots J ell)
    (he : (L g s).val = (R g t).val)
    (hstep : ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (hk : ¬ ((L g s).val : ℤ) ∣ k) :
    s = t ∧ s ∈ physicalSharedSlots (C g) := by
  have hp := hP g _ (L g s).property
  have hd : (L g s).val ∣ physicalD C L aux :=
    Int.natCast_dvd_natCast.mp
      (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hstep).resolve_left hk)
  have hs := (physical_mark_dvd_D_iff_shared C L aux hP hdis hlist.2.1 g s).mp hd
  obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
  have hcopy := hlist.1 g j hj
  have hst : Sum.inl j = t := (R g).injective (by
    rw [← hcopy]
    exact Subtype.ext he)
  exact ⟨hst, hs⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_group_marks_inter_eq_shared
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k) :
    physicalGroupMarks L g ∩ physicalGroupMarks R g = physicalGroupSharedPrimes C L g := by
  ext p
  rw [mem_inter, mem_physical_group_marks, mem_physical_group_marks,
    mem_physical_group_shared_primes]
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have he := hs.trans ht.symm
    exact ⟨s, (physical_bare_common_mark_shared C aux k L R hlist hP hdis
      g s t he (hcompat g s t he) (hk s)).2, hs⟩
  · rintro ⟨s, hs, he⟩
    obtain ⟨j, hj, rfl⟩ := (physical_mem_shared_slots_iff (C g) s).mp hs
    exact ⟨⟨Sum.inl j, he⟩,
      ⟨Sum.inl j, (congrArg Subtype.val (hlist.1 g j hj)).symm.trans he⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_group_new_marks_card
    (hcompat : ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ))
    (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k) :
    (physicalGroupMarks R g \ physicalGroupMarks L g).card = ell + (C g).card := by
  rw [card_sdiff,
    physical_bare_group_marks_inter_eq_shared C aux k L R hlist hP hdis hcompat g hk,
    physical_group_marks_card, physical_group_shared_primes_card]
  have hc : (C g).card ≤ J := by
    simpa only [Fintype.card_fin] using card_le_univ (C g)
  omega
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_common_mark_step_dvd_of_residues {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L R : PhysicalMarkLists P J ell)
    (ρ : ∀ p : PhysicalPrime P, ZMod p.2.val) (a step : ℤ)
    (hL : ∀ p ∈ physicalMarkedPrimes L, ρ p = -(a : ZMod p.2.val))
    (hR : ∀ p ∈ physicalMarkedPrimes R, ρ p = -((a + step : ℤ) : ZMod p.2.val))
    (g : G) (s t : PhysicalSlots J ell) (he : (L g s).val = (R g t).val) :
    ((L g s).val : ℤ) ∣ step := by
  let p : PhysicalPrime P := ⟨g, L g s⟩
  have hpL : p ∈ physicalMarkedPrimes L := by
    rw [mem_physical_marked_primes, mem_physical_group_marks]
    exact ⟨s, rfl⟩
  have hpR : p ∈ physicalMarkedPrimes R := by
    rw [mem_physical_marked_primes, mem_physical_group_marks]
    exact ⟨t, he.symm⟩
  have hcast : (a : ZMod p.2.val) = ((a + step : ℤ) : ZMod p.2.val) :=
    neg_injective ((hL p hpL).symm.trans (hR p hpR))
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a (a + step) p.2.val).mp hcast
  simpa only [add_sub_cancel_left] using hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_step_compatibility_of_residues {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (aux : PhysicalAuxLabels P C) (k : ℤ) (L R : PhysicalMarkLists P J ell)
    (ρ : ∀ p : PhysicalPrime P, ZMod p.2.val) (a : ℤ)
    (hL : ∀ p ∈ physicalMarkedPrimes L, ρ p = -(a : ZMod p.2.val))
    (hR : ∀ p ∈ physicalMarkedPrimes R,
      ρ p = -((a + k * (physicalD C L aux : ℤ) : ℤ) : ZMod p.2.val)) :
    ∀ g s t, (L g s).val = (R g t).val →
      ((L g s).val : ℤ) ∣ k * (physicalD C L aux : ℤ) :=
  physical_common_mark_step_dvd_of_residues L R ρ a
    (k * (physicalD C L aux : ℤ)) hL hR
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def activeRunCount {α : Type*} [DecidableEq α]
    (A : ℕ → Finset α) (edges : ℕ) (p : α) : ℕ :=
  (if p ∈ A 0 then 1 else 0) +
    ∑ j ∈ range edges, if p ∈ A (j + 1) \ A j then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_mem_indicator_of_subset {α : Type*} [DecidableEq α]
    (pool s : Finset α) (hs : s ⊆ pool) :
    (∑ p ∈ pool, if p ∈ s then (1 : ℕ) else 0) = s.card := by
  rw [← sum_filter]
  have he : pool.filter (fun p => p ∈ s) = s := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  simp only [he, sum_const, smul_eq_mul, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_activeRunCount {α : Type*} [DecidableEq α]
    (pool : Finset α) (A : ℕ → Finset α) (edges : ℕ)
    (hA : ∀ j ≤ edges, A j ⊆ pool) :
    (∑ p ∈ pool, activeRunCount A edges p) =
      (A 0).card + ∑ j ∈ range edges, (A (j + 1) \ A j).card := by
  simp only [activeRunCount, sum_add_distrib]
  rw [sum_mem_indicator_of_subset pool (A 0) (hA 0 (Nat.zero_le edges)), sum_comm]
  congr 1
  apply sum_congr rfl
  intro j hj
  apply sum_mem_indicator_of_subset
  exact subset_trans sdiff_subset (hA (j + 1) (by simpa using mem_range.mp hj))
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_path_mass_grouped {G : Type*} [Fintype G] {J : ℕ}
    (V : G → ℝ) (C : ℕ → G → Finset (Fin J)) (ell edges : ℕ) :
    physicalStateMass V J ell *
      (∏ j ∈ range edges, physicalCompletionMass V (C j) ell) =
    ∏ g, (1 / V g) ^ ((J + ell) + ∑ j ∈ range edges, (ell + (C j g).card)) := by
  unfold physicalStateMass physicalCompletionMass
  simp only [one_div, ← inv_pow]
  rw [prod_comm (s := range edges) (t := univ), ← prod_mul_distrib]
  apply prod_congr rfl
  intro g hg
  rw [prod_pow_eq_pow_sum, ← pow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_run_count {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ}
    (L : ℕ → PhysicalMarkLists P J ell) (C : ℕ → G → Finset (Fin J))
    (edges : ℕ) (g : G)
    (hnew : ∀ j < edges,
      (physicalGroupMarks (L (j + 1)) g \ physicalGroupMarks (L j) g).card =
        ell + (C j g).card) :
    (∑ p ∈ P g, activeRunCount (fun j => physicalGroupMarks (L j) g) edges p) =
      (J + ell) + ∑ j ∈ range edges, (ell + (C j g).card) := by
  rw [sum_activeRunCount (P g) _ edges
    (fun j _ => physical_group_marks_subset (L j) g), physical_group_marks_card]
  congr 1
  apply sum_congr rfl
  intro j hj
  exact hnew j (mem_range.mp hj)
end
section
open scoped BigOperators
open MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalReturnPhase (θ : ℝ) (h : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (h : ℂ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_zero (θ : ℝ) :
    physicalReturnPhase θ 0 = 1 := by
  simp [physicalReturnPhase]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_add (θ : ℝ) (h k : ℤ) :
    physicalReturnPhase θ (h + k) = physicalReturnPhase θ h * physicalReturnPhase θ k := by
  simp only [physicalReturnPhase, Int.cast_add, mul_add, Complex.exp_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_continuous (h : ℤ) :
    Continuous (fun θ : ℝ => physicalReturnPhase θ h) := by
  unfold physicalReturnPhase
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_intervalIntegrable (h : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => physicalReturnPhase θ h) volume a b :=
  (physicalReturnPhase_continuous h).intervalIntegrable a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_integral (h : ℤ) :
    (∫ θ : ℝ in (0 : ℝ)..1, physicalReturnPhase θ h) = if h = 0 then 1 else 0 := by
  by_cases hh : h = 0
  · subst h
    simp [physicalReturnPhase_zero]
  · have hc : (h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (by exact_mod_cast hh) Complex.two_pi_I_ne_zero
    have he : (fun θ : ℝ => physicalReturnPhase θ h) =
        (fun θ : ℝ => Complex.exp (((h : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * θ)) := by
      funext θ
      unfold physicalReturnPhase
      congr 1
      ring
    rw [he, integral_exp_mul_complex hc]
    simp [hh, Complex.exp_int_mul_two_pi_mul_I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physicalReturnPhase_finset_sum {E : Type*} (edges : Finset E)
    (offset : E → ℤ) (θ : ℝ) :
    physicalReturnPhase θ (∑ e ∈ edges, offset e) =
      ∏ e ∈ edges, physicalReturnPhase θ (offset e) := by
  classical
  induction edges using Finset.induction_on with
  | empty => simp [physicalReturnPhase_zero]
  | @insert e edges he ih => simp [Finset.sum_insert he, Finset.prod_insert he,
      physicalReturnPhase_add, ih]
end
section
open Finset Classical
open MeasureTheory
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  {patterns : Finset I}
  (C : I → G → Finset (Fin J))
  (k : ℕ → I → ℤ)
  (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
  (L : ℕ → PhysicalMarkLists P J ell)
  (edges j : ℕ)
include G I sharedInstance1 P J ell patterns C k a L edges j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_offset_eq_sum  :
    physicalBareOffset C k a L edges j =
      ∑ t ∈ range j, physicalBareStep C (k (edges - 1 - t)) (a t) (L t) := by
  induction j with
  | zero => simp [physicalBareOffset]
  | succ j ih => simp [physicalBareOffset, sum_range_succ, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_offset_phase_eq_prod  (θ : ℝ) :
    physicalReturnPhase θ (physicalBareOffset C k a L edges j) =
      ∏ t ∈ range j, physicalReturnPhase θ
        (physicalBareStep C (k (edges - 1 - t)) (a t) (L t)) := by
  rw [physical_bare_offset_eq_sum, physicalReturnPhase_finset_sum]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GhostFiniteState (R : Type*) := Option (Option R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostFiniteInitial {R : Type*} : GhostFiniteState R → ℝ
  | none => 1
  | some _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostFiniteKernel {R : Type*} [DecidableEq R]
    (hit : R) (η β : ℝ) : GhostFiniteState R → GhostFiniteState R → ℝ
  | none, none => 1
  | none, some _ => 0
  | some none, none => 0
  | some none, some none => 1
  | some none, some (some r) => if r = hit then -η else 0
  | some (some r), none => if r = hit then -β * η else 0
  | some (some _), some none => 0
  | some (some r), some (some s) =>
      if s = r then 1 - η * (if r = hit then 1 else 0) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostFiniteVector {R : Type*} (s : GhostLifespanState R) : GhostFiniteState R → ℝ
  | none => 1
  | some none => s.completed
  | some (some r) => s.pending r
end
section
open Finset
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_retrieval_factorial {j a : ℕ} (ha : a ≤ j) :
    (j.descFactorial a : ℝ) / j.factorial = 1 / ((j-a).factorial : ℝ) := by
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hja : ((j-a).factorial : ℝ) ≠ 0 := by positivity
  have hfac : ((j-a).factorial : ℝ) * (j.descFactorial a : ℝ) = j.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial ha
  field_simp
  nlinarith [hfac]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_retrieval_reversal (u a b : ℕ) :
    ((u+a).descFactorial a : ℝ) / (u+a).factorial =
      ((u+b).descFactorial b : ℝ) / (u+b).factorial := by
  rw [ordered_retrieval_factorial (by omega), ordered_retrieval_factorial (by omega)]
  simp
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_tensor {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] {R : Type*} [CommSemiring R]
    (K : ℕ → (i : I) → X i → X i → R) (f : (i : I) → X i → R)
    (n : ℕ) (x : (i : I) → X i) :
    finitePathAction (fun j x y => ∏ i, K j i (x i) (y i))
        (fun x => ∏ i, f i (x i)) n x =
      ∏ i, finitePathAction (fun j => K j i) (f i) n (x i) := by
  classical
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [finitePathAction, ih]
    simp_rw [← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i y =>
      K n i (x i) y * finitePathAction (fun j => K j i) (f i) n y)).symm
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure ActiveGhostState (R : Type*) where
  unborn : ℝ
  pending : R → ℝ
  completed : ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeGhostStep {R : Type*} [DecidableEq R]
    (active : Bool) (hit : R) (η β : ℝ) (s : ActiveGhostState R) :
    ActiveGhostState R :=
  if active then
    { unborn := 0
      pending := fun r => if r = hit then s.pending r + β * s.unborn else 0
      completed := s.pending hit + β * s.unborn }
  else
    { unborn := s.unborn
      pending := fun r => s.pending r * (1 - η * (if r = hit then 1 else 0)) -
        β * s.unborn * η * (if r = hit then 1 else 0)
      completed := s.completed - η * s.pending hit }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeGhostRun {R : Type*} [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) : ℕ → ActiveGhostState R
  | 0 => ⟨1, fun _ => 0, 0⟩
  | n + 1 => activeGhostStep (a n) (h n) (η n) β (activeGhostRun a h η β n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeGhostLocalFactor {R : Type*} [DecidableEq R]
    (active : Bool) (hit : R) (η : ℝ) (r : R) : ℝ :=
  if active then (if r = hit then 1 else 0)
  else 1 - η * (if r = hit then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeGhost_pending {R : Type*} [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (r : R) :
    (activeGhostRun a h η β n).pending r =
      β * ((∏ i ∈ range n, activeGhostLocalFactor (a i) (h i) (η i) r) -
        (activeGhostRun a h η β n).unborn) := by
  induction n with
  | zero => simp [activeGhostRun]
  | succ n ih =>
    cases ha : a n <;>
      simp only [activeGhostRun, activeGhostStep, activeGhostLocalFactor,
        ha, Bool.false_eq_true, ↓reduceIte, prod_range_succ] <;>
      rw [ih] <;> simp only [activeGhostLocalFactor] <;> split <;> simp_all <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeGhost_completed_balance {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    (activeGhostRun a h η β n).completed =
      (∑ r : R, (activeGhostRun a h η β n).pending r) +
        β * (activeGhostRun a h η β n).unborn * ∑ i ∈ range n, η i := by
  induction n with
  | zero => simp [activeGhostRun]
  | succ n ih =>
    cases ha : a n
    · have hs : (∑ r : R, (activeGhostRun a h η β (n + 1)).pending r) =
          (∑ r : R, (activeGhostRun a h η β n).pending r) -
            η n * (activeGhostRun a h η β n).pending (h n) -
            β * (activeGhostRun a h η β n).unborn * η n := by
        simp only [activeGhostRun, activeGhostStep, ha, Bool.false_eq_true,
          ↓reduceIte, mul_sub, mul_one, sum_sub_distrib]
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
        ring
      rw [hs]
      simp only [activeGhostRun, activeGhostStep, ha, Bool.false_eq_true,
        ↓reduceIte, sum_range_succ]
      rw [ih]
      ring
    · simp [activeGhostRun, activeGhostStep, ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeGhost_product_eq_weight {R : Type*} [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (n : ℕ) (r : R) :
    (∏ i ∈ range n, activeGhostLocalFactor (a i) (h i) (η i) r) =
      activeResidueWeight (range n) ((range n).filter (fun i => a i = true)) h η r := by
  classical
  have hs : range n \ (range n).filter (fun i => a i = true) =
      (range n).filter (fun i => ¬ a i = true) := by
    ext i
    simp only [mem_sdiff, mem_filter]
    tauto
  rw [activeResidueWeight, hs]
  rw [← prod_filter_mul_prod_filter_not (range n) (fun i => a i = true)
    (fun i => activeGhostLocalFactor (a i) (h i) (η i) r)]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp only [mem_filter] at hi
    simp [activeGhostLocalFactor, hi.2]
  · apply prod_congr rfl
    intro i hi
    simp only [mem_filter] at hi
    simp [activeGhostLocalFactor, hi.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeGhost_completed_product {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    (activeGhostRun a h η β n).completed =
      β * ((∑ r : R, ∏ i ∈ range n, activeGhostLocalFactor (a i) (h i) (η i) r) -
        (Fintype.card R : ℝ) * (activeGhostRun a h η β n).unborn +
        (activeGhostRun a h η β n).unborn * ∑ i ∈ range n, η i) := by
  rw [activeGhost_completed_balance]
  simp_rw [activeGhost_pending]
  rw [← mul_sum, sum_sub_distrib]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeGhost_vacuum_identity {R : Type*} [Fintype R] [DecidableEq R]
    [Nonempty R] (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (hb : b = 1 - (∑ i ∈ range n, η i) / Fintype.card R) (hb0 : b ≠ 0) :
    (activeGhostRun a h η ((Fintype.card R : ℝ) * b)⁻¹ n).unborn +
      (activeGhostRun a h η ((Fintype.card R : ℝ) * b)⁻¹ n).completed =
      ((∑ r : R, ∏ i ∈ range n,
        activeGhostLocalFactor (a i) (h i) (η i) r) / Fintype.card R) / b := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have heq : b * Fintype.card R = Fintype.card R - ∑ i ∈ range n, η i := by
    rw [hb]
    field_simp
  have hcancel : 1 - ((Fintype.card R : ℝ) * b)⁻¹ * Fintype.card R +
      ((Fintype.card R : ℝ) * b)⁻¹ * (∑ i ∈ range n, η i) = 0 := by
    field_simp
    nlinarith [heq]
  rw [activeGhost_completed_product]
  calc
    _ = ((Fintype.card R : ℝ) * b)⁻¹ *
        (∑ r : R, ∏ i ∈ range n, activeGhostLocalFactor (a i) (h i) (η i) r) +
        (activeGhostRun a h η ((Fintype.card R : ℝ) * b)⁻¹ n).unborn *
        (1 - ((Fintype.card R : ℝ) * b)⁻¹ * Fintype.card R +
          ((Fintype.card R : ℝ) * b)⁻¹ * (∑ i ∈ range n, η i)) := by ring
    _ = _ := by rw [hcancel]; simp only [mul_zero, add_zero, div_eq_mul_inv, mul_inv_rev]; ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeGhostFiniteKernel {R : Type*} [DecidableEq R]
    (active : Bool) (hit : R) (η β : ℝ) : GhostFiniteState R → GhostFiniteState R → ℝ :=
  if active then fun x y => match x, y with
    | none, _ => 0
    | some none, none => β
    | some none, some none => 0
    | some none, some (some r) => if r = hit then 1 else 0
    | some (some r), none => if r = hit then β else 0
    | some (some _), some none => 0
    | some (some r), some (some s) => if r = hit ∧ s = r then 1 else 0
  else ghostFiniteKernel hit η β
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def activeGhostFiniteVector {R : Type*} (s : ActiveGhostState R) : GhostFiniteState R → ℝ
  | none => s.unborn
  | some none => s.completed
  | some (some r) => s.pending r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_ghost_finite_kernel_step {R : Type*} [Fintype R] [DecidableEq R]
    (active : Bool) (hit : R) (η β : ℝ) (s : ActiveGhostState R) (x : GhostFiniteState R) :
    (∑ y, activeGhostFiniteKernel active hit η β x y * activeGhostFiniteVector s y) =
      activeGhostFiniteVector (activeGhostStep active hit η β s) x := by
  cases active <;> rcases x with _ | (_ | r)
  · simp [activeGhostFiniteKernel, ghostFiniteKernel, activeGhostFiniteVector, activeGhostStep]
  · simp [activeGhostFiniteKernel, ghostFiniteKernel, activeGhostFiniteVector, activeGhostStep,
      sub_eq_add_neg, mul_comm]
  · simp [activeGhostFiniteKernel, ghostFiniteKernel, activeGhostFiniteVector, activeGhostStep]
    split <;> simp_all
    ring
  · simp [activeGhostFiniteKernel, activeGhostFiniteVector, activeGhostStep]
  · simp [activeGhostFiniteKernel, activeGhostFiniteVector, activeGhostStep, add_comm]
  · by_cases hr : r = hit
    · subst r
      simp [activeGhostFiniteKernel, activeGhostFiniteVector, activeGhostStep, add_comm]
    · simp [activeGhostFiniteKernel, activeGhostFiniteVector, activeGhostStep, hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_ghost_finite_action_eq_vector {R : Type*} [Fintype R] [DecidableEq R]
    (a : ℕ → Bool) (h : ℕ → R) (η : ℕ → ℝ) (β : ℝ) (n : ℕ) (x : GhostFiniteState R) :
    finitePathAction (fun j => activeGhostFiniteKernel (a j) (h j) (η j) β)
      ghostFiniteInitial n x = activeGhostFiniteVector (activeGhostRun a h η β n) x := by
  induction n generalizing x with
  | zero => rcases x with _ | (_ | r) <;> rfl
  | succ n ih =>
    simp only [finitePathAction, ih, activeGhostRun]
    exact active_ghost_finite_kernel_step (a n) (h n) (η n) β _ x
end
section
open Finset
end
section
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostMemoryShift {R : Type*} [AddGroup R] (t : R) :
    GhostFiniteState R ≃ GhostFiniteState R where
  toFun
    | none => none
    | some none => some none
    | some (some r) => some (some (r - t))
  invFun
    | none => none
    | some none => some none
    | some (some r) => some (some (r + t))
  left_inv := by intro x; rcases x with _ | (_ | r) <;> simp
  right_inv := by intro x; rcases x with _ | (_ | r) <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostMemoryShift_add {R : Type*} [AddGroup R] (t u : R)
    (x : GhostFiniteState R) :
    ghostMemoryShift (t + u) x = ghostMemoryShift t (ghostMemoryShift u x) := by
  rcases x with _ | (_ | r) <;> simp [ghostMemoryShift, sub_add_eq_sub_sub_swap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghostMemoryShift_symm {R : Type*} [AddGroup R] (t : R)
    (x : GhostFiniteState R) :
    (ghostMemoryShift t).symm x = ghostMemoryShift (-t) x := by
  rcases x with _ | (_ | r) <;> simp [ghostMemoryShift]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem independent_residues_integer_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) [∀ i, NeZero (m i)]
    (hc : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (r : ∀ i, ZMod (m i)) :
    ∃ n : ℤ, ∀ i, (n : ZMod (m i)) = r i := by
  obtain ⟨k, hk⟩ := (lifespan_crt_bijective m hc).surjective r
  refine ⟨(k.val : ℤ), ?_⟩
  intro i
  simpa only [Int.cast_natCast] using congrFun hk i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residues_integer_lift {G : Type*} [Fintype G]
    {P : G → Finset ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (r : ∀ p : PhysicalPrime P, ZMod p.2.val) :
    ∃ n : ℤ, ∀ p : PhysicalPrime P, (n : ZMod p.2.val) = r p := by
  classical
  let : ∀ p : PhysicalPrime P, NeZero p.2.val :=
    fun p => ⟨(hprime p.1 p.2.val p.2.property).ne_zero⟩
  exact independent_residues_integer_lift (fun p : PhysicalPrime P => p.2.val)
    (physical_prime_pool_coprime hP hprime) r
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalResidues {G : Type*} (P : G → Finset ℕ) :=
  ∀ p : PhysicalPrime P, ZMod p.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResiduesOfInt {G : Type*} (P : G → Finset ℕ) (n : ℤ) : PhysicalResidues P :=
  fun _ => n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalTranslateResidues {G : Type*} {P : G → Finset ℕ}
    (r : PhysicalResidues P) (d : ℤ) : PhysicalResidues P := fun p => r p + d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_translate_residues_int {G : Type*} (P : G → Finset ℕ) (n d : ℤ) :
    physicalTranslateResidues (physicalResiduesOfInt P n) d = physicalResiduesOfInt P (n + d) := by
  funext p
  exact (Int.cast_add n d).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_translate_residues_zero {G : Type*} {P : G → Finset ℕ}
    (r : PhysicalResidues P) : physicalTranslateResidues r 0 = r := by
  funext p
  simp [physicalTranslateResidues]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_translate_residues_add {G : Type*} {P : G → Finset ℕ}
    (r : PhysicalResidues P) (a b : ℤ) :
    physicalTranslateResidues (physicalTranslateResidues r a) b = physicalTranslateResidues r (a + b) := by
  funext p
  simp [physicalTranslateResidues, add_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueMarksValid {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) : Prop :=
  ∀ g s, r ⟨g, L g s⟩ = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalResidueMarksAt {G : Type*} (P : G → Finset ℕ) (J ell : ℕ)
    (r : PhysicalResidues P) := {L : PhysicalMarkLists P J ell // physicalResidueMarksValid r L}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_marks_int_iff {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (n : ℤ) (L : PhysicalMarkLists P J ell) :
    physicalResidueMarksValid (physicalResiduesOfInt P n) L ↔
      ∀ g s, ((L g s).val : ℤ) ∣ n := by
  simp only [physicalResidueMarksValid, physicalResiduesOfInt, ZMod.intCast_zmod_eq_zero_iff_dvd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueDivisorPool {G : Type*} (P : G → Finset ℕ)
    (g : G) (r : PhysicalResidues P) : Finset ℕ := by
  classical
  exact (P g).attach.filter (fun p => r ⟨g, p⟩ = 0) |>.image Subtype.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_divisor_pool_int {G : Type*} (P : G → Finset ℕ)
    (g : G) (n : ℤ) :
    physicalResidueDivisorPool P g (physicalResiduesOfInt P n) = physicalDivisorPool P g n := by
  classical
  ext p
  simp only [physicalResidueDivisorPool, mem_image, mem_filter, mem_attach,
    true_and, physicalResiduesOfInt, ZMod.intCast_zmod_eq_zero_iff_dvd, physicalDivisorPool]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.property, ha⟩
  · rintro ⟨hp, hd⟩
    exact ⟨⟨p, hp⟩, hd, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueOmega {G : Type*} (P : G → Finset ℕ)
    (g : G) (r : PhysicalResidues P) : ℕ := (physicalResidueDivisorPool P g r).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueVertexWeight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell)
    (q : ℝ) (r : PhysicalResidues P) : ℝ := by
  classical
  exact if physicalResidueMarksValid r L then
    ∏ g, q^(physicalResidueOmega P g r - (J + ell)) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_weight_int {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell)
    (q : ℝ) (n : ℤ) :
    physicalResidueVertexWeight L q (physicalResiduesOfInt P n) = physicalVertexWeight L q n := by
  simp only [physicalResidueVertexWeight, physical_residue_marks_int_iff, physicalResidueOmega,
    physical_residue_divisor_pool_int, physicalVertexWeight, physicalOmega]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalBareStepCoeff {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (n : ℤ) (L R : PhysicalMarkLists P J ell) : ℂ :=
  physicalBareLabeledScalar V patterns C ζ K a L R *
    ((physicalVertexWeight L (Real.sqrt q) n *
      physicalVertexWeight R (Real.sqrt q) (n + physicalBareStep C k a L) : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_labeled_norm_row_as_marks {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (x : PhysicalState P J ell)
    (positions : Finset ℤ) (hm : x.1 + physicalBareStep C k a x.2.val ∈ positions) :
    (∑ y ∈ physicalCutoff P J ell positions, ‖physicalLabeledCoeff V patterns C q ζ k K a x y‖) =
      ∑ R : PhysicalMarkLists P J ell, ‖physicalBareStepCoeff V patterns C q ζ k K a x.1 x.2.val R‖ := by
  let m := x.1 + physicalBareStep C k a x.2.val
  let F : PhysicalMarkLists P J ell → ℝ := fun R =>
    ‖physicalBareStepCoeff V patterns C q ζ k K a x.1 x.2.val R‖
  have he : ∀ y : PhysicalState P J ell,
      ‖physicalLabeledCoeff V patterns C q ζ k K a x y‖ =
        if y.1 = m then F y.2.val else 0 := by
    intro y
    rw [physical_labeled_vertex_factor V patterns C hq]
    change ‖(if y.1 = m then _ else _)‖ = _
    by_cases h : y.1 = m
    · simp only [h]
      rfl
    · simp only [if_neg h, norm_zero]
  simp only [he]
  rw [physical_cutoff_sum_at, if_pos hm]
  apply physical_marks_sum_all P J ell m F
  intro L h
  dsimp only [m] at h
  simp only [F, physicalBareStepCoeff, physicalVertexWeight, if_neg h,
    mul_zero, Complex.ofReal_zero, norm_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueStepCoeff {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (r : PhysicalResidues P)
    (L R : PhysicalMarkLists P J ell) : ℂ :=
  physicalBareLabeledScalar V patterns C ζ K a L R *
    ((physicalResidueVertexWeight L (Real.sqrt q) r *
      physicalResidueVertexWeight R (Real.sqrt q)
        (physicalTranslateResidues r (physicalBareStep C k a L)) : ℝ) : ℂ)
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
  (ζ : I → ℝ)
  (k : I → ℤ)
  (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (a : PhysicalEdgeLabels P J ell patterns C)
  (n : ℤ)
  (L R : PhysicalMarkLists P J ell)
include G I sharedInstance1 sharedInstance2 P J ell V patterns C q ζ k K a n L R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_step_coeff_int  :
    physicalResidueStepCoeff V patterns C q ζ k K a (physicalResiduesOfInt P n) L R =
      physicalBareStepCoeff V patterns C q ζ k K a n L R := by
  simp only [physicalResidueStepCoeff, physical_translate_residues_int,
    physical_residue_vertex_weight_int, physicalBareStepCoeff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_step_coeff_zero
    (h : ¬ ∀ g s, ((L g s).val : ℤ) ∣ n) :
    physicalBareStepCoeff V patterns C q ζ k K a n L R = 0 := by
  simp only [physicalBareStepCoeff, physicalVertexWeight, if_neg h,
    zero_mul, Complex.ofReal_zero, mul_zero]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_bare_step_row_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] (P : G → Finset ℕ)
      (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      ∀ (I : Type) (patterns : Finset I) (C : I → G → Finset (Fin J)) (B : I → ℝ),
      (∀ i ∈ patterns, ∀ g, (C i g).card ≤ m) → (∀ i ∈ patterns, 0 ≤ B i) →
      ∀ (ζ : I → ℝ) (k : I → ℤ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ),
        (∀ i ∈ patterns, ∀ L R aux, ‖K i L R aux‖ ≤ B i) →
        letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
        ∀ (n : ℤ) (L : PhysicalMarkLists P J ell),
        (∑ a : PhysicalEdgeLabels P J ell patterns C, ∑ R : PhysicalMarkLists P J ell,
          ‖physicalBareStepCoeff V patterns C q ζ k K a n L R‖) ≤
          (∑ i ∈ patterns, B i) * A^(Fintype.card G) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_absolute_operator_bounds hq0 hq1 hv ell m
  refine ⟨A, hA, ?_⟩
  intro G _ _ P J V hV hMass I patterns C B hC hB ζ k K hK
  classical
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro n L
  by_cases hL : ∀ g s, ((L g s).val : ℤ) ∣ n
  · let x : PhysicalState P J ell := ⟨n, L, hL⟩
    let positions := univ.image (fun a : PhysicalEdgeLabels P J ell patterns C =>
      n + physicalBareStep C k a L)
    have hm : ∀ a : PhysicalEdgeLabels P J ell patterns C,
        x.1 + physicalBareStep C k a x.2.val ∈ positions := by
      intro a
      exact mem_image.mpr ⟨a, mem_univ a, rfl⟩
    have he : (∑ a : PhysicalEdgeLabels P J ell patterns C, ∑ R : PhysicalMarkLists P J ell,
        ‖physicalBareStepCoeff V patterns C q ζ k K a n L R‖) =
        ∑ y ∈ physicalCutoff P J ell positions, physicalAbsoluteOperator V patterns C q ζ k K x y := by
      calc
        _ = ∑ a : PhysicalEdgeLabels P J ell patterns C,
            ∑ y ∈ physicalCutoff P J ell positions,
              ‖physicalLabeledCoeff V patterns C q ζ k K a x y‖ := by
          apply sum_congr rfl
          intro a _
          exact (physical_labeled_norm_row_as_marks V patterns C hq0 ζ k K a x positions (hm a)).symm
        _ = _ := by rw [sum_comm]; simp only [physical_labeled_coefficient_abs_sum]
    rw [he]
    exact (hbound G P J V hV hMass I patterns C ζ k K B hC hB hK x
      (physicalCutoff P J ell positions)).1
  · simp only [physical_bare_step_coeff_zero V patterns C q ζ k K _ n L _ hL,
      norm_zero, sum_const_zero]
    exact mul_nonneg (sum_nonneg hB) (pow_nonneg (zero_le_one.trans hA) _)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalBareResidueState {G : Type*} (P : G → Finset ℕ) (J ell : ℕ) :=
  PhysicalResidues P × PhysicalMarkLists P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueInitialMass {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (x : PhysicalBareResidueState P J ell) : ℝ := by
  classical
  exact physicalStateMass V J ell * ∏ p : PhysicalPrime P,
    (if p ∈ physicalMarkedPrimes x.2 then (if x.1 p = 0 then (1 : ℝ) else 0) else 1) / (p.2.val : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_initial_mass_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (x : PhysicalBareResidueState P J ell) : 0 ≤ physicalResidueInitialMass V x := by
  classical
  unfold physicalResidueInitialMass
  apply mul_nonneg (physical_state_mass_pos V hV J ell).le
  apply prod_nonneg
  intro p _
  apply div_nonneg
  · split_ifs <;> positivity
  · exact Nat.cast_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_initial_mass_total {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) :
    (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x) ≤ 1 := by
  classical
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [physicalResidueInitialMass, ← mul_sum]
  simpa only [← mul_sum] using (physical_initial_residue_total_mass (J := J) (ell := ell) V hV hMass)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_initial_mass_zero {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (x : PhysicalBareResidueState P J ell) (h : ¬ physicalResidueMarksValid x.1 x.2) :
    physicalResidueInitialMass V x = 0 := by
  classical
  unfold physicalResidueMarksValid at h
  push Not at h
  obtain ⟨g, s, hs⟩ := h
  have hm : (⟨g, x.2 g s⟩ : PhysicalPrime P) ∈ physicalMarkedPrimes x.2 := by
    rw [mem_physical_marked_primes, mem_physical_group_marks]
    exact ⟨s, rfl⟩
  unfold physicalResidueInitialMass
  have hz : (∏ p : PhysicalPrime P,
      (if p ∈ physicalMarkedPrimes x.2 then (if x.1 p = 0 then (1 : ℝ) else 0) else 1) / (p.2.val : ℝ)) = 0 := by
    apply prod_eq_zero (mem_univ (⟨g, x.2 g s⟩ : PhysicalPrime P))
    simp only [if_pos hm, if_neg hs, zero_div]
  rw [hz, mul_zero]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def deterministicTargetKernel {R M A : Type*}
    (step : A → R → M → R) (weight : A → R → M → M → ℂ)
    (a : A) (x y : R × M) : ℂ := by
  classical
  exact if y.1 = step a x.1 x.2 then weight a x.1 x.2 y.2 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_target_norm_row {R M A : Type*}
    [Fintype R] [Fintype M] [Fintype A]
    (step : A → R → M → R) (weight : A → R → M → M → ℂ)
    (x : R × M) :
    (∑ y : R × M, ∑ a : A, ‖deterministicTargetKernel step weight a x y‖) =
      ∑ a : A, ∑ m : M, ‖weight a x.1 x.2 m‖ := by
  classical
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  simp [deterministicTargetKernel, apply_ite]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residues_of_int_surjective {G : Type*} [Fintype G]
    {P : G → Finset ℕ} (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) : Function.Surjective (physicalResiduesOfInt P) := by
  intro r
  obtain ⟨n, hn⟩ := physical_residues_integer_lift hP hprime r
  exact ⟨n, funext hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueLabeledCoeff {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (x y : PhysicalBareResidueState P J ell) : ℂ :=
  deterministicTargetKernel (fun a r L => physicalTranslateResidues r (physicalBareStep C k a L))
    (physicalResidueStepCoeff V patterns C q ζ k K) a x y
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  [sharedInstance4 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  (q : ℝ)
  (ζ : I → ℝ)
  (k : I → ℤ)
  (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
include G I sharedInstance1 sharedInstance2 P sharedInstance4 J ell V patterns C q ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_labeled_norm_row  :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    ∀ x : PhysicalBareResidueState P J ell,
    (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
      ‖physicalResidueLabeledCoeff V patterns C q ζ k K a x y‖) =
      ∑ a : PhysicalEdgeLabels P J ell patterns C, ∑ R : PhysicalMarkLists P J ell,
        ‖physicalResidueStepCoeff V patterns C q ζ k K a x.1 x.2 R‖ := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro x
  exact deterministic_target_norm_row _ _ x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_row_bound_of_lift
    (hlift : ∀ r : PhysicalResidues P, ∃ n : ℤ, physicalResiduesOfInt P n = r) (H : ℝ) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ (n : ℤ) (L : PhysicalMarkLists P J ell),
      (∑ a : PhysicalEdgeLabels P J ell patterns C, ∑ R : PhysicalMarkLists P J ell,
        ‖physicalBareStepCoeff V patterns C q ζ k K a n L R‖) ≤ H) →
    ∀ x : PhysicalBareResidueState P J ell,
      (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q ζ k K a x y‖) ≤ H := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow x
  rw [physical_residue_labeled_norm_row]
  obtain ⟨n, hn⟩ := hlift x.1
  rw [← hn]
  simp only [physical_residue_step_coeff_int]
  exact hrow n x.2
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_residue_operator_row_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (G : Type) [Fintype G] [DecidableEq G] (P : G → Finset ℕ)
      [∀ p : PhysicalPrime P, NeZero p.2.val],
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      ∀ (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      ∀ (I : Type) (patterns : Finset I) (C : I → G → Finset (Fin J)) (B : I → ℝ),
      (∀ i ∈ patterns, ∀ g, (C i g).card ≤ m) → (∀ i ∈ patterns, 0 ≤ B i) →
      ∀ (ζ : I → ℝ) (k : I → ℤ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ),
        (∀ i ∈ patterns, ∀ L R aux, ‖K i L R aux‖ ≤ B i) →
        letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
        ∀ x : PhysicalBareResidueState P J ell,
        (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
          ‖physicalResidueLabeledCoeff V patterns C q ζ k K a x y‖) ≤
          (∑ i ∈ patterns, B i) * A^(Fintype.card G) := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_bare_step_row_bound hq0 hq1 hv ell m
  refine ⟨A, hA, ?_⟩
  intro G _ _ P _ hP hprime J V hV hMass I patterns C B hC hB ζ k K hK
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  exact physical_residue_row_bound_of_lift V patterns C q ζ k K
    (physical_residues_of_int_surjective hP hprime) _
    (hbound G P J V hV hMass I patterns C B hC hB ζ k K hK)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_averaged_path_bound {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a x y‖) ≤ H) →
    ∀ terminal : PhysicalBareResidueState P J ell → PhysicalBareResidueState P J ell → ℂ,
    (∀ x y, ‖terminal x y‖ ≤ 1) → ∀ n : ℕ,
    (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x *
      ∑ p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalBareResidueState P J ell,
        ‖labeledPathTerm (fun j a u v => physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a u v)
          (terminal x) n x p‖) ≤ H^n := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow terminal ht n
  exact averaged_absolute_labeled_path_bound _ terminal (physicalResidueInitialMass V) hH hrow ht
    (physical_residue_initial_mass_nonneg V hV) (physical_residue_initial_mass_total V hV hMass) n
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_path_factorization {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ) (r : PhysicalResidues P) :
    (∏ j ∈ visits, physicalResidueVertexWeight (labels j) (q j)
      (physicalTranslateResidues r (offset j))) =
      ∏ p : PhysicalPrime P, activeResidueWeight visits
        (visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
        (fun j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) (r p) := by
  obtain ⟨n, rfl⟩ := physical_residues_of_int_surjective hP hprime r
  simpa only [physical_translate_residues_int, physical_residue_vertex_weight_int,
    physicalResiduesOfInt] using physical_vertex_path_factorization labels visits offset q n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_expectation {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ) :
    (∑ r : PhysicalResidues P, (∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) *
      ∏ j ∈ visits, physicalResidueVertexWeight (labels j) (q j)
        (physicalTranslateResidues r (offset j))) =
      poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ visits
        (fun p => visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
        (fun p j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) := by
  classical
  simp only [physical_residue_vertex_path_factorization hP hprime]
  let f := fun (p : PhysicalPrime P) (a : ZMod p.2.val) =>
    activeResidueWeight visits (visits.filter (fun j => p ∈ physicalMarkedPrimes (labels j)))
      (fun j => -(offset j : ZMod p.2.val)) (fun j => 1 - q j) a
  change (∑ r : PhysicalResidues P, (∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) *
    ∏ p : PhysicalPrime P, f p (r p)) = ∏ p : PhysicalPrime P, (∑ a, f p a) / (p.2.val : ℝ)
  have he : ∀ r : PhysicalResidues P,
      (∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) * (∏ p : PhysicalPrime P, f p (r p)) =
        ∏ p : PhysicalPrime P, f p (r p) / (p.2.val : ℝ) := by
    intro r
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    ring
  simp only [he]
  simpa only [← sum_div] using
    (Fintype.prod_sum (fun (p : PhysicalPrime P) (a : ZMod p.2.val) =>
      f p a / (p.2.val : ℝ))).symm
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_marks_valid_iff_marked {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) :
    physicalResidueMarksValid r L ↔ ∀ p ∈ physicalMarkedPrimes L, r p = 0 := by
  constructor
  · intro h p hp
    rcases p with ⟨g, p⟩
    obtain ⟨s, hs⟩ := (mem_physical_group_marks L g p.val).mp
      ((mem_physical_marked_primes L ⟨g, p⟩).mp hp)
    have he : L g s = p := Subtype.ext hs
    rw [← he]
    exact h g s
  · intro h g s
    apply h ⟨g, L g s⟩
    rw [mem_physical_marked_primes, mem_physical_group_marks]
    exact ⟨s, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_initial_mass_of_valid {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell)
    (h : physicalResidueMarksValid r L) :
    physicalResidueInitialMass V (r, L) =
      physicalStateMass V J ell * ∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ) := by
  classical
  unfold physicalResidueInitialMass
  congr 1
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ physicalMarkedPrimes L
  · have hr := (physical_residue_marks_valid_iff_marked r L).mp h p hp
    simp only [hp, hr, if_true]
  · simp only [hp, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_initial_mass_sum_of_supported
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (F : PhysicalResidues P → PhysicalMarkLists P J ell → ℝ)
    (hF : ∀ r L, ¬ physicalResidueMarksValid r L → F r L = 0) :
    (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x * F x.1 x.2) =
      physicalStateMass V J ell * ∑ L : PhysicalMarkLists P J ell,
        ∑ r : PhysicalResidues P, (∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) * F r L := by
  classical
  have hpoint (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) :
      physicalResidueInitialMass V (r, L) * F r L =
        physicalStateMass V J ell * ((∏ p : PhysicalPrime P, 1 / (p.2.val : ℝ)) * F r L) := by
    by_cases h : physicalResidueMarksValid r L
    · rw [physical_residue_initial_mass_of_valid V r L h, mul_assoc]
    · rw [hF r L h, mul_zero, mul_zero, mul_zero]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [hpoint, ← mul_sum]
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
include G sharedInstance1 P J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_weight_nonneg  (L : PhysicalMarkLists P J ell)
    {q : ℝ} (hq : 0 ≤ q) (r : PhysicalResidues P) :
    0 ≤ physicalResidueVertexWeight L q r := by
  classical
  unfold physicalResidueVertexWeight
  split_ifs
  · exact prod_nonneg (fun _ _ => pow_nonneg hq _)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_weight_zero_of_invalid  (L : PhysicalMarkLists P J ell)
    (q : ℝ) (r : PhysicalResidues P) (h : ¬ physicalResidueMarksValid r L) :
    physicalResidueVertexWeight L q r = 0 := by
  classical
  simp only [physicalResidueVertexWeight, if_neg h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_vertex_product_nonneg
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ) (hq : ∀ j ∈ visits, 0 ≤ q j)
    (r : PhysicalResidues P) :
    0 ≤ ∏ j ∈ visits, physicalResidueVertexWeight (labels j) (q j)
      (physicalTranslateResidues r (offset j)) := by
  exact prod_nonneg (fun j hj => physical_residue_vertex_weight_nonneg
    (labels j) (hq j hj) (physicalTranslateResidues r (offset j)))
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_schedule_nonneg {q : ℝ} (hq : 0 ≤ q) (edges j : ℕ) :
    0 ≤ physicalEndpointSchedule q edges j := by
  unfold physicalEndpointSchedule
  split_ifs
  · exact Real.sqrt_nonneg q
  · exact hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFiniteResidueExpectation {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ} {patterns : Finset I}
    (C : I → G → Finset (Fin J)) (q : ℝ) (k : ℕ → I → ℤ)
    (N : ℕ) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℝ :=
  poolPathResidueExpectation (fun p : PhysicalPrime P => p.2.val) univ (range (N + 2))
    (fun a => (range (N + 2)).filter (fun j => a ∈ physicalMarkedPrimes (finitePathMarks L₀ p j)))
    (fun a j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L₀ p) (N + 1) j : ZMod a.2.val))
    (fun j => 1 - physicalEndpointSchedule q (N + 1) j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_residue_expectation_nonneg {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ} {patterns : Finset I}
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q) (k : ℕ → I → ℤ)
    (N : ℕ) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    0 ≤ physicalFiniteResidueExpectation C q k N L₀ p := by
  unfold physicalFiniteResidueExpectation
  rw [← physical_residue_vertex_expectation hP hprime]
  apply sum_nonneg
  intro r _
  apply mul_nonneg
  · exact prod_nonneg (fun p _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
  · exact physical_residue_vertex_product_nonneg _ _ _ _
      (fun j _ => physical_endpoint_schedule_nonneg hq (N + 1) j) r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_return_scalar_norm_le {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) :
    ‖physicalBareReturnScalar V patterns C ζ k K a L edges‖ ≤
      ‖physicalBareWalkScalar V patterns C ζ K a L edges‖ := by
  unfold physicalBareReturnScalar
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (physicalBareWalkScalar V patterns C ζ K a L edges)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def deterministicBarePathTerm {R M A S : Type*} [Mul S]
    (step : ℕ → A → R → M → R) (weight : ℕ → A → R → M → M → S)
    (terminal : R → M → S) : (n : ℕ) → R → M → (Fin n → A × M) → S
  | 0, r, m, _ => terminal r m
  | n + 1, r, m, p => weight n (p 0).1 r m (p 0).2 *
      deterministicBarePathTerm step weight terminal n
        (step n (p 0).1 r m) (p 0).2 (Fin.tail p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_target_absolute_path_sum {R M A : Type*}
    [Fintype R] [Fintype M] [Fintype A]
    (step : ℕ → A → R → M → R) (weight : ℕ → A → R → M → M → ℂ)
    (terminal : R → M → ℂ) (n : ℕ) (r : R) (m : M) :
    (∑ p : Fin n → A × (R × M),
      ‖labeledPathTerm (fun j => deterministicTargetKernel (step j) (weight j))
        (fun x => terminal x.1 x.2) n (r, m) p‖) =
      ∑ p : Fin n → A × M, ‖deterministicBarePathTerm step weight terminal n r m p‖ := by
  classical
  induction n generalizing r m with
  | zero => simp [labeledPathTerm, deterministicBarePathTerm]
  | succ n ih =>
    calc
      _ = ∑ z : A × (R × M), ∑ p : Fin n → A × (R × M),
          ‖deterministicTargetKernel (step n) (weight n) z.1 (r, m) z.2‖ *
            ‖labeledPathTerm (fun j => deterministicTargetKernel (step j) (weight j))
              (fun x => terminal x.1 x.2) n z.2 p‖ := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A × (R × M)))
          (fun p => ‖labeledPathTerm
            (fun j => deterministicTargetKernel (step j) (weight j))
            (fun x => terminal x.1 x.2) (n + 1) (r, m) p‖), Fintype.sum_prod_type]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro p _
        exact norm_mul _ _
      _ = ∑ z : A × (R × M),
          ‖deterministicTargetKernel (step n) (weight n) z.1 (r, m) z.2‖ *
            ∑ p : Fin n → A × M,
              ‖deterministicBarePathTerm step weight terminal n z.2.1 z.2.2 p‖ := by
        apply sum_congr rfl
        intro z _
        rw [← mul_sum]
        exact congrArg (fun s => ‖deterministicTargetKernel (step n) (weight n) z.1 (r, m) z.2‖ * s)
          (ih z.2.1 z.2.2)
      _ = ∑ z : A × M, ∑ p : Fin n → A × M,
          ‖weight n z.1 r m z.2‖ *
            ‖deterministicBarePathTerm step weight terminal n (step n z.1 r m) z.2 p‖ := by
        simp [Fintype.sum_prod_type, deterministicTargetKernel, apply_ite, ite_mul, mul_sum]
      _ = _ := by
        symm
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A × M))
          (fun p => ‖deterministicBarePathTerm step weight terminal (n + 1) r m p‖),
          Fintype.sum_prod_type]
        apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro p _
        exact norm_mul _ _
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueBarePathTerm {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (N : ℕ) (r : PhysicalResidues P) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin N → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) : ℂ :=
  deterministicBarePathTerm
    (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
    (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
    (fun _ _ => (1 : ℂ)) N r L₀ p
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
theorem physical_residue_bare_path_term_zero_of_invalid
     (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (N : ℕ) (r : PhysicalResidues P) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hL : ¬ physicalResidueMarksValid r L₀) :
    physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) r L₀ p = 0 := by
  simp only [physicalResidueBarePathTerm, deterministicBarePathTerm,
    physicalResidueStepCoeff, physicalResidueVertexWeight, if_neg hL,
    zero_mul, Complex.ofReal_zero, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_path_term_int  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (t : ℕ) (n : ℤ) (L : PhysicalMarkLists P J ell)
    (p : Fin t → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    deterministicBarePathTerm
      (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
      (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
      (fun _ _ => (1 : ℂ)) t (physicalResiduesOfInt P n) L p =
    translatedPathTerm (fun j => physicalBareStep C (k j))
      (fun j => physicalBareKernel V patterns C q (ζ j) (k j) (K j))
      (fun _ _ => (1 : ℂ)) t n L p := by
  induction t generalizing n L with
  | zero => rfl
  | succ t ih =>
    simp only [deterministicBarePathTerm, translatedPathTerm,
      physical_translate_residues_int, physical_residue_step_coeff_int, ih]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_path_term_factor_int  {q : ℝ} (hq : 0 ≤ q)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (N : ℕ) (n : ℤ) :
    deterministicBarePathTerm
      (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
      (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
      (fun _ _ => (1 : ℂ)) (N + 1) (physicalResiduesOfInt P n) (L 0)
      (fun j : Fin (N + 1) => (a j.val, L (j.val + 1))) =
        physicalBareWalkScalar V patterns C ζ K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalResidueVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (physicalTranslateResidues (physicalResiduesOfInt P n)
              (physicalBareOffset C k a L (N + 1) j)) : ℝ) : ℂ) := by
  rw [physical_residue_path_term_int]
  simpa only [physical_translate_residues_int, physical_residue_vertex_weight_int, mul_one] using
    physical_free_path_term_factor V patterns C hq ζ k K (fun _ _ => (1 : ℂ)) a L N n
end
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (V : G → ℝ)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  {q : ℝ}
  (hq : 0 ≤ q)
  (ζ : ℕ → I → ℝ)
  (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
include G I sharedInstance1 sharedInstance2 P J ell hP hprime V patterns C q hq ζ k K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_path_term_factor
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (N : ℕ) (r : PhysicalResidues P) :
    deterministicBarePathTerm
      (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
      (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
      (fun _ _ => (1 : ℂ)) (N + 1) r (L 0)
      (fun j : Fin (N + 1) => (a j.val, L (j.val + 1))) =
        physicalBareWalkScalar V patterns C ζ K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalResidueVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (physicalTranslateResidues r
              (physicalBareOffset C k a L (N + 1) j)) : ℝ) : ℂ) := by
  obtain ⟨n, rfl⟩ := physical_residues_of_int_surjective hP hprime r
  exact physical_residue_path_term_factor_int V patterns C hq ζ k K a L N n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_finite_path_factor
    (N : ℕ) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (r : PhysicalResidues P) :
    let a := finitePathLabels p
    let L := finitePathMarks L₀ p
    physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) r L₀ p =
        physicalBareWalkScalar V patterns C ζ K a L (N + 1) *
          ((∏ j ∈ range (N + 2), physicalResidueVertexWeight (L j)
            (physicalEndpointSchedule q (N + 1) j)
            (physicalTranslateResidues r
              (physicalBareOffset C k a L (N + 1) j)) : ℝ) : ℂ) := by
  have h := physical_residue_path_term_factor hP hprime V patterns C hq ζ k K
    (finitePathLabels p) (finitePathMarks L₀ p) N r
  rw [finite_path_sequences] at h
  exact h
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_bare_path_mass_bound {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a x y‖) ≤ H) →
    ∀ n : ℕ,
    (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x *
      ∑ p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        ‖deterministicBarePathTerm
          (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
          (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
          (fun _ _ => (1 : ℂ)) n x.1 x.2 p‖) ≤ H^n := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow n
  have hb := physical_residue_averaged_path_bound V hV hMass patterns C q ζ k K H hH
    hrow (fun _ _ => (1 : ℂ)) (fun _ _ => by simp) n
  have he (x : PhysicalBareResidueState P J ell) :
      (∑ p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalBareResidueState P J ell,
        ‖labeledPathTerm (fun j a u v => physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a u v)
          (fun _ => (1 : ℂ)) n x p‖) =
      ∑ p : Fin n → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        ‖deterministicBarePathTerm
          (fun j a r L => physicalTranslateResidues r (physicalBareStep C (k j) a L))
          (fun j => physicalResidueStepCoeff V patterns C q (ζ j) (k j) (K j))
          (fun _ _ => (1 : ℂ)) n x.1 x.2 p‖ := by
    exact deterministic_target_absolute_path_sum _ _ (fun _ _ => (1 : ℂ)) n x.1 x.2
  simpa only [he] using hb
end
section
open Finset
section
variable
  {G I : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
  [sharedInstance4 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (V : G → ℝ)
include G I sharedInstance1 sharedInstance2 P sharedInstance4 J ell hP hprime V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_path_norm_expectation  (patterns : Finset I) (C : I → G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (N : ℕ) (L₀ : PhysicalMarkLists P J ell)
    (p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    (∑ r : PhysicalResidues P, (∏ a : PhysicalPrime P, 1 / (a.2.val : ℝ)) *
      ‖physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) r L₀ p‖) =
      ‖physicalBareWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)‖ *
        physicalFiniteResidueExpectation C q k N L₀ p := by
  let L := finitePathMarks L₀ p
  let a := finitePathLabels p
  let W := fun r : PhysicalResidues P => ∏ j ∈ range (N + 2),
    physicalResidueVertexWeight (L j) (physicalEndpointSchedule q (N + 1) j)
      (physicalTranslateResidues r (physicalBareOffset C k a L (N + 1) j))
  have hW (r : PhysicalResidues P) : 0 ≤ W r :=
    physical_residue_vertex_product_nonneg _ _ _ _
      (fun j _ => physical_endpoint_schedule_nonneg hq (N + 1) j) r
  have he (r : PhysicalResidues P) :
      ‖physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) r L₀ p‖ =
        ‖physicalBareWalkScalar V patterns C ζ K a L (N + 1)‖ * W r := by
    rw [physical_residue_finite_path_factor hP hprime V patterns C hq ζ k K]
    change ‖physicalBareWalkScalar V patterns C ζ K a L (N + 1) * (W r : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW r)]
  simp only [he]
  calc
    _ = ‖physicalBareWalkScalar V patterns C ζ K a L (N + 1)‖ *
        ∑ r : PhysicalResidues P, (∏ a : PhysicalPrime P, 1 / (a.2.val : ℝ)) * W r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      ring
    _ = _ := congrArg (fun z => ‖physicalBareWalkScalar V patterns C ζ K a L (N + 1)‖ * z)
      (physical_residue_vertex_expectation hP hprime L (range (N + 2))
        (physicalBareOffset C k a L (N + 1)) (physicalEndpointSchedule q (N + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_expected_walk_mass  (patterns : Finset I) (C : I → G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (N : ℕ) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x *
      ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        ‖physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) x.1 x.2 p‖) =
      physicalStateMass V J ell * ∑ L₀ : PhysicalMarkLists P J ell,
        ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
          ‖physicalBareWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)‖ *
            physicalFiniteResidueExpectation C q k N L₀ p := by
  classical
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  let F := fun (r : PhysicalResidues P) (L : PhysicalMarkLists P J ell) =>
    ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
      ‖physicalResidueBarePathTerm V patterns C q ζ k K (N + 1) r L p‖
  have hF : ∀ r L, ¬ physicalResidueMarksValid r L → F r L = 0 := by
    intro r L h
    apply sum_eq_zero
    intro p _
    rw [physical_residue_bare_path_term_zero_of_invalid V patterns C q ζ k K N r L p h, norm_zero]
  change (∑ x : PhysicalBareResidueState P J ell, physicalResidueInitialMass V x * F x.1 x.2) = _
  rw [physical_residue_initial_mass_sum_of_supported V F hF]
  congr 1
  apply sum_congr rfl
  intro L₀ _
  simp only [F, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  exact physical_residue_path_norm_expectation hP hprime V patterns C hq ζ k K N L₀ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_expected_walk_mass_bound  (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a x y‖) ≤ H) →
    ∀ N : ℕ,
      physicalStateMass V J ell * ∑ L₀ : PhysicalMarkLists P J ell,
        ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
          ‖physicalBareWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)‖ *
            physicalFiniteResidueExpectation C q k N L₀ p ≤ H^(N + 1) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow N
  rw [← physical_residue_expected_walk_mass hP hprime V patterns C hq ζ k K N]
  exact physical_residue_bare_path_mass_bound V hV hMass patterns C q ζ k K H hH hrow (N + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_expected_return_mass_bound  (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    {q : ℝ} (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (H : ℝ) (hH : 0 ≤ H) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ a : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) a x y‖) ≤ H) →
    ∀ N : ℕ,
      physicalStateMass V J ell * ∑ L₀ : PhysicalMarkLists P J ell,
        ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
          ‖physicalBareReturnScalar V patterns C ζ k K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)‖ *
            physicalFiniteResidueExpectation C q k N L₀ p ≤ H^(N + 1) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow N
  calc
    _ ≤ physicalStateMass V J ell * ∑ L₀ : PhysicalMarkLists P J ell,
        ∑ p : Fin (N + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
          ‖physicalBareWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1)‖ *
            physicalFiniteResidueExpectation C q k N L₀ p := by
      apply mul_le_mul_of_nonneg_left _ (physical_state_mass_pos V hV J ell).le
      apply sum_le_sum
      intro L₀ _
      apply sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_right
        (physical_bare_return_scalar_norm_le V patterns C ζ k K (finitePathLabels p) (finitePathMarks L₀ p) (N + 1))
        (physical_finite_residue_expectation_nonneg hP hprime C hq k N L₀ p)
    _ ≤ _ := physical_expected_walk_mass_bound hP hprime V hV hMass patterns C hq ζ k K H hH hrow N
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
  [sharedInstance4 : ∀ p : PhysicalPrime P, NeZero p.2.val]
  {J ell : ℕ}
  (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (V : G → ℝ)
  (hV : ∀ g, 0 < V g)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (patterns : Finset I)
  (C : I → G → Finset (Fin J))
  {q : ℝ}
  (hq : 0 ≤ q)
  (ζ : ℕ → I → ℝ)
  (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (starts : Finset ℤ)
  (r b : ℕ)
  (hbound : ∀ j < r + 1, physicalOperatorStepBound P J ell patterns C (k j) ≤ b)
include G I sharedInstance1 sharedInstance2 P sharedInstance4 J ell hP hprime V hV hMass patterns C q hq ζ k K starts r b hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_error_of_residue_rows
    (H ε : ℝ) (hH : 0 ≤ H) (hε : 0 ≤ ε) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ label : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) label x y‖) ≤ H) →
    (∀ (L : PhysicalMarkLists P J ell)
      (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell),
      |(∑ n ∈ starts, physicalFiniteVertexProduct C q k r L p n) / (starts.card : ℝ) -
        physicalFiniteVertexExpectation C q k r L p| ≤ ε * physicalFiniteVertexExpectation C q k r L p) →
    ‖physicalRootMoment V patterns C q ζ k K starts r b -
      physicalRootResidueModel V patterns C q ζ k K r‖ ≤ ε * H^(r + 1) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow herror
  have hm := physical_expected_return_mass_bound hP hprime V hV hMass patterns C hq ζ k K H hH hrow r
  have he := physical_root_replacement_error V hV patterns C hq ζ k K starts r b hbound ε herror
  apply he.trans
  exact mul_le_mul_of_nonneg_left hm hε
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_exponential_error
    {T : ℝ} (hT : 0 < T) (D E : ℝ) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    (∀ j (x : PhysicalBareResidueState P J ell),
      (∑ y : PhysicalBareResidueState P J ell, ∑ label : PhysicalEdgeLabels P J ell patterns C,
        ‖physicalResidueLabeledCoeff V patterns C q (ζ j) (k j) (K j) label x y‖) ≤ T^D) →
    (∀ (L : PhysicalMarkLists P J ell)
      (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell),
      |(∑ n ∈ starts, physicalFiniteVertexProduct C q k r L p n) / (starts.card : ℝ) -
        physicalFiniteVertexExpectation C q k r L p| ≤
          Real.exp (-(E + D) * (r + 1) * Real.log T) * physicalFiniteVertexExpectation C q k r L p) →
    ‖physicalRootMoment V patterns C q ζ k K starts r b -
      physicalRootResidueModel V patterns C q ζ k K r‖ ≤ Real.exp (-E * (r + 1) * Real.log T) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  intro hrow herror
  have he := physical_root_error_of_residue_rows hP hprime V hV hMass patterns C hq ζ k K
    starts r b hbound (T^D) (Real.exp (-(E + D) * (r + 1) * Real.log T))
    (Real.rpow_nonneg hT.le D) (Real.exp_pos _).le hrow herror
  apply he.trans_eq
  rw [Real.rpow_def_of_pos hT, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring
end
end
section
open Finset
section
variable
  {X Y R : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  [sharedInstance3 : Semiring R]
  (e : ℕ → X ≃ Y)
  (K : ℕ → X → X → R)
  (f : X → R)
  (n : ℕ)
include X Y R sharedInstance1 sharedInstance2 sharedInstance3 e K f n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_conjugate  (x : X) :
    finitePathAction
        (fun j y z => K j ((e (j + 1)).symm y) ((e j).symm z))
        (fun y => f ((e 0).symm y)) n (e n x) =
      finitePathAction K f n x := by
  classical
  induction n generalizing x with
  | zero => simp [finitePathAction]
  | succ n ih =>
    simp only [finitePathAction, Equiv.symm_apply_apply]
    rw [← (e n).sum_comp]
    simp only [Equiv.symm_apply_apply, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_path_action_conjugate_apply  (y : Y) :
    finitePathAction
        (fun j y z => K j ((e (j + 1)).symm y) ((e j).symm z))
        (fun y => f ((e 0).symm y)) n y =
      finitePathAction K f n ((e n).symm y) := by
  simpa using finite_path_action_conjugate e K f n ((e n).symm y)
end
end
section
open Finset
end
section
open Finset
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_baseline_bounds {T p : ℝ} (hT : 0 ≤ T) (hp : 0 < p)
    (hTp : 2 * T ≤ p) : 1 / 2 ≤ 1 - T / p ∧ 1 - T / p ≤ 1 := by
  have hlo : 0 ≤ T / p := div_nonneg hT hp.le
  have hhi : T / p ≤ 1 / 2 := (div_le_iff₀ hp).2 (by linarith)
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_baseline_inv_bounds {b : ℝ} (hb : 1 / 2 ≤ b ∧ b ≤ 1) :
    1 ≤ 1 / b ∧ 1 / b ≤ 2 := by
  have hb0 : 0 < b := by linarith [hb.1]
  constructor
  · exact (le_div_iff₀ hb0).2 (by linarith [hb.2])
  · exact (div_le_iff₀ hb0).2 (by linarith [hb.1])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_tilted_mass_bounds {ι : Type*} (S : Finset ι) (w b : ι → ℝ)
    (V : ℝ) (hV : 0 < V) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hMass : ∑ i ∈ S, w i = V) (hb : ∀ i ∈ S, 1 / 2 ≤ b i ∧ b i ≤ 1) :
    1 ≤ (∑ i ∈ S, w i / b i) / V ∧ (∑ i ∈ S, w i / b i) / V ≤ 2 := by
  have hterm : ∀ i ∈ S, w i ≤ w i / b i ∧ w i / b i ≤ 2 * w i := by
    intro i hi
    have hbi := memory_baseline_inv_bounds (hb i hi)
    constructor
    · calc
        w i = w i * 1 := by ring
        _ ≤ w i * (1 / b i) := mul_le_mul_of_nonneg_left hbi.1 (hw i hi)
        _ = _ := by ring
    · calc
        w i / b i = w i * (1 / b i) := by ring
        _ ≤ w i * 2 := mul_le_mul_of_nonneg_left hbi.2 (hw i hi)
        _ = _ := by ring
  have hlo : V ≤ ∑ i ∈ S, w i / b i := by
    rw [← hMass]
    exact sum_le_sum (fun i hi => (hterm i hi).1)
  have hhi : (∑ i ∈ S, w i / b i) ≤ 2 * V := by
    rw [← hMass, mul_sum]
    exact sum_le_sum (fun i hi => (hterm i hi).2)
  constructor
  · exact (le_div_iff₀ hV).2 (by simpa using hlo)
  · exact (div_le_iff₀ hV).2 hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_tilted_physical_label_mass {G : Type*} {P : G → Finset ℕ}
    (V : G → ℝ) (g : G) (b : P g → ℝ) (hV : 0 < V g)
    (hMass : ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hb : ∀ p, 1 / 2 ≤ b p ∧ b p ≤ 1) :
    1 ≤ ∑ p : P g, physicalLabelLaw V g p / b p ∧
      (∑ p : P g, physicalLabelLaw V g p / b p) ≤ 2 := by
  have hl : ∀ p : P g, 0 ≤ physicalLabelLaw V g p := by
    intro p
    exact div_nonneg zero_le_one (mul_nonneg hV.le (Nat.cast_nonneg p.val))
  simpa only [div_one] using memory_tilted_mass_bounds univ (physicalLabelLaw V g)
    b 1 zero_lt_one (fun p _ => hl p) (physical_label_law_sum V g hV hMass)
    (fun p _ => hb p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_baseline_prod_bounds {ι : Type*} (S : Finset ι) (b : ι → ℝ)
    (hb : ∀ i ∈ S, 1 / 2 ≤ b i ∧ b i ≤ 1) :
    0 < ∏ i ∈ S, b i ∧ (∏ i ∈ S, b i) ≤ 1 := by
  have hb0 : ∀ i ∈ S, 0 < b i := by
    intro i hi
    linarith [(hb i hi).1]
  exact ⟨prod_pos hb0, prod_le_one₀ (fun i hi => (hb0 i hi).le) (fun i hi => (hb i hi).2)⟩
end
section
open Finset
end
section
open Finset
end
section
open Finset
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_residue_operator_power_row_bound {q v : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (ell m : ℕ)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (T : ℝ), 0 < T →
      ∀ (G : Type) [Fintype G] [DecidableEq G],
      (Fintype.card G : ℝ) ≤ C * Real.log T →
      ∀ (P : G → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val],
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      ∀ (J : ℕ) (V : G → ℝ), (∀ g, v ≤ V g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      ∀ (I : Type) (patterns : Finset I) (slots : I → G → Finset (Fin J))
        (bounds : I → ℝ),
      (∀ i ∈ patterns, ∀ g, (slots i g).card ≤ m) →
      (∀ i ∈ patterns, 0 ≤ bounds i) → (∑ i ∈ patterns, bounds i) ≤ T^B →
      ∀ (ζ : I → ℝ) (k : I → ℤ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (slots i) → ℂ),
      (∀ i ∈ patterns, ∀ L R aux, ‖K i L R aux‖ ≤ bounds i) →
      letI : Fintype (PhysicalEdgeLabels P J ell patterns slots) := inferInstance
      ∀ x : PhysicalBareResidueState P J ell,
      (∑ y : PhysicalBareResidueState P J ell,
        ∑ a : PhysicalEdgeLabels P J ell patterns slots,
          ‖physicalResidueLabeledCoeff V patterns slots q ζ k K a x y‖) ≤ T^D := by
  obtain ⟨A, hA, hrow⟩ := exists_physical_residue_operator_row_bound hq0 hq1 hv ell m
  refine ⟨B + C * Real.log A, add_nonneg hB (mul_nonneg hC (Real.log_nonneg hA)), ?_⟩
  intro T hT G _ _ hG P _ hP hprime J V hV hMass I patterns slots bounds hslots
    hbounds hsum ζ k K hK
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns slots) := inferInstance
  intro x
  exact (hrow G P hP hprime J V hV hMass I patterns slots bounds hslots hbounds ζ k K hK x).trans
    (group_pattern_weight_power_bound hT hA hG hsum)
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_replacement_of_power_rows
    {a c d C V E γ D q : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (had : a + d < 1)
    (hC : 0 < C) (hV : 0 < V) (hE : 0 ≤ E) (hγ : 0 < γ) (hD : 0 ≤ D)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (J ell : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (weights : G → ℝ) (I : Type) (patterns : Finset I)
      (slots : I → G → Finset (Fin J))
      (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (slots i) → ℂ)
      (r b N : ℕ) (z : ℤ),
      r + 1 = 2 * Nat.ceil (T^a) →
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      (Fintype.card G : ℝ) ≤ C * Real.log T →
      (∀ g, 0 < weights g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = weights g) →
      (∀ g, weights g ≤ V) →
      (∀ g p, p ∈ P g → Real.exp (T^c) ≤ (p : ℝ)) →
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (T^d)) →
      (∀ j < r + 1, physicalOperatorStepBound P J ell patterns slots (k j) ≤ b) →
      0 < N → γ * T ≤ Real.log (N : ℝ) →
      letI : Fintype (PhysicalEdgeLabels P J ell patterns slots) := inferInstance
      (∀ j (x : PhysicalBareResidueState P J ell),
        (∑ y : PhysicalBareResidueState P J ell, ∑ label : PhysicalEdgeLabels P J ell patterns slots,
          ‖physicalResidueLabeledCoeff weights patterns slots q (ζ j) (k j) (K j) label x y‖) ≤ T^D) →
      ‖physicalRootMoment weights patterns slots q ζ k K (Ico z (z + N)) r b -
        physicalRootResidueModel weights patterns slots q ζ k K r‖ ≤
        Real.exp (-E * (r + 1) * Real.log T) := by
  filter_upwards [eventually_physical_finite_vertex_replacement ha hc hd had hC hV
    (add_nonneg hE hD) hγ J ell, eventually_gt_atTop (0 : ℝ)] with T hreplace hT
  intro G _ _ P _ weights I patterns slots ζ k K r b N z hlen hP hprime hs
    hweights hMass hupper hmin hmax hbound hN hNb
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns slots) := inferInstance
  intro hrow
  apply physical_root_exponential_error hP hprime weights hweights hMass patterns slots
    hq0 ζ k K (Ico z (z + N)) r b hbound hT D E hrow
  intro L p
  have hp := hreplace G P I patterns slots k r hlen L p q N z hP hprime hs
    (fun g => (hMass g).trans_le (hupper g)) hmin hmax hq0 hq1 hN hNb
  simpa only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using hp
end
section
open Filter Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_replacement
    {a c d C V v E γ B q : ℝ}
    (ha : 0 ≤ a) (hc : 0 < c) (hd : 0 < d) (had : a + d < 1)
    (hC : 0 < C) (hV : 0 < V) (hv : 0 < v) (hE : 0 ≤ E)
    (hγ : 0 < γ) (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (J ell m : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ (G : Type) [Fintype G] [DecidableEq G]
      (P : G → Finset ℕ) [∀ p : PhysicalPrime P, NeZero p.2.val]
      (weights : G → ℝ) (I : Type) (patterns : Finset I)
      (slots : I → G → Finset (Fin J)) (bounds : I → ℝ)
      (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (slots i) → ℂ)
      (r b N : ℕ) (z : ℤ),
      r + 1 = 2 * Nat.ceil (T^a) →
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ g p, p ∈ P g → p.Prime) →
      (Fintype.card G : ℝ) ≤ C * Real.log T →
      (∀ g, v ≤ weights g) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = weights g) →
      (∀ g, weights g ≤ V) →
      (∀ g p, p ∈ P g → Real.exp (T^c) ≤ (p : ℝ)) →
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (T^d)) →
      (∀ i ∈ patterns, ∀ g, (slots i g).card ≤ m) →
      (∀ i ∈ patterns, 0 ≤ bounds i) → (∑ i ∈ patterns, bounds i) ≤ T^B →
      (∀ j i, i ∈ patterns → ∀ L R aux, ‖K j i L R aux‖ ≤ bounds i) →
      (∀ j < r + 1, physicalOperatorStepBound P J ell patterns slots (k j) ≤ b) →
      0 < N → γ * T ≤ Real.log (N : ℝ) →
      ‖physicalRootMoment weights patterns slots q ζ k K (Ico z (z + N)) r b -
        physicalRootResidueModel weights patterns slots q ζ k K r‖ ≤
        Real.exp (-E * (r + 1) * Real.log T) := by
  obtain ⟨D, hD, hrow⟩ := exists_physical_residue_operator_power_row_bound hq0 hq1 hv ell m hC.le hB
  filter_upwards [eventually_physical_root_replacement_of_power_rows ha hc hd had hC hV hE hγ hD
    hq0 hq1.le J ell, eventually_gt_atTop (0 : ℝ)] with T hreplace hT
  intro G _ _ P _ weights I patterns slots bounds ζ k K r b N z hlen hP hprime hs hlow
    hMass hupper hmin hmax hslots hbounds hsum hK hcut hN hNb
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns slots) := inferInstance
  apply hreplace G P weights I patterns slots ζ k K r b N z hlen hP hprime hs
    (fun g => hv.trans_le (hlow g)) hMass hupper hmin hmax hcut hN hNb
  intro j x
  exact hrow T hT G hs P hP hprime J weights hlow hMass I patterns slots bounds
    hslots hbounds hsum (ζ j) (k j) (K j) (hK j) x
end
section
open Finset
end
section
open Filter Finset
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_dvd_finset_prod_iff_mem (s : Finset ℕ)
    (hs : ∀ q ∈ s, Nat.Prime q) {p : ℕ} (hp : Nat.Prime p) :
    p ∣ ∏ q ∈ s, q ↔ p ∈ s := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have he : p = q := ((Nat.dvd_prime (hs q hq)).mp hpq).resolve_left hp.ne_one
    exact he ▸ hq
  · intro hp
    exact dvd_prod_of_mem (fun q => q) hp
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (S : G → Finset ℕ)
  (hS : ∀ g p, p ∈ S g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (S g) (S h)))
include G sharedInstance1 S hS hdis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_prime_dvd_prod_iff_mem
    (A : G → Finset ℕ) (hA : ∀ g, A g ⊆ S g)
    (g : G) {p : ℕ} (hp : p ∈ S g) :
    p ∣ (∏ h, ∏ q ∈ A h, q) ↔ p ∈ A g := by
  constructor
  · intro hd
    obtain ⟨h, _, hdh⟩ := ((hS g p hp).prime.dvd_finsetProd_iff _).mp hd
    have hmem : p ∈ A h :=
      (prime_dvd_finset_prod_iff_mem (A h) (fun q hq => hS h q (hA h hq))
        (hS g p hp)).mp hdh
    have hgh : g = h := by
      by_contra hne
      exact (disjoint_left.mp (hdis hne)) hp (hA h hmem)
    subst h
    exact hmem
  · intro hpA
    exact dvd_trans (dvd_prod_of_mem (fun q => q) hpA)
      (dvd_prod_of_mem (fun h => ∏ q ∈ A h, q) (mem_univ g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_prime_subset_prod_eq_iff
    {A B : G → Finset ℕ} (hA : ∀ g, A g ⊆ S g) (hB : ∀ g, B g ⊆ S g) :
    (∏ g, ∏ p ∈ A g, p) = (∏ g, ∏ p ∈ B g, p) ↔ A = B := by
  constructor
  · intro he
    funext g
    ext p
    constructor
    · intro hp
      have hd := (grouped_prime_dvd_prod_iff_mem S hS hdis A hA g (hA g hp)).mpr hp
      rw [he] at hd
      exact (grouped_prime_dvd_prod_iff_mem S hS hdis B hB g (hA g hp)).mp hd
    · intro hp
      have hd := (grouped_prime_dvd_prod_iff_mem S hS hdis B hB g (hB g hp)).mpr hp
      rw [← he] at hd
      exact (grouped_prime_dvd_prod_iff_mem S hS hdis A hA g (hB g hp)).mp hd
  · rintro rfl
    rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PrimeOmissionChoices {G : Type*} (S : G → Finset ℕ) (ell : ℕ) :=
  ∀ g, ↥((S g).powersetCard ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeOmissionProduct {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell : ℕ) (A : PrimeOmissionChoices S ell) : ℕ :=
  ∏ g, ∏ p ∈ (A g).val, p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_omission_product_injective {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell : ℕ) (hS : ∀ g p, p ∈ S g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (S g) (S h))) :
    Function.Injective (primeOmissionProduct S ell) := by
  intro A B he
  have hAB : (fun g => (A g).val) = (fun g => (B g).val) :=
    (grouped_prime_subset_prod_eq_iff S hS hdis
      (fun g => (mem_powersetCard.mp (A g).property).1)
      (fun g => (mem_powersetCard.mp (B g).property).1)).mp he
  funext g
  exact Subtype.ext (congrFun hAB g)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem omission_natCast_injective {Ω : Type*} (p : ℕ) (U : Ω → ℕ)
    (hU : Function.Injective U) (hlt : ∀ c, U c < p) :
    Function.Injective (fun c => (U c : ZMod p)) := by
  intro c d he
  apply hU
  have h := (ZMod.natCast_eq_natCast_iff' (U c) (U d) p).mp he
  simpa only [Nat.mod_eq_of_lt (hlt c), Nat.mod_eq_of_lt (hlt d)] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rareOmissionChoices {Ω Particle : Type*}
    (choices : Finset Ω) (pending : Finset Particle) (allows : Particle → Ω → Prop) : Finset Ω := by
  classical
  exact choices.filter (fun c => ∃ z ∈ pending, allows z c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rare_omission_choices_card_le {Ω Particle : Type*}
    (choices : Finset Ω) (pending : Finset Particle) (allows : Particle → Ω → Prop)
    (hunique : ∀ z ∈ pending, ∀ c ∈ choices, ∀ d ∈ choices,
      allows z c → allows z d → c = d) :
    (rareOmissionChoices choices pending allows).card ≤ pending.card := by
  classical
  have he : rareOmissionChoices choices pending allows =
      pending.biUnion (fun z => choices.filter (allows z)) := by
    ext c
    simp only [rareOmissionChoices, mem_filter, mem_biUnion]
    aesop
  rw [he]
  calc
    _ ≤ ∑ z ∈ pending, (choices.filter (allows z)).card := card_biUnion_le
    _ ≤ ∑ _z ∈ pending, 1 := by
      apply sum_le_sum
      intro z hz
      apply card_le_one.mpr
      intro c hc d hd
      exact hunique z hz c (mem_filter.mp hc).1 d (mem_filter.mp hd).1
        (mem_filter.mp hc).2 (mem_filter.mp hd).2
    _ = pending.card := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complementary_omission_unique {Ω K : Type*} [Field K]
    (U D : Ω → K) (hU : Function.Injective U) (F r k : K) (hk : k ≠ 0)
    (hfactor : ∀ c, U c * D c = F) {c d : Ω}
    (hDc : D c ≠ 0) (hc : r + k * D c = 0) (hd : r + k * D d = 0) : c = d := by
  have hD : D c = D d := mul_left_cancel₀ hk (add_left_cancel (hc.trans hd.symm))
  apply hU
  apply mul_right_cancel₀ hDc
  calc
    U c * D c = F := hfactor c
    _ = U d * D d := (hfactor d).symm
    _ = U d * D c := by rw [hD]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modular_complementary_omission_unique {Ω : Type*} {p : ℕ}
    (hp : p.Prime) (U D : Ω → ℕ) (hU : Function.Injective U)
    (hlt : ∀ c, U c < p) (F : ℕ) (hfactor : ∀ c, U c * D c = F)
    (r : ZMod p) (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) {c d : Ω}
    (hDc : ¬ p ∣ D c)
    (hc : r + (k : ZMod p) * (D c : ZMod p) = 0)
    (hd : r + (k : ZMod p) * (D d : ZMod p) = 0) : c = d := by
  have : Fact p.Prime := ⟨hp⟩
  apply complementary_omission_unique
    (fun c => (U c : ZMod p)) (fun c => (D c : ZMod p))
    (omission_natCast_injective p U hU hlt) (F : ZMod p) r (k : ZMod p)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).not.mpr hk)
    (fun c => by rw [← Nat.cast_mul, hfactor c])
    ((ZMod.natCast_eq_zero_iff (D c) p).not.mpr hDc) hc hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem modular_eligible_omission_card_le {Ω Particle : Type*}
    (choices : Finset Ω) (pending : Finset Particle) (U : Ω → ℕ)
    (hU : Function.Injective U) (p : Particle → ℕ) (hp : ∀ z, (p z).Prime)
    (D : Particle → Ω → ℕ) (F : Particle → ℕ)
    (hfactor : ∀ z c, U c * D z c = F z)
    (r : ∀ z, ZMod (p z)) (k : ℤ) (hk : ∀ z ∈ pending, ¬ (p z : ℤ) ∣ k)
    (hlt : ∀ z ∈ pending, ∀ c, U c < p z) :
    (rareOmissionChoices choices pending
      (fun z c => ¬ p z ∣ D z c ∧ r z + (k : ZMod (p z)) * (D z c : ZMod (p z)) = 0)).card ≤
      pending.card := by
  apply rare_omission_choices_card_le
  intro z hz c hc d hd hcz hdz
  exact modular_complementary_omission_unique (hp z) U (D z) hU (hlt z hz)
    (F z) (hfactor z) (r z) k (hk z hz) hcz.1 hcz.2 hdz.2
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeFullProduct {G : Type*} [Fintype G]
    (S : G → Finset ℕ) : ℕ := ∏ g, ∏ p ∈ S g, p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeRetainedProduct {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell : ℕ) (A : PrimeOmissionChoices S ell) : ℕ :=
  ∏ g, ∏ p ∈ S g \ (A g).val, p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeOmissionDilation {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell D_B : ℕ) (A : PrimeOmissionChoices S ell) : ℕ :=
  D_B * primeRetainedProduct S ell A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_omission_mul_retained_eq_full {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell : ℕ) (A : PrimeOmissionChoices S ell) :
    primeOmissionProduct S ell A * primeRetainedProduct S ell A = primeFullProduct S := by
  unfold primeOmissionProduct primeRetainedProduct primeFullProduct
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  rw [mul_comm]
  exact prod_sdiff (mem_powersetCard.mp (A g).property).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_omission_mul_dilation_eq {G : Type*} [Fintype G]
    (S : G → Finset ℕ) (ell D_B : ℕ) (A : PrimeOmissionChoices S ell) :
    primeOmissionProduct S ell A * primeOmissionDilation S ell D_B A =
      D_B * primeFullProduct S := by
  unfold primeOmissionDilation
  rw [mul_left_comm, prime_omission_mul_retained_eq_full]
end
section
open Finset
end
section
open Finset
end
section
open Finset
open scoped Classical
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem succ_le_choose_add (ell J : ℕ) (hell : 0 < ell) :
    J + 1 ≤ (J + ell).choose ell := by
  calc
    J + 1 = (J + 1).choose J := (Nat.choose_succ_self_right J).symm
    _ ≤ (J + ell).choose J := Nat.choose_le_choose J (by omega)
    _ = (J + ell).choose ell := Nat.choose_symm_add
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_choose_add_atTop (ell : ℕ) (hell : 0 < ell) :
    Tendsto (fun J : ℕ => (J + ell).choose ell) atTop atTop := by
  apply tendsto_atTop_mono (fun J => (Nat.le_succ J).trans (succ_le_choose_add ell J hell))
  exact tendsto_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tendsto_log_choose_add_atTop (ell : ℕ) (hell : 0 < ell) :
    Tendsto (fun J : ℕ => Real.log (((J + ell).choose ell : ℕ) : ℝ)) atTop atTop := by
  exact Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp
      (tendsto_choose_add_atTop ell hell))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_log_choose_add_gt_ge (ell : ℕ) (hell : 0 < ell) (K : ℝ) (J₀ : ℕ) :
    ∃ J : ℕ, J₀ ≤ J ∧ K < Real.log (((J + ell).choose ell : ℕ) : ℝ) :=
  ((eventually_ge_atTop J₀).and
    ((tendsto_log_choose_add_atTop ell hell).eventually_gt_atTop K)).exists
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_average_of_equal_fiber_card {Ω T : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [DecidableEq T] (q : Ω → T)
    (hcard : ∀ t u : T, Fintype.card {a : Ω // q a = t} = Fintype.card {a : Ω // q a = u})
    (f : T → ℝ) :
    (∑ a : Ω, f (q a)) / (Fintype.card Ω : ℝ) =
      (∑ t : T, f t) / (Fintype.card T : ℝ) := by
  let a₀ : Ω := Classical.choice inferInstance
  let m : ℕ := Fintype.card {a : Ω // q a = q a₀}
  have hm : ∀ t : T, Fintype.card {a : Ω // q a = t} = m := fun t => hcard t (q a₀)
  have hmpos : 0 < m := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨a₀, rfl⟩⟩
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hmpos)
  have hsum : ∀ f : T → ℝ, (∑ a : Ω, f (q a)) = (m : ℝ) * ∑ t : T, f t := by
    intro f
    rw [← Fintype.sum_fiberwise' q f]
    simp only [sum_const, card_univ, hm, nsmul_eq_mul]
    rw [← mul_sum]
  have htotal : (Fintype.card Ω : ℝ) = (m : ℝ) * (Fintype.card T : ℝ) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one] using hsum (fun _ => 1)
  rw [hsum f, htotal]
  exact mul_div_mul_left _ _ hmne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev UniformOmissionSubsets (α : Type*) [Fintype α] (ell : ℕ) :=
  ↥((univ : Finset α).powersetCard ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def permutedOmissionSubset {α : Type*} [Fintype α] {ell : ℕ}
    (s : Finset α) (hs : s.card = ell) (σ : Equiv.Perm α) : UniformOmissionSubsets α ell :=
  ⟨s.map σ.toEmbedding, mem_powersetCard.mpr ⟨subset_univ _, by simpa only [card_map] using hs⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_omission_subsets_card (α : Type*) [Fintype α] (ell : ℕ) :
    Fintype.card (UniformOmissionSubsets α ell) = (Fintype.card α).choose ell := by
  simp only [UniformOmissionSubsets, Fintype.card_coe, card_powersetCard, card_univ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem permuted_omission_fiber_card_eq {α : Type*} [Fintype α] {ell : ℕ}
    (s : Finset α) (hs : s.card = ell) (t u : UniformOmissionSubsets α ell) :
    Fintype.card {σ : Equiv.Perm α // permutedOmissionSubset s hs σ = t} =
      Fintype.card {σ : Equiv.Perm α // permutedOmissionSubset s hs σ = u} := by
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_map_finset_eq t.val u.val
    ((mem_powersetCard.mp t.property).2.trans (mem_powersetCard.mp u.property).2.symm)
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.mulLeft τ) ?_
  intro σ
  constructor
  · intro hσ
    apply Subtype.ext
    have hv : s.map σ.toEmbedding = t.val := congrArg Subtype.val hσ
    change s.map (τ * σ).toEmbedding = u.val
    calc
      s.map (τ * σ).toEmbedding = (s.map σ.toEmbedding).map τ.toEmbedding := by
        rw [map_map]
        rfl
      _ = u.val := by rw [hv, hτ]
  · intro hσ
    apply Subtype.ext
    apply (map_injective τ.toEmbedding)
    have hv : s.map (τ * σ).toEmbedding = u.val := congrArg Subtype.val hσ
    change (s.map σ.toEmbedding).map τ.toEmbedding = t.val.map τ.toEmbedding
    rw [hτ, map_map]
    exact hv
end
section
open Finset
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pointwiseMapFiberEquiv {G Ω T : Type*} (q : Ω → T) (t : G → T) :
    {a : G → Ω // (fun g => q (a g)) = t} ≃ (∀ g, {a : Ω // q a = t g}) where
  toFun a g := ⟨a.val g, congrFun a.property g⟩
  invFun a := ⟨fun g => (a g).val, funext (fun g => (a g).property)⟩
  left_inv a := by
    apply Subtype.ext
    rfl
  right_inv a := by
    funext g
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pointwise_map_fiber_card {G Ω T : Type*}
    [Fintype G] [Fintype Ω] [DecidableEq T] (q : Ω → T) (t : G → T) :
    Fintype.card {a : G → Ω // (fun g => q (a g)) = t} =
      ∏ g, Fintype.card {a : Ω // q a = t g} := by
  rw [← Fintype.card_pi]
  exact Fintype.card_congr (pointwiseMapFiberEquiv q t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pointwise_map_fiber_card_eq {G Ω T : Type*}
    [Fintype G] [Fintype Ω] [DecidableEq T] (q : Ω → T)
    (hcard : ∀ t u : T, Fintype.card {a : Ω // q a = t} = Fintype.card {a : Ω // q a = u})
    (t u : G → T) :
    Fintype.card {a : G → Ω // (fun g => q (a g)) = t} =
      Fintype.card {a : G → Ω // (fun g => q (a g)) = u} := by
  rw [pointwise_map_fiber_card, pointwise_map_fiber_card]
  exact prod_congr rfl (fun g _ => hcard (t g) (u g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_pointwise_average_of_equal_fiber_card {G Ω T : Type*}
    [Fintype G] [Fintype Ω] [Nonempty Ω] [Fintype T] [DecidableEq T]
    (q : Ω → T)
    (hcard : ∀ t u : T, Fintype.card {a : Ω // q a = t} = Fintype.card {a : Ω // q a = u})
    (f : (G → T) → ℝ) :
    (∑ a : G → Ω, f (fun g => q (a g))) / (Fintype.card (G → Ω) : ℝ) =
      (∑ t : G → T, f t) / ((Fintype.card T) ^ Fintype.card G : ℕ) := by
  have h := uniform_average_of_equal_fiber_card
    (Ω := G → Ω) (T := G → T) (fun a g => q (a g))
    (fun t u => pointwise_map_fiber_card_eq q hcard t u) f
  simpa only [Fintype.card_pi, prod_const, card_univ] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GroupedOmissionSubsets (G α : Type*) [Fintype α] (ell : ℕ) :=
  G → UniformOmissionSubsets α ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def groupedPermutedOmissions {G α : Type*} [Fintype α] {ell : ℕ}
    (s : Finset α) (hs : s.card = ell) (σ : G → Equiv.Perm α) :
    GroupedOmissionSubsets G α ell := fun g => permutedOmissionSubset s hs (σ g)
section
variable
  {G α : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : Fintype α]
  {ell : ℕ}
  (s : Finset α)
  (hs : s.card = ell)
include G α sharedInstance1 sharedInstance2 ell s hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_uniform_omission_average  (f : GroupedOmissionSubsets G α ell → ℝ) :
    (∑ σ : G → Equiv.Perm α, f (groupedPermutedOmissions s hs σ)) /
        (Fintype.card (G → Equiv.Perm α) : ℝ) =
      (∑ t : GroupedOmissionSubsets G α ell, f t) /
        (((Fintype.card α).choose ell) ^ Fintype.card G : ℕ) := by
  unfold groupedPermutedOmissions
  have h := uniform_pointwise_average_of_equal_fiber_card
    (G := G) (Ω := Equiv.Perm α) (T := UniformOmissionSubsets α ell)
    (permutedOmissionSubset s hs) (fun t u => permuted_omission_fiber_card_eq s hs t u) f
  simpa only [uniform_omission_subsets_card] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_uniform_bad_omission_fraction  (bad : Finset (GroupedOmissionSubsets G α ell)) :
    ((univ.filter (fun σ : G → Equiv.Perm α => groupedPermutedOmissions s hs σ ∈ bad)).card : ℝ) /
        (Fintype.card (G → Equiv.Perm α) : ℝ) =
      (bad.card : ℝ) / (((Fintype.card α).choose ell) ^ Fintype.card G : ℕ) := by
  have h := grouped_uniform_omission_average s hs (fun t => if t ∈ bad then 1 else 0)
  simpa only [sum_boole, filter_mem_eq_inter, univ_inter] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_uniform_bad_omission_fraction_le  (bad : Finset (GroupedOmissionSubsets G α ell))
    (B : ℕ) (hbad : bad.card ≤ B) :
    ((univ.filter (fun σ : G → Equiv.Perm α => groupedPermutedOmissions s hs σ ∈ bad)).card : ℝ) /
        (Fintype.card (G → Equiv.Perm α) : ℝ) ≤
      (B : ℝ) / (((Fintype.card α).choose ell) ^ Fintype.card G : ℕ) := by
  rw [grouped_uniform_bad_omission_fraction]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hbad) (Nat.cast_nonneg _)
end
end
section
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_one_div_mul_log {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    (∫ x in A..B, 1 / (x * Real.log x)) = Real.log (Real.log B) - Real.log (Real.log A) := by
  simpa only [one_div, mul_inv, div_eq_mul_inv, one_mul] using
    integral_inv_div_log hA (hA.trans_le hAB)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_one_div_mul_log_exp {t lam : ℝ} (ht : 0 < t) (hlam : 1 ≤ lam) :
    (∫ x in Real.exp t..Real.exp (lam * t), 1 / (x * Real.log x)) = Real.log lam := by
  rw [integral_one_div_mul_log (Real.one_lt_exp_iff.mpr ht)
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left ht.le hlam)), Real.log_exp, Real.log_exp,
    Real.log_mul (by positivity) ht.ne']
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_counting_lower_constant_pos : 0 < Real.log 2 / 2 := by positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_counting_upper_constant_pos : 0 < Real.log 4 + 1 := by positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_primeCounting_chebyshev_bounds :
    ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := by
  have hlog : Tendsto (fun x : ℝ => Real.log (x + 2) / x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, pow_one, one_mul, add_neg_cancel_right] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_id)
  have hsmall : ∀ᶠ x : ℝ in atTop, Real.log (x + 2) / x < Real.log 2 / 4 :=
    hlog.eventually_lt_const (by positivity)
  filter_upwards [hsmall, eventually_ge_atTop (4 : ℝ),
    Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)] with x hx hx4 hupper
  refine ⟨?_, hupper⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlog2 : 0 < Real.log 2 := by positivity
  have hsmall' := (div_lt_iff₀ hx0).mp hx
  apply le_trans ?_ (Chebyshev.pi_ge' hx1)
  apply div_le_div_of_nonneg_right _ (Real.log_pos hx1).le
  nlinarith
end
section
open Finset MeasureTheory
open Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeBand (A B : ℝ) : Finset ℕ :=
  (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeBandHarmonic (A B : ℝ) : ℝ :=
  ∑ p ∈ primeBand A B, 1 / (p : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeCountingReal (x : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x⌋₊ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_primeBand_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (p : ℕ) :
    p ∈ primeBand A B ↔ p.Prime ∧ A < (p : ℝ) ∧ (p : ℝ) ≤ B := by
  simp only [primeBand, mem_filter, mem_Ioc, Nat.floor_lt hA, Nat.le_floor_iff hB]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeCountingReal_eq_sum (x : ℝ) :
    primeCountingReal x = ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then (1 : ℝ) else 0 := by
  rw [sum_boole]
  simp only [primeCountingReal, Nat.primeCounting, Nat.primeCounting',
    Nat.count_eq_card_filter_range, Nat.range_succ_eq_Icc_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_nonneg (A B : ℝ) : 0 ≤ primeBandHarmonic A B := by
  exact sum_nonneg (fun _ _ => by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeCountingReal_nonneg (x : ℝ) : 0 ≤ primeCountingReal x := by
  exact Nat.cast_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_counting_quotient_intervalIntegrable {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    IntervalIntegrable (fun t => primeCountingReal t / t^2) volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAB]
  have hg : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc A B) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hA.trans_le ht.1)
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have h := integrableOn_mul_sum_Icc (fun n => if n.Prime then (1 : ℝ) else 0) hA.le hg (m := 0)
  simpa only [← primeCountingReal_eq_sum, div_eq_mul_inv, mul_comm] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeBandHarmonic_eq_abel {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    primeBandHarmonic A B = primeCountingReal B / B - primeCountingReal A / A +
      ∫ t in A..B, primeCountingReal t / t^2 := by
  let c : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  have hc (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊, c n) = primeCountingReal x :=
    (primeCountingReal_eq_sum x).symm
  have hd : ∀ t ∈ Set.Icc A B, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hA.trans_le ht.1)
    fun_prop
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc A B) := by
    simp only [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hA.trans_le ht.1)
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have hs := sum_mul_eq_sub_sub_integral_mul c hA.le hAB hd hi
  have hl : (∑ n ∈ Ioc ⌊A⌋₊ ⌊B⌋₊, (n : ℝ)⁻¹ * c n) = primeBandHarmonic A B := by
    simp only [primeBandHarmonic, primeBand, sum_filter, c, mul_ite, mul_one, mul_zero, one_div]
  have he : (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t * ∑ n ∈ Icc 0 ⌊t⌋₊, c n) =
      (fun t => -(primeCountingReal t / t^2)) := by
    funext t
    rw [deriv_inv, hc]
    ring
  rw [hl, hc, hc, he, integral_neg, ← intervalIntegral.integral_of_le hAB, sub_neg_eq_add] at hs
  simpa only [div_eq_mul_inv, mul_comm] using hs
end
end Bounty
end
