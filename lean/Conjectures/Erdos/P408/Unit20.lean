import Conjectures.Erdos.P408.Unit10
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit13
import Conjectures.Erdos.P408.Unit15
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit17
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit19
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit3
import Conjectures.Erdos.P408.Unit4
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit6
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Finite.Prod
import Mathlib.CategoryTheory.Countable
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Topology.Separation.CompletelyRegular

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma edgeSymmetryFactor_pos (P: PrimeGroups) (M: ℕ) :
    0 < Erdos821.S2Core.edgeSymmetryFactor P M := by
  unfold Erdos821.S2Core.edgeSymmetryFactor
  have hcard : 0 < (Fintype.card (P.Permutations M) : ℝ) := by
    have h1 : 0 < Fintype.card (P.Permutations M) := Fintype.card_pos
    exact Nat.cast_pos.mpr h1
  positivity
lemma edgeSymmetryFactor_ne_zero (P: PrimeGroups) (M: ℕ) :
    Erdos821.S2Core.edgeSymmetryFactor P M ≠ 0 :=
  ne_of_gt (edgeSymmetryFactor_pos P M)
lemma absKernel_eq (A: Model F P J m) (n: ℕ) (rho theta: ℝ) (i: Fin n)
    (s t : P.MemoryState (J + F.ell)) :
    Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t =
      Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) * ∑ c : Erdos821.S2Core.EdgeChoice A s,
        if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0 := rfl
lemma row_kernel_support_subset (A: Model F P J m) {n: ℕ} (rho theta: ℝ) (i: Fin n)
    (s : P.MemoryState (J + F.ell)) :
    {t | Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} ⊆
      {t | ∃ c : Erdos821.S2Core.EdgeChoice A s, Erdos821.S2Core.edgeChoiceValid A .all i s t c} := by
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [absKernel_eq] at ht
  have hfac := edgeSymmetryFactor_ne_zero P (J + F.ell)
  have hsum : (∑ c : Erdos821.S2Core.EdgeChoice A s, if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) ≠ 0 := by
    intro h0
    apply ht
    rw [h0, mul_zero]
  by_contra hnone
  push Not at hnone
  have hall : ∀ c : Erdos821.S2Core.EdgeChoice A s, (if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    intro c
    have hn := hnone c
    simp [hn]
  have hsum0 : (∑ c : Erdos821.S2Core.EdgeChoice A s, if Erdos821.S2Core.edgeChoiceValid A .all i s t c then ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ else 0) = 0 := by
    simp [hall]
  exact hsum hsum0
lemma row_kernel_set_finite (A: Model F P J m) {n: ℕ} (rho theta: ℝ) (i: Fin n)
    (s : P.MemoryState (J + F.ell)) :
    Set.Finite {t | Erdos821.S2Core.absoluteMemoryEdgeKernel A n rho theta i .all s t ≠ 0} := by
  exact (row_valid_set_finite A i s).subset (row_kernel_support_subset A rho theta i s)
lemma row_summable (F: FixedData) (r: MemoryParameters F)
    (A : Model F P J m) (n : ℕ) (theta : ℝ) (i : Fin n)
    (s : P.MemoryState (J + F.ell)) :
    Summable (fun t => ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) := by
  classical
  have hfin := row_kernel_set_finite A r.rho theta i s
  have hw : ∀ t : P.MemoryState (J + F.ell), P.memoryWeight r.v t ≠ 0 := by
    intro t
    unfold PrimeGroups.memoryWeight
    apply pow_ne_zero
    have hv : 0 < r.v := lt_trans zero_lt_one r.v_gt
    exact ne_of_gt hv
  have hsup : Function.support (fun t => ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) ⊆
      {t | Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t ≠ 0} := by
    intro t ht
    simp only [Function.support, Set.mem_ofPred_eq] at ht ⊢
    intro h0
    apply ht
    rw [h0]
    simp
  have hfin2 : Function.HasFiniteSupport (fun t => ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A n r.rho theta i .all s t : ℝ) : ℂ)‖ * P.memoryWeight r.v t) :=
    hfin.subset hsup
  exact summable_of_hasFiniteSupport hfin2
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
lemma small_zeros_ge (P: PrimeGroups) {M: ℕ} (y: P.SmallResidues) (a: P.Labels M)
    (hphys : P.smallPhysical y a) (g : P.SmallGroup) :
    M ≤ ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) := by
  classical
  obtain ⟨hinj, hzero⟩ := hphys g
  have hsub : Finset.image (a g.val) Finset.univ ⊆ Finset.univ.filter (fun p : P.Prime g.val => y g p = 0) := by
    intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hzero i
  have hcard_range : (Finset.image (a g.val) Finset.univ).card = M := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc M = (Finset.image (a g.val) Finset.univ).card := hcard_range.symm
    _ ≤ ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card) := Finset.card_le_card hsub
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
lemma smallDamping_le_one {P: PrimeGroups} {F: FixedData} {J: ℕ}
    (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (hphys : P.smallPhysical y a) :
    Erdos821.S2Core.smallDamping F J y ≤ 1 := by
  classical
  unfold Erdos821.S2Core.smallDamping
  have hexp_nonneg : (0:ℝ) ≤ (((Erdos821.S2Core.smallOmega y : ℝ) - ((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ)) / 2) := by
    have hge : (((J : ℝ) + (F.ell : ℝ)) * (Fintype.card P.SmallGroup : ℝ) ≤ (Erdos821.S2Core.smallOmega y : ℝ)) := by
      have h1 : ∀ g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ))) ≤
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) := by
        intro g
        have hle : J + F.ell ≤ (Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card :=
          small_zeros_ge P y a hphys g
        have hcast : (((J + F.ell : ℕ)) : ℝ) = ((J : ℝ) + (F.ell : ℝ)) := by
          push_cast
          ring_nf
        rw [← hcast]
        exact Nat.cast_le.mpr hle
      have hsum : ∑ _g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ))) ≤ ∑ g : P.SmallGroup,
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro g _
        exact h1 g
      have lhs_eq : ∑ _g : P.SmallGroup, (((J : ℝ) + (F.ell : ℝ)))
          = (((J : ℝ) + (F.ell : ℝ))) * (Fintype.card P.SmallGroup : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have rhs_eq : ∑ g : P.SmallGroup,
          ((Finset.univ.filter (fun p : P.Prime g.val => y g p = 0)).card : ℝ)
          = (Erdos821.S2Core.smallOmega y : ℝ) := by
        unfold Erdos821.S2Core.smallOmega
        rw [Nat.cast_sum]
      rw [lhs_eq, rhs_eq] at hsum
      exact hsum
    linarith
  have hq0 : (0:ℝ) ≤ F.q := F.q_pos.le
  have hq1 : F.q ≤ 1 := F.q_lt.le
  exact Real.rpow_le_one hq0 hq1 hexp_nonneg
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
lemma pow_mul_rho_bound_aux (rho: ℝ) (hrho0: 0 < rho) (hrho1: rho < 1) (A: ℕ) (hA: 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, (z : ℝ) ^ A * rho ^ z ≤ C := by
  classical
  have hlog : Real.log rho < 0 := by
    have h1 : Real.log rho < Real.log 1 := Real.log_lt_log hrho0 hrho1
    simpa using h1
  let δ : ℝ := -Real.log rho / 2
  have hδ : 0 < δ := by
    unfold δ
    linarith
  let e1 : ℝ := Real.exp 1
  have he1 : 1 < e1 := by
    have h := Real.add_one_le_exp 1
    norm_num at h
    linarith
  have he1pos : 0 < e1 := lt_trans zero_lt_one he1
  let C0 : ℝ := (A / (e1 * δ)) ^ A
  have hC0pos : 0 < C0 := by
    unfold C0
    apply pow_pos
    apply div_pos
    · exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hA)
    · exact mul_pos he1pos hδ
  have key : ∀ z : ℕ, (z : ℝ) ^ A ≤ C0 * Real.exp (δ * z) := by
    intro z
    have hy : (δ * z / (A : ℝ)) ≤ Real.exp (δ * z / A - 1) := by
      have h := Real.add_one_le_exp (δ * (z : ℝ) / A - 1)
      have heq : (δ * (z : ℝ) / (A : ℝ) - 1) + 1 = δ * z / (A : ℝ) := by ring_nf
      rw [heq] at h
      exact h
    have hexp : Real.exp (δ * (z : ℝ) / (A : ℝ) - 1) = Real.exp (δ * z / (A : ℝ)) / e1 := by
      rw [Real.exp_sub]
    rw [hexp] at hy
    have hApos : (0:ℝ) < (A : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hA)
    have hz_le : (z : ℝ) ≤ (A / (e1 * δ)) * Real.exp (δ * z / (A : ℝ)) := by
      have h1 : ((A : ℝ) / δ) * (δ * (z : ℝ) / (A : ℝ)) ≤ ((A : ℝ) / δ) * (Real.exp (δ * z / (A : ℝ)) / e1) := by
        apply mul_le_mul_of_nonneg_left hy
        apply div_nonneg hApos.le hδ.le
      have lhs : ((A : ℝ) / δ) * (δ * (z : ℝ) / (A : ℝ)) = (z : ℝ) := by
        field_simp
      have rhs : ((A : ℝ) / δ) * (Real.exp (δ * z / (A : ℝ)) / e1) = (A / (e1 * δ)) * Real.exp (δ * z / (A : ℝ)) := by
        field_simp
      rw [lhs, rhs] at h1
      exact h1
    have hz_nonneg : (0:ℝ) ≤ (z : ℝ) := Nat.cast_nonneg _
    have hC_nonneg : (0:ℝ) ≤ (A / (e1 * δ)) * Real.exp (δ * (z : ℝ) / (A : ℝ)) := by
      apply mul_nonneg
      · apply div_nonneg hApos.le (mul_nonneg he1pos.le hδ.le)
      · exact (Real.exp_pos _).le
    have hpow := pow_le_pow_left₀ hz_nonneg hz_le A
    have hexpA : ((A / (e1 * δ)) * Real.exp (δ * (z : ℝ) / (A : ℝ))) ^ A =
        C0 * Real.exp (δ * (z : ℝ)) := by
      unfold C0
      rw [mul_pow]
      congr 1
      have h2 := Real.exp_nat_mul (δ * (z : ℝ) / (A : ℝ)) A
      have heq : (A : ℝ) * (δ * (z : ℝ) / (A : ℝ)) = δ * (z : ℝ) := by
        field_simp
      rw [heq] at h2
      exact h2.symm
    rw [hexpA] at hpow
    exact hpow
  have rho_eq : ∀ z : ℕ, rho ^ z = Real.exp (Real.log rho * (z : ℝ)) := by
    intro z
    have h1 : rho ^ ((z : ℝ)) = Real.exp (Real.log rho * (z : ℝ)) := Real.rpow_def_of_pos hrho0 _
    have h2 : rho ^ ((z : ℝ)) = rho ^ z := Real.rpow_natCast rho z
    rw [h2] at h1
    exact h1
  refine ⟨C0, hC0pos, fun z => ?_⟩
  have hz := key z
  have hr := rho_eq z
  calc (z : ℝ) ^ A * rho ^ z
      = (z : ℝ) ^ A * Real.exp (Real.log rho * z) := by rw [hr]
    _ ≤ (C0 * Real.exp (δ * z)) * Real.exp (Real.log rho * z) := by
        apply mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ = C0 * (Real.exp (δ * z) * Real.exp (Real.log rho * z)) := by ring_nf
    _ = C0 * Real.exp ((δ + Real.log rho) * z) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
    _ ≤ C0 * 1 := by
        apply mul_le_mul_of_nonneg_left _ hC0pos.le
        have hexp_nonpos : (δ + Real.log rho) * (z : ℝ) ≤ 0 := by
          have hsum : δ + Real.log rho = Real.log rho / 2 := by
            unfold δ
            ring_nf
          rw [hsum]
          apply mul_nonpos_of_nonpos_of_nonneg
          · linarith
          · exact Nat.cast_nonneg _
        have hle : Real.exp ((δ + Real.log rho) * z) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr hexp_nonpos
        exact hle
    _ = C0 := by ring_nf
lemma pow_mul_rho_bound (rho: ℝ) (hrho0: 0 < rho) (hrho1: rho < 1) (Amax: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ) (_ : a ≤ Amax) (z : ℕ), (z : ℝ) ^ a * rho ^ z ≤ C := by
  classical
  by_cases hMax : Amax = 0
  · subst hMax
    refine ⟨1, zero_lt_one, fun a ha z => ?_⟩
    have ha0 : a = 0 := Nat.le_zero.mp ha
    subst ha0
    simp
    have hrho_le : rho ^ z ≤ (1:ℝ) := pow_le_one₀ hrho0.le hrho1.le
    simpa using hrho_le
  ·
    have hAmax_pos : 1 ≤ Amax := Nat.one_le_iff_ne_zero.mpr hMax
    obtain ⟨Cmax, hCmax_pos, hCmax⟩ := pow_mul_rho_bound_aux rho hrho0 hrho1 Amax hAmax_pos
    refine ⟨1 + Cmax, by linarith, fun a ha z => ?_⟩
    have hz_a_le : (z : ℝ) ^ a ≤ 1 + (z : ℝ) ^ Amax := by
      by_cases hz0 : (z : ℝ) = 0
      ·
        have h0a : (z : ℝ) ^ a ≤ (1:ℝ) := by
          rw [hz0]
          exact pow_le_one₀ le_rfl zero_le_one
        have hnonneg : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
        have h1A : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
        linarith
      ·
        have hz_ge : (1:ℝ) ≤ (z : ℝ) := by
          have hzn : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr (fun h => hz0 (by simp [h]))
          exact Nat.one_le_cast.mpr hzn
        have hpow_le : (z : ℝ) ^ a ≤ (z : ℝ) ^ Amax := pow_le_pow_right₀ hz_ge ha
        have h1A : (0:ℝ) ≤ (z : ℝ) ^ Amax := pow_nonneg (Nat.cast_nonneg _) _
        linarith
    have hrho_le_one : rho ^ z ≤ (1:ℝ) := pow_le_one₀ hrho0.le hrho1.le
    calc (z : ℝ) ^ a * rho ^ z
        ≤ (1 + (z : ℝ) ^ Amax) * rho ^ z := by
          apply mul_le_mul_of_nonneg_right hz_a_le (pow_nonneg hrho0.le _)
      _ = rho ^ z + (z : ℝ) ^ Amax * rho ^ z := by ring_nf
      _ ≤ 1 + Cmax := by
          apply add_le_add hrho_le_one (hCmax z)
lemma descFactorial_le_pow (z a: ℕ): ((z.descFactorial a: ℕ): ℝ) ≤ (z: ℝ) ^ a := by
  have h := Nat.descFactorial_le_pow z a
  have hcast : ((z.descFactorial a : ℕ) : ℝ) ≤ (((z ^ a : ℕ)) : ℝ) := Nat.cast_le.mpr h
  rwa [Nat.cast_pow] at hcast
end Erdos821.P3Edge
end
end

section
open scoped BigOperators
open Filter Topology
open scoped Classical
namespace Erdos821.GraphLemmas
theorem tendsto_pow_mul_geometric (k: ℕ) (r: ℝ) (hr: ‖r‖ < 1) :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) atTop (𝓝 0) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hco : Tendsto (fun n : ℕ => ((n : ℝ) ^ k * r ^ n)) Filter.cofinite (𝓝 0) :=
    hsumm.tendsto_cofinite_zero
  rwa [Nat.cofinite_eq_atTop] at hco
theorem bounded_pow_mul_geometric (k: ℕ) (r: ℝ) (hr0: 0 ≤ r) (hr1: r < 1) :
    ∃ C, ∀ n : ℕ, ((n : ℝ) ^ k * r ^ n) ≤ C := by
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have htend := tendsto_pow_mul_geometric k r hr_norm
  have hbdd : Bornology.IsBounded (Set.range (fun n : ℕ => ((n : ℝ) ^ k * r ^ n))) :=
    Metric.isBounded_range_of_tendsto _ htend
  rw [Metric.isBounded_range_iff] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C + (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)), ?_⟩
  intro n
  have hdist := hC n 0
  have hle : ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) ≤ C := by
    calc ((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))
        ≤ |((n : ℝ) ^ k * r ^ n) - (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ))| := le_abs_self _
      _ = dist (((n : ℝ) ^ k * r ^ n)) (((0 : ℕ) : ℝ) ^ k * r ^ (0 : ℕ)) := by
          rw [Real.dist_eq]
      _ ≤ C := hdist
  linarith
theorem sqrt_pow_eq (q: ℝ) (hq: 0 < q) (z: ℕ) :
    q ^ (((z : ℕ) : ℝ) / 2) = (Real.sqrt q) ^ z := by
  have hq0 : 0 ≤ q := le_of_lt hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
  congr 1
  ring
theorem vinv_bound (v V: ℝ) (hv: 0 < v) (hV: v ≤ V) (t tMax: ℕ) (ht: t ≤ tMax) :
    V ^ (-(t : ℤ)) ≤ max 1 ((v⁻¹) ^ tMax) := by
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hVt : 0 < V ^ t := pow_pos hVpos t
  have hvt : 0 < v ^ t := pow_pos hv t
  have hle : v ^ t ≤ V ^ t := pow_le_pow_left₀ (le_of_lt hv) hV t
  have hVinv : V ^ (-(t : ℤ)) = ((V ^ t)⁻¹) := by
    rw [zpow_neg, zpow_natCast]
  have hvinv : ((V ^ t)⁻¹) ≤ ((v ^ t)⁻¹) := by
    rw [inv_le_inv₀ hVt hvt]
    exact hle
  have hvinv2 : ((v ^ t)⁻¹) = (v⁻¹) ^ t := by
    rw [inv_pow]
  rw [hvinv2] at hvinv
  rw [hVinv]
  have hmax : (v⁻¹) ^ t ≤ max 1 ((v⁻¹) ^ tMax) := by
    by_cases hge : 1 ≤ v⁻¹
    · have hmono : (v⁻¹) ^ t ≤ (v⁻¹) ^ tMax :=
        pow_le_pow_right₀ hge ht
      calc (v⁻¹) ^ t ≤ (v⁻¹) ^ tMax := hmono
        _ ≤ max 1 ((v⁻¹) ^ tMax) := le_max_right _ _
    · have hlt : v⁻¹ < 1 := lt_of_not_ge hge
      have hv0 : 0 ≤ v⁻¹ := le_of_lt (inv_pos.mpr hv)
      have hle1 : (v⁻¹) ^ t ≤ 1 := pow_le_one₀ hv0 (le_of_lt hlt)
      calc (v⁻¹) ^ t ≤ 1 := hle1
        _ ≤ max 1 ((v⁻¹) ^ tMax) := le_max_left _ _
  exact le_trans hvinv hmax
theorem desc_le (z t tMax: ℕ) (ht: t ≤ tMax) :
    (z + t).descFactorial t ≤ (z + tMax) ^ tMax := by
  have h1 : (z + t).descFactorial t ≤ (z + t) ^ t :=
    Nat.descFactorial_le_pow _ _
  have h2 : (z + t) ^ t ≤ (z + tMax) ^ t := by
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add_left ht z
  have h3 : (z + tMax) ^ t ≤ (z + tMax) ^ tMax := by
    by_cases hb : 1 ≤ z + tMax
    · exact Nat.pow_le_pow_right hb ht
    · have h0 : z + tMax = 0 := Nat.lt_one_iff.mp (lt_of_not_ge hb)
      have hz : z = 0 := by omega
      have htM : tMax = 0 := by omega
      subst hz; subst htM
      have ht0 : t = 0 := Nat.le_zero.mp ht
      subst ht0
      simp
  exact le_trans (le_trans h1 h2) h3
theorem bounded_shifted (tMax: ℕ) (r: ℝ) (hr0: 0 ≤ r) (hr1: r < 1) :
    ∃ C, ∀ z : ℕ, ((((z + tMax : ℕ) : ℝ) ^ tMax) * r ^ z) ≤ C := by
  choose C hC using fun m => bounded_pow_mul_geometric m r hr0 hr1
  refine ⟨∑ m ∈ Finset.range (tMax + 1),
    ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) * C m), ?_⟩
  intro z
  have hexpand : ((((z + tMax : ℕ) : ℝ) ^ tMax)) =
      ∑ m ∈ Finset.range (tMax + 1),
        ((z : ℝ) ^ m * (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) := by
    rw [Nat.cast_add, add_pow]
  rw [hexpand, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  have hbound := hC m z
  have hnonneg : 0 ≤ (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) := by
    positivity
  calc ((z : ℝ) ^ m * (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) * r ^ z
      = ((z : ℝ) ^ m * r ^ z) * ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) := by ring
    _ ≤ C m * ((tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound hnonneg
    _ = (tMax : ℝ) ^ (tMax - m) * (tMax.choose m : ℝ) * C m := by ring
end Erdos821.GraphLemmas
namespace Erdos821.Blueprint.Graph
theorem damped_factorial_bound (q v: ℝ) (hq: 0 < q) (hq' : q < 1) (hv: 0 < v)
    (tMax : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (t z : ℕ) (V : ℝ), t ≤ tMax → v ≤ V →
      V ^ (-(t : ℤ)) * ((z + t).descFactorial t : ℝ) * q ^ ((z : ℝ) / 2) ≤ C := by
  set r : ℝ := Real.sqrt q with hr_def
  have hr0 : 0 ≤ r := Real.sqrt_nonneg q
  have hr1 : r < 1 := by
    have hlt : Real.sqrt q < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (le_of_lt hq) hq'
    rwa [Real.sqrt_one] at hlt
  have hr_pow : ∀ z : ℕ, q ^ (((z : ℕ) : ℝ) / 2) = r ^ z :=
    fun z => Erdos821.GraphLemmas.sqrt_pow_eq q hq z
  obtain ⟨C0, hC0⟩ := Erdos821.GraphLemmas.bounded_shifted tMax r hr0 hr1
  set Cv : ℝ := max 1 ((v⁻¹) ^ tMax) with hCv_def
  have hCv_pos : 0 < Cv := lt_max_iff.mpr (Or.inl one_pos)
  have hCv_ge : ∀ t : ℕ, t ≤ tMax → ∀ V : ℝ, v ≤ V → V ^ (-(t : ℤ)) ≤ Cv := by
    intro t ht V hV
    have hle := Erdos821.GraphLemmas.vinv_bound v V hv hV t tMax ht
    rw [hCv_def]
    exact hle
  have hC0_nonneg : 0 ≤ C0 := by
    have h0 := hC0 0
    have hterm_nonneg : 0 ≤ ((((0 + tMax : ℕ) : ℝ) ^ tMax) * r ^ (0 : ℕ)) := by
      positivity
    linarith
  refine ⟨max 1 (Cv * C0), lt_max_iff.mpr (Or.inl one_pos), ?_⟩
  intro t z V ht hV
  have hVle := hCv_ge t ht V hV
  have hdesc_nat : (z + t).descFactorial t ≤ (z + tMax) ^ tMax :=
    Erdos821.GraphLemmas.desc_le z t tMax ht
  have hdescR : (((z + t).descFactorial t : ℕ) : ℝ) ≤ ((((z + tMax : ℕ)) : ℝ) ^ tMax) := by
    exact_mod_cast hdesc_nat
  have hr_eq := hr_pow z
  have hshift := hC0 z
  have hVpos : 0 < V := lt_of_lt_of_le hv hV
  have hVpow_pos : 0 < V ^ (-(t : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    exact inv_pos.mpr (pow_pos hVpos t)
  have hdesc_nonneg : 0 ≤ (((z + t).descFactorial t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq_nonneg : 0 ≤ q ^ (((z : ℕ) : ℝ) / 2) := le_of_lt (Real.rpow_pos_of_pos hq _)
  have hr_pow_nonneg : 0 ≤ r ^ z := pow_nonneg hr0 z
  rw [hr_eq]
  have hdesc_r : (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z ≤ ((((z + tMax : ℕ)) : ℝ) ^ tMax) * r ^ z := by
    apply mul_le_mul_of_nonneg_right hdescR hr_pow_nonneg
  have hdesc_r_bound : (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z ≤ C0 := le_trans hdesc_r hshift
  have hV_nonneg : 0 ≤ V ^ (-(t : ℤ)) := le_of_lt hVpow_pos
  have hprod_nonneg : 0 ≤ (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z :=
    mul_nonneg hdesc_nonneg hr_pow_nonneg
  calc V ^ (-(t : ℤ)) * (((z + t).descFactorial t : ℕ) : ℝ) * r ^ z
      = V ^ (-(t : ℤ)) * ((((z + t).descFactorial t : ℕ) : ℝ) * r ^ z) := by ring
    _ ≤ Cv * C0 := mul_le_mul hVle hdesc_r_bound hprod_nonneg (le_trans (by positivity : (0:ℝ) ≤ 1) (le_max_left _ _))
    _ ≤ max 1 (Cv * C0) := le_max_right _ _
example : @Erdos821.Blueprint.Graph.damped_factorial_bound =
    @Erdos821.Blueprint.Graph.damped_factorial_bound := rfl
end Erdos821.Blueprint.Graph
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
lemma small_count_damp (q: ℝ) (hq0: 0 < q) (hq1: q < 1) (ell: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, ell ≤ Y →
      (Y : ℝ) ^ ell * q ^ ((((Y - ell : ℕ)) : ℝ) / 2) ≤ C := by
  classical
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq1 : Real.sqrt q < 1 := by
    have h := Real.sqrt_lt_sqrt hq0.le hq1
    simpa using h
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound (Real.sqrt q) hsq0 hsq1 ell
  refine ⟨C₀ / (Real.sqrt q) ^ ell, div_pos hC₀pos (pow_pos hsq0 _), fun Y hY => ?_⟩
  have hsq : q ^ ((((Y - ell : ℕ)) : ℝ) / 2) = (Real.sqrt q) ^ (Y - ell) :=
    Erdos821.GraphLemmas.sqrt_pow_eq q hq0 (Y - ell)
  have hnum : (Y : ℝ) ^ ell * (Real.sqrt q) ^ Y ≤ C₀ := hC₀ ell (le_refl _) Y
  have hpow : (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
      = (Real.sqrt q) ^ Y := by
    have hY2 : Y - ell + ell = Y := Nat.sub_add_cancel hY
    calc (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
        = (Real.sqrt q) ^ ((Y - ell) + ell) := by rw [pow_add]
      _ = (Real.sqrt q) ^ Y := by rw [hY2]
  have hfin : (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) ≤ C₀ / (Real.sqrt q) ^ ell := by
    rw [le_div_iff₀ (pow_pos hsq0 _)]
    have heq : (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell
        = (Y : ℝ) ^ ell * (Real.sqrt q) ^ Y := by
      calc _ = (Y : ℝ) ^ ell * ((Real.sqrt q) ^ (Y - ell) * (Real.sqrt q) ^ ell) := by
              ring
        _ = _ := by rw [hpow]
    rw [heq]
    exact hnum
  calc (Y : ℝ) ^ ell * q ^ ((((Y - ell : ℕ)) : ℝ) / 2)
      = (Y : ℝ) ^ ell * (Real.sqrt q) ^ (Y - ell) := by rw [hsq]
    _ ≤ C₀ / (Real.sqrt q) ^ ell := hfin
end Erdos821.P3Edge
end
end

section
open scoped BigOperators
open Filter
open scoped Classical
namespace Erdos821.GraphLemmas
theorem sum_powerset_neg_one {ι: Type*} [DecidableEq ι] (U: Finset ι) :
    ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction with
  | empty => simp
  | insert a s has =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint (s.powerset) (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro A hA himg
      have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
      obtain ⟨B, _, hB⟩ := Finset.mem_image.mp himg
      have haA : a ∈ A := by rw [← hB]; exact Finset.mem_insert_self a B
      exact has (hAsub haA)
    rw [Finset.sum_union hdisj]
    have himg : ∑ A ∈ s.powerset.image (insert a), (-1 : ℤ) ^ A.card
        = - ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro A hA
        have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
        have haA : a ∉ A := fun h => has (hAsub h)
        rw [Finset.card_insert_of_notMem haA, pow_succ]
        ring
      · intro A hA B hB hab
        have hAsub : A ⊆ s := Finset.mem_powerset.mp hA
        have hBsub : B ⊆ s := Finset.mem_powerset.mp hB
        have haA : a ∉ A := fun h => has (hAsub h)
        have haB : a ∉ B := fun h => has (hBsub h)
        have hcon : Finset.erase (insert a A) a = Finset.erase (insert a B) a :=
          congrArg (·.erase a) hab
        simp [Finset.erase_insert haA, Finset.erase_insert haB] at hcon
        exact hcon
    rw [himg, add_neg_cancel]
    simp
end Erdos821.GraphLemmas
namespace Erdos821.Blueprint.Analytic
theorem inclusion_exclusion {ι: Type*} [DecidableEq ι] (U: Finset ι)
    (hU : U.Nonempty) :
    ∑ A ∈ U.powerset.erase ∅, (-1 : ℤ) ^ A.card = -1 := by
  have hne : U ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hU
  have hsum : ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card = 0 := by
    rw [Erdos821.GraphLemmas.sum_powerset_neg_one]
    simp [hne]
  have hmem : (∅ : Finset ι) ∈ U.powerset := Finset.empty_mem_powerset U
  have hadd := Finset.add_sum_erase (s := U.powerset)
    (f := fun A => (-1 : ℤ) ^ A.card) hmem
  have h0 : (-1 : ℤ) ^ (∅ : Finset ι).card = 1 := by simp
  have hadd2 : (1 : ℤ) + ∑ A ∈ U.powerset.erase ∅, (-1 : ℤ) ^ A.card
      = ∑ A ∈ U.powerset, (-1 : ℤ) ^ A.card := by
    rw [← h0]
    exact hadd
  linarith
example : @Erdos821.Blueprint.Analytic.inclusion_exclusion =
    @Erdos821.Blueprint.Analytic.inclusion_exclusion := rfl
end Erdos821.Blueprint.Analytic
namespace Erdos821.Blueprint.Graph
theorem omission_congruence_unique (p: ℕ) (hp: Nat.Prime p)
    (r A : ZMod p) (hA : A ≠ 0) (U₁ U₂ : ℕ)
    (h₁ : 0 < U₁) (h₁p : U₁ < p) (h₂ : 0 < U₂) (h₂p : U₂ < p)
    (hc₁ : r * (U₁ : ZMod p) + A = 0) (hc₂ : r * (U₂ : ZMod p) + A = 0) :
    U₁ = U₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have _h₁ : 0 < U₁ := h₁
  have _h₂ : 0 < U₂ := h₂
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at hc₁
    exact hA hc₁
  have e1 : r * (U₁ : ZMod p) = -A := eq_neg_of_add_eq_zero_left hc₁
  have e2 : r * (U₂ : ZMod p) = -A := eq_neg_of_add_eq_zero_left hc₂
  have hmul : r * (U₁ : ZMod p) = r * (U₂ : ZMod p) := by rw [e1, e2]
  have hcast : (U₁ : ZMod p) = (U₂ : ZMod p) := mul_left_cancel₀ hr hmul
  have hv1 : ((U₁ : ZMod p).val) = U₁ := ZMod.val_natCast_of_lt h₁p
  have hv2 : ((U₂ : ZMod p).val) = U₂ := ZMod.val_natCast_of_lt h₂p
  have hval : ((U₁ : ZMod p).val) = ((U₂ : ZMod p).val) := congrArg ZMod.val hcast
  rw [hv1, hv2] at hval
  exact hval
example : @Erdos821.Blueprint.Graph.omission_congruence_unique =
    @Erdos821.Blueprint.Graph.omission_congruence_unique := rfl
theorem omission_number_grows (ell: ℕ) (h: 0 < ell) :
    Tendsto (fun J : ℕ => Real.log (Nat.choose (J + ell) ell)) atTop atTop := by
  have h1ell : 1 ≤ ell := h
  have hbound : ∀ J : ℕ, J + 1 ≤ Nat.choose (J + ell) ell := by
    intro J
    have hle : J + 1 ≤ J + ell := Nat.add_le_add_left h1ell J
    have hmono : (J + 1).choose J ≤ (J + ell).choose J :=
      Nat.choose_le_choose J hle
    have hsucc : (J + 1).choose J = J + 1 := Nat.choose_succ_self_right J
    have hsymm : (J + ell).choose J = (J + ell).choose ell := Nat.choose_symm_add
    omega
  have hboundR : ∀ J : ℕ, ((J + 1 : ℕ) : ℝ) ≤ ((Nat.choose (J + ell) ell : ℕ) : ℝ) := by
    intro J
    exact Nat.cast_le.mpr (hbound J)
  have hcast : Tendsto (fun J : ℕ => ((J : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hplus1 : Tendsto (fun J : ℕ => ((J : ℕ) : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop_mono (fun J => le_add_of_nonneg_right zero_le_one)
    exact hcast
  have hchoose : Tendsto (fun J : ℕ => ((Nat.choose (J + ell) ell : ℕ) : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop_mono _ hplus1
    intro J
    simpa using hboundR J
  exact Real.tendsto_log_atTop.comp hchoose
example : @Erdos821.Blueprint.Graph.omission_number_grows =
    @Erdos821.Blueprint.Graph.omission_number_grows := rfl
end Erdos821.Blueprint.Graph
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma nonshared_card_le (ν: Pattern P J F.ell m) (g: P.Group) :
    (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g i)).card
      ≤ ν.t g := by
  classical
  have hslot_inj : Function.Injective ν.slot := by
    intro a b h
    have hval : (ν.slot a).val = (ν.slot b).val := congrArg Fin.val h
    have hval2 : a.val = b.val := hval
    exact Fin.ext hval2
  have himg_card : (((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩)).card = J - (ν.changed g).card := by
    rw [Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hsub : (((Finset.univ \ ν.changed g).map
      ⟨ν.slot, hslot_inj⟩)) ⊆
      Finset.univ.filter (fun i : Fin (J + F.ell) => ν.shared g i) := by
    intro i hi
    simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨j, rfl, hj⟩
  have hcard := Finset.card_le_card hsub
  rw [himg_card] at hcard
  have htot : (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g i)).card +
      (Finset.univ.filter (fun i : Fin (J + F.ell) => ν.shared g i)).card
      = J + F.ell := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (J + F.ell)))) (fun i => ν.shared g i)
    rw [Finset.card_univ, Fintype.card_fin] at h
    linarith
  have htb : (ν.changed g).card ≤ m := ν.bound g
  unfold Pattern.t
  omega
lemma prom_card_le (ν: Pattern P J F.ell m) (g: P.BigGroup)
    (B : Finset (Fin (J + F.ell))) (hB : ∀ i ∈ B, ¬ ν.shared g.val i) :
    B.card ≤ F.ell + m := by
  have h1 : B.card ≤ (Finset.univ.filter
    (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).card := by
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hB i hi
  have h2 := nonshared_card_le ν g.val
  have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
  unfold Pattern.t at h2
  omega
lemma transfer_pairs_card_le (ν: Pattern P J F.ell m) (g: P.BigGroup) :
    ((Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset ×ˢ
      (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset).card
      ≤ 4 ^ (F.ell + m) := by
  have htg : (Finset.univ.filter
      (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).card ≤ F.ell + m := by
    have h2 := nonshared_card_le ν g.val
    have h3 : (ν.changed g.val).card ≤ m := ν.bound g.val
    unfold Pattern.t at h2
    omega
  calc ((Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset ×ˢ
        (Finset.univ.filter (fun i : Fin (J + F.ell) => ¬ ν.shared g.val i)).powerset).card
      = 2 ^ (Finset.univ.filter _).card * 2 ^ (Finset.univ.filter _).card := by
        rw [Finset.card_product, Finset.card_powerset]
    _ ≤ 2 ^ (F.ell + m) * 2 ^ (F.ell + m) :=
        Nat.mul_le_mul (pow_le_pow_right₀ (by norm_num) htg)
          (pow_le_pow_right₀ (by norm_num) htg)
    _ = 4 ^ (F.ell + m) := by
        calc 2 ^ (F.ell+m) * 2 ^ (F.ell+m)
            = (2 * 2) ^ (F.ell+m) := (mul_pow (2:Nat) 2 (F.ell+m)).symm
          _ = 4 ^ (F.ell+m) := by
              have h44 : (2:Nat) * 2 = 4 := by norm_num
              rw [h44]
lemma Vinv_pow_le (hv: 0 < F.vMin) (V: ℝ) (hV: F.vMin ≤ V)
    (a : ℕ) (ha : a ≤ F.ell + m) :
    V ^ (-(a : ℤ)) ≤ max 1 (F.vMin⁻¹ ^ (F.ell + m)) :=
  Erdos821.GraphLemmas.vinv_bound F.vMin V hv hV a (F.ell + m) ha
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {g: P.Group}
def smallPrefixFibre (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) : Finset (Fin (J + ell) → P.Prime g) :=
  Finset.univ.filter (fun a => Function.Injective a ∧ (∀ i, y (a i) = 0) ∧
    ∀ j : Fin J, a (Fin.castAdd ell j) = d j)
theorem smallPrefixFibre_nonempty (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (h : (smallPrefixFibre J ell y d).Nonempty) :
    Function.Injective d ∧ (∀ j, y (d j) = 0) ∧
      J + ell ≤ (Finset.univ.filter (fun p : P.Prime g => y p = 0)).card := by
  classical
  obtain ⟨a, ha⟩ := h
  obtain ⟨hinj, hzero, hprefix⟩ := (Finset.mem_filter.mp ha).2
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val (hinj ((hprefix i).trans (hij.trans (hprefix j).symm)))
    exact hh
  · intro j
    rw [← hprefix j]
    exact hzero _
  · have hcard : (Finset.univ.image a).card = J + ell := by
      rw [Finset.card_image_of_injective _ hinj]
      simp
    rw [← hcard]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩
theorem smallPrefixFibre_card (J ell: ℕ) (y: (p: P.Prime g) → ZMod p.val)
    (d : Fin J → P.Prime g) (hd : Function.Injective d) (hy : ∀ j, y (d j) = 0) :
    (smallPrefixFibre J ell y d).card ≤
      ((Finset.univ.filter (fun p : P.Prime g => y p = 0)).card - J).descFactorial ell := by
  classical
  let Z := Finset.univ.filter (fun p : P.Prime g => y p = 0)
  let D := Finset.univ.image d
  let B := Z \ D
  have hDZ : D ⊆ Z := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy j⟩
  have hD : D.card = J := by
    rw [Finset.card_image_of_injective _ hd]
    simp
  have hB : B.card = Z.card - J := by
    rw [Finset.card_sdiff_of_subset hDZ, hD]
  let suffix : {a // a ∈ smallPrefixFibre J ell y d} → (Fin ell ↪ {p // p ∈ B}) :=
    fun a => {
      toFun := fun i => ⟨a.val (Fin.natAdd J i), by
        obtain ⟨ha, hzero, hprefix⟩ := (Finset.mem_filter.mp a.property).2
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero _⟩, ?_⟩
        intro hp
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
        have heq : Fin.castAdd ell j = Fin.natAdd J i := ha ((hprefix j).trans hj)
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega⟩
      inj' := by
        intro i j hij
        obtain ⟨ha, _, _⟩ := (Finset.mem_filter.mp a.property).2
        have hh := ha (congrArg Subtype.val hij)
        apply Fin.ext
        have hv := congrArg Fin.val hh
        simp only [Fin.val_natAdd] at hv
        omega
    }
  have hinj : Function.Injective suffix := by
    intro a b hab
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have ha := ((Finset.mem_filter.mp a.property).2).2.2 j
      have hb := ((Finset.mem_filter.mp b.property).2).2.2 j
      exact ha.trans hb.symm
    · exact congrArg Subtype.val (congrArg (fun f : Fin ell ↪ {p // p ∈ B} => f j) hab)
  have hc := Fintype.card_le_of_injective suffix hinj
  simpa only [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_fin, hB] using hc
def smallGroupWeight (F: FixedData) (J: ℕ) (g: P.SmallGroup)
    (y : (p : P.Prime g.val) → ZMod p.val) : ℝ :=
  (P.V g.val) ^ (-(F.ell : ℤ)) *
    F.q ^ ((((Finset.univ.filter (fun p : P.Prime g.val => y p = 0)).card : ℝ) -
      ((J : ℝ) + (F.ell : ℝ))) / 2)
lemma smallGroupWeight_nonneg (F: FixedData) (J: ℕ) (g: P.SmallGroup)
    (hV : 0 < P.V g.val) (y : (p : P.Prime g.val) → ZMod p.val) :
    0 ≤ smallGroupWeight F J g y := by
  unfold smallGroupWeight
  exact mul_nonneg (zpow_nonneg hV.le _) (Real.rpow_nonneg F.q_pos.le _)
lemma prod_smallGroupWeight_eq (F: FixedData) (J: ℕ) (y: P.SmallResidues) :
    (∏ g : P.SmallGroup, smallGroupWeight F J g (y g)) =
      Erdos821.S2Core.smallTargetFactor (P := P) F * Erdos821.S2Core.smallDamping F J y := by
  unfold smallGroupWeight Erdos821.S2Core.smallTargetFactor Erdos821.S2Core.smallDamping Erdos821.S2Core.smallOmega
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos F.q_pos]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Nat.cast_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
lemma smallPrefixFibre_sum_le (F: FixedData) (J m: ℕ) (Csmall0: ℝ)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (g : P.SmallGroup) (hVlo : F.vMin ≤ P.V g.val)
    (y : (p : P.Prime g.val) → ZMod p.val) (d : Fin J → P.Prime g.val) :
    (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) ≤
      max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := by
  classical
  have hsum : (∑ b : Fin (J + F.ell) → P.Prime g.val,
      if b ∈ smallPrefixFibre J F.ell y d then smallGroupWeight F J g y else 0) =
      ((smallPrefixFibre J F.ell y d).card : ℝ) * smallGroupWeight F J g y := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  rcases Finset.eq_empty_or_nonempty (smallPrefixFibre J F.ell y d) with hemp | hne
  · rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact le_trans zero_le_one (le_max_left _ _)
  · obtain ⟨hd, hy, hZ⟩ := smallPrefixFibre_nonempty J F.ell y d hne
    set Z := (Finset.univ.filter (fun p : P.Prime g.val => y p = 0)).card
    have hcard_R : ((smallPrefixFibre J F.ell y d).card : ℝ) ≤ ((Z - J : ℕ) : ℝ) ^ F.ell :=
      le_trans (Nat.cast_le.mpr (smallPrefixFibre_card J F.ell y d hd hy))
        (descFactorial_le_pow (Z - J) F.ell)
    have hY : F.ell ≤ Z - J := by omega
    have hexp_eq : ((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2 =
        ((((Z - J) - F.ell : ℕ) : ℝ) / 2) := by
      have h1 : (Z - J) - F.ell = Z - (J + F.ell) := Nat.sub_sub Z J F.ell
      rw [h1, Nat.cast_sub hZ, Nat.cast_add]
    have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
    have hVinv : (P.V g.val) ^ (-(F.ell : ℤ)) ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) :=
      Vinv_pow_le F.vMin_pos (P.V g.val) hVlo F.ell (Nat.le_add_right _ _)
    have hdamp : ((Z - J : ℕ) : ℝ) ^ F.ell *
        F.q ^ ((((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) ≤ Csmall0 := by
      rw [hexp_eq]
      exact hCsmall0 (Z - J) hY
    have hwg_nn : 0 ≤ smallGroupWeight F J g y := smallGroupWeight_nonneg F J g hVpos y
    calc ((smallPrefixFibre J F.ell y d).card : ℝ) * smallGroupWeight F J g y
        ≤ ((Z - J : ℕ) : ℝ) ^ F.ell * smallGroupWeight F J g y :=
          mul_le_mul_of_nonneg_right hcard_R hwg_nn
      _ = (P.V g.val) ^ (-(F.ell : ℤ)) *
          (((Z - J : ℕ) : ℝ) ^ F.ell *
            F.q ^ (((Z : ℝ) - ((J : ℝ) + (F.ell : ℝ))) / 2)) := by
          unfold smallGroupWeight
          ring
      _ ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0 := by
          apply mul_le_mul hVinv hdamp
          · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg F.q_pos.le _)
          · exact le_trans zero_le_one (le_max_left _ _)
      _ ≤ max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0) := le_max_right _ _
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
lemma promo_allmaps_bound (rho: ℝ) (hrho0: 0 < rho) (hrho1: rho < 1) (Amax: ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Z' a : ℕ), a ≤ Amax →
      (Z' : ℝ) ^ a * rho ^ (Z' - a) ≤ C := by
  classical
  obtain ⟨C₀, hC₀pos, hC₀⟩ := pow_mul_rho_bound rho hrho0 hrho1 Amax
  refine ⟨max (C₀ / rho ^ Amax) (((Amax : ℕ) : ℝ) ^ Amax), ?_, fun Z' a ha => ?_⟩
  · exact lt_of_lt_of_le (div_pos hC₀pos (pow_pos hrho0 _)) (le_max_left _ _)
  · by_cases hZa : a ≤ Z'
    · have hZX : a + (Z' - a) = Z' := Nat.add_sub_cancel' hZa
      have h1 : (Z' : ℝ) ^ a * rho ^ Z' ≤ C₀ := hC₀ a ha Z'
      have h2 : rho ^ Amax ≤ rho ^ a :=
        pow_le_pow_of_le_one hrho0.le hrho1.le ha
      have h3 : ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a ≤ C₀ / rho ^ Amax := by
        have h4 : ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a ≤ C₀ / rho ^ a :=
          div_le_div_of_nonneg_right h1 (pow_nonneg hrho0.le _)
        have h5 : C₀ / rho ^ a ≤ C₀ / rho ^ Amax := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left _ hC₀pos.le
          exact (inv_le_inv₀ (pow_pos hrho0 _) (pow_pos hrho0 _)).mpr h2
        exact le_trans h4 h5
      have hN : (Z' : ℝ) ^ a * rho ^ (Z' - a)
          = ((Z' : ℝ) ^ a * rho ^ Z') / rho ^ a := by
        have hpow : rho ^ Z' = rho ^ a * rho ^ (Z' - a) := by
          conv_lhs => rw [← hZX]
          rw [pow_add]
        rw [eq_div_iff (pow_ne_zero _ (ne_of_gt hrho0)), hpow]
        ring
      rw [hN]
      exact le_trans h3 (le_max_left _ _)
    · push Not at hZa
      have hle : Z' ≤ Amax := le_trans (le_of_lt hZa) ha
      have hsub : Z' - a = 0 := Nat.sub_eq_zero_of_le (le_of_lt hZa)
      rw [hsub, pow_zero, mul_one]
      have h1 : (Z' : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ a :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) _
      have h2 : ((Amax : ℕ) : ℝ) ^ a ≤ ((Amax : ℕ) : ℝ) ^ Amax := by
        by_cases hA : Amax = 0
        · subst hA
          have ha0 : a = 0 := Nat.le_zero.mp ha
          subst ha0
          simp
        · exact pow_le_pow_right₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hA) ha
      exact le_trans (le_trans h1 h2) (le_max_right _ _)
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def transZeroSet {g: P.BigGroup} (z: P.Memory g.val) (delta: ℤ) :
    Finset (Fin z.card) :=
  Finset.univ.filter (fun i => (Erdos821.S2Core.memoryEntry z i).2 + (delta : ZMod (Erdos821.S2Core.memoryEntry z i).1.val) = 0)
lemma zeroMemoryIndices_translate_delete_add_ge {g: P.BigGroup}
    (z : P.Memory g.val) (delta : ℤ) (R : Finset (Fin z.card)) (w : P.Memory g.val) :
    (transZeroSet z delta).card - R.card ≤
      (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices z R + w))).card := by
  classical
  have hmap_add : Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices z R + w) =
      Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices z R) + Erdos821.S2Core.translateMemory delta w := by
    unfold Erdos821.S2Core.translateMemory
    exact Multiset.map_add _ _ _
  rw [hmap_add, zeroMemoryIndices_add_card]
  have hdel : (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta (Erdos821.S2Core.deleteMemoryIndices z R))).card =
      ((transZeroSet z delta) \ R).card := by
    rw [zeroMemoryIndices_card]
    unfold Erdos821.S2Core.translateMemory
    rw [deleteMemoryIndices_eq_map, Multiset.map_map, Multiset.filter_map, Multiset.card_map]
    have hfilt : (Finset.univ \ R).filter
        (fun i : Fin z.card => (Erdos821.S2Core.translateParticle delta (Erdos821.S2Core.memoryEntry z i)).2 = 0) =
        (transZeroSet z delta) \ R := by
      ext i
      unfold transZeroSet Erdos821.S2Core.translateParticle
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    change ((Finset.univ \ R).filter
      (fun i : Fin z.card => (Erdos821.S2Core.translateParticle delta (Erdos821.S2Core.memoryEntry z i)).2 = 0)).card = _
    rw [hfilt]
  have hsdiff : (transZeroSet z delta).card - R.card ≤ ((transZeroSet z delta) \ R).card :=
    Finset.le_card_sdiff R (transZeroSet z delta)
  omega
lemma target_rho_pow_le {g: P.BigGroup} (r: MemoryParameters F)
    (z : P.Memory g.val) (delta : ℤ) (A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z.card) (w : P.Memory g.val) :
    r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
      (Erdos821.S2Core.deleteMemoryIndices z (Finset.univ.image f_g) + w))).card ≤
      r.rho ^ ((transZeroSet z delta).card - A_g.card) := by
  have hcard_img : (Finset.univ.image f_g).card ≤ A_g.card := by
    calc (Finset.univ.image f_g).card
        ≤ (Finset.univ : Finset {idx : Fin (J + F.ell) // idx ∈ A_g}).card :=
          Finset.card_image_le
      _ = A_g.card := by simp
  have hge : (transZeroSet z delta).card - A_g.card ≤
      (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
        (Erdos821.S2Core.deleteMemoryIndices z (Finset.univ.image f_g) + w))).card := by
    have h1 := zeroMemoryIndices_translate_delete_add_ge z delta (Finset.univ.image f_g) w
    omega
  exact pow_le_pow_of_le_one r.rho_pos.le r.rho_lt.le hge
lemma fresh_sum_eq_card {α: Type*} [Fintype α] [DecidableEq α]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (w : α → ℝ) :
    ∑ a : ι → α, ∏ i, w (a i) = (∑ a, w a) ^ (Fintype.card ι) := by
  classical
  have h1 := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset α))
    (fun _ : ι => fun a : α => w a)
  have lhs : (∏ _i : ι, ∑ _j : α, w _j) = (∑ a, w a) ^ (Fintype.card ι) := by
    rw [Finset.prod_const, Finset.card_univ]
  have rhs : (∑ x ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset α)), ∏ i, w (x i))
      = ∑ a : ι → α, ∏ i, w (a i) := by
    rw [Fintype.piFinset_univ]
  have h1' : (∏ _i : ι, ∑ _j : α, w _j)
      = (∑ x ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset α)), ∏ i, w (x i)) := h1
  rw [lhs, rhs] at h1'
  exact h1'.symm
lemma sum_fixed_outside_eq {ι α: Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (Q : ι → Prop) [DecidablePred Q] (b₀ : ι → α) (w : α → ℝ) :
    (∑ b : ι → α, if (∀ i, Q i → b i = b₀ i) then (∏ i : ι, if Q i then 1 else w (b i)) else 0) =
      (∑ a : α, w a) ^ (Fintype.card {i : ι // ¬ Q i}) := by
  classical
  rw [← fresh_sum_eq_card {i : ι // ¬ Q i} w, ← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun (φ : {i : ι // ¬ Q i} → α) _ =>
    fun i : ι => if h : Q i then b₀ i else φ ⟨i, h⟩)
  · intro φ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    exact dite_eq_left hi
  · intro φ₁ _ φ₂ _ h
    funext j
    have hj := congrArg (fun f : ι → α => f j.val) h
    simpa [dite_eq_right j.property] using hj
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨fun j => b j.val, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : Q i
    · rw [dite_eq_left hi, hb i hi]
    · rw [dite_eq_right hi]
  · intro φ _
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    apply Finset.prod_bij (fun (j : {i : ι // ¬ Q i}) _ => j.val)
    · intro j _
      simp [j.property]
    · intro j₁ _ j₂ _ h
      exact Subtype.ext h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
    · intro j _
      simp [dite_eq_right j.property]
lemma weight_ratio_le (r: MemoryParameters F)
    (a b : ℕ) (_ha : a ≤ F.ell + m) (hb : b ≤ F.ell + m) :
    (r.v ^ b / r.v ^ a) ≤ r.v ^ (F.ell + m) := by
  have hv : 1 < r.v := r.v_gt
  have hpos : 0 < r.v ^ a := pow_pos (lt_trans zero_lt_one hv) _
  calc r.v ^ b / r.v ^ a ≤ r.v ^ b := by
        rw [div_le_iff₀ hpos]
        have h1 : r.v ^ b ≤ r.v ^ b * r.v ^ a := by
          have ha1 : 1 ≤ r.v ^ a := one_le_pow₀ hv.le
          calc r.v ^ b = r.v ^ b * 1 := (mul_one _).symm
            _ ≤ r.v ^ b * r.v ^ a :=
              mul_le_mul_of_nonneg_left ha1 (pow_nonneg (le_of_lt (lt_trans zero_lt_one hv)) _)
        linarith [h1]
    _ ≤ r.v ^ (F.ell + m) := pow_le_pow_right₀ hv.le hb
def bigGroupConst (F: FixedData) (r: MemoryParameters F) (m: ℕ)
    (Cprom : ℝ) : ℝ :=
  max 1 ((4 : ℝ) ^ (F.ell + m) * max 1 Cprom *
    max 1 (max ((F.vMax) ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m))) *
    (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)))
lemma bigGroupConst_ge_one (F: FixedData) (r: MemoryParameters F) (m: ℕ)
    (Cprom : ℝ) : 1 ≤ bigGroupConst F r m Cprom := le_max_left _ _
lemma bigGroupConst_pos (F: FixedData) (r: MemoryParameters F) (m: ℕ)
    (Cprom : ℝ) : 0 < bigGroupConst F r m Cprom :=
  lt_of_lt_of_le zero_lt_one (bigGroupConst_ge_one F r m Cprom)
def bigGroupValid (ν: Pattern P J F.ell m) (delta: ℤ) (g: P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) : Prop :=
  (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
  (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
  (∀ j : Fin J, j ∉ ν.changed g.val → b_g (ν.slot j) = a_g (ν.slot j)) ∧
  (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
    (Erdos821.S2Core.memoryEntry z_g (f_g idx)).1 = b_g idx.val ∧
    (Erdos821.S2Core.memoryEntry z_g (f_g idx)).2 + (delta : ZMod (Erdos821.S2Core.memoryEntry z_g (f_g idx)).1.val) = 0)
def bigGroupWeight (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) : ℝ :=
  (∏ idx : Fin (J + F.ell),
    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx)) *
  (P.V g.val) ^ (-(A_g.card : ℤ)) *
  r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
    (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card *
  (r.v ^ B_g.card / r.v ^ A_g.card)
lemma bigGroupWeight_nonneg (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hV : 0 < P.V g.val) (htilted : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card)
    (b_g : Fin (J + F.ell) → P.Prime g.val) :
    0 ≤ bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g := by
  unfold bigGroupWeight
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · apply Finset.prod_nonneg
        intro idx _
        split_ifs
        · exact zero_le_one
        · exact htilted _
      · exact zpow_nonneg hV.le _
    · exact pow_nonneg r.rho_pos.le _
  · exact div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
lemma bigGroup_label_sum_le (F: FixedData) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card) :
    (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
      if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
        (∏ idx : Fin (J + F.ell),
          if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
      else 0) ≤
    if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
       (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
       (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)
    then (2 : ℝ) ^ (F.ell + m) else 0 := by
  classical
  by_cases hcond : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
      (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
      (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)
  · rw [ite_eq_left hcond]
    obtain ⟨hB, hA, hzero⟩ := hcond
    let Q : Fin (J + F.ell) → Prop := fun idx => ν.shared g.val idx ∨ idx ∈ A_g
    let b₀ : Fin (J + F.ell) → P.Prime g.val :=
      fun idx => if h : idx ∈ A_g then (Erdos821.S2Core.memoryEntry z_g (f_g ⟨idx, h⟩)).1 else a_g idx
    have hle : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
        if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
          (∏ idx : Fin (J + F.ell),
            if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
        else 0) ≤
        ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if (∀ idx, Q idx → b_g idx = b₀ idx) then
            (∏ idx : Fin (J + F.ell),
              if Q idx then 1 else tiltedMu F P n g.val (b_g idx))
          else 0 := by
      apply Finset.sum_le_sum
      intro b_g _
      by_cases hval : bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g
      · have hfix : ∀ idx, Q idx → b_g idx = b₀ idx := by
          intro idx hQ
          rcases hQ with hsh | hmem
          · have hnotA : idx ∉ A_g := fun hm => hA idx hm hsh
            simp only [b₀, dite_eq_right hnotA]
            obtain ⟨j, rfl, hj⟩ := hsh
            exact hval.2.2.1 j hj
          · simp only [b₀, dite_eq_left hmem]
            exact (hval.2.2.2 ⟨idx, hmem⟩).1.symm
        rw [ite_eq_left hval, ite_eq_left hfix]
      · rw [ite_eq_right hval]
        split_ifs
        · apply Finset.prod_nonneg
          intro idx _
          split_ifs
          · exact zero_le_one
          · exact htilted_nn _
        · exact le_refl 0
    have heq := sum_fixed_outside_eq Q b₀ (fun p => tiltedMu F P n g.val p)
    have hcard_le : Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} ≤ F.ell + m := by
      have hsub : Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ Q idx) ⊆
          Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ ν.shared g.val idx) := by
        intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, not_or] at hidx ⊢
        exact hidx.1
      have h1 : Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx} =
          (Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ Q idx)).card :=
        Fintype.card_subtype _
      have h2 := Finset.card_le_card hsub
      have h3 := nonshared_card_le ν g.val
      have h4 : (ν.changed g.val).card ≤ m := ν.bound g.val
      unfold Pattern.t at h3
      omega
    have hsum_nn : 0 ≤ ∑ p : P.Prime g.val, tiltedMu F P n g.val p :=
      Finset.sum_nonneg (fun p _ => htilted_nn p)
    calc (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
            (∏ idx : Fin (J + F.ell),
              if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
          else 0)
        ≤ (∑ p : P.Prime g.val, tiltedMu F P n g.val p) ^
            (Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx}) := by
          rw [← heq]
          convert hle using 3
      _ ≤ (2 : ℝ) ^ (Fintype.card {idx : Fin (J + F.ell) // ¬ Q idx}) :=
          pow_le_pow_left₀ hsum_nn htilted_sum _
      _ ≤ (2 : ℝ) ^ (F.ell + m) :=
          pow_le_pow_right₀ (by norm_num) hcard_le
  · rw [ite_eq_right hcond]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro b_g _
    rw [ite_eq_right]
    intro hval
    apply hcond
    refine ⟨hval.1, hval.2.1, fun idx => ?_⟩
    simp only [transZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hval.2.2.2 idx).2
lemma bigGroup_retrieval_sum_le (r: MemoryParameters F) (m: ℕ)
    (Cprom : ℝ) (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val)
    (B_g A_g : Finset (Fin (J + F.ell))) (hA : ∀ idx ∈ A_g, ¬ ν.shared g.val idx) :
    (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
        r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
          (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
      else 0) ≤ max 1 Cprom := by
  classical
  set Z' := (transZeroSet z_g delta).card
  have hle_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
        r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
          (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
      else 0) ≤
      ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        if f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
            transZeroSet z_g delta) then
          r.rho ^ (Z' - A_g.card)
        else 0 := by
    apply Finset.sum_le_sum
    intro f_g _
    have hmem_iff : (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g},
        f_g idx ∈ transZeroSet z_g delta) ↔
        f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
          transZeroSet z_g delta) := by
      rw [Fintype.mem_piFinset]
    by_cases hf : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
    · rw [ite_eq_left hf, ite_eq_left (hmem_iff.mp hf)]
      exact target_rho_pow_le r z_g delta A_g f_g (Erdos821.S2Core.storedMemory a_g B_g)
    · rw [ite_eq_right hf, ite_eq_right (mt hmem_iff.mpr hf)]
  have hpi_card : (Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
      transZeroSet z_g delta)).card = Z' ^ A_g.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hsum_const : (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
      if f_g ∈ Fintype.piFinset (fun _ : {idx : Fin (J + F.ell) // idx ∈ A_g} =>
          transZeroSet z_g delta) then
        r.rho ^ (Z' - A_g.card)
      else 0) = (Z' : ℝ) ^ A_g.card * r.rho ^ (Z' - A_g.card) := by
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, hpi_card, nsmul_eq_mul]
    push_cast
    rfl
  have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
  calc (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
          r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
            (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
        else 0)
      ≤ (Z' : ℝ) ^ A_g.card * r.rho ^ (Z' - A_g.card) := by
        rw [← hsum_const]
        exact hle_const
    _ ≤ Cprom := hCprom Z' A_g.card hA_card
    _ ≤ max 1 Cprom := le_max_right _ _
lemma bigGroup_sum_le (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (Cprom : ℝ) (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (ν : Pattern P J F.ell m) (delta : ℤ) (g : P.BigGroup)
    (hVlo : F.vMin ≤ P.V g.val)
    (htilted_nn : ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (a_g : Fin (J + F.ell) → P.Prime g.val) (z_g : P.Memory g.val) :
    (∑ B_g : Finset (Fin (J + F.ell)),
      ∑ A_g : Finset (Fin (J + F.ell)),
        ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
          ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) ≤
      bigGroupConst F r m Cprom := by
  classical
  have hVpos : 0 < P.V g.val := lt_of_lt_of_le F.vMin_pos hVlo
  have hvpos : 0 < r.v := lt_trans zero_lt_one r.v_gt
  let CV : ℝ := max 1 (max ((F.vMax) ^ (F.ell + m)) ((F.vMin⁻¹) ^ (F.ell + m)))
  have hCV_pos : 0 < CV := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinner_BA : ∀ B_g A_g : Finset (Fin (J + F.ell)),
      (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
        ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
          if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
            bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
          else 0) ≤
      if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
        max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))
      else 0 := by
    intro B_g A_g
    by_cases hBA : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx)
    · rw [ite_eq_left hBA]
      obtain ⟨hB, hA⟩ := hBA
      have hB_card : B_g.card ≤ F.ell + m := prom_card_le ν g B_g hB
      have hA_card : A_g.card ≤ F.ell + m := prom_card_le ν g A_g hA
      have hV_le : (P.V g.val) ^ (-(A_g.card : ℤ)) ≤ CV := by
        calc (P.V g.val) ^ (-(A_g.card : ℤ))
            ≤ max 1 ((F.vMin⁻¹) ^ (F.ell + m)) :=
              Vinv_pow_le F.vMin_pos (P.V g.val) hVlo A_g.card hA_card
          _ ≤ CV := by
              apply max_le (le_max_left _ _)
              exact le_max_of_le_right (le_max_right _ _)
      have hw_le : (r.v ^ B_g.card / r.v ^ A_g.card) ≤ r.v ^ (F.ell + m) :=
        weight_ratio_le r A_g.card B_g.card hA_card hB_card
      have hf_step : ∀ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
          (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) ≤
          (if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
            r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
              (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
          else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
        intro f_g
        have hpull : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
            if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
              bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
            else 0) =
            (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0) *
            ((P.V g.val) ^ (-(A_g.card : ℤ)) *
              r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card *
              (r.v ^ B_g.card / r.v ^ A_g.card)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b_g _
          split_ifs
          · unfold bigGroupWeight
            ring
          · ring
        rw [hpull]
        have hbl := bigGroup_label_sum_le F n ν delta g htilted_nn htilted_sum a_g z_g B_g A_g f_g
        by_cases hf : ∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta
        · have hcond_pos : (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
              (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) :=
            ⟨hB, hA, hf⟩
          rw [ite_eq_left hcond_pos] at hbl
          rw [ite_eq_left hf]
          have hrho_nn : 0 ≤ r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
              (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card :=
            pow_nonneg r.rho_pos.le _
          have hV_nn : 0 ≤ (P.V g.val) ^ (-(A_g.card : ℤ)) := zpow_nonneg hVpos.le _
          have hw_nn : 0 ≤ r.v ^ B_g.card / r.v ^ A_g.card :=
            div_nonneg (pow_nonneg hvpos.le _) (pow_nonneg hvpos.le _)
          calc (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
                if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                  (∏ idx : Fin (J + F.ell),
                    if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
                else 0) *
              ((P.V g.val) ^ (-(A_g.card : ℤ)) *
                r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                  (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card *
                (r.v ^ B_g.card / r.v ^ A_g.card))
              ≤ ((2 : ℝ) ^ (F.ell + m)) *
                (CV *
                  r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                    (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card *
                  (r.v ^ (F.ell + m))) := by
                apply mul_le_mul hbl
                · apply mul_le_mul
                  · exact mul_le_mul_of_nonneg_right hV_le hrho_nn
                  · exact hw_le
                  · exact hw_nn
                  · exact mul_nonneg hCV_pos.le hrho_nn
                · exact mul_nonneg (mul_nonneg hV_nn hrho_nn) hw_nn
                · positivity
            _ = r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                  (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card *
                (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by ring
        · have hcond_neg : ¬ ((∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧
              (∀ idx ∈ A_g, ¬ ν.shared g.val idx) ∧
              (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta)) :=
            fun hc => hf hc.2.2
          rw [ite_eq_right hcond_neg] at hbl
          rw [ite_eq_right hf, zero_mul]
          have hsum_nn : 0 ≤ ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0 := by
            apply Finset.sum_nonneg
            intro b_g _
            split_ifs
            · apply Finset.prod_nonneg
              intro idx _
              split_ifs
              · exact zero_le_one
              · exact htilted_nn _
            · exact le_refl 0
          have hsum_zero : (∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                (∏ idx : Fin (J + F.ell),
                  if ν.shared g.val idx ∨ idx ∈ A_g then 1 else tiltedMu F P n g.val (b_g idx))
              else 0) = 0 := le_antisymm hbl hsum_nn
          rw [hsum_zero, zero_mul]
      calc (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
            ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
              else 0)
          ≤ ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
              (if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
                r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                  (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
              else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) :=
            Finset.sum_le_sum (fun f_g _ => hf_step f_g)
        _ = (∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
              if (∀ idx : {idx : Fin (J + F.ell) // idx ∈ A_g}, f_g idx ∈ transZeroSet z_g delta) then
                r.rho ^ (Erdos821.S2Core.zeroMemoryIndices (Erdos821.S2Core.translateMemory delta
                  (Erdos821.S2Core.deleteMemoryIndices z_g (Finset.univ.image f_g) + Erdos821.S2Core.storedMemory a_g B_g))).card
              else 0) * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
            rw [← Finset.sum_mul]
        _ ≤ max 1 Cprom * (CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))) := by
            apply mul_le_mul_of_nonneg_right
              (bigGroup_retrieval_sum_le r m Cprom hCprom ν delta g a_g z_g B_g A_g hA)
            exact mul_nonneg (mul_nonneg hCV_pos.le (pow_nonneg hvpos.le _)) (by positivity)
        _ = max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)) := by ring
    · rw [ite_eq_right hBA]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro f_g _
      apply Finset.sum_eq_zero
      intro b_g _
      rw [ite_eq_right]
      intro hval
      exact hBA ⟨hval.1, hval.2.1⟩
  let S_non := (Finset.univ.filter (fun idx : Fin (J + F.ell) => ¬ ν.shared g.val idx)).powerset
  let C_inner := max 1 Cprom * CV * (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m))
  have hC_inner_nn : 0 ≤ C_inner := by
    dsimp [C_inner]
    exact mul_nonneg (mul_nonneg (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hCV_pos.le)
      (pow_nonneg hvpos.le _)) (by positivity)
  have hBA_sum : (∑ B_g : Finset (Fin (J + F.ell)),
      ∑ A_g : Finset (Fin (J + F.ell)),
        if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
          C_inner
        else 0) = ((S_non ×ˢ S_non).card : ℝ) * C_inner := by
    rw [← Finset.sum_product']
    have hfilt : (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Finset (Fin (J + F.ell)) × Finset (Fin (J + F.ell)) =>
          (∀ idx ∈ p.1, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ p.2, ¬ ν.shared g.val idx)) =
        S_non ×ˢ S_non := by
      ext ⟨B_g, A_g⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        S_non, Finset.mem_powerset, Finset.subset_iff]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  have hcard_4 : ((S_non ×ˢ S_non).card : ℝ) ≤ (4 : ℝ) ^ (F.ell + m) := by
    have h := transfer_pairs_card_le ν g
    exact_mod_cast h
  calc (∑ B_g : Finset (Fin (J + F.ell)),
        ∑ A_g : Finset (Fin (J + F.ell)),
          ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin z_g.card,
            ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
              if bigGroupValid ν delta g a_g z_g B_g A_g f_g b_g then
                bigGroupWeight F r n ν delta g a_g z_g B_g A_g f_g b_g
              else 0)
      ≤ ∑ B_g : Finset (Fin (J + F.ell)),
          ∑ A_g : Finset (Fin (J + F.ell)),
            if (∀ idx ∈ B_g, ¬ ν.shared g.val idx) ∧ (∀ idx ∈ A_g, ¬ ν.shared g.val idx) then
              C_inner
            else 0 :=
        Finset.sum_le_sum (fun B_g _ => Finset.sum_le_sum (fun A_g _ => hinner_BA B_g A_g))
    _ = ((S_non ×ˢ S_non).card : ℝ) * C_inner := hBA_sum
    _ ≤ (4 : ℝ) ^ (F.ell + m) * C_inner :=
        mul_le_mul_of_nonneg_right hcard_4 hC_inner_nn
    _ = (4 : ℝ) ^ (F.ell + m) * max 1 Cprom * CV *
          (r.v ^ (F.ell + m)) * ((2 : ℝ) ^ (F.ell + m)) := by
        dsimp [C_inner]
        ring
    _ ≤ bigGroupConst F r m Cprom := le_max_right _ _
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
lemma pow_groups_le_rpow (C: ℝ) (hC: 0 < C) (cardGroups: ℕ) (C0 L K: ℝ)
    (_hC0 : 0 < C0) (hL1 : 1 < L) (hK0 : 0 ≤ K) (hK : C0 * Real.log C ≤ K)
    (hcard : (cardGroups : ℝ) ≤ C0 * Real.log L) :
    C ^ cardGroups ≤ L ^ K := by
  classical
  have hLpos : 0 < L := lt_trans zero_lt_one hL1
  have hlogL_nonneg : 0 ≤ Real.log L := le_of_lt (Real.log_pos hL1)
  by_cases hC1 : 1 ≤ C
  ·
    have hlogC_nonneg : 0 ≤ Real.log C := Real.log_nonneg hC1
    have hCpow_eq : C ^ cardGroups = Real.exp (Real.log C * (cardGroups : ℝ)) := by
      have h1 : C ^ ((cardGroups : ℝ)) = Real.exp (Real.log C * (cardGroups : ℝ)) :=
        (Real.rpow_def_of_pos hC _).symm ▸ rfl
      have h2 : C ^ ((cardGroups : ℝ)) = C ^ cardGroups := Real.rpow_natCast C cardGroups
      rw [h2] at h1
      exact h1
    have hLpow_eq : L ^ K = Real.exp (K * Real.log L) := by
      have h1 : L ^ K = Real.exp (Real.log L * K) := Real.rpow_def_of_pos hLpos K
      rw [mul_comm] at h1
      exact h1
    rw [hCpow_eq, hLpow_eq]
    apply Real.exp_le_exp.mpr
    have h1 : Real.log C * (cardGroups : ℝ) ≤ Real.log C * (C0 * Real.log L) := by
      apply mul_le_mul_of_nonneg_left hcard hlogC_nonneg
    have h2 : Real.log C * (C0 * Real.log L) = (C0 * Real.log C) * Real.log L := by
      ring_nf
    have h3 : (C0 * Real.log C) * Real.log L ≤ K * Real.log L := by
      apply mul_le_mul_of_nonneg_right hK hlogL_nonneg
    linarith
  ·
    push Not at hC1
    have hC_le_one : C ≤ 1 := le_of_lt hC1
    have hLHS_le_one : C ^ cardGroups ≤ (1:ℝ) := pow_le_one₀ hC.le hC_le_one
    have hRHS_ge_one : (1:ℝ) ≤ L ^ K := by
      have h1 : (1:ℝ) ^ K = 1 := Real.one_rpow K
      have h2 : (1:ℝ) ^ K ≤ L ^ K := Real.rpow_le_rpow zero_le_one hL1.le hK0
      rwa [h1] at h2
    linarith
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
def patternSup (A: Model F P J m) (v: Fin A.patternCount): ℝ :=
  sSup (Set.range (fun z : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J =>
    ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖))
lemma patternSup_nonneg (A: Model F P J m) (v: Fin A.patternCount) :
    0 ≤ patternSup A v := by
  classical
  unfold patternSup
  rcases Set.eq_empty_or_nonempty (Set.range (fun z : P.BigLabels (J + F.ell) ×
      P.BigLabels (J + F.ell) × P.BigAux J =>
      ‖(A.pattern v).coefficient z.1 z.2.1 z.2.2‖)) with h | h
  · rw [h]
    simp
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, rfl⟩ := Set.mem_range.mp hy
    exact le_trans (norm_nonneg _) (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self z))
lemma sum_patternSup_eq (A: Model F P J m) :
    ∑ v : Fin A.patternCount, patternSup A v = A.patternMass := rfl
lemma patternMass_nonneg (A: Model F P J m): 0 ≤ A.patternMass := by
  rw [← sum_patternSup_eq]
  exact Finset.sum_nonneg (fun v _ => patternSup_nonneg A v)
lemma coeff_le_patternSup (A: Model F P J m) (v: Fin A.patternCount)
    (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J) :
    ‖(A.pattern v).coefficient a b u‖ ≤ patternSup A v := by
  classical
  unfold patternSup
  exact le_csSup (Set.finite_range _).bddAbove
    (Set.mem_range_self (⟨a, b, u⟩ : P.BigLabels (J + F.ell) × P.BigLabels (J + F.ell) × P.BigAux J))
lemma edgeChoiceCoefficient_norm_le_patternSup (A: Model F P J m) (n: ℕ) (rho theta: ℝ)
    (i : Fin n) (s t : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s) :
    ‖Erdos821.S2Core.edgeChoiceCoefficient A n rho theta i s t c‖ ≤
      patternSup A c.2.2.1 * |Erdos821.S2Core.rawEdgeWeight A n rho (A.pattern c.2.2.1) c.2.2.2.1
        (Erdos821.S2Core.permuteActive c.1 s) (Erdos821.S2Core.permuteActive c.2.1 t) c.2.2.2.2| := by
  classical
  unfold Erdos821.S2Core.edgeChoiceCoefficient
  simp only []
  have hphase : ‖phase (theta * ((Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i)
      (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1 : ℤ) : ℝ))‖ = 1 :=
    norm_phase _
  have hcoeff : ∀ (a b : P.BigLabels (J + F.ell)) (u : P.BigAux J),
      ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower
        ((A.pattern c.2.2.1).D (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1) A.zeta‖ ≤
        patternSup A c.2.2.1 := by
    intro a b u
    calc ‖(A.pattern c.2.2.1).coefficient a b u * imaginaryPower _ _‖
        = ‖(A.pattern c.2.2.1).coefficient a b u‖ * 1 := by
          rw [norm_mul, norm_imaginaryPower, mul_one]
      _ ≤ patternSup A c.2.2.1 := by
          rw [mul_one]
          exact coeff_le_patternSup A c.2.2.1 a b u
  by_cases hf : Erdos821.S2Core.edgeForward i = true
  · simp only [hf, ite_true] at ⊢
    rw [hf] at hphase
    have hz := hcoeff (P.restrictBig (Erdos821.S2Core.permuteActive c.1 s).2.1)
      (P.restrictBig (Erdos821.S2Core.permuteActive c.2.1 t).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hphase, mul_one,
      mul_comm (patternSup A c.2.2.1) _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  · rw [ite_eq_right hf] at ⊢
    have hz := hcoeff (P.restrictBig (Erdos821.S2Core.permuteActive c.2.1 t).2.1)
      (P.restrictBig (Erdos821.S2Core.permuteActive c.1 s).2.1) (fun g => c.2.2.2.1 g.val)
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      hphase, mul_one, mul_comm (patternSup A c.2.2.1) _]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
lemma source_damp_le_one (F: FixedData) (r: MemoryParameters F)
    (J : ℕ) (y : P.SmallResidues) (a : P.Labels (J + F.ell))
    (hphys : P.smallPhysical y a) (Zs : ℕ) :
    Erdos821.S2Core.smallDamping F J y * r.rho ^ Zs ≤ 1 := by
  have h1 : Erdos821.S2Core.smallDamping F J y ≤ 1 := smallDamping_le_one y a hphys
  have h2 : r.rho ^ Zs ≤ 1 := pow_le_one₀ r.rho_pos.le r.rho_lt.le
  have hnn2 : 0 ≤ r.rho ^ Zs := pow_nonneg r.rho_pos.le _
  calc Erdos821.S2Core.smallDamping F J y * r.rho ^ Zs ≤ 1 * 1 :=
        mul_le_mul h1 h2 hnn2 zero_le_one
    _ = 1 := mul_one 1
lemma sum_pi_prod {ι: Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ g, Fintype (α g)] [∀ g, DecidableEq (α g)]
    (h : (g : ι) → α g → ℝ) :
    (∑ x : (g : ι) → α g, ∏ g : ι, h g (x g)) = ∏ g : ι, ∑ x_g : α g, h g x_g := by
  classical
  have h1 := Finset.prod_univ_sum (fun g : ι => (Finset.univ : Finset (α g)))
    (fun g : ι => fun x_g : α g => h g x_g)
  rw [Fintype.piFinset_univ] at h1
  exact h1.symm
lemma prod_group_split (H: P.Group → ℝ) :
    (∏ g : P.Group, H g) = (∏ g : P.BigGroup, H g.val) * (∏ g : P.SmallGroup, H g.val) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun g : P.Group => P.big g = true)]
  congr 1
  · symm
    apply Finset.prod_bij (fun (g : P.BigGroup) _ => g.val)
    · intro g _
      simp [g.property]
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      exact ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rfl
  · symm
    apply Finset.prod_bij (fun (g : P.SmallGroup) _ => g.val)
    · intro g _
      simp [g.property]
    · intro g₁ _ g₂ _ h
      exact Subtype.ext h
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hg
      exact ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    · intro g _
      rfl
lemma sum_labels_split
    (F_big : (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ)
    (F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ) :
    (∑ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup, F_big g (b g.val)) * (∏ g : P.SmallGroup, F_small g (b g.val))) =
    (∏ g : P.BigGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_big g b_g) *
    (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := by
  classical
  let F_all : (g : P.Group) → (Fin (J + F.ell) → P.Prime g) → ℝ :=
    fun g b_g => if h : P.big g = true then F_big ⟨g, h⟩ b_g
      else F_small ⟨g, Bool.eq_false_iff.mpr h⟩ b_g
  have hbig : ∀ (g : P.BigGroup) (b_g : Fin (J + F.ell) → P.Prime g.val),
      F_all g.val b_g = F_big g b_g := by
    intro g b_g
    dsimp [F_all]
    rw [dite_eq_left g.property]
  have hsmall : ∀ (g : P.SmallGroup) (b_g : Fin (J + F.ell) → P.Prime g.val),
      F_all g.val b_g = F_small g b_g := by
    intro g b_g
    dsimp [F_all]
    have hnot : ¬ P.big g.val = true := by rw [g.property]; decide
    rw [dite_eq_right hnot]
  have hterm : ∀ b : P.Labels (J + F.ell),
      (∏ g : P.BigGroup, F_big g (b g.val)) * (∏ g : P.SmallGroup, F_small g (b g.val)) =
      ∏ g : P.Group, F_all g (b g) := by
    intro b
    rw [prod_group_split (fun g => F_all g (b g))]
    congr 1
    · apply Finset.prod_congr rfl (fun g _ => (hbig g (b g.val)).symm)
    · apply Finset.prod_congr rfl (fun g _ => (hsmall g (b g.val)).symm)
  simp_rw [hterm]
  rw [sum_pi_prod F_all, prod_group_split (fun g => ∑ b_g, F_all g b_g)]
  congr 1
  · apply Finset.prod_congr rfl
    intro g _
    exact Finset.sum_congr rfl (fun b_g _ => hbig g b_g)
  · apply Finset.prod_congr rfl
    intro g _
    exact Finset.sum_congr rfl (fun b_g _ => hsmall g b_g)
lemma rawEdgeWeight_nonneg (r: MemoryParameters F) (n: ℕ)
    (A : Model F P J m) (ν : Pattern P J F.ell m) (u : P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice ss)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    0 ≤ Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt tr := by
  unfold Erdos821.S2Core.rawEdgeWeight
  have haux : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
  have hfresh : 0 ≤ Erdos821.S2Core.freshBigFactor F n ν tr.2.1 tt.2.1 := by
    unfold Erdos821.S2Core.freshBigFactor
    apply Finset.prod_nonneg (fun g _ => Finset.prod_nonneg (fun idx _ => ?_))
    split_ifs
    · exact zero_le_one
    · exact htilted g _
  have hVbig : 0 ≤ ∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ)) :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hVsmall : 0 ≤ Erdos821.S2Core.smallTargetFactor (P := P) F :=
    Finset.prod_nonneg (fun g _ => zpow_nonneg (hV g.val).le _)
  have hd1 : 0 ≤ Erdos821.S2Core.smallDamping F J ss.1 := Real.rpow_nonneg F.q_pos.le _
  have hd2 : 0 ≤ Erdos821.S2Core.smallDamping F J tt.1 := Real.rpow_nonneg F.q_pos.le _
  have hrho : 0 ≤ r.rho ^ ((∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (ss.2.2 g)).card) +
      (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (tt.2.2 g)).card)) :=
    pow_nonneg r.rho_pos.le _
  positivity
lemma rawEdgeWeight_mul_weight_le (r: MemoryParameters F) (n: ℕ)
    (A : Model F P J m) (ν : Pattern P J F.ell m) (forward : Bool) (u : P.Aux J)
    (ss tt : P.MemoryState (J + F.ell)) (tr : Erdos821.S2Core.TransferChoice ss)
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (hvalid : Erdos821.S2Core.rawEdgeValid A ν forward u ss tt tr) :
    |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt ≤
      ν.auxMass u * P.memoryWeight r.v ss *
        ((∏ g : P.BigGroup,
          if bigGroupValid ν (Erdos821.S2Core.edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
            bigGroupWeight F r n ν (Erdos821.S2Core.edgeDelta A ν forward ss.2.1 u) g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
              (Erdos821.S2Core.translateSmallResidues (Erdos821.S2Core.edgeDelta A ν forward ss.2.1 u) ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues (Erdos821.S2Core.edgeDelta A ν forward ss.2.1 u) ss.1 g)
          else 0)) := by
  classical
  set delta := Erdos821.S2Core.edgeDelta A ν forward ss.2.1 u
  have hbg : ∀ g : P.BigGroup,
      bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    obtain ⟨hB, hA, hinj, hprom, hmem⟩ := hg g
    refine ⟨fun idx hidx => (hB idx hidx).1, hA, ?_, ?_⟩
    · intro j hj
      exact (hcomp g.val (ν.slot j) ⟨j, rfl, hj⟩).symm
    · intro idx
      exact ⟨(hprom idx).1, (hprom idx).2.1⟩
  have hsg : ∀ g : P.SmallGroup,
      tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) := by
    intro g
    obtain ⟨hphys_s, hphys_t, hcomp, hban, hsmall_eq, hg⟩ := hvalid
    simp only [smallPrefixFibre, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(hphys_t g).1, ?_, ?_⟩
    · intro idx
      have h0 := (hphys_t g).2 idx
      rwa [hsmall_eq] at h0
    · intro j
      have hch : j ∉ ν.changed g.val := by
        rw [ν.small g.val g.property]
        exact Finset.notMem_empty j
      exact (hcomp g.val (ν.slot j) ⟨j, rfl, hch⟩).symm
  set B_prod := ∏ g : P.BigGroup,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
        (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val)
    else 0
  set S_prod := ∏ g : P.SmallGroup,
    if tt.2.1 g.val ∈ smallPrefixFibre J F.ell
        (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
        (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
      smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
    else 0
  have hbig_prod : B_prod =
      Erdos821.S2Core.freshBigFactor F n ν tr.2.1 tt.2.1 *
        (∏ g : P.BigGroup, (P.V g.val) ^ (-((tr.2.1 g).card : ℤ))) *
        r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (tt.2.2 g)).card) *
        (∏ g : P.BigGroup, (r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card)) := by
    have h1 : B_prod =
        ∏ g : P.BigGroup,
          bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
            (tr.1 g) (tr.2.1 g) (tr.2.2 g) (tt.2.1 g.val) := by
      apply Finset.prod_congr rfl
      intro g _
      rw [ite_eq_left (hbg g)]
    rw [h1]
    unfold bigGroupWeight Erdos821.S2Core.freshBigFactor
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_pow_eq_pow_sum]
    congr 1
    congr 1
    apply Finset.prod_congr rfl
    intro g _
    have hmem : tt.2.2 g = Erdos821.S2Core.translateMemory delta
        (Erdos821.S2Core.deleteMemoryIndices (ss.2.2 g) (Erdos821.S2Core.retrievedIndices tr g) +
          Erdos821.S2Core.storedMemory (ss.2.1 g.val) (tr.1 g)) :=
      (hvalid.2.2.2.2.2 g).2.2.2.2
    rw [hmem]
    rfl
  have hsmall_prod : S_prod =
      Erdos821.S2Core.smallTargetFactor (P := P) F * Erdos821.S2Core.smallDamping F J tt.1 := by
    have h1 : S_prod = ∏ g : P.SmallGroup, smallGroupWeight F J g (tt.1 g) := by
      apply Finset.prod_congr rfl
      intro g _
      rw [ite_eq_left (hsg g), hvalid.2.2.2.2.1]
    rw [h1, prod_smallGroupWeight_eq]
  have hw_eq : P.memoryWeight r.v tt =
      P.memoryWeight r.v ss * ∏ g : P.BigGroup, (r.v ^ (tr.1 g).card / r.v ^ (tr.2.1 g).card) := by
    unfold PrimeGroups.memoryWeight PrimeGroups.memorySize
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    have hcard := rawEdgeValid_memory_card A ν forward u ss tt tr hvalid g
    have hinj : Function.Injective (tr.2.2 g) := (hvalid.2.2.2.2.2 g).2.2.1
    have hle : (tr.2.1 g).card ≤ (ss.2.2 g).card := by
      have hc := Fintype.card_le_of_injective (tr.2.2 g) hinj
      simpa using hc
    have hvne : r.v ≠ 0 := ne_of_gt (lt_trans zero_lt_one r.v_gt)
    rw [hcard, pow_add]
    have hsub : r.v ^ ((ss.2.2 g).card - (tr.2.1 g).card) =
        r.v ^ (ss.2.2 g).card / r.v ^ (tr.2.1 g).card := by
      rw [eq_div_iff (pow_ne_zero _ hvne), ← pow_add, Nat.sub_add_cancel hle]
    rw [hsub]
    ring
  have hB_nn : 0 ≤ B_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    rw [ite_eq_left (hbg g)]
    exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
  have hS_nn : 0 ≤ S_prod := by
    apply Finset.prod_nonneg (fun g _ => ?_)
    rw [ite_eq_left (hsg g)]
    exact smallGroupWeight_nonneg F J g (hV g.val) _
  have haux_nn : 0 ≤ ν.auxMass u := by
    unfold Pattern.auxMass
    exact Finset.prod_nonneg (fun g _ =>
      Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
  have hdamp := source_damp_le_one F r J ss.1 ss.2.1 hvalid.1
    (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (ss.2.2 g)).card)
  have hlhs_eq : |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss tt tr| * P.memoryWeight r.v tt =
      (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) *
        (Erdos821.S2Core.smallDamping F J ss.1 *
          r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (ss.2.2 g)).card)) := by
    rw [abs_of_nonneg (rawEdgeWeight_nonneg r n A ν u ss tt tr hV htilted), hw_eq,
      hbig_prod, hsmall_prod]
    unfold Erdos821.S2Core.rawEdgeWeight
    rw [pow_add]
    ring
  rw [hlhs_eq]
  calc (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) *
        (Erdos821.S2Core.smallDamping F J ss.1 *
          r.rho ^ (∑ g : P.BigGroup, (Erdos821.S2Core.zeroMemoryIndices (ss.2.2 g)).card))
      ≤ (ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod)) * 1 := by
        apply mul_le_mul_of_nonneg_left hdamp
        exact mul_nonneg (mul_nonneg haux_nn (memoryWeight_nonneg r ss)) (mul_nonneg hB_nn hS_nn)
    _ = ν.auxMass u * P.memoryWeight r.v ss * (B_prod * S_prod) := mul_one _
def bigChoiceLabelSum (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g A_g : Finset (Fin (J + F.ell)))
    (f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card) : ℝ :=
  ∑ b_g : Fin (J + F.ell) → P.Prime g.val,
    if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g then
      bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g) B_g A_g f_g b_g
    else 0
def bigChoiceMapSum (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g A_g : Finset (Fin (J + F.ell))) : ℝ :=
  ∑ f_g : {idx : Fin (J + F.ell) // idx ∈ A_g} → Fin (ss.2.2 g).card,
    bigChoiceLabelSum F r n ν delta ss g B_g A_g f_g
def bigChoiceRetrSum (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell))
    (g : P.BigGroup) (B_g : Finset (Fin (J + F.ell))) : ℝ :=
  ∑ A_g : Finset (Fin (J + F.ell)),
    bigChoiceMapSum F r n ν delta ss g B_g A_g
lemma prod_le_const_pow {α: Type*} [Fintype α] (f: α → ℝ) (C: ℝ)
    (hf0 : ∀ a, 0 ≤ f a) (hfC : ∀ a, f a ≤ C) :
    ∏ a : α, f a ≤ C ^ Fintype.card α := by
  classical
  rw [← Finset.card_univ]
  have h : ∀ s : Finset α, ∏ a ∈ s, f a ≤ C ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hfC a) ih (Finset.prod_nonneg (fun x _ => hf0 x))
        (le_trans (hf0 a) (hfC a))
  exact h Finset.univ
lemma sum_transfer_labels_le (F: FixedData) (r: MemoryParameters F) (n: ℕ)
    (Cprom Csmall0 : ℝ)
    (hCprom : ∀ Z' a : ℕ, a ≤ F.ell + m → (Z' : ℝ) ^ a * r.rho ^ (Z' - a) ≤ Cprom)
    (hCsmall0 : ∀ Y : ℕ, F.ell ≤ Y →
      (Y : ℝ) ^ F.ell * F.q ^ ((((Y - F.ell : ℕ)) : ℝ) / 2) ≤ Csmall0)
    (hVlo : ∀ g : P.Group, F.vMin ≤ P.V g)
    (htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p)
    (htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P n g.val p ≤ 2)
    (ν : Pattern P J F.ell m) (delta : ℤ) (ss : P.MemoryState (J + F.ell)) :
    (∑ tr : Erdos821.S2Core.TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
            bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
          else 0)) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup *
        (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
  classical
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => lt_of_lt_of_le F.vMin_pos (hVlo g)
  let F_small : (g : P.SmallGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun g b_g =>
      if b_g ∈ smallPrefixFibre J F.ell
          (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
      else 0
  let F_big : Erdos821.S2Core.TransferChoice ss → (g : P.BigGroup) → (Fin (J + F.ell) → P.Prime g.val) → ℝ :=
    fun tr g b_g =>
      if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) b_g
      else 0
  have hinner : (∑ tr : Erdos821.S2Core.TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup, F_big tr g (b g.val)) *
        (∏ g : P.SmallGroup, F_small g (b g.val))) =
      (∑ tr : Erdos821.S2Core.TransferChoice ss,
        ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) *
      (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun tr _ => sum_labels_split (F_big tr) F_small)
  have hgoal_eq : (∑ tr : Erdos821.S2Core.TransferChoice ss,
      ∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
            bigGroupWeight F r n ν delta g (ss.2.1 g.val) (ss.2.2 g)
              (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
              (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta ss.1 g)
          else 0)) =
      (∑ tr : Erdos821.S2Core.TransferChoice ss,
        ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) *
      (∏ g : P.SmallGroup, ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) := hinner
  rw [hgoal_eq]
  have htr_eq : (∑ tr : Erdos821.S2Core.TransferChoice ss,
      ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (tr.1 g) (tr.2.1 g) (tr.2.2 g)) =
      ∏ g : P.BigGroup, ∑ B_g : Finset (Fin (J + F.ell)),
        bigChoiceRetrSum F r n ν delta ss g B_g := by
    unfold Erdos821.S2Core.TransferChoice
    rw [Fintype.sum_prod_type]
    have hstep1 : ∀ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        (∑ p : (A : (g : P.BigGroup) → Finset (Fin (J + F.ell))) ×
            ((g : P.BigGroup) → (i : {i : Fin (J + F.ell) // i ∈ A g}) → Fin (ss.2.2 g).card),
          ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (p.1 g) (p.2 g)) =
        ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta ss g (B g) := by
      intro B
      rw [Fintype.sum_sigma]
      have hstep_f : (∑ a : P.BigGroup → Finset (Fin (J + F.ell)),
          ∑ f : (g : P.BigGroup) → {idx : Fin (J + F.ell) // idx ∈ a g} → Fin (ss.2.2 g).card,
            ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (a g) (f g)) =
          ∑ a : P.BigGroup → Finset (Fin (J + F.ell)),
            ∏ g : P.BigGroup, bigChoiceMapSum F r n ν delta ss g (B g) (a g) :=
        Finset.sum_congr rfl (fun a _ =>
          sum_pi_prod (fun g f_g => bigChoiceLabelSum F r n ν delta ss g (B g) (a g) f_g))
      rw [hstep_f]
      exact sum_pi_prod (fun g A_g => bigChoiceMapSum F r n ν delta ss g (B g) A_g)
    have hstep2 : (∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
        ∑ p : (A : (g : P.BigGroup) → Finset (Fin (J + F.ell))) ×
            ((g : P.BigGroup) → (i : {i : Fin (J + F.ell) // i ∈ A g}) → Fin (ss.2.2 g).card),
          ∏ g : P.BigGroup, bigChoiceLabelSum F r n ν delta ss g (B g) (p.1 g) (p.2 g)) =
        ∑ B : (g : P.BigGroup) → Finset (Fin (J + F.ell)),
          ∏ g : P.BigGroup, bigChoiceRetrSum F r n ν delta ss g (B g) :=
      Finset.sum_congr rfl (fun B _ => hstep1 B)
    rw [hstep2]
    exact sum_pi_prod (fun g B_g => bigChoiceRetrSum F r n ν delta ss g B_g)
  rw [htr_eq]
  have hbig_prod_le : (∏ g : P.BigGroup,
      ∑ B_g : Finset (Fin (J + F.ell)), bigChoiceRetrSum F r n ν delta ss g B_g) ≤
      (bigGroupConst F r m Cprom) ^ Fintype.card P.BigGroup := by
    apply prod_le_const_pow
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      refine Finset.sum_nonneg (fun B_g _ => Finset.sum_nonneg (fun A_g _ =>
        Finset.sum_nonneg (fun f_g _ => Finset.sum_nonneg (fun b_g _ => ?_))))
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta g (hVpos g.val) (htilted_nn g) _ _ _ _ _ _
      · exact le_refl 0
    · intro g
      unfold bigChoiceRetrSum bigChoiceMapSum bigChoiceLabelSum
      exact bigGroup_sum_le F r n Cprom hCprom ν delta g (hVlo g.val)
        (htilted_nn g) (htilted_sum g) (ss.2.1 g.val) (ss.2.2 g)
  have hsmall_prod_le : (∏ g : P.SmallGroup,
      ∑ b_g : Fin (J + F.ell) → P.Prime g.val, F_small g b_g) ≤
      (max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)) ^ Fintype.card P.SmallGroup := by
    apply prod_le_const_pow
    · intro g
      refine Finset.sum_nonneg (fun b_g _ => ?_)
      dsimp [F_small]
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
      · exact le_refl 0
    · intro g
      exact smallPrefixFibre_sum_le F J m Csmall0 hCsmall0 g (hVlo g.val) _ _
  apply mul_le_mul hbig_prod_le hsmall_prod_le
  · refine Finset.prod_nonneg (fun g _ => Finset.sum_nonneg (fun b_g _ => ?_))
    dsimp [F_small]
    split_ifs
    · exact smallGroupWeight_nonneg F J g (hVpos g.val) _
    · exact le_refl 0
  · exact pow_nonneg (bigGroupConst_pos F r m Cprom).le _
lemma sum_target_for_choice_le (r: MemoryParameters F) (n: ℕ) (theta: ℝ) (i: Fin n)
    (A : Model F P J m) (s : P.MemoryState (J + F.ell)) (c : Erdos821.S2Core.EdgeChoice A s)
    (S : Finset (P.MemoryState (J + F.ell)))
    (hV : ∀ g : P.Group, 0 < P.V g)
    (htilted : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P n g.val p) :
    (∑ t ∈ S,
      if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
        ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
      else 0) ≤
    patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
      (∑ b : P.Labels (J + F.ell),
        (∏ g : P.BigGroup,
          if bigGroupValid (A.pattern c.2.2.1)
              (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
            bigGroupWeight F r n (A.pattern c.2.2.1)
              (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
              g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
              (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
          else 0) *
        (∏ g : P.SmallGroup,
          if b g.val ∈ smallPrefixFibre J F.ell
              (Erdos821.S2Core.translateSmallResidues
                (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                s.1 g)
              (fun j => (Erdos821.S2Core.permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
            smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues
              (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
              s.1 g)
          else 0)) := by
  classical
  set ss := Erdos821.S2Core.permuteActive c.1 s
  set ν := A.pattern c.2.2.1
  set u := c.2.2.2.1
  set tr := c.2.2.2.2
  set delta := Erdos821.S2Core.edgeDelta A ν (Erdos821.S2Core.edgeForward i) ss.2.1 u
  let Term : P.Labels (J + F.ell) → ℝ := fun b =>
    (∏ g : P.BigGroup,
      if bigGroupValid ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
        bigGroupWeight F r n ν delta g (ss.2.1 g.val) (s.2.2 g)
          (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
      else 0) *
    (∏ g : P.SmallGroup,
      if b g.val ∈ smallPrefixFibre J F.ell
          (Erdos821.S2Core.translateSmallResidues delta s.1 g)
          (fun j => ss.2.1 g.val (Fin.castAdd F.ell j)) then
        smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues delta s.1 g)
      else 0)
  have hTerm_nn : ∀ b : P.Labels (J + F.ell), 0 ≤ Term b := by
    intro b
    apply mul_nonneg
    · apply Finset.prod_nonneg (fun g _ => ?_)
      split_ifs
      · exact bigGroupWeight_nonneg F r n ν delta g (hV g.val) (htilted g) _ _ _ _ _ _
      · exact le_refl 0
    · apply Finset.prod_nonneg (fun g _ => ?_)
      split_ifs
      · exact smallGroupWeight_nonneg F J g (hV g.val) _
      · exact le_refl 0
  have hpt : ∀ t ∈ S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c),
      ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t ≤
        patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1) := by
    intro t ht
    have hval : Erdos821.S2Core.edgeChoiceValid A .all i s t c := (Finset.mem_filter.mp ht).2
    have hcoeff := edgeChoiceCoefficient_norm_le_patternSup A n r.rho theta i s t c
    have hraw := rawEdgeWeight_mul_weight_le r n A ν (Erdos821.S2Core.edgeForward i) u ss (Erdos821.S2Core.permuteActive c.2.1 t)
      tr hV htilted hval.1
    have hwt_t : P.memoryWeight r.v (Erdos821.S2Core.permuteActive c.2.1 t) = P.memoryWeight r.v t := rfl
    have hwt_s : P.memoryWeight r.v ss = P.memoryWeight r.v s := rfl
    rw [hwt_t, hwt_s] at hraw
    calc ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
        ≤ (patternSup A c.2.2.1 *
            |Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss (Erdos821.S2Core.permuteActive c.2.1 t) tr|) *
            P.memoryWeight r.v t :=
          mul_le_mul_of_nonneg_right hcoeff (memoryWeight_nonneg r t)
      _ = patternSup A c.2.2.1 *
          (|Erdos821.S2Core.rawEdgeWeight A n r.rho ν u ss (Erdos821.S2Core.permuteActive c.2.1 t) tr| *
            P.memoryWeight r.v t) := by ring
      _ ≤ patternSup A c.2.2.1 *
          (ν.auxMass u * P.memoryWeight r.v s * Term (P.act c.2.1 t.2.1)) :=
          mul_le_mul_of_nonneg_left hraw (patternSup_nonneg A c.2.2.1)
      _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          Term (P.act c.2.1 t.2.1) := by ring
  have hinj : Set.InjOn (fun t : P.MemoryState (J + F.ell) => P.act c.2.1 t.2.1)
      (S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hv₁ : Erdos821.S2Core.edgeChoiceValid A .all i s t₁ c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)).2
    have hv₂ : Erdos821.S2Core.edgeChoiceValid A .all i s t₂ c := (Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)).2
    have h1 : t₁.1 = t₂.1 := (valid_target_small A i s t₁ c hv₁).trans
      (valid_target_small A i s t₂ c hv₂).symm
    have h2 : t₁.2.1 = t₂.2.1 := by
      funext g j
      have hj := congrArg (fun b : P.Labels (J + F.ell) => b g ((c.2.1 g).symm j)) heq
      simpa [PrimeGroups.act] using hj
    have h3 : t₁.2.2 = t₂.2.2 := by
      funext g
      exact (valid_target_mem A i s t₁ c hv₁ g).trans (valid_target_mem A i s t₂ c hv₂ g).symm
    cases t₁ with
    | mk y₁ p₁ =>
      cases p₁ with
      | mk a₁ m₁ =>
        cases t₂ with
        | mk y₂ p₂ =>
          cases p₂ with
          | mk a₂ m₂ =>
            dsimp at h1 h2 h3
            subst h1 h2 h3
            rfl
  have hsum_img : (∑ t ∈ S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c),
      Term (P.act c.2.1 t.2.1)) ≤ ∑ b : P.Labels (J + F.ell), Term b := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_univ_sum_of_nonneg hTerm_nn
  have hC_nn : 0 ≤ patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s := by
    apply mul_nonneg
    · apply mul_nonneg (patternSup_nonneg A c.2.2.1)
      unfold Pattern.auxMass
      exact Finset.prod_nonneg (fun g _ =>
        Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hV g) (u g j)).le))
    · exact memoryWeight_nonneg r s
  calc (∑ t ∈ S,
        if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t
        else 0)
      = ∑ t ∈ S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c),
          ‖Erdos821.S2Core.edgeChoiceCoefficient A n r.rho theta i s t c‖ * P.memoryWeight r.v t := by
        rw [← Finset.sum_filter]
    _ ≤ ∑ t ∈ S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c),
          patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
            Term (P.act c.2.1 t.2.1) :=
        Finset.sum_le_sum hpt
    _ = patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          ∑ t ∈ S.filter (fun t => Erdos821.S2Core.edgeChoiceValid A .all i s t c),
            Term (P.act c.2.1 t.2.1) := by
        rw [← Finset.mul_sum]
    _ ≤ patternSup A c.2.2.1 * ν.auxMass u * P.memoryWeight r.v s *
          ∑ b : P.Labels (J + F.ell), Term b :=
        mul_le_mul_of_nonneg_left hsum_img hC_nn
theorem row_tsum_le (F: FixedData) (r: MemoryParameters F) (m: ℕ) (C₁: ℝ) :
    ∃ Ca : ℝ, ∀ J : ℕ, ∃ x₀ : ℝ, ∀ x : ℝ, x ≥ x₀ → ∀ P : PrimeGroups,
      P.Admissible F x → ∀ A : Model F P J m, A.patternMass ≤ (L x) ^ C₁ →
      ∀ (theta : ℝ) (i : Fin (N x)) (s : P.MemoryState (J + F.ell)),
        ∑' t, ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
          P.memoryWeight r.v t ≤
          (L x) ^ Ca * P.memoryWeight r.v s := by
  classical
  obtain ⟨Cprom, hCprom_pos, hCprom⟩ :=
    promo_allmaps_bound r.rho r.rho_pos r.rho_lt (F.ell + m)
  obtain ⟨Csmall0, hCsmall0_pos, hCsmall0⟩ :=
    small_count_damp F.q F.q_pos F.q_lt F.ell
  let Cbig := bigGroupConst F r m Cprom
  have hCbig_ge : 1 ≤ Cbig := bigGroupConst_ge_one F r m Cprom
  have hCbig_pos : 0 < Cbig := bigGroupConst_pos F r m Cprom
  let Csmall := max 1 (max 1 ((F.vMin⁻¹) ^ (F.ell + m)) * Csmall0)
  have hCsmall_ge : 1 ≤ Csmall := le_max_left _ _
  have hCsmall_pos : 0 < Csmall := lt_of_lt_of_le zero_lt_one hCsmall_ge
  let Kbig : ℝ := F.C₀ * Real.log Cbig
  let Ksmall : ℝ := F.C₀ * Real.log Csmall
  have hKbig_nn : 0 ≤ Kbig := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCbig_ge)
  have hKsmall_nn : 0 ≤ Ksmall := mul_nonneg F.C₀_pos.le (Real.log_nonneg hCsmall_ge)
  refine ⟨C₁ + Kbig + Ksmall, fun J => ?_⟩
  let xfact : ℝ := 10 * ((taylorTerms F).factorial : ℝ)
  refine ⟨max 3 (Real.exp xfact), fun x hx P hP A hA theta i s => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxexp : Real.exp xfact ≤ x := le_trans (le_max_right _ _) hx
  have hL1 : 1 < L x := one_lt_L hx3
  have hLpos : 0 < L x := lt_trans zero_lt_one hL1
  have hLfact : xfact ≤ L x := by
    have hlog := Real.log_le_log (Real.exp_pos _) hxexp
    rwa [Real.log_exp] at hlog
  have hx1 : 1 ≤ L x := hL1.le
  have hL10 : 10 * ((taylorTerms F).factorial : ℝ) ≤ L x := hLfact
  have hVlo : ∀ g : P.Group, F.vMin ≤ P.V g := fun g => (hP.2.2.2.2.1 g).1
  have hVpos : ∀ g : P.Group, 0 < P.V g := fun g => V_pos_of_adm hP g
  have hVne : ∀ g : P.Group, P.V g ≠ 0 := fun g => ne_of_gt (hVpos g)
  have htilted_nn : ∀ g : P.BigGroup, ∀ p : P.Prime g.val, 0 ≤ tiltedMu F P (N x) g.val p :=
    fun g p => (tiltedMu_pos hx1 hP (N x) rfl hL10 g p).le
  have htilted_sum : ∀ g : P.BigGroup, ∑ p : P.Prime g.val, tiltedMu F P (N x) g.val p ≤ 2 :=
    fun g => tiltedMu_sum_le_two hx1 hP (N x) rfl hL10 g
  have hcard_big : ((Fintype.card P.BigGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.bigGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.2.2.1
    have hcard_eq : (Fintype.card P.BigGroup : ℝ) = (P.bigGroups.card : ℝ) := by
      rw [PrimeGroups.bigGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hcard_small : ((Fintype.card P.SmallGroup : ℕ) : ℝ) ≤ F.C₀ * Real.log (L x) := by
    have hle : (P.smallGroups.card : ℝ) ≤ F.C₀ * T x := hP.2.1
    have hcard_eq : (Fintype.card P.SmallGroup : ℝ) = (P.smallGroups.card : ℝ) := by
      rw [PrimeGroups.smallGroups]
      simp [Fintype.card_subtype]
    rw [hcard_eq]
    exact hle
  have hbig_pow : Cbig ^ Fintype.card P.BigGroup ≤ (L x) ^ Kbig :=
    pow_groups_le_rpow Cbig hCbig_pos _ F.C₀ (L x) Kbig
      F.C₀_pos hL1 hKbig_nn (le_refl _) hcard_big
  have hsmall_pow : Csmall ^ Fintype.card P.SmallGroup ≤ (L x) ^ Ksmall :=
    pow_groups_le_rpow Csmall hCsmall_pos _ F.C₀ (L x) Ksmall
      F.C₀_pos hL1 hKsmall_nn (le_refl _) hcard_small
  have hwpos : 0 < P.memoryWeight r.v s := memoryWeight_pos r s
  have hfin : Set.Finite {t : P.MemoryState (J + F.ell) |
      Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
    row_kernel_set_finite A r.rho theta i s
  have htsum_eq : (∑' t, ‖((Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t : ℝ) : ℂ)‖ *
        P.memoryWeight r.v t) =
      ∑ t ∈ hfin.toFinset,
        Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t := by
    rw [tsum_eq_sum]
    · apply Finset.sum_congr rfl
      intro t _
      rw [norm_cast_absolute]
    · intro b hb
      have hnot : b ∉ {t : P.MemoryState (J + F.ell) |
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t ≠ 0} :=
        fun hcon => hb (hfin.mem_toFinset.mpr hcon)
      simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hnot
      rw [norm_cast_absolute, hnot, zero_mul]
  let P_all : ℝ := Cbig ^ Fintype.card P.BigGroup * Csmall ^ Fintype.card P.SmallGroup
  have hP_all_nn : 0 ≤ P_all :=
    mul_nonneg (pow_nonneg hCbig_pos.le _) (pow_nonneg hCsmall_pos.le _)
  have hrow_fin_le : ∑ t ∈ hfin.toFinset,
        Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t ≤
      A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
        (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := by
    have hswap : (∑ t ∈ hfin.toFinset,
          Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t) =
        Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0 := by
      unfold Erdos821.S2Core.absoluteMemoryEdgeKernel
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
    rw [hswap]
    have hc_sum : (∑ c : Erdos821.S2Core.EdgeChoice A s,
          ∑ t ∈ hfin.toFinset,
            if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
              ‖Erdos821.S2Core.edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
            else 0) ≤
        ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
          (A.patternMass * P_all * P.memoryWeight r.v s) := by
      calc (∑ c : Erdos821.S2Core.EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0)
          ≤ ∑ c : Erdos821.S2Core.EdgeChoice A s,
              patternSup A c.2.2.1 * (A.pattern c.2.2.1).auxMass c.2.2.2.1 * P.memoryWeight r.v s *
                (∑ b : P.Labels (J + F.ell),
                  (∏ g : P.BigGroup,
                    if bigGroupValid (A.pattern c.2.2.1)
                        (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                        g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                        (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val) then
                      bigGroupWeight F r (N x) (A.pattern c.2.2.1)
                        (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                        g ((Erdos821.S2Core.permuteActive c.1 s).2.1 g.val) (s.2.2 g)
                        (c.2.2.2.2.1 g) (c.2.2.2.2.2.1 g) (c.2.2.2.2.2.2 g) (b g.val)
                    else 0) *
                  (∏ g : P.SmallGroup,
                    if b g.val ∈ smallPrefixFibre J F.ell
                        (Erdos821.S2Core.translateSmallResidues
                          (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                          s.1 g)
                        (fun j => (Erdos821.S2Core.permuteActive c.1 s).2.1 g.val (Fin.castAdd F.ell j)) then
                      smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues
                        (Erdos821.S2Core.edgeDelta A (A.pattern c.2.2.1) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive c.1 s).2.1 c.2.2.2.1)
                        s.1 g)
                    else 0)) :=
            Finset.sum_le_sum (fun c _ => sum_target_for_choice_le r (N x) theta i A s c hfin.toFinset hVpos htilted_nn)
        _ = ∑ π : P.Permutations (J + F.ell),
              ∑ τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) *
                      ∑ tr : Erdos821.S2Core.TransferChoice s,
                        ∑ b : P.Labels (J + F.ell),
                          (∏ g : P.BigGroup,
                            if bigGroupValid (A.pattern v)
                                (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                g ((Erdos821.S2Core.permuteActive π s).2.1 g.val) (s.2.2 g)
                                (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val) then
                              bigGroupWeight F r (N x) (A.pattern v)
                                (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                g ((Erdos821.S2Core.permuteActive π s).2.1 g.val) (s.2.2 g)
                                (tr.1 g) (tr.2.1 g) (tr.2.2 g) (b g.val)
                            else 0) *
                          (∏ g : P.SmallGroup,
                            if b g.val ∈ smallPrefixFibre J F.ell
                                (Erdos821.S2Core.translateSmallResidues
                                  (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                  s.1 g)
                                (fun j => (Erdos821.S2Core.permuteActive π s).2.1 g.val (Fin.castAdd F.ell j)) then
                              smallGroupWeight F J g (Erdos821.S2Core.translateSmallResidues
                                (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                                s.1 g)
                            else 0) := by
            unfold Erdos821.S2Core.EdgeChoice
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun π _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun τ _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun v _ => ?_)
            rw [Fintype.sum_prod_type]
            apply Finset.sum_congr rfl (fun u _ => ?_)
            dsimp only []
            rw [← Finset.mul_sum]
        _ ≤ ∑ _π : P.Permutations (J + F.ell),
              ∑ _τ : P.Permutations (J + F.ell),
                ∑ v : Fin A.patternCount,
                  ∑ u : P.Aux J,
                    (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all := by
            apply Finset.sum_le_sum (fun π _ => Finset.sum_le_sum (fun τ _ =>
              Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun u _ => ?_))))
            apply mul_le_mul_of_nonneg_left
              (sum_transfer_labels_le F r (N x) Cprom Csmall0 hCprom hCsmall0
                hVlo htilted_nn htilted_sum (A.pattern v)
                (Erdos821.S2Core.edgeDelta A (A.pattern v) (Erdos821.S2Core.edgeForward i) (Erdos821.S2Core.permuteActive π s).2.1 u)
                (Erdos821.S2Core.permuteActive π s))
            apply mul_nonneg
            · apply mul_nonneg (patternSup_nonneg A v)
              unfold Pattern.auxMass
              exact Finset.prod_nonneg (fun g _ =>
                Finset.prod_nonneg (fun j _ => (mu_pos_of_V_pos g (hVpos g) (u g j)).le))
            · exact memoryWeight_nonneg r s
        _ = ((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * P_all * P.memoryWeight r.v s) := by
            have hu : ∀ v : Fin A.patternCount,
                (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all) =
                patternSup A v * (P.memoryWeight r.v s * P_all) := by
              intro v
              have h1 : (∑ u : P.Aux J, (patternSup A v * (A.pattern v).auxMass u * P.memoryWeight r.v s) * P_all) =
                  patternSup A v * (∑ u : P.Aux J, (A.pattern v).auxMass u) * (P.memoryWeight r.v s * P_all) := by
                rw [Finset.mul_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl (fun u _ => by ring)
              rw [h1, auxMass_sum_eq_one (A.pattern v) hVne, mul_one]
            simp_rw [hu, ← Finset.sum_mul, sum_patternSup_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc (Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
          ∑ c : Erdos821.S2Core.EdgeChoice A s,
            ∑ t ∈ hfin.toFinset,
              if Erdos821.S2Core.edgeChoiceValid A .all i s t c then
                ‖Erdos821.S2Core.edgeChoiceCoefficient A (N x) r.rho theta i s t c‖ * P.memoryWeight r.v t
              else 0)
        ≤ Erdos821.S2Core.edgeSymmetryFactor P (J + F.ell) *
            (((Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ)) *
              (A.patternMass * P_all * P.memoryWeight r.v s)) :=
          mul_le_mul_of_nonneg_left hc_sum (edgeSymmetryFactor_nonneg P (J + F.ell))
      _ = A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := by
          unfold Erdos821.S2Core.edgeSymmetryFactor
          have hcard_pos : (0 : ℝ) < (Fintype.card (P.Permutations (J + F.ell)) : ℝ) ^ (2 : ℕ) := by
            positivity
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcard_pos), one_mul]
          dsimp [P_all]
          ring
  rw [htsum_eq]
  calc ∑ t ∈ hfin.toFinset,
        Erdos821.S2Core.absoluteMemoryEdgeKernel A (N x) r.rho theta i .all s t * P.memoryWeight r.v t
      ≤ A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
          (Csmall ^ Fintype.card P.SmallGroup) * P.memoryWeight r.v s := hrow_fin_le
    _ ≤ ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) * P.memoryWeight r.v s := by
        have hCb0 : 0 ≤ Cbig ^ Fintype.card P.BigGroup := pow_nonneg hCbig_pos.le _
        have hCs0 : 0 ≤ Csmall ^ Fintype.card P.SmallGroup := pow_nonneg hCsmall_pos.le _
        have hL10' : 0 ≤ (L x) ^ C₁ := Real.rpow_nonneg hLpos.le _
        have hL20 : 0 ≤ (L x) ^ Kbig := Real.rpow_nonneg hLpos.le _
        have hL30 : 0 ≤ (L x) ^ Ksmall := Real.rpow_nonneg hLpos.le _
        have hmid : A.patternMass * (Cbig ^ Fintype.card P.BigGroup) *
            (Csmall ^ Fintype.card P.SmallGroup) ≤
            ((L x) ^ C₁) * ((L x) ^ Kbig) * ((L x) ^ Ksmall) := by
          apply mul_le_mul _ hsmall_pow hCs0 (mul_nonneg hL10' hL20)
          exact mul_le_mul hA hbig_pow hCb0 hL10'
        exact mul_le_mul hmid (le_refl _) hwpos.le (mul_nonneg (mul_nonneg hL10' hL20) hL30)
    _ = (L x) ^ (C₁ + Kbig + Ksmall) * P.memoryWeight r.v s := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos]
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
lemma finite_multiset_bounded (α: Type*) [Fintype α] [DecidableEq α] (N: ℕ) :
    Set.Finite {z : Multiset α | z.card ≤ N} := by
  classical
  let S : Set (Multiset α) := {z | z.card ≤ N}
  suffices h : Finite S by exact h
  let F := (a : α) → Fin (N + 1)
  have hF : Fintype F := inferInstance
  have hFinF : Finite F := inferInstance
  let f : S → F := fun z a =>
    ⟨z.val.count a, Nat.lt_succ_of_le (le_trans (Multiset.count_le_card a z.val) z.property)⟩
  have hfinj : Function.Injective f := by
    intro ⟨z1, h1⟩ ⟨z2, h2⟩ heq
    simp only [S, Set.mem_ofPred_eq] at h1 h2
    have hcount : ∀ a : α, z1.count a = z2.count a := by
      intro a
      have h : f ⟨z1, h1⟩ a = f ⟨z2, h2⟩ a := by rw [heq]
      simp only [f] at h
      exact congrArg Fin.val h
    have heqz : z1 = z2 := by
      ext a
      exact hcount a
    simp [heqz]
  exact Finite.of_injective f hfinj
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
variable {α: Type*} [Fintype α] [DecidableEq α]
def multFact (z: Multiset α): ℝ :=
  ∏ u ∈ z.toFinset, ((z.count u).factorial : ℝ)
omit [Fintype α] in
lemma multFact_pos (z: Multiset α): 0 < multFact z := by
  unfold multFact
  apply Finset.prod_pos
  intro u _
  positivity
end Erdos821.P3Edge
end
end

section
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Erdos821.P3Edge
open Erdos821.Blueprint.Graph
open Erdos821.S2Core
variable {F: FixedData} {P: PrimeGroups} {J m: ℕ}
lemma translateParticle_add (d₁ d₂: ℤ) {g: P.Group} (z: P.Particle g) :
    Erdos821.S2Core.translateParticle d₁ (Erdos821.S2Core.translateParticle d₂ z) = Erdos821.S2Core.translateParticle (d₁ + d₂) z := by
  cases z with
  | mk p r =>
    unfold Erdos821.S2Core.translateParticle
    dsimp only []
    congr 1
    push_cast
    ring
lemma translateParticle_zero {g: P.Group} (z: P.Particle g) :
    Erdos821.S2Core.translateParticle 0 z = z := by
  cases z with
  | mk p r =>
    unfold Erdos821.S2Core.translateParticle
    dsimp only []
    congr 1
    simp
lemma translateParticle_neg_cancel (d: ℤ) {g: P.Group} (z: P.Particle g) :
    Erdos821.S2Core.translateParticle (-d) (Erdos821.S2Core.translateParticle d z) = z := by
  rw [translateParticle_add, neg_add_cancel, translateParticle_zero]
lemma translateParticle_cancel_neg (d: ℤ) {g: P.Group} (z: P.Particle g) :
    Erdos821.S2Core.translateParticle d (Erdos821.S2Core.translateParticle (-d) z) = z := by
  rw [translateParticle_add, add_neg_cancel, translateParticle_zero]
def translateParticle_equiv (d: ℤ) {g: P.Group} :
    P.Particle g ≃ P.Particle g where
  toFun := Erdos821.S2Core.translateParticle d
  invFun := Erdos821.S2Core.translateParticle (-d)
  left_inv := translateParticle_neg_cancel d
  right_inv := translateParticle_cancel_neg d
lemma translateParticle_injective (d: ℤ) {g: P.Group} :
    Function.Injective (Erdos821.S2Core.translateParticle (P := P) (g := g) d) :=
  (translateParticle_equiv d).injective
lemma translateMemory_neg_cancel (d: ℤ) {g: P.Group} (z: P.Memory g) :
    Erdos821.S2Core.translateMemory (-d) (Erdos821.S2Core.translateMemory d z) = z := by
  unfold Erdos821.S2Core.translateMemory
  rw [Multiset.map_map]
  have hcomp : (Erdos821.S2Core.translateParticle (-d) ∘ Erdos821.S2Core.translateParticle d) =
      (id : P.Particle g → P.Particle g) := by
    funext x
    exact translateParticle_neg_cancel d x
  rw [hcomp, Multiset.map_id]
lemma translateMemory_add (d: ℤ) {g: P.Group} (z₁ z₂: P.Memory g) :
    Erdos821.S2Core.translateMemory d (z₁ + z₂) = Erdos821.S2Core.translateMemory d z₁ + Erdos821.S2Core.translateMemory d z₂ := by
  unfold Erdos821.S2Core.translateMemory
  exact Multiset.map_add _ z₁ z₂
lemma translateMemory_count (d: ℤ) {g: P.Group} (z: P.Memory g) (v: P.Particle g) :
    (Erdos821.S2Core.translateMemory d z).count (Erdos821.S2Core.translateParticle d v) = z.count v := by
  unfold Erdos821.S2Core.translateMemory
  exact Multiset.count_map_eq_count' (Erdos821.S2Core.translateParticle d) z (translateParticle_injective d) v
lemma multFact_eq_prod_univ {α: Type*} [Fintype α] [DecidableEq α] (z: Multiset α) :
    multFact z = ∏ u : α, ((z.count u).factorial : ℝ) := by
  unfold multFact
  apply Finset.prod_subset (Finset.subset_univ z.toFinset)
  intro u _ hu
  have hc : z.count u = 0 := Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hu)
  simp [hc]
lemma multFact_translateMemory (d: ℤ) {g: P.Group} (z: P.Memory g) :
    multFact (Erdos821.S2Core.translateMemory d z) = multFact z := by
  rw [multFact_eq_prod_univ, multFact_eq_prod_univ]
  rw [← Equiv.prod_comp (translateParticle_equiv (P := P) (g := g) d)]
  apply Finset.prod_congr rfl
  intro v _
  change (((Erdos821.S2Core.translateMemory d z).count (Erdos821.S2Core.translateParticle d v)).factorial : ℝ) = _
  rw [translateMemory_count]
lemma groupMemoryMass_eq_div_multFact (F: FixedData) (n: ℕ) (g: P.Group) (z: P.Memory g) :
    P.groupMemoryMass F n g z =
      (z.map (fun u => tiltedMu F P n g u.1)).prod / multFact z := rfl
end Erdos821.P3Edge
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
