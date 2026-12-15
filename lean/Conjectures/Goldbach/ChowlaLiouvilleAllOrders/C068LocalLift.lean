import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C066Transport
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C067Horizontal

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.LocalSieve.BCH
/-! # A uniform trajectory theorem on rational BCH nilmanifolds

The bounded representatives theorem supplies the coordinate box.
The quotient projection is Lipschitz there with the quantitative
constant from the BCH metric estimates. These two inputs furnish a
finite code with the required size bound.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

/-- Uniformity in the dimension and the coefficient, lattice and
inverse-radius bounds. The exponent depends only on the step and the
fixed exponent in the inverse-radius bound. -/
theorem bch_code (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (u r : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (H : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      0 < r → 1/r ≤ Real.exp ((u+2)^a) →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      Code (dist : X → X → ℝ) (Real.exp ((u+D)^D)) (2*r) := by
  obtain ⟨C₀,hC₀,hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C,hC,hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C+5,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H u r hl hin hout hc hu hd hH hl' hr hri
  let := realificationQuotientMetricSpace e Γ l hl hout
  let B : ℝ≥0 := ⟨Real.exp ((u + C₀)^C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
  let Λ := Γ.map NilpotentLieBCHGroup.realificationHom
  let φ := basisHomeomorph (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let f : (ι → ℝ) → G ⧸ Λ := fun v => QuotientGroup.mk (φ.symm v)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ) (lieStructureConstants e)
      (fun i j k => (realLieBasis_structure e i j k).symm) hc Λ
      (realification_subgroup_closed_discrete e Γ l hl hout).1 B hB
  have hcov : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨z,hz,γ,hγ,hg⟩ := hrep e hnil Γ l H u hl hin hc hu hd hH hl' g
      refine ⟨φ z,hz,?_⟩
      unfold f
      rw [Homeomorph.symm_apply_apply, hg]
      exact (quotient_mk_mul_mem Λ z ⟨γ,hγ⟩).symm
  obtain ⟨hb,hk,hri'⟩ := hbudget (Fintype.card ι) H u hu hd hH
  exact code_of_box f (Real.exp_pos _) hr hf hcov hC hu hd hb hk (hri.trans hri')

/-- The large sieve comparison for every trajectory on a realified
nilmanifold. The same numerical threshold works for all manifolds with
the indicated bounds. -/
theorem bch_uniform (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), 200^4 ≤ P → 2 ≤ H₀ → H₀ ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → 8*(Q : ℝ)*T ≤ Real.exp ((u+2)^a) →
      Room P H₀ Q (Real.exp ((u+D)^D)) T →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_code s a
  refine ⟨D,hD,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hP h₀ hp hh hQ hT hi hs
  let := realificationQuotientMetricSpace e Γ l hl hout
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have c := h e hnil Γ l Ht u (1/(8*(Q : ℝ)*T)) hl hin hout hc hu hd hHt hl'
    (by positivity) (by simpa only [one_div,inv_inv] using hi)
  exact uniform_of_code hP h₀ hp hh hQ hT hs c

end Chowla.LocalSieve
end
end

-- Chowla.LocalSieve.Manifold
/-! # The zero-kernel estimate in the geometric parameter range -/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

theorem bch_uniform_power (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp u → T ≤ Real.exp u →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → Real.exp ((u+D)^D) ≤ H₀ →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_uniform s 3
  refine ⟨D+10,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hp hh hQ hT hq ht hlog hsize
  have hd' : 12 ≤ D+10 := by omega
  have hlower : (12 : ℝ) ≤ u + (D+10 : ℕ) :=
    (by exact_mod_cast hd' : (12:ℝ) ≤ (D+10 : ℕ)).trans (le_add_of_nonneg_left hu)
  have hbase : (200:ℝ)^4 ≤ H₀ := by
    calc
      _ ≤ 12^12 := by norm_num
      _ ≤ (u + (D+10 : ℕ))^12 := pow_le_pow_left₀ (by norm_num) hlower _
      _ ≤ (u + (D+10 : ℕ))^(D+10) :=
        pow_le_pow_right₀ (by linarith only [hlower]) hd'
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hsize)
  have hbase' : 200^4 ≤ H₀ := by exact_mod_cast hbase
  have hp' := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans hp
  have hT' := zero_le_one.trans hT
  exact h e hnil Γ l Ht u hl hin hout hc hu hd hHt hl' P H₀ H Q T
    (hbase'.trans hp') (by omega) hp' hh hQ hT (radius_bound hu hq ht hT')
    (room_of_power hu hD (by omega) hq ht hT' hlog hsize)

end Chowla.LocalSieve
end
end

-- Chowla.LocalLift.Leaf
/-! # The intrinsic zero-kernel comparison -/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem Data.injective (h : Data D B π k p) (hi : Function.Injective π) :
    Function.Injective h.orbit.π := by
  have hreal : Function.Injective (realificationLieHom π) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) π.toLinearMap hi
  intro u v he
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change u.log = v.log
  apply coefficients.injective
  apply Finsupp.ext
  intro a
  apply hreal
  have hh := congrArg (fun g : Transport.Orbit B.filtration.realification =>
    coefficients g.log a) he
  change coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers u).log a =
    coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers v).log a at hh
  rw [Direct.projectOrbit_log,Direct.projectOrbit_log,coefficients_map,coefficients_map] at hh
  exact hh

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.inj_of_zero (h : Data D B π 0 p) : Function.Injective π := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h.kernel))

theorem Comparison.zero (s : ℕ) : ∃ C, 2 ≤ C ∧ Comparison s 0 C := by
  obtain ⟨C,hC,hs⟩ := LocalSieve.bch_uniform_power s
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hlog _ hsize g hg
  obtain ⟨u,hu⟩ := hg
  have hp₀ : 0 ≤ p := by linarith
  have hsc (i j k) :
      RationalHeightLE (lieStructureConstants D.basis i j k) ⌊Real.exp p⌋₊ := by
    obtain ⟨ha,hb⟩ := (rationalLogHeight_le_iff ..).mp (A.source.2.2.1 i j k)
    exact ⟨Nat.le_floor ha,Nat.le_floor hb⟩
  let := D.metricSpace
  have uni := hs D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
    D.grid _ p D.grid_pos D.inner_grid D.outer_grid hsc hp₀
    (by simpa only [Fintype.card_fin] using A.source.1) (Nat.floor_le (Real.exp_pos p).le)
    A.source.2.1 P H₀ H Q T hP hH hQ hT hq ht hlog hsize (A.orbit.read u)
  refine LocalSieve.Uniform.terminal u hu (A.injective A.inj_of_zero)
    (Transport.progression D.filtration.realification) ?_ ?_ uni
  · intro q b
    rw [← hu]
    exact Direct.projectOrbit_progression _ _ _ A.layers _ _ _
  · exact fun q b n => A.progression_read q b u n

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Power
/-! # Quantitative closure of the kernel induction

The number of choices and the bound for a child's geometry come from
the current node. The inverse precision of the child is then chosen
uniformly at the common enlarged bound. A finite composition of the
resulting bounds is absorbed in a single exponent depending only on
the initial degree and kernel dimension.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

/-- Class of the next problems. The source model and its dimension
can change, as can the geometric data on the projected problem. -/
inductive Ranked (s k P H : ℕ) (p : ℝ) : Problem.{0} → Prop where
  | intrinsic {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      (A : Data D B π k p) {Q : ℕ} (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p)
      {g} (hg : g ∈ A.orbit.π.range) :
      Ranked s k P H p (A.orbit.problem (Transport.progression B.filtration.realification)
        g (P*H) Q)

structure Scales (P H₀ H : ℕ) (p : ℝ) : Prop where
  ge : 2 ≤ p
  prime : H₀^2 ≤ P
  length : H₀ ≤ H
  upper : Real.log P ≤ (H₀:ℝ)^(1/5:ℝ)
  lower : (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P

/-- The budget of the current node uses `2*T` and the chosen list
size. No data from deeper levels are required. -/
def Reduces (s k C : ℕ) : Prop :=
  ∀ (P H₀ H : ℕ) (p T : ℝ), Scales P H₀ H p → 1 ≤ T → T ≤ Real.exp p →
    Real.exp ((p+C)^C) ≤ H₀ →
    ∀ D, Ranked s (k+1) P H p D →
      D.Holds (Law.primes P) (P*H) (1/T) (1/T) ∨
      ∃ m : ℕ, 2*T*(m+1) ≤ Real.exp ((p+C)^C) ∧
        D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H ((p+C)^C))

variable {s k C C' P H₀ H : ℕ} {p T : ℝ} {D : Problem.{0}}

lemma Ranked.mono (h : Ranked s k P H p D) {q : ℝ} (hp : p ≤ q) :
    Ranked s k P H q D := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact .intrinsic (a.mono le_rfl hp) hQ (hq.trans (Real.exp_le_exp.mpr hp)) hg

lemma Ranked.holds (h : Ranked s k P H p D) (hc : Comparison s k C)
    (sc : Scales P H₀ H p) (hT : 1 ≤ T) (ht : T ≤ Real.exp p)
    (hroom : Real.exp ((p+C)^C) ≤ H₀) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  cases h with
  | intrinsic a hQ hq hg =>
    exact hc _ _ _ p sc.ge a P H₀ H _ T sc.prime sc.length hQ hT hq ht
      sc.upper sc.lower hroom _ hg

lemma step_account {m : ℕ} {q : ℝ} (ht : 0 < T)
    (hstep : D.Step (Law.primes P) (P*H) (1/(2*T)) (1/(2*T)) m (Ranked s k P H q))
    (hb : 2*T*(m+1) ≤ Real.exp q)
    (ih : ∀ E, Ranked s k P H q E →
      E.Holds (Law.primes P) (P*H) (1/Real.exp q) (1/Real.exp q)) :
    D.Holds (Law.primes P) (P*H) (1/T) (1/T) := by
  have he : (m+1:ℝ) * (1 / Real.exp q) ≤ 1 / (2*T) := by
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul,mul_comm]
    exact hb
  have ha : 1/(2*T)+1/(2*T) = 1/T := by field_simp; ring
  refine (hstep.holds ih (by positivity)).mono ?_ ?_
  · rw [← ha]
    refine add_le_add (le_trans ?_ he) le_rfl
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (Nat.cast_nonneg m) : (1:ℝ) ≤ m+1) (by positivity : 0 ≤ 1/Real.exp q)
  · rw [← ha]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ 1 / Real.exp q)).trans he)

theorem Reduces.close (h : Reduces s k C) (hC : 2 ≤ C) (ih : Comparison s k C') :
    ∃ a, 2 ≤ a ∧ Comparison s (k+1) a := by
  let B := (Polynomial.X + Polynomial.C C : Polynomial ℕ)^C
  obtain ⟨a,ha,hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + Polynomial.C C')^C')
  refine ⟨a,ha,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D' B' π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hi lo hroom g hg
  let q := (p+C)^C
  have hp' : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₂ : 2 ≤ q :=
    (hp.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans
      (le_self_pow₀ (by linarith : 1 ≤ p+C) (by omega : C ≠ 0))
  have hb : q + (q+C')^C' ≤ (p+a)^a := by
    simpa [B,q,Polynomial.eval₂_pow] using hbudget p (by linarith)
  have hnow : Real.exp q ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_right (by positivity)).trans hb)).trans hroom
  have hnext : Real.exp ((q+C')^C') ≤ H₀ :=
    (Real.exp_le_exp.mpr ((le_add_of_nonneg_left hq₀).trans hb)).trans hroom
  rcases h P H₀ H p T ⟨hp,hP,hH,hi,lo⟩ hT ht hnow _ (.intrinsic A hQ hq hg) with done|step
  · exact done
  obtain ⟨m,hcount,hstep⟩ := step
  exact step_account (zero_lt_one.trans_le hT) hstep hcount
    (fun _ hE => hE.holds ih ⟨hq₂,hP,hH,hi,lo⟩
      (Real.one_le_exp_iff.mpr hq₀) le_rfl hnext)

theorem kernel_induction (s : ℕ) (step : ∀ k, ∃ C, 2 ≤ C ∧ Reduces s k C) (k : ℕ) :
    ∃ C, 2 ≤ C ∧ Comparison s k C := by
  induction k with
  | zero => exact Comparison.zero s
  | succ k ih =>
    obtain ⟨a,ha,hstep⟩ := step k
    obtain ⟨b,_,hb⟩ := ih
    exact hstep.close ha hb

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Mean
/-! # The central-average child

An invariant observable may be read on the rational quotient. A lift of
a global polynomial into the original manifold is adjusted by one
constant central translation. Thus the global comparison needs no
approximation in this branch.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.CircleFourier OAI.Erdos3.VectorPolynomial
open OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Vertical (family quotientExponent quotientExponent_two)
open Vertical.Central (action action_coe direction direction_eq)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e n k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M} {v : L}

theorem Data.constant_translate (a : Data D B π k p) (hz : ∀ w : L, ⁅v,w⁆ = 0)
    (hv : π v = 0) (t : Vertical.Angle) :
    let := D.metricSpace
    ∃ z, a.orbit.π z = 1 ∧ ∀ u i, a.orbit.read (z*u) i =
      (action D v hz).act t (a.orbit.read u i) := by
  let := D.metricSpace
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
  let x : D.RealGroup := realBCHLine (direction D v) r
  let z := D.filtration.realification.constantPolynomialOrbit (fun _ : Unit => 1) x
  refine ⟨z,?_,?_⟩
  · apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    change VectorPolynomial.map ((realificationLieHom π).toLinearMap.restrictScalars ℚ)
      (monomial (0 : Unit →₀ ℕ) x.coord) = 0
    have hx : realificationLieHom π x.coord = 0 := by
      change realificationLieHom π (r • direction D v) = 0
      rw [direction_eq,map_smul,map_smul,realificationLieHom_inclusion,hv,map_zero,
        smul_zero,smul_zero]
    rw [map_monomial]
    change monomial (0 : Unit →₀ ℕ) (realificationLieHom π x.coord) = _
    rw [hx,monomial,TensorProduct.tmul_zero]
  · intro u i
    rw [action_coe]
    simp only [orbit,OrbitNet.point,z,map_mul,NilpotentLieFiltration.polynomialOrbitEval_constant]
    rfl

variable {N P Q Q' H T : ℕ} {ε : ℝ}
  {g : Transport.Orbit B.filtration.realification}

theorem Data.mean_transfer (a : Data D B π (k+1) p)
    (hz : ∀ w : L, ⁅v,w⁆ = 0) (hv : π v = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v}) (hI' : ∀ x ∈ I, π x = 0)
    [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s n)
    (hf : E.filtration = quotientFiltration D.filtration I)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL:=D.filtration.lowerCentralSeries_eq_bot) (hM:=E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis i)) j) ≤ p)
    (hE : E.GeometryComplexityLE p)
    {q : ℝ} (a' : Data E B (lieQuotientDescend I π hI') k q)
    (hp : 0 ≤ p) (hQ : (Q:ℝ) ≤ Real.exp p)
    (hQ' : Real.exp ((p+1+quotientExponent s)^(quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    {C : Problem.{0} → Prop}
    (hc : C (a'.orbit.problem (Transport.progression B.filtration.realification) g N Q')) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g N Q).Branch P N ε T 0 1 C
      (a.orbit.averaged l g N Q (action D v hz) ε) := by
  let := D.metricSpace
  let := E.metricSpace
  let l := Transport.progression B.filtration.realification
  let f := projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf)
  have hproj (u) : a'.orbit.π (f u) = a.orbit.π u :=
    DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
      (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
      a.layers (fun _ => rfl)) _
  refine Problem.Branch.singleton _ hc ?_
  rintro r _ b F hF - ⟨h,hh,rfl⟩ hgap
  change ℕ → D.Space → ℂ at F
  have htest : LocalSieve.Allowed (X := D.Space) N Q dist F := hF
  obtain ⟨G,hG,hg⟩ := Vertical.descend_allowed D v hz I hI E hp a.source hE hΓ
    (fun i j => he j i) hQ hQ' hqq F htest
  have hag (n : ℕ) (hn : n < N) (u) (i : ℕ) :
      G n (a'.orbit.read (f u) i) = family (action D v hz) F n (a.orbit.read u i) := by
    simp only [orbit,OrbitNet.point,f,Direct.projectOrbit_eval]
    exact hg _ hn _
  refine ⟨G,hG,a'.orbit.read (f h),⟨f h,(hproj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro z ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := quotient_surjective I hf u'
    have hu := (hproj u).symm.trans hu'
    obtain ⟨t,hle⟩ := Vertical.overall_translate (action D v hz) htest (a.orbit.read u)
    obtain ⟨w,hw,ha'⟩ := a.constant_translate hz hv t
    have hw' := ha (a.orbit.read (w*u))
      ⟨w*u,by rw [map_mul,hw,one_mul]; exact hu,rfl⟩
    rw [show a.orbit.read (w*u) = fun n => (action D v hz).act t (a.orbit.read u n)
        from funext (ha' u)] at hw'
    refine (le_of_eq ?_).trans (hle.trans hw')
    exact expect_congr rfl fun i hi => congrArg Complex.re (hag _ (mem_range.mp hi) u i)

def meanHeight (s : ℕ) (p : ℝ) :=
  changeHeight (quotientHeight p) + ((quotientHeight p + 1 + quotientExponent s)^
    (quotientExponent s) + 1)

set_option maxRecDepth 4096 in
theorem Data.mean_branch (a : Data D B π (k+1) p)
    (hp : 0 ≤ p) (hz : ∀ w : L, ⁅v,w⁆ = 0) (hne : v ≠ 0) (hv : π v = 0)
    (hsize : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ p)
    (hQ : 1 ≤ Q) (hq : (Q:ℝ) ≤ Real.exp p) (hg : g ∈ a.orbit.π.range)
    {q : ℝ} (hfinal : meanHeight s p ≤ q) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    (a.orbit.problem l g (P*H) Q).Branch P (P*H) ε T 0 1 (Ranked s k P H q)
      (a.orbit.averaged l g (P*H) Q (action D v hz) ε) := by
  let := D.metricSpace
  let l := Transport.progression B.filtration.realification
  let I := centralIdeal v hz
  obtain ⟨n,_,E,hf,hΓ,hE,he⟩ := quotient_model D v I rfl hp a.source hsize
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (L ⧸ I))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I)) := inferInstance
  let : T2Space (ℝ ⊗[ℚ] (L ⧸ I)) := intrinsic_t2 E
  let := E.metricSpace
  have ha := quotientHeight_ge hp
  let a₀ := a.mono le_rfl ha
  have hI' := central_vanish hz hv
  have hp' := hp.trans ha
  let a' := a₀.quotient hp' I hI' (central_mem v hz) hne E hf hE he
  let r := (quotientHeight p+1+quotientExponent s)^(quotientExponent s)
  let Q' := ⌈Real.exp r⌉₊
  have hr : quotientHeight p ≤ r := by
    have h := quotientExponent_two s
    unfold r
    exact ((le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_right
      (Nat.cast_nonneg _))).trans (le_self_pow₀ (by linarith) (by omega))
  have hqq : Q ≤ Q' := Nat.cast_le (α := ℝ) |>.mp
    (hq.trans ((Real.exp_le_exp.mpr (ha.trans hr)).trans (Nat.le_ceil _)))
  refine a₀.mean_transfer (N := P*H) (P := P) (g := g) (ε := ε) (T := T)
    (C := Ranked s k P H q) (Q := Q) (Q' := Q') hz hv I rfl hI' E hf hΓ.le he hE a' hp'
    (hq.trans (Real.exp_le_exp.mpr ha)) (Nat.le_ceil _) hqq ?_
  have hr' := hp'.trans hr
  have hc := changeHeight_ge hp'
  have hc' : changeHeight (quotientHeight p) ≤ q :=
    (le_add_of_nonneg_right (add_nonneg hr' zero_le_one)).trans hfinal
  have hq' : r+1 ≤ q := (le_add_of_nonneg_left (hp'.trans hc)).trans hfinal
  refine Ranked.intrinsic (a'.mono le_rfl hc') (hQ.trans hqq)
    ((ceil_exp_le_exp_add_one hr').trans (Real.exp_le_exp.mpr hq')) ?_
  obtain ⟨u,hu⟩ := hg
  refine ⟨projectOrbit D.filtration E.filtration (lieQuotientMap I) (quotient_layers I hf) u,?_⟩
  exact (DFunLike.congr_fun (projection_comp D.filtration E.filtration B.filtration
    (lieQuotientMap I) (lieQuotientDescend I π hI') (quotient_layers I hf) a'.layers
    a.layers (fun _ => rfl)) _).trans hu

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Limits
/-! # One simultaneous choice of the budgets at a positive node

All the logarithmic sizes on a node are fixed before the row, the
subgroup and the test are selected. The auxiliary exponent for the
terminal estimate is included so that an injective projection can
stop immediately, even at a node of nominally positive rank.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
namespace Chowla.LocalLift

/-- The four outer exponents govern the subgroup criterion, the
transport theorem, affine extension, and the lattice children. -/
structure Limits (s C c a b : ℕ) (p q : ℝ) where
  u : ℝ
  w : ℝ
  y : ℝ
  z : ℝ
  j : ℝ
  f : ℝ
  l : ℝ
  x : ℝ
  start : p ≤ u
  basis : (p+3)^14 ≤ u
  line : (((p+3)^14+1)^2+2)^7 ≤ u
  small : power C (verticalSize u) = w
  uw : u ≤ w
  wy : w+1 ≤ y
  model : (w+3)^11 ≤ y
  yz : y ≤ z
  restriction : (y+2)^4 ≤ z
  prime : u+2+(w+4)^4 ≤ z
  zj : z ≤ j
  image : mapHeight s z ≤ j
  jf : j ≤ f
  move : power c j + 1 ≤ f
  fl : f ≤ l
  correction : adjustHeight s f ≤ l
  lift : liftHeight s f ≤ l
  lx : l ≤ x
  extend : power a l ≤ x
  xq : x < q
  lattice : power b x ≤ q
  mean : meanHeight s u ≤ q
  count : u+3+(w+4)^4+(power c j+1)+(x+1) ≤ q

namespace Cost
variable {f : ℝ → ℝ}

lemma power_cost (hf : Cost f) (a : ℕ) : Cost (fun p => power a (f p)) :=
  (hf.add (nat a)).pow a

lemma mean_cost (hf : Cost f) (s : ℕ) : Cost (fun p => meanHeight s (f p)) := by
  have h : Cost (fun p => quotientHeight (f p)) :=
    (((hf.add three).pow 51).add two).pow 9
  have h' : Cost (fun p => changeHeight (quotientHeight (f p))) :=
    (((h.add three).pow 5).add two).pow 4
  exact h'.add ((((h.add one).add (nat (Vertical.quotientExponent s))).pow
    (Vertical.quotientExponent s)).add one)

lemma map_cost (hf : Cost f) (s : ℕ) : Cost (fun p => mapHeight s (f p)) :=
  (hf.power_cost (mapExponent s)).add one

lemma correction_cost (hf : Cost f) (s : ℕ) : Cost (fun p => adjustHeight s (f p)) := by
  have h : Cost (fun p => sectionHeight (f p)) :=
    (((((hf.add two).pow 4).add three).pow 7).add two).pow 4
  exact (((h.map_cost s).map_cost s).power_cost (productExponent s)).add one

end Cost

lemma adjust_lift {p : ℝ} (s : ℕ) (hp : 0 ≤ p) : liftHeight s p ≤ adjustHeight s p := by
  have hm := mapHeight_ge s (hp.trans (liftHeight_ge s hp))
  exact (hm.trans (power_ge (productExponent_two s)
    (hp.trans (pushedHeight_ge s hp)))).trans (le_add_of_nonneg_right zero_le_one)

lemma growth_three {p : ℝ} {c : ℕ} (h : 0 ≤ p) (hc : 1 ≤ c) :
    p+1 ≤ (p+3)^c := by
  rw [show p+3=p+1+2 by ring]
  exact le_power_budget (by positivity) hc

lemma vertical_weaken {p : ℝ} (h : 0 ≤ p) : p ≤ verticalSize p := by
  unfold verticalSize
  linarith only [h,sq_nonneg p]

lemma mean_pos {p : ℝ} (s : ℕ) (h : 0 ≤ p) : 0 ≤ meanHeight s p := by
  have hq := h.trans (quotientHeight_ge h)
  have hc := hq.trans (changeHeight_ge hq)
  exact add_nonneg hc (add_nonneg (pow_nonneg
    (add_nonneg (add_nonneg hq zero_le_one) (Nat.cast_nonneg _)) _) zero_le_one)

lemma u_ge {p : ℝ} (hp : 0 ≤ p) : p ≤ ((p+1)^2+2)^7 := by
  have h : 1 ≤ p+1 := le_add_of_nonneg_left hp
  have h' := (le_add_of_nonneg_right zero_le_one).trans
    (le_self_pow₀ h (by decide : 2 ≠ 0))
  exact h'.trans (le_power_budget (hp.trans h') (by decide : 1 ≤ 7))

set_option maxHeartbeats 650000 in
theorem limits (s t C c a b : ℕ) (ht : 2 ≤ t) (hC : 2 ≤ C)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ p : ℝ, 2 ≤ p →
      power t p ≤ power m p ∧ Nonempty (Limits s C c a b p (power m p)) := by
  let U (p : ℝ) := (((p+3)^14+1)^2+2)^7
  let W p := power C (verticalSize (U p))
  let Y p := (W p + 3)^11
  let Z p := (Y p + 2)^4 + (U p + 2 + (W p + 4)^4)
  let J p := mapHeight s (Z p)
  let F p := power c (J p) + 1
  let L' p := adjustHeight s (F p)
  let X p := power a (L' p)
  let M p := U p + 3 + (W p + 4)^4 + F p + (X p + 1)
  have hU : Cost U :=
    (((((Cost.var.add Cost.three).pow 14).add Cost.one).pow 2).add Cost.two).pow 7
  have hW : Cost W :=
    (Cost.fortyThree.mul ((hU.pow 2).add (Cost.three.mul hU))).power_cost C
  have hY : Cost Y := (hW.add Cost.three).pow 11
  have hZ : Cost Z :=
    ((hY.add Cost.two).pow 4).add ((hU.add Cost.two).add ((hW.add Cost.four).pow 4))
  have hJ : Cost J := hZ.map_cost s
  have hF : Cost F := (hJ.power_cost c).add Cost.one
  have hL : Cost L' := hF.correction_cost s
  have hX : Cost X := hL.power_cost a
  have hM : Cost M :=
    (((hU.add Cost.three).add ((hW.add Cost.four).pow 4)).add hF).add (hX.add Cost.one)
  obtain ⟨m,hm,hbudget⟩ := ((((Cost.var.power_cost t).add (hU.mean_cost s)).add
    (hX.power_cost b)).add hM).bound
  refine ⟨m,hm,fun p hp => ?_⟩
  have hp₀ : 0 ≤ p := by linarith
  have h₀ : (p+3)^14 ≤ U p := u_ge (by positivity)
  have h₁ := ((le_add_of_nonneg_right zero_le_one).trans
    (growth_three hp₀ (by decide : 1 ≤ 14))).trans h₀
  have hu := hp₀.trans h₁
  have hv : U p ≤ verticalSize (U p) := vertical_weaken hu
  have h₂ : U p ≤ W p := hv.trans (power_ge hC (hu.trans hv))
  have hw := hu.trans h₂
  have h₃ : W p+1 ≤ Y p := growth_three hw (by decide : 1 ≤ 11)
  have hy := (add_nonneg hw zero_le_one).trans h₃
  have hz₁ : (Y p+2)^4 ≤ Z p := le_add_of_nonneg_right
    (add_nonneg (add_nonneg hu (by norm_num)) (pow_nonneg (add_nonneg hw (by norm_num)) _))
  have hz₂ : U p+2+(W p+4)^4 ≤ Z p := le_add_of_nonneg_left
    (pow_nonneg (add_nonneg hy (by norm_num)) _)
  have h₄ := (le_power_budget hy (by decide : 1 ≤ 4)).trans hz₁
  have hz := hy.trans h₄
  have h₅ : Z p ≤ J p := mapHeight_ge s hz
  have hj := hz.trans h₅
  have h₆ : J p ≤ F p := (power_ge hc hj).trans (le_add_of_nonneg_right zero_le_one)
  have hf := hj.trans h₆
  have h₇ : F p ≤ L' p := adjustHeight_ge s hf
  have hl := hf.trans h₇
  have h₈ : L' p ≤ X p := power_ge ha hl
  have hx := hl.trans h₈
  have h₉ := mean_pos s hu
  have ht' := hp₀.trans (power_ge ht hp₀)
  have hb' := hx.trans (power_ge hb hx)
  have hm' : X p + 1 ≤ M p := le_add_of_nonneg_left
    (add_nonneg (add_nonneg (add_nonneg hu (by norm_num))
      (pow_nonneg (add_nonneg hw (by norm_num)) _)) hf)
  have hm₀ := (add_nonneg hx zero_le_one).trans hm'
  have h := hbudget p hp₀
  change power t p + meanHeight s (U p) + power b (X p) + M p ≤ power m p at h
  have htotal : M p ≤ power m p :=
    (le_add_of_nonneg_left (add_nonneg (add_nonneg ht' h₉) hb')).trans h
  refine ⟨?_,⟨⟨U p,W p,Y p,Z p,J p,F p,L' p,X p,h₁,h₀,le_rfl,rfl,h₂,h₃,le_rfl,h₄,hz₁,
    hz₂,h₅,le_rfl,h₆,le_rfl,h₇,le_rfl,adjust_lift _ hf,h₈,le_rfl,?_,?_,?_,htotal⟩⟩⟩
  · exact (((le_add_of_nonneg_right h₉).trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (lt_add_of_pos_right _ zero_lt_one).trans_le (hm'.trans htotal)
  · exact ((le_add_of_nonneg_left (add_nonneg ht' h₉)).trans
      (le_add_of_nonneg_right hm₀)).trans h
  · exact (((le_add_of_nonneg_left ht').trans (le_add_of_nonneg_right hb')).trans
      (le_add_of_nonneg_right hm₀)).trans h

end Chowla.LocalLift
end
end

-- Chowla.Pair.Children
noncomputable section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)
open Orbit.Affine (Pulls)

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {s d e n k P H Q Q' m : ℕ} {u q ε : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

abbrev Paths {V : Type} [LieRing V] [LieAlgebra ℚ V]
    (F : NilpotentLieFiltration V s) := Transport.Orbit F.realification

def subgroupPaths (D : RationalFilteredNilmanifold L s d) (K : LieSubalgebra ℚ L) :
    Paths (D.filtration.restrictLieSubalgebra K) →* Paths D.filtration :=
  Direct.projectOrbit (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (fun _ _ h => h)

/-- The extensions can depend on the prime and the row. The quality
parameter may also vary, provided the logarithmic bound is uniform. -/
def Realizes (A : Data D B π (k+1) u) (P H : ℕ)
    (new : Transport.Bound (Paths D.filtration))
    (z : Paths B.filtration × Paths B.filtration) : Prop :=
  ∀ p ∈ Law.primes P, ∀ (b : Fin p) (a r : Paths D.filtration), new a r →
    A.orbit.π a = progression B.filtration.realification p b z.1 →
    A.orbit.π r = progression B.filtration.realification p b z.2 →
    ∃ a' r', A.orbit.π a' = z.1 ∧ A.orbit.π r' = z.2 ∧ A.affine.line b a' = a ∧
      (∀ j, A.orbit.read (A.affine.line b r') j = A.orbit.read r j) ∧
      ∃ X : ℕ, (X:ℝ) ≤ Real.exp u ∧ Quality D.filtration D.basis (↑(P*H)) X a' r'

/-- A single global child for one denominator, with a fixed trajectory
group and an arbitrary new readout space. -/
def LatticeChild {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration) (P H Q Q' m : ℕ) (q : ℝ) : Prop :=
  ∃ (Y : Type) (R : Orbit (Paths B.filtration) J Y),
    (∀ t, R.π t = A.orbit.π (ι t)) ∧
    (∀ p : ℕ, ∀ b : Fin p, A.affine.Row ι R b) ∧
    Ranked s k P H q (R.problem (progression B.filtration.realification) g (P*H) Q') ∧
    ∀ a r : Paths D.filtration,
      D.filtration.PolynomialSlowBound D.basis Freeze.wt (fun _ => (↑(P*H))) (Real.exp u)
        (Freeze.orbitCoord D a) →
      D.filtration.PolynomialRationalGrid D.basis Freeze.wt m (Freeze.orbitCoord D r) →
      Pulls A.orbit ι R (P*H) Q Q' a r

/-- Fix all the children first, indexed by positive integers up to the
exponential budget. Each row uses its actual grid denominator. -/
theorem children_of_denominators {J : Type} [Group J] (A : Data D B π (k+1) u)
    (ι : J →* Paths D.filtration) (g : Paths B.filtration)
    (z : Paths B.filtration × Paths B.filtration)
    (new : Transport.Bound (Paths D.filtration)) (hε : 0 ≤ ε)
    (hN : 0 < P*H) (realize : Realizes A P H new z)
    (child : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ Real.exp u →
      LatticeChild A ι (rem g z) P H Q Q' m q) :
    A.orbit.Children (progression B.filtration.realification) g (P*H) Q P ι
      new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  classical
  let I := Fin ⌊Real.exp u⌋₊
  have hi (i : I) := child (i.val+1) (Nat.succ_pos _)
    ((Nat.cast_le.mpr i.isLt).trans (Nat.floor_le (Real.exp_pos u).le))
  unfold LatticeChild at hi
  choose Y R hproj hrow hrank hpull using hi
  have hw : Fintype.card I ≤ ⌈Real.exp u⌉₊ := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le (α := ℝ)).mp
      ((Nat.floor_le (Real.exp_pos u).le).trans (Nat.le_ceil _))
  refine Orbit.Affine.children A.affine hε hw R hproj (fun p _ b i => hrow i p b)
    hrank ?_
  intro p hp b a r hnew ha hr
  obtain ⟨a',r',ha',hr',hl,hc,X,hX,hs,m,hm,hm',hg⟩ := realize p hp b a r hnew ha hr
  have hm₀ := Nat.le_floor ((Nat.cast_le.mpr hm').trans hX)
  let i : I := ⟨m-1,by omega⟩
  have hg' : D.filtration.PolynomialRationalGrid D.basis Freeze.wt (i.val+1)
      (Freeze.orbitCoord D r') := by
    rw [show i.val+1 = m by exact Nat.sub_add_cancel hm]
    exact Transport.wrapped_grid.mp hg
  refine ⟨a',r',ha',hr',hl,hc,i,hpull i a' r' ?_ hg'⟩
  have hn : 0 < (↑(P*H):ℝ) := Nat.cast_pos.mpr hN
  exact D.filtration.polynomialSlowBound_mono D.basis Freeze.wt (fun _ => (↑(P*H)))
    (fun _ => hn) hX _ ((Transport.wrapped_slow hn).mp hs)

end Chowla.LocalLift
end
end

-- Chowla.Pair.Statement
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ}

abbrev square (G : Geometry s d) := RationalFilteredNilmanifold.pi (fun _ : Bool => G.model)

abbrev JointPath (G : Geometry s d) := PolyGroup (square G).filtration.realification

/-- The projected polynomial logarithm is the specified one, including
its constant term.  The center b is in cofactor coordinates. -/
def Aligned (G : Geometry s d) (g : JointPath G) (i : Bool) (b q : ℕ) (A : Nil G) : Prop :=
  VectorPolynomial.map
    ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      g.coord.val = (pull G.model.filtration.realification (↑(q*b) : ℚ) q
        (traj G.model A)).coord.val

def Excludes {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (K : LieSubalgebra ℚ (Bool → L)) : Prop :=
  ∀ i : Bool, ¬∀ x : L, x ∈ LieAlgebra.center ℚ L → (Pi.single i x : Bool → L) ∈ K

/-- A comparison on one edge. The first endpoint is the false coordinate
at q(b+t), the second the true coordinate at p(b+t). -/
def Compared (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (g : JointPath G),
      Small (square G) K R ∧ Excludes K ∧ Split (square G) g K H R ∧
      Aligned G g false b q A ∧ Aligned G g true b p D

theorem Compared.mono {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R R' : ℝ}
    (ha : Compared G h u v p q A D H R) (hH : 0 < H) (hR : R ≤ R') :
    Compared G h u v p q A D H R' := by
  obtain ⟨b,h₁,h₂,h₃,h₄,K,g,hK,hE,hS,hA,hD⟩ := ha
  exact ⟨b,h₁,h₂,h₃,h₄,K,g,hK.mono _ hR,hE,hS.mono _ hH hR,hA,hD⟩

def Comparison (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D → VerticalTest A → VerticalTest D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r+C)^C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Compared G h u v p q A D (width h Q) ((r+C)^C)

end Chowla.Pair
end
end

-- Chowla.Pair.Center
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ} (G : Geometry s d)

/-- Project a lifted group element before reduction modulo the lattice. -/
def see (i : Bool) : (square G).RealGroup →* G.model.RealGroup :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (square G).filtration.lowerCentralSeries_eq_bot)
    (hM := G.model.filtration.lowerCentralSeries_eq_bot)
    (liePiEval (M := fun _ : Bool => G.L) i)

/-- Lift a central translation on just one coordinate. -/
def put (i : Bool) (z : G.model.RealGroup) : (square G).RealGroup :=
  ⟨(LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord⟩

theorem see_put (i : Bool) (z : G.model.RealGroup) : see G i (put G i z) = z := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = z.coord
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem see_other {i j : Bool} (hij : j ≠ i) (z : G.model.RealGroup) :
    see G j (put G i z) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) j)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = 0
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) j) = 0
    rw [Pi.single_eq_of_ne hij,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem coordinate_ext {g g' : (square G).RealGroup}
    (h : ∀ i, see G i g = see G i g') : g = g' := by
  have proj (v : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) :
      TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L) v i =
        realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply NilpotentLieBCHGroup.ext
  apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L)).injective
  funext i
  rw [proj,proj]
  exact congrArg (fun x : G.model.RealGroup => x.coord) (h i)

theorem put_commute (i : Bool) (z : G.model.RealGroup) (hz : ∀ x, Commute z x)
    (x : (square G).RealGroup) : Commute (put G i z) x := by
  apply coordinate_ext G
  intro j
  rw [map_mul,map_mul]
  by_cases h : j = i
  · subst j
    rw [see_put]
    exact hz _
  · rw [see_other G h,one_mul,mul_one]

theorem put_mem (i : Bool) (K : LieSubalgebra ℚ (Bool → G.L))
    (hK : ∀ x : G.L, x ∈ LieAlgebra.center ℚ G.L → (Pi.single i x : Bool → G.L) ∈ K)
    (z : G.model.RealGroup)
    (hz : z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ) :
    (put G i z).coord ∈ realificationLieSubalgebra K := by
  have hm : (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ≤
      (K.toSubmodule.baseChange ℝ).comap
        ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (show Pi.single i x ∈ K.toSubmodule from hK x hx)
  exact hm hz

/-- The nontrivial vertical character at either endpoint rules out the
corresponding rational coordinate center in the comparison subgroup.
No relation is needed between the two characters. -/
theorem central_excludes {A D : Nil G} (hA : VerticalTest A) (hD : VerticalTest D)
    (K : LieSubalgebra ℚ (Bool → G.L))
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = A.observable (view false x) * star (D.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Excludes K := by
  intro i hK
  cases i with
  | false =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hA
    apply hc
    apply hAvoid (put G false z) (put_mem G false K hK z hz) (put_commute G false z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : true ≠ false),one_smul,he,mul_assoc]
  | true =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hD
    have hc' : star c ≠ 1 := by
      intro h
      exact hc (by simpa using congrArg star h)
    apply hc'
    apply hAvoid (put G true z) (put_mem G true K hK z hz) (put_commute G true z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : false ≠ true),one_smul,he,star_mul]
    ring

end Chowla.Pair
end
end

-- Chowla.Pair.Adapted
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module

/-- In the product geometry each basis vector carries the weight of the
corresponding basis vector of its own factor. No basis change is needed. -/
theorem adapted {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : ∀ i, Fin (d i) → ℕ)
    (hw : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k})) :
    ∃ W : Fin (Fintype.card (Σ i, Fin (d i))) → ℕ, ∀ j, (pi D).filtration.layer j =
      Submodule.span ℚ ((pi D).basis '' {k | j ≤ W k}) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let W := fun k => w (e.symm k).1 (e.symm k).2
  refine ⟨W, fun j => ?_⟩
  ext x
  rw [Basis.mem_span_image]
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer j ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  have re (k) : (pi D).basis.repr x k =
      (D (e.symm k).1).basis.repr (x (e.symm k).1) (e.symm k).2 := by
    change (productFinBasis D).repr x k = _
    rw [productFinBasis,Basis.repr_reindex_apply,Pi.basis_repr]
  constructor
  · intro h k hk
    have hx := h (e.symm k).1
    rw [hw,Basis.mem_span_image] at hx
    apply hx
    exact Finsupp.mem_support_iff.mpr ((re k) ▸ Finsupp.mem_support_iff.mp hk)
  · intro h i
    rw [hw,Basis.mem_span_image]
    intro k hk
    have ht : (pi D).basis.repr x (e ⟨i,k⟩) ≠ 0 := by
      rw [re,e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hk
    have ha : j ≤ W (e ⟨i,k⟩) := h (Finsupp.mem_support_iff.mpr ht)
    unfold W at ha
    rw [e.symm_apply_apply] at ha
    exact ha

end Chowla.Pair
end
end

-- Chowla.Pair.Reduction
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

variable {s d : ℕ}

/-- The fixed product topology; the rational basis is the product
basis used for Small and Split. -/
def doubled (G : Geometry s d) : Geometry s (Fintype.card (Σ _ : Bool, Fin d)) := by
  let : FiniteDimensional ℚ (Bool → G.L) := (square G).basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → G.L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → G.L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → G.L)) := by
    let B := (square G).basis.baseChange ℝ
    have hc : Continuous B.equivFun :=
      IsModuleTopology.continuous_of_linearMap B.equivFun.toLinearMap
    exact T2Space.of_injective_continuous B.equivFun.injective hc
  exact { L := Bool → G.L, model := square G }

/-- The part of product formation used here. In particular, the orbit
identity is coefficientwise, and the observable identity holds at all
points of the product space. -/
def Products (s a : ℕ) : Prop :=
  ∀ {d : ℕ} (G : Geometry s d) {r : ℝ} (A D : Nil G), 2 ≤ r →
  A.ComplexityLE r → D.ComplexityLE r → A.normBound ≤ 1 → D.normBound ≤ 1 →
  ∃ (T : Nil (doubled G)) (view : Bool → (square G).Space → G.model.Space),
    T.ComplexityLE ((r+a)^a) ∧
    (∀ i z x, view i (z • x) = see G i z • view i x) ∧
    (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
    (∀ x, T.eval x = A.eval x * star (D.eval x)) ∧
    (∀ i, VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
      T.orbit.log = (if i then D.orbit else A.orbit).log)

/-- In the range of the product theorem, this budget also dominates
both periods and the density loss from the residue-class selection. -/
theorem period_budget {r : ℝ} {a : ℕ} (hr : 2 ≤ r) (ha : 2 ≤ a) :
    4*r ≤ (r+a)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  exact (show 4*r ≤ (r+a)^2 by nlinarith [sq_nonneg r]).trans
    (pow_le_pow_right₀ (by linarith) ha)

def sample {G : Geometry s d} (A : Nil G) (n : ℕ) : ℂ := A.eval (fun _ => n)

theorem sample_bound {G : Geometry s d} (A : Nil G) (hA : A.normBound ≤ 1) (n : ℕ) :
    ‖sample A n‖ ≤ 1 :=
  (A.norm_eval_le _).trans (by exact_mod_cast hA)

theorem sample_progression {G : Geometry s d} (A : Nil G) (b q t : ℕ) :
    (StepDrop.restrict G.model A (↑(q*b)) q).eval (fun _ => t) = sample A (q*(b+t)) := by
  rw [restrict_eval]
  simp [sample,mul_add]

theorem path_aligned {G : Geometry s d} (g : JointPath G) (i : Bool) (A : Nil G)
    (b q : ℕ)
    (he : VectorPolynomial.map
      ((realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)).toLinearMap.restrictScalars ℚ)
        g.coord.val = (StepDrop.restrict G.model A (↑(q*b)) q).orbit.log) :
    Aligned G g i b q A := by
  unfold Aligned
  rw [he]
  change (pull G.model.filtration.realification (((q*b : ℕ) : ℤ) : ℚ)
    q (traj G.model A)).coord.val = _
  rw [Int.cast_natCast]

/-- The full output before assuming either endpoint has a vertical
character.  We keep the biased progression and the precise test on
which the central-direction criterion was applied. -/
def Factored (G : Geometry s d) (h u v p q : ℕ) (A D : Nil G) (H R : ℝ) : Prop :=
  ∃ b : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
    ∃ (K : LieSubalgebra ℚ (Bool → G.L)) (T : Nil (doubled G))
      (view : Bool → (square G).Space → G.model.Space),
      Small (square G) K R ∧ Avoids (doubled G).model T K ∧
      Split (square G) (traj (doubled G).model T) K H R ∧
      Aligned G (traj (doubled G).model T) false b q A ∧
      Aligned G (traj (doubled G).model T) true b p D ∧
      (∀ i z x, view i (z • x) = see G i z • view i x) ∧
      (∀ x, T.observable x = A.observable (view false x) * star (D.observable (view true x))) ∧
      ∃ (ρ : ℝ) (m n : ℕ), ρ ≤ R ∧ T.ComplexityLE ρ ∧ 0 < m ∧ (m:ℝ) ≤ exp ρ ∧
        exp (-ρ)*H ≤ n ∧ (n:ℝ) ≤ exp ρ*H ∧ Bias (doubled G).model T 0 m n ρ

theorem Factored.compared {G : Geometry s d} {h u v p q : ℕ} {A D : Nil G} {H R : ℝ}
    (hf : Factored G h u v p q A D H R) (hA : VerticalTest A) (hD : VerticalTest D) :
    Compared G h u v p q A D H R := by
  obtain ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK,hAvoid,hS,hL,hU,hview,hobs,_⟩ := hf
  have hE := central_excludes G hA hD K view hview T.observable hobs hAvoid
  exact ⟨b,h₁,h₂,h₃,h₄,K,_,hK,hE,hS,hL,hU⟩

def Factorization (s C : ℕ) : Prop :=
  ∀ {d h u v N p q : ℕ} {Q r δ : ℝ} {G : Geometry s d} {f g : Word} {A D : Nil G},
    ∀ (w : Fin d → ℕ),
    (∀ j, G.model.filtration.layer j = Submodule.span ℚ (G.model.basis '' {i | j ≤ w i})) →
    Native G h r u f A → Native G h r v g D →
    0 < Q → Q ≤ q → 2 ≤ r → exp (-r) ≤ δ → exp ((r+C)^C) ≤ width h Q →
    δ * width h Q ≤ ‖overlap N f g p q‖ →
    Factored G h u v p q A D (width h Q) ((r+C)^C)

theorem Factorization.comparison {C : ℕ} (h : Factorization s C) : Comparison s C := by
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hA hD hQ hq hr hδ hH he
  exact (h w hw hf hg hQ hq hr hδ hH he).compared hA hD

/-- The one-edge comparison from a product construction and the
univariate central-direction criterion. -/
theorem factor_of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨C,hC,hcost⟩ := StepDrop.compose a c
  refine ⟨C,hC,?_⟩
  intro d h₀ u v N p q Q r δ G f g A D w hw hf hg hQ hq hr hδ hH he
  let R := (r+a)^a
  let H := width h₀ Q
  have hr₀ : 0 ≤ r := by linarith
  have hR : 4*r ≤ R := period_budget hr ha
  have hR₁ : 1 ≤ R := by linarith
  have hcost' : (R+c)^c ≤ (r+C)^C := hcost r hr₀
  have hH' : exp ((R+c)^c) ≤ H := (exp_le_exp.mpr hcost').trans hH
  have hH₁ : 1 ≤ H := (one_le_exp_iff.mpr (show 0 ≤ (R+c)^c from
    (zero_le_one.trans hR₁).trans (StepDrop.growth hc (zero_le_one.trans hR₁)))).trans hH'
  have hH₀ : 0 < H := zero_lt_one.trans_le hH₁
  have hδ₀ : 0 < δ := (exp_pos _).trans_le hδ
  obtain ⟨b,m,n,h₁,h₂,h₃,h₄,hm,hm',hn,hn',hs⟩ :=
    cofactor (A := sample A) (D := sample D) (r := r) (u := u) (v := v)
      hf.data hg.data hQ hq hH₁ (mul_pos hδ₀ hH₀) he
  have hb (i : ℕ) : ‖pair (sample A) (sample D) p q (b+m*i)‖ ≤ 1 := by
    rw [pair,norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sample_bound A hf.norm _)).trans
      (sample_bound D hg.norm _)
  obtain ⟨hmR,hnL,hnR,hbias⟩ := density (by linarith : 1 ≤ r) hR hδ hH₀ hm' hn hn' hb hs
  let A' := StepDrop.restrict G.model A (↑(q*b)) q
  let D' := StepDrop.restrict G.model D (↑(p*b)) p
  obtain ⟨T,view,hT,hview,hobs,hev,horb⟩ := product G A' D' hr
    hf.complexity hg.complexity hf.norm hg.norm
  have hB : Bias (doubled G).model T 0 m n R := by
    have heq (i : ℕ) : T.eval (fun _ => (0:ℤ)+m*i) =
        pair (sample A) (sample D) p q (b+m*i) := by
      rw [hev,zero_add,← Nat.cast_mul]
      unfold A' D'
      rw [sample_progression,sample_progression]
      rfl
    unfold Bias
    simp_rw [heq]
    exact hbias
  obtain ⟨W,hW⟩ := adapted (fun _ : Bool => G.model) (fun _ => w) (fun _ => hw)
  obtain ⟨K,hK,hAvoid,hS⟩ := h (doubled G).model W hW T 0 m n R H hR₁ hT hH'
    (by simpa using (mul_pos (exp_pos R) hH₀).le) hm hmR hnL hnR hB
  let y := traj (doubled G).model T
  have hL : Aligned G y false b q A := path_aligned (G:=G) y false A b q (horb false)
  have hU : Aligned G y true b p D := path_aligned (G:=G) y true D b p (horb true)
  exact ⟨b,h₁,h₂,h₃,h₄,K,T,view,hK.mono _ hcost',hAvoid,hS.mono _ hH₀ hcost',hL,hU,
    hview,hobs,R,m,n,(StepDrop.growth hc (zero_le_one.trans hR₁)).trans hcost',
    hT,hm,hmR,hnL,hnR,hB⟩

theorem of_products {a c : ℕ} (ha : 2 ≤ a) (product : Products s a)
    (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨C,hC,hr⟩ := factor_of_products ha product hc h
  exact ⟨C,hC,hr.comparison⟩

end Chowla.Pair
end
end

-- Chowla.Terminal.Coordinate
/-! # Projecting the two factors of a polynomial comparison -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

def slot (d : ℕ) (i : Bool) (j : Fin d) :
    Fin (Fintype.card (Σ _ : Bool, Fin d)) :=
  Fintype.equivFin _ ⟨i,j⟩

theorem proj_rat (G : Geometry s d) (x : Bool → G.L) (i : Bool) (j : Fin d) :
    (square G).basis.repr x (slot d i j) = G.model.basis.repr (x i) j := by
  change (productFinBasis (fun _ : Bool => G.model)).repr x (slot d i j) = _
  rw [productFinBasis,Basis.repr_reindex_apply,slot,Equiv.symm_apply_apply,Pi.basis_repr]

theorem proj_real (G : Geometry s d) (x : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) (j : Fin d) :
    ((square G).basis.baseChange ℝ).repr x (slot d i j) =
      (G.model.basis.baseChange ℝ).repr
        (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) j := by
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
    rw [realificationLieHom_tmul,Basis.baseChange_repr_tmul,Basis.baseChange_repr_tmul,
      proj_rat]
    rfl
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]

theorem proj_slow {E : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) (i : Bool) (j : Fin d) (n : ℕ) :
    |(G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients E.coord.val (Finsupp.single () n))) j| * H^n ≤ exp p := by
  have ht := hE (Finsupp.single () n) (slot d i j)
  have hs : monomialScale (fun _ : Unit => H) (Finsupp.single () n) = H^n := by
    simp [monomialScale,Finsupp.prod_single_index]
  rw [proj_real,hs] at ht
  exact (le_div_iff₀ (pow_pos hH n)).mp ht

theorem proj_grid {V : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (i : Bool) (j : Fin d) (n : ℕ) :
    ∃ a : ℤ, (G.model.basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i)
        (coefficients V.coord.val (Finsupp.single () n))) j = (a:ℝ) / m := by
  obtain ⟨z,hz⟩ := hV
  let t := (Finsupp.single () n, slot d i j)
  refine ⟨z t, (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mpr ?_⟩
  rw [mul_comm,← proj_real]
  exact (congrFun hz t).symm

end Chowla.Terminal
end
end

-- Chowla.Terminal.Pair
/-! # Choices for the subgroup on a compared edge -/

noncomputable section

noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (Bool → L)}

abbrev evaluate (L : Type*) [LieRing L] [LieAlgebra ℚ L] (i : Bool) :
    (Bool → L) →ₗ⁅ℚ⁆ L :=
  liePiEval (M:=fun _ : Bool => L) i

def pair (L : Type*) [LieRing L] [LieAlgebra ℚ L] :
    (Bool → L) →ₗ⁅ℚ⁆ (L × L) :=
  LieHom.prod (evaluate L false) (evaluate L true)

theorem pair_inj : Function.Injective (pair L) := by
  intro x y h
  funext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem mem_pair (x : Bool → L) : (x false, x true) ∈ K.map (pair L) ↔ x ∈ K := by
  constructor
  · rintro ⟨y,hy,hxy⟩
    exact (show y = x from pair_inj (show pair L y = pair L x from hxy)) ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

theorem no_left (h : Excludes K) : ¬ LeftCenter (K.map (pair L)) := by
  intro hl
  apply h false
  intro x hx
  apply (mem_pair _).mp
  simpa using hl x hx

theorem no_right (h : Excludes K) : ¬ RightCenter (K.map (pair L)) := by
  intro hr
  apply h true
  intro x hx
  apply (mem_pair _).mp
  simpa using hr x hx

def Kills (K : LieSubalgebra ℚ (Bool → L)) (i : Bool) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realForm χ (realificationLieHom (evaluate L i) x) = 0

def Identifies (K : LieSubalgebra ℚ (Bool → L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x ∈ realificationLieSubalgebra K,
    realificationLieHom (evaluate L false) x =
      realificationLieHom φ.toLieHom (realificationLieHom (evaluate L true) x)

theorem kills_of_zero {i : Bool} {χ : L →ₗ[ℚ] ℚ} (h : ∀ x ∈ K, χ (x i) = 0) :
    Kills K i χ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] x.val i) = 0
    rw [realForm_tmul,h _ x.property,Rat.cast_zero,mul_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_zero]

theorem identifies_of_graph {φ : L ≃ₗ⁅ℚ⁆ L}
    (h : Subdirect.Graph (K.map (pair L)) φ) : Identifies K φ := by
  intro x hx
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z)
      ((h _ _).mp ((mem_pair x.val).mpr x.property))
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem pair_choices (G : Geometry s d)
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (hp : 0 ≤ p) (hg : G.model.GeometryComplexityLE p)
    {K : LieSubalgebra ℚ (Bool → G.L)}
    (hK : Small (square G) K p) (he : Excludes K) :
    (∃ (i : Bool) (χ : G.L →ₗ[ℚ] ℚ), χ ≠ 0 ∧ Horizontal χ ∧
      (∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ (p+2)^30) ∧ Kills K i χ) ∨
    (∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L, Identifies K φ ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (p+2)^8) ∧
      (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (p+2)^8)) := by
  obtain ⟨v,hv,hv'⟩ := hK
  have hs : Submodule.span ℚ (Set.range ((pair G.L).toLinearMap ∘ v)) =
      (K.map (pair G.L)).toSubmodule := by
    rw [Set.range_comp, ← Submodule.map_span,hv]
    rfl
  have hh (i : Bool) (l) (j : Fin d) :
      rationalLogHeight (G.model.basis.repr (v l i) j) ≤ p := by
    rw [← proj_rat G]
    exact hv' _ _
  rcases log_choices (e:=G.model.basis) G.model.filtration.lowerCentralSeries_eq_bot
      hcent hp hg.1 hg.2.2.1 _ hs (hh false) (hh true) with
    ⟨χ,⟨hne,hhor,hk⟩,hχ⟩ | hl | hr | ⟨φ,hφ,h₁,h₂⟩
  · left
    rcases hk with h|h
    · exact ⟨false,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
    · exact ⟨true,χ,hne,hhor,hχ,kills_of_zero fun x hx => h _ _ ((mem_pair x).mpr hx)⟩
  · exact (no_left he hl).elim
  · exact (no_right he hr).elim
  · exact Or.inr ⟨φ,identifies_of_graph hφ,h₁,h₂⟩

end Chowla.Terminal
end
end
