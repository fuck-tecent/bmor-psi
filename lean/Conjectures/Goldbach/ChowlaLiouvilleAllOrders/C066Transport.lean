import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C065LocalLift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Transport.SmoothAffine
/-! # Quantitative smoothness on each progression -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

lemma mono_scale (N : ℝ) (α : Unit →₀ ℕ) :
    monomialScale (fun _ : Unit => N) α = N ^ deg α := by
  conv_lhs => rw [← monoIndex_deg α]
  simp only [monomialScale, monoIndex, Finsupp.prod_single_index, pow_zero]

lemma slow_iff (hN : 0 < N) :
    Slow F e N D a ↔ ∀ α i, |realCoords e (coefficients a.log α) i| ≤
      (D:ℝ) / monomialScale (fun _ : Unit => N) α := by
  unfold Slow Smooth
  simp only [mono_scale, le_div_iff₀ (pow_pos hN _)]

private lemma eval_affine (p b : ℕ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (affineSub p b) f) =
      eval₂ (fun i => (b:ℝ) + (p:ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [affineSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_progression (b : Fin p) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (progression F.realification p b a).log =
      realAxisAffinePullback (fun _ => b.val) (fun _ => p)
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [progression, F.realification.polynomialOrbitSubstitute_log,
    ← coordinate_eval₂, eval_affine, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.progression (h : Slow F e (P*N) D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e N (affineCost s D) (Transport.progression F.realification p b a) := by
  have hN' : 0 < N := zero_lt_one.trans_le hN
  have hPN : 0 < (P:ℝ)*N := mul_pos (Nat.cast_pos.mpr hP) hN'
  have hs := (slow_iff hPN).mp h
  apply (slow_iff hN').mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => P*N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card:ℝ) ≤ ((s:ℝ)+1)*2^s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hp' : (p:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp hp).1.2.le
  have hb : (b.val:ℝ) ≤ p := by exact_mod_cast b.isLt.le
  have hphys (_ : Unit) : |(b.val:ℝ)| + |(p:ℝ)| * N ≤ 4*(P*N) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith only [hb, hp', mul_le_mul_of_nonneg_right hp' hN'.le,
      mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg (α := ℝ) P)]
  have hl := realAxisAffinePullback_coeff_bound (fun _ => P*N) (fun _ => N)
    (fun _ => b.val) (fun _ => p) (fun _ => hPN) (fun _ => hN') Q
    (by norm_num : (1:ℝ) ≤ 4) hcoeff hphys hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_progression (e := e) b a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hN') α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Quality.progression (h : Quality F e (P*N) D a r)
    (hN : 1 ≤ N) (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Quality F e N (affineCost s D) (Transport.progression F.realification p b a)
      (Transport.progression F.realification p b r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.progression hN hP hp b, q, hq, hd.trans (affineCost_ge s D), hr.progression b⟩

end Chowla.Transport
end
end

-- Chowla.Transport.CoefficientMaps
/-! # Coefficientwise rational linear maps of trajectories

The map may depend on the degree. One denominator is cleared across all
degrees and both bases simultaneously. No bound is imposed on rational
numerators. The maps need not preserve brackets. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t D H q : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {a r : Orbit F.realification} {x y : Orbit B.realification} {N : ℝ}

/-- Definitionally the coefficient bounds on the full orbit logarithms,
including the constant term. -/
lemma Quality.presentation (hN : 0 < N) :
    Quality F e N D a r ↔
    (∀ α i, |(e.baseChange ℝ).repr (coefficients a.log α) i| ≤
      (D:ℝ) / monomialScale (fun _ : Unit => N) α) ∧
    ∃ q, 0 < q ∧ q ≤ D ∧ ∀ α,
      (fun i => (e.baseChange ℝ).repr (coefficients r.log α) i) ∈ realDenominatorGrid q := by
  unfold Quality Gridded realCoords
  rw [slow_iff hN]
  simp only [grid_iff, realCoords]

def mapCap (s d m H D : ℕ) := max (d*H*D) (H^((s+1)*(d*m))*D)

def ByDegree (S : ℕ → L →ₗ[ℚ] M) (a : Orbit F.realification)
    (x : Orbit B.realification) :=
  ∀ α, coefficients x.log α = (S (deg α)).baseChange ℝ (coefficients a.log α)

variable [Fintype ι]

lemma linear_formula (e : Basis ι ℚ L) (f : Basis κ ℚ M) (S : L →ₗ[ℚ] M)
    (v : ℝ ⊗[ℚ] L) (j : κ) :
    realCoords f (S.baseChange ℝ v) j =
      ∑ i, realCoords e v i * (f.repr (S (e i)) j : ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr v]
  unfold realCoords
  rw [map_sum, map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma Slow.by_degree (h : Slow F e N D a) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) : Slow B f N (Fintype.card ι * H * D) x := by
  intro α
  rw [hx]
  by_cases ha : deg α ≤ s
  · have hu := matrix_smooth (fun i k => f.repr (S (deg α) (e i)) k)
      (hs _ ha) (linear_formula e f (S (deg α)) (coefficients a.log α)) le_rfl
      hN (Nat.cast_nonneg _) (h α)
    rw [Nat.cast_mul, Nat.cast_mul]
    exact hu
  · intro i
    rw [a.degreeLE α (lt_of_not_ge ha)]
    simp [realCoords]
    positivity

variable [Fintype κ]

lemma Gridded.by_degree (h : Gridded F e q r) (hq : 0 < q)
    (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hy : ByDegree S r y) :
    ∃ l, 0 < l ∧ l ≤ H^((s+1)*(Fintype.card ι*Fintype.card κ))*q ∧ Gridded B f l y := by
  let m : Fin (s+1) × ι × κ → ℚ := fun z => f.repr (S z.1.val (e z.2.1)) z.2.2
  refine ⟨arrayDenominator m * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    simpa only [Fintype.card_prod, Fintype.card_fin] using arrayDenominator_le m
      (H := H) (fun z => (hs z.1.val (Nat.le_of_lt_succ z.1.isLt) z.2.1 z.2.2).2)
  · intro α k
    rw [hy]
    by_cases ha : deg α ≤ s
    · rw [linear_formula e f, Finset.mul_sum, Nat.cast_mul]
      apply Whole.sum
      intro i _
      convert (h α i).mul (array_whole m (⟨deg α,Nat.lt_succ_of_le ha⟩,i,k)) using 1
      dsimp only [m]
      ring
    · rw [r.degreeLE α (lt_of_not_ge ha)]
      simp [realCoords, Whole.zero]

theorem Quality.by_degree (h : Quality F e N D a r) (hN : 0 ≤ N) (S : ℕ → L →ₗ[ℚ] M)
    (hs : ∀ j, j ≤ s → ∀ i k, RationalHeightLE (f.repr (S j (e i)) k) H)
    (hx : ByDegree S a x) (hy : ByDegree S r y) :
    Quality B f N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) x y := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  obtain ⟨l,hl,hld,hg⟩ := hr.by_degree hq S hs hy
  exact ⟨(ha.by_degree hN S hs hx).mono (le_max_left _ _), l, hl,
    hld.trans ((Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)), hg⟩

theorem Quality.rebase (h : Quality F e N D a r) (hN : 0 ≤ N)
    (b : Basis κ ℚ L) (hb : ∀ i k, RationalHeightLE (b.repr (e i) k) H) :
    Quality F b N (mapCap s (Fintype.card ι) (Fintype.card κ) H D) a r := by
  apply h.by_degree hN (fun _ => LinearMap.id) (fun _ _ => hb)
  · intro α
    simp
  · intro α
    simp

end Chowla.Transport
end
end

-- Chowla.Transport.ReverseAffine
/-! # Reversing a progression in the smooth factor -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a : Orbit F.realification} {N M : ℝ}

def ratSub (r c : ℚ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C c + MvPolynomial.C r * MvPolynomial.X i

lemma rat_degree (r c : ℚ) (i : Unit) :
    ratSub r c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 r) (weightedSupportLE_X _ i)

def ratAffine (F : NilpotentLieFiltration L s) (r c : ℚ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (ratSub r c) (rat_degree r c)

lemma ratAffine_log (r c : ℚ) (g : Orbit F) :
    (ratAffine F r c g).log = substitute (ratSub r c) g.log := rfl

lemma ratAffine_comp (r c t z : ℚ) (g : Orbit F) :
    ratAffine F r c (ratAffine F t z g) = ratAffine F (t*r) (z+t*c) g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F r c (ratAffine F t z g)).log -
    (ratAffine F (t*r) (z+t*c) g).log) = 0
  rw [map_sub, ratAffine_log, ratAffine_log, ratAffine_log, eval_substitute,
    eval_substitute, eval_substitute, sub_eq_zero]
  apply congrArg (fun y => eval y g.log)
  funext i
  simp [ratSub]
  ring

@[simp] lemma ratAffine_id (g : Orbit F) : ratAffine F 1 0 g = g := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  change eval x ((ratAffine F 1 0 g).log - g.log) = 0
  rw [map_sub, ratAffine_log, eval_substitute]
  simp [ratSub]

def reverse (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) : Orbit F →* Orbit F :=
  ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p)

@[simp] lemma progression_reverse (b : Fin p) (g : Orbit F) :
    progression F p b (reverse F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (p:ℚ) (b.val:ℚ) (ratAffine F _ _ g) = g
  rw [ratAffine_comp, show 1/(p:ℚ)*p = 1 by field_simp, show -(b.val:ℚ)/p + 1/p*b.val = 0 by ring,
    ratAffine_id]

@[simp] lemma reverse_progression (b : Fin p) (g : Orbit F) :
    reverse F p b (progression F p b g) = g := by
  have hp : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt b.isLt))
  change ratAffine F (1/(p:ℚ)) (-(b.val:ℚ)/p) (ratAffine F (p:ℚ) (b.val:ℚ) g) = g
  rw [ratAffine_comp, show (p:ℚ)*(1/p) = 1 by field_simp, show (b.val:ℚ) + p*(-(b.val:ℚ)/p) = 0 by
    field_simp; ring, ratAffine_id]

lemma progression_injective (F : NilpotentLieFiltration L s) (p : ℕ) (b : Fin p) :
    Function.Injective (progression F p b) :=
  Function.LeftInverse.injective (reverse_progression b)

private lemma eval_rat (r c : ℚ) (z : Unit → ℝ) (f : Poly (ℝ ⊗[ℚ] L)) :
    eval₂ z (substitute (ratSub r c) f) =
      eval₂ (fun i => (c:ℝ) + (r:ℝ) * z i) f := by
  induction f using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [substitute_tmul, eval₂_tmul]
      rw [MvPolynomial.comp_aeval_apply]
      simp [ratSub]
  | add f g hf hg => simp only [map_add, hf, hg]

lemma coordinate_ratAffine (r c : ℚ) (a : Orbit F.realification) (j : ι) :
    coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom
      (ratAffine F.realification r c a).log =
      realAxisAffinePullback (fun _ => (c:ℝ)) (fun _ => (r:ℝ))
        (coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log) := by
  apply MvPolynomial.funext
  intro x
  rw [ratAffine_log, ← coordinate_eval₂, eval_rat, coordinate_eval₂, realAxisAffinePullback_eval]

lemma Slow.ratAffine (h : Slow F e N D a) (hN : 0 < N) (hM : 0 < M) (r c : ℚ)
    (hphys : |(c:ℝ)| + |(r:ℝ)| * M ≤ 4*N) :
    Slow F e M (affineCost s D) (Transport.ratAffine F.realification r c a) := by
  have hs := (slow_iff hN).mp h
  apply (slow_iff hM).mpr
  intro α j
  let Q := coordinate ((e.baseChange ℝ).coord j).toAddMonoidHom a.log
  have hdeg : Q.totalDegree ≤ s :=
    (degreeLE_one_iff_basis_totalDegree (e.baseChange ℝ) s a.log).mp a.degreeLE j
  have hcoeff (β) : |Q.coeff β| ≤ D / monomialScale (fun _ : Unit => N) β := by
    unfold Q
    rw [coeff_coordinate]
    exact hs β j
  have hcard : (Q.support.card:ℝ) ≤ ((s:ℝ)+1)*2^s := by
    have hx := polynomial_support_card_le Q hdeg
    rw [Fintype.card_unit] at hx
    exact_mod_cast hx
  have hl := realAxisAffinePullback_coeff_bound (fun _ => N) (fun _ => M)
    (fun _ => (c:ℝ)) (fun _ => (r:ℝ)) (fun _ => hN) (fun _ => hM) Q
    (by norm_num : (1:ℝ) ≤ 4) hcoeff (fun _ => hphys) hdeg α
  have he := congrArg (fun v : MvPolynomial Unit ℝ => v.coeff α)
    (coordinate_ratAffine (e := e) r c a j)
  rw [coeff_coordinate] at he
  change |((e.baseChange ℝ).coord j).toAddMonoidHom (coefficients _ α)| ≤ _
  rw [he]
  apply hl.trans
  apply div_le_div_of_nonneg_right _ (monomialScale_pos _ (fun _ => hM) α).le
  unfold affineCost
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
    (Nat.cast_nonneg _)) (by positivity)

lemma Slow.inverse_progression (h : Slow F e N D a) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) :
    Slow F e (P*N) (affineCost s D) (reverse F.realification p b a) := by
  have hN' := zero_lt_one.trans_le hN
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_primes.mp hp).2.pos
  have hl : (P:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp hp).1.1
  have hb : (b.val:ℝ) ≤ p := Nat.cast_le.mpr b.isLt.le
  unfold reverse
  apply h.ratAffine hN' (mul_pos (Nat.cast_pos.mpr hP) hN')
  push_cast
  rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hp',
    abs_of_pos (by positivity : 0 < 1/(p:ℝ))]
  field_simp
  nlinarith only [hb, mul_le_mul_of_nonneg_right hl hN'.le,
    mul_le_mul_of_nonneg_right hN hp'.le,hp']

end Chowla.Transport
end
end

-- Chowla.Transport.Reindex
/-! # Independent affine changes of the two factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r a : Orbit F.realification} {N : ℝ}

lemma Gridded.reindex (h : Gridded F e q r) (u v : ℕ) :
    Gridded F e q (F.realification.polynomialOrbitSubstitute
      (affineSub u v) (affine_degree u v) r) := by
  intro α i
  rw [F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral u v α β).mul (h β i)

theorem Quality.extend (h : Quality F e N D a r) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) (u v : ℕ) :
    Quality F e (P*N) (affineCost s D)
      (reverse F.realification p b a)
      (F.realification.polynomialOrbitSubstitute (affineSub u v) (affine_degree u v) r) := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  exact ⟨ha.inverse_progression hN hP hp b,q,hq,hd.trans (affineCost_ge s D),hr.reindex u v⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Descent
/-! # The complete quotient descent with explicit budgets

The only operations used after projecting and lifting are multiplication
of two trajectories, inversion and integral affine reparametrization. -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D E P T W p : ℕ} {N : ℝ} {mul : ℕ → ℕ}

/-- Quantitative closure at one fixed degree. -/
structure Operations (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
    (mul : ℕ → ℕ) : Prop where
  extensive : ∀ X, X ≤ mul X
  prod : ∀ {N : ℝ} {D : ℕ} {a r x y : Orbit F.realification}, 0 < N →
    Quality F e N D a r → Quality F e N D x y → Quality F e N (mul D) (a*x) (y*r)
  affine : ∀ {N : ℝ} {D P p : ℕ} {x y : Orbit F.realification},
    1 ≤ N → 0 < P → p ∈ primes P → ∀ b : Fin p, Quality F e (P*N) D x y →
    Quality F e N (affineCost s D) (progression F.realification p b x)
      (progression F.realification p b y)

variable {a r x y : Orbit F.realification}

lemma Quality.inv (h : Quality F e N D a r) : Quality F e N D a⁻¹ r⁻¹ := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  exact ⟨ha.inv, q, hq, hd, hr.inv⟩

lemma Operations.undo (h : Operations F e mul) (hN : 1 ≤ N) (hP : 0 < P)
    (hp : p ∈ primes P) (b : Fin p)
    (ha : Quality F e N D a r) (hx : Quality F e (P*N) E x y) :
    Quality F e N (mul (max D (affineCost s E))) ((progression F.realification p b x)⁻¹ * a)
      (r * (progression F.realification p b y)⁻¹) :=
  h.prod (zero_lt_one.trans_le hN)
    ((h.affine hN hP hp b hx).inv.mono (le_max_right _ _)) (ha.mono (le_max_left _ _))

variable [Fintype ι]

theorem Target.descent (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e mul) (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P)
    (hsmall : ((2:ℝ)^s + 1)*W*(commonCost s (Fintype.card ι) H mul D : ℝ)^2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D)
      (Quality F e (P*N) (globalCost s (Fintype.card ι) H mul D))
      (Quality F e N (residualCost s (Fintype.card ι) H mul D)) P T
      (testCost s (Fintype.card ι) H mul D) (listCost s (Fintype.card ι) H mul D) := by
  let d := Fintype.card ι
  let M := commonCost s d H mul D
  let C := localCost s d H mul D
  let locs n := Quality F e N (C n)
  let piece n := Quality F e (P*N) (pieceCap d H (C (n+1)))
  let outer n := Quality F e (P*N) ((combine d H M mul)^[n] 1)
  have hP := Nat.zero_lt_of_lt hw
  have hPN : 0 < (P:ℝ)*N := mul_pos (Nat.cast_pos.mpr hP) (zero_lt_one.trans_le hN)
  have hM (n) : projectionCap d H (C n) ≤ M := projectionCap_mono d H
    (localCost_mono h.extensive n)
  have hstep (t k : ℕ) (ht : 1 ≤ t) (_ : t ≤ s) (hk : k ≤ s) :
      Step (progression F.realification) A.real.group (A.real.flag t (k+1)) (A.real.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T (d*M) (stepCost d M) := by
    let n := remaining s t k
    have hn : n < length s := (remaining_lt ht hk).resolve_right (by omega)
    have hf : ((2:ℝ)^s + 1)*W*(projectionCap d H (C (n+1)) : ℝ)^2 < N :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (hM (n+1))) _) (by positivity)) hsmall
    refine Step.mono (A.step hs t k hk hH hF hA hr hN hw hf le_rfl ?_)
      (Nat.mul_le_mul_left _ (hM (n+1))) (stepCost_mono d (hM (n+1)))
    intro p hp b a r x y ha hx
    have he : C n = advance s d H mul (C (n+1)) := localCost_succ mul hn
    change Quality F e N (C n) _ _
    rw [he]
    exact h.undo hN hP hp b ha hx
  have hbase : outer 0 1 1 := quality_one F e _ le_rfl
  have hprod (n : ℕ) (_ : n < length s) (a r a' r' : Orbit F.realification)
      (ha : piece n a r) (ha' : outer n a' r') : outer (n+1) (a*a') (r'*r) := by
    unfold outer
    rw [Function.iterate_succ_apply']
    exact h.prod hPN (ha.mono ((coordCap_mono _ _ (hM (n+1))).trans (le_max_left _ _)))
      (ha'.mono (le_max_right _ _))
  have hf := A.real.chain hs hstep hbase hprod
  have he : locs (length s) = Quality F e N D := by
    simp [locs, C, localCost]
  rw [he] at hf
  apply hf.controlled
  intro p hp b a r x y ha hx
  obtain ⟨hl, ht⟩ := h.undo hN hP hp b ha hx
  exact ⟨by simpa only [residualCost, globalCost, M, d, mul_inv_rev, inv_inv] using hl.inv, ht⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Products
/-! # Effective BCH bounds for the two kinds of factors -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {a r : Orbit F.realification} {N : ℝ}

abbrev wrap (F : NilpotentLieFiltration L s) :=
  F.realification.polynomialOrbitCoordinates (fun _ : Unit => 1)

lemma wrapped_slow (hN : 0 < N) :
    Slow F e N D a ↔
      F.PolynomialSlowBound e (fun _ : Unit => 1) (fun _ => N) D (wrap F a) :=
  slow_iff hN

lemma wrapped_grid :
    Gridded F e q r ↔
      F.PolynomialRationalGrid e (fun _ : Unit => 1) q (wrap F r) := by
  rw [NilpotentLieFiltration.PolynomialRationalGrid, grid_iff]
  exact ⟨fun h z => h z.1 z.2, fun h α i => h (α,i)⟩

lemma Gridded.multiple {m : ℕ} (h : Gridded F e q r) (hq : 0 < q) (hm : q ∣ m) :
    Gridded F e m r :=
  wrapped_grid.mpr (F.polynomialRationalGrid_of_dvd e _ hq hm _ (wrapped_grid.mp h))

theorem operations_exist (s : ℕ) :
    ∃ C K : ℕ, ∀ {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι]
      (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ),
      (∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) →
      ∀ H : ℕ, 1 ≤ H → (∀ i j k, RationalHeightLE (e.repr ⁅e i,e j⁆ k) H) →
        Operations F e (productCap C K (Fintype.card ι) H) := by
  obtain ⟨C,_,hC⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨K,_,hK⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  refine ⟨C,K,?_⟩
  intro L ι _ _ _ F e ω he H hH hb
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  swap
  · intro N D P p x y hN hP hp b h
    exact h.progression hN hP hp b
  intro N D a r x y hN h₁ h₂
  let w := fun _ : Unit => (1:ℕ)
  let p := parameter (Fintype.card ι) H D
  obtain ⟨hp, hd, hh, hd₂, hd₁⟩ := parameter_bounds (Fintype.card ι) H D
  have hp' : 0 ≤ p := zero_le_one.trans hp
  have hu : (Fintype.card Unit:ℝ) ≤ p := by simpa using hp
  have hw : ∀ i, 0 < w i := fun _ => Nat.zero_lt_one
  obtain ⟨ha,q,hq,hqd,hr⟩ := h₁
  obtain ⟨hx,l,hl,hld,hy⟩ := h₂
  constructor
  · have hbound {g : Orbit F.realification} (hs : Slow F e N D g) :
        F.PolynomialSlowBound e w (fun _ => N) (Real.exp ((p+2)^1)) (wrap F g) :=
      F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN)
        (hd₁.trans (Real.exp_le_exp.mpr (show p ≤ (p+2)^1 by rw [pow_one]; linarith)))
        _ ((wrapped_slow hN).mp hs)
    have h := hC F e ω he w hw H p hH hp' hd hu hh hb (fun _ => N) (fun _ => hN)
      [wrap F a, wrap F x] le_rfl (by
        intro g hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact hbound ha
        · exact hbound hx)
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    apply (wrapped_slow hN).mpr
    apply F.polynomialSlowBound_mono e w (fun _ => N) (fun _ => hN) _ _ h
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((le_max_left _ _).trans (le_max_right _ _)))
  · have hql : ((q*l:ℕ):ℝ) ≤ Real.exp p := by
      apply le_trans _ hd₂
      exact_mod_cast (show q*l ≤ D^2 by rw [sq]; exact Nat.mul_le_mul hqd hld)
    obtain ⟨m,hm,hmp,_,hmul⟩ := hK F e ω he w hw H p hH hp' hd hu hh hb (q*l)
      (Nat.mul_pos hq hl) hql
    have h := hmul [wrap F y, wrap F r] le_rfl (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact wrapped_grid.mp (hy.multiple hl (dvd_mul_left _ _))
      · exact wrapped_grid.mp (hr.multiple hq (dvd_mul_right _ _)))
    simp only [List.prod_cons, List.prod_nil, mul_one, ← map_mul] at h
    refine ⟨m,hm,?_,wrapped_grid.mpr h⟩
    exact (Nat.cast_le.mp (hmp.trans (Nat.le_ceil _))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end Chowla.Transport
end
end

-- Chowla.Transport.Costs
/-! # Quantitative admissibility of the full factorization list -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

namespace Cost

variable {f g : Data → ℕ}

lemma coord (hg : Cost g) (hf : Cost f) :
    Cost (fun u => coordCap u.d (g u) (f u)) := by
  unfold coordCap coordGrid
  simp only [pow_mul]
  exact ((dim.mul hg).mul hf).sup (hg.dim_pow.dim_pow.mul hf)

lemma chart : Cost (fun u => chartHeight u.d u.H) := by
  unfold chartHeight rationalSolveHeight
  simp only [pow_add, pow_mul]
  exact height.sup ((dim.dim_pow.down (fun u => Nat.factorial_le_pow u.d)).mul
    ((height.dim_pow.dim_pow.mul height.dim_pow).dim_pow))

lemma project (hf : Cost f) :
    Cost (fun u => projectionCap u.d u.H (f u)) := chart.coord hf

lemma piece (hf : Cost f) : Cost (fun u => pieceCap u.d u.H (f u)) :=
  height.coord hf.project

lemma step (hf : Cost f) : Cost (fun u => stepCost u.d (f u)) := by
  have h : Cost (fun u => width (f u) (f u)) := by
    apply ((hf.mul hf).add (const 1)).down
    intro u
    apply Nat.ceil_le.mpr
    simp
  exact hf.mul (((const 2).mul h).add (const 1)).dim_pow

lemma affine (hf : Cost f) (s : ℕ) : Cost (fun u => affineCost s (f u)) :=
  ((const ((s+1)*2^s)).mul hf).mul (const (4^s))

lemma iterate (T : Data → ℕ → ℕ)
    (ht : ∀ {f : Data → ℕ}, Cost f → Cost (fun u => T u (f u)))
    (hf : Cost f) (n : ℕ) : Cost (fun u => (T u)^[n] (f u)) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact ht ih

variable (s C K : ℕ)

lemma common : Cost (fun u => commonCost s u.d u.H (productCap C K u.d u.H) u.D) := by
  apply Cost.project
  exact iterate (fun u => advance s u.d u.H (productCap C K u.d u.H))
    (fun hf => (hf.sup (hf.piece.affine s)).product C K) input _

lemma output : Cost (fun u => globalCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  iterate (fun u => combine u.d u.H (commonCost s u.d u.H (productCap C K u.d u.H) u.D)
    (productCap C K u.d u.H))
    (fun hf => ((height.coord (common s C K)).sup hf).product C K) (const 1) _

lemma residual : Cost (fun u => residualCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (input.sup ((output s C K).affine s)).product C K

lemma tests : Cost (fun u => testCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (dim.mul (common s C K)).mul ((((common s C K).step.add (const 1)).pow (length s)).down
    (fun _ => nodes_le _ _))

lemma list : Cost (fun u => listCost s u.d u.H (productCap C K u.d u.H) u.D) :=
  (common s C K).step.pow (length s)

end Cost

def envelope (s C K d H D : ℕ) :=
  let m := productCap C K d H
  max (max (commonCost s d H m D) (globalCost s d H m D))
    (max (residualCost s d H m D) (max (testCost s d H m D) (listCost s d H m D)))

theorem envelope_bound (s C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d H D : ℕ, (d:ℝ) ≤ p →
      (H:ℝ) ≤ Real.exp p → (D:ℝ) ≤ Real.exp p →
      (envelope s C K d H D : ℝ) ≤ Real.exp ((p+B)^B) := by
  have h : Cost (fun u => envelope s C K u.d u.H u.D) :=
    ((Cost.common s C K).sup (Cost.output s C K)).sup ((Cost.residual s C K).sup
      ((Cost.tests s C K).sup (Cost.list s C K)))
  obtain ⟨B,hB,h⟩ := h.bound
  exact ⟨B,hB,fun p hp d H D hd hh hb => h ⟨d,H,D,p,hp,hd,hh,hb⟩⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Envelope
/-! # A single cap and an arbitrary accuracy for all trajectories -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H D P T W X c m A R : ℕ} {N : ℝ}

lemma Controlled.enlarge {G : Subgroup (Orbit F.realification)}
    (h : Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) A) (Quality F e N R) P (T*X) c m)
    (hx : 0 < X) (ha : A ≤ X) (hr : R ≤ X) (hc : c ≤ X) (hm : m ≤ X) :
    Controlled (progression F.realification) G (Quality F e N D)
      (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,?_,S,hS.trans hm,?_,?_⟩
  · rw [one_mul]
    apply Nat.le_of_mul_le_mul_left _ hx
    rw [← mul_assoc, mul_comm X T]
    exact he.trans (Nat.mul_le_mul_right _ hc)
  · intro z hz
    exact ⟨(hs z hz).1.mono ha, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr',ht⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr',ht.mono hr⟩

variable [Fintype ι] {C K : ℕ}

theorem Target.factor_of_operations (A : Target F) (hs : 1 ≤ s) (hH : 1 ≤ H)
    (hF : ∀ j, Spanned e H (F.layer j)) (hA : ∀ j, Spanned e H (A.space j))
    (h : Operations F e (productCap C K (Fintype.card ι) H))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P (T*X) W)
    (hx : 0 < X) (he : envelope s C K (Fintype.card ι) H D ≤ X)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(X:ℝ)^2 < N) :
    Controlled (progression F.realification) A.real.group
      (Quality F e N D) (Quality F e (P*N) X) (Quality F e N X) P T 1 X := by
  simp only [envelope, max_le_iff] at he
  refine (A.descent hs hH hF hA h hr hN hw ?_).enlarge hx he.1.2 he.2.1
    he.2.2.1 he.2.2.2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr he.1.1) _) (by positivity)) hsmall

def cap (B : ℕ) (p : ℝ) := ⌈Real.exp ((p+B)^B)⌉₊

lemma cap_pos (B : ℕ) (p : ℝ) : 0 < cap B p := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem uniform_room (s C K : ℕ) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ u : ℝ, 0 ≤ u → ∀ d H D : ℕ, (d:ℝ) ≤ u →
      (H:ℝ) ≤ Real.exp u → (D:ℝ) ≤ Real.exp u →
      ∀ P : ℕ, 2^((T*cap B u)^w) ≤ P →
        envelope s C K d H D ≤ cap B u ∧ (T*cap B u)^w < P ∧
        ∀ j, 0 < j → j ≤ s → Recurs j P (T*cap B u) ((T*cap B u)^w) := by
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨B,hB,hcost⟩ := envelope_bound s C K
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu d H D hd hh hb P hp
  have hcap : envelope s C K d H D ≤ cap B u :=
    Nat.cast_le.mp ((hcost u hu d H D hd hh hb).trans (Nat.le_ceil _))
  exact ⟨hcap, Nat.lt_two_pow_self.trans_le hp,
    h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp⟩

end Chowla.Transport
end
end

-- Chowla.Transport.Images
/-! # Spanning families for nonadapted intrinsic group data -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {e : Basis ι ℚ L} {f : Basis κ ℚ M}
    {s d H K : ℕ} {u : ℝ} {U : Submodule ℚ L}

lemma Spanned.mono (h : Spanned e H U) (hk : H ≤ K) : Spanned e K U := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (h.ge.trans (Submodule.span_mono ?_))
  exact fun x hx => ⟨fun i => (hx.1 i).mono hk,hx.2⟩

lemma Spanned.image (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hb : ∀ x ∈ boundedSet e H, T x ∈ boundedSet f K) : Spanned f K (U.map T) := by
  have he := congrArg (Submodule.map T) h
  rw [Submodule.map_span] at he
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (he.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨hb x hx.1,x,hx.2,rfl⟩

lemma Spanned.linear [Fintype ι] (h : Spanned e H U) (T : L →ₗ[ℚ] M)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H:ℝ) ≤ Real.exp u)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (e i)) k) ≤ u) :
    Spanned f ⌈Real.exp ((u+2)^4)⌉₊ (U.map T) :=
  h.image T (fun x hx k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
    e f T hu hd hT x (fun i => rationalLogHeight_le_of_height (hx i) hh) k))

lemma Spanned.rebase [Fintype ι] (h : Spanned e H U) (b : Basis κ ℚ L)
    (hu : 0 ≤ u) (hd : (Fintype.card ι : ℝ) ≤ u) (hh : (H:ℝ) ≤ Real.exp u)
    (hb : ∀ i k, rationalLogHeight (b.repr (e i) k) ≤ u) :
    Spanned b ⌈Real.exp ((u+2)^4)⌉₊ U := by
  simpa using h.linear (f := b) LinearMap.id hu hd hh hb

lemma Spanned.adapted (S : Set ι) (hH : 1 ≤ H) :
    Spanned e H (Submodule.span ℚ (e '' S)) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) (Submodule.span_mono ?_)
  intro x hx
  refine ⟨?_,Submodule.subset_span hx⟩
  obtain ⟨i,_,rfl⟩ := hx
  intro j
  rw [Basis.repr_self, Finsupp.single_apply]
  split
  · exact rationalHeightLE_one hH
  exact rationalHeightLE_zero hH

lemma Spanned.adapted_image (S : Set ι) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, RationalHeightLE (f.repr (T (e i)) k) H) :
    Spanned f H ((Submodule.span ℚ (e '' S)).map T) := by
  refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
  conv_lhs => rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
  exact ⟨hT i,e i,Submodule.subset_span (Set.mem_image_of_mem e hi),rfl⟩

variable (D : RationalFilteredNilmanifold L s d)

private lemma zero_eq_one : D.filtration.layer 0 = D.filtration.layer 1 := by
  rw [D.filtration.one_eq_top]
  exact top_unique (D.filtration.one_eq_top ▸ D.filtration.antitone (by decide : 0 ≤ 1))

theorem intrinsic_spanned (hD : D.GeometryComplexityLE u) (j : ℕ) :
    Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
  have h (j : ℕ) (hj : 1 ≤ j) : Spanned D.basis ⌈Real.exp u⌉₊ (D.filtration.layer j) := by
    obtain ⟨b,hb⟩ := D.exists_positive_layer_basis j hj hD
    exact span_inter_eq_of_spanning_family _ b b.span_eq _
      (fun i k => rationalHeightLE_ceil_exp (hb i k))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

theorem intrinsic_image_spanned (hD : D.GeometryComplexityLE u) (T : L →ₗ[ℚ] M)
    (hT : ∀ i k, rationalLogHeight (f.repr (T (D.basis i)) k) ≤ u) (j : ℕ) :
    Spanned f ⌈Real.exp ((u+2)^4)⌉₊ ((D.filtration.layer j).map T) := by
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hd : (Fintype.card (Fin d) : ℝ) ≤ u := by simpa using hD.1
  have h (j : ℕ) (hj : 1 ≤ j) :
      Spanned f ⌈Real.exp ((u+2)^4)⌉₊ ((D.filtration.layer j).map T) := by
    obtain ⟨b,hb⟩ := D.exists_positive_layer_basis j hj hD
    have hs := congrArg (Submodule.map (D.filtration.layer j).subtype) b.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at hs
    refine le_antisymm (Submodule.span_le.mpr (fun _ h => h.2)) ?_
    conv_lhs => rw [← hs, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,rfl⟩
    exact ⟨fun k => rationalHeightLE_ceil_exp (linearMap_coordinate_logHeight
      D.basis f T hu hd hT (b i : L) (hb i) k), b i, (b i).property, rfl⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [zero_eq_one]
    exact h _ le_rfl
  exact h _ hj

end Chowla.Transport
end
end

-- Chowla.Transport.NativeOperations
/-! # Multiplication in a rational basis not adapted to the layers -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

lemma Cost.mapCap {f : Data → ℕ} (h : Cost f) (s : ℕ) :
    Cost (fun u => Transport.mapCap s u.d u.d u.H (f u)) := by
  unfold Transport.mapCap
  simp only [pow_mul]
  exact ((dim.mul height).mul h).sup (((height.pow (s+1)).dim_pow.dim_pow).mul h)

lemma product_rebased (s C K : ℕ) :
    ∃ B, ∀ d H D, mapCap s d d H (productCap C K d H (mapCap s d d H D)) ≤
      productCap B B d H D := by
  obtain ⟨B,_,h⟩ := (((Cost.input.mapCap s).product C K).mapCap s).bound
  refine ⟨B,?_⟩
  intro d H D
  obtain ⟨hp,hd,hh,_,hb⟩ := parameter_bounds d H D
  have he := h ⟨d,H,D,parameter d H D,zero_le_one.trans hp,hd,hh,hb⟩
  exact (Nat.cast_le.mp (he.trans (Nat.le_ceil _))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

def intrinsicHeight (p : ℝ) := ⌈Real.exp ((p+3)^11)⌉₊

lemma intrinsicHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (intrinsicHeight p : ℝ) ≤ Real.exp ((p+3)^11 + 1) :=
  ceil_exp_le_exp_add_one (pow_nonneg (by linarith) _)

lemma intrinsicHeight_ge {p : ℝ} (hp : 0 ≤ p) :
    ⌈Real.exp p⌉₊ ≤ intrinsicHeight p ∧ ⌈Real.exp ((p+2)^4)⌉₊ ≤ intrinsicHeight p := by
  have hq : 1 ≤ p+3 := by linarith
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr ?_),Nat.ceil_mono (Real.exp_le_exp.mpr ?_)⟩
  · exact (show p ≤ p+3 by linarith).trans (le_self_pow₀ hq (by decide))
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ p+2) (by linarith : p+2 ≤ p+3) 4).trans
      (pow_le_pow_right₀ hq (by decide))

theorem intrinsic_operations_exist (s : ℕ) :
    ∃ B : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      D.GeometryComplexityLE p →
      Operations D.filtration D.basis (productCap B B d (intrinsicHeight p)) := by
  obtain ⟨C,K,ho⟩ := operations_exist s
  obtain ⟨B,hB⟩ := product_rebased s C K
  refine ⟨B,?_⟩
  intro L _ _ d D p hD
  have hp := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hq : 1 ≤ p+3 := by linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ p := by simpa using hD.1
  obtain ⟨b,w,_,_,_,hf,hb,hi,hbr⟩ :=
    D.filtration.exists_bounded_sorted_adapted_basis_logHeight D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq)
      hp hd hD.2.2.2 hD.2.2.1
  have hH : 1 ≤ intrinsicHeight p := one_le_ceil_exp _
  have hbe (i j) : RationalHeightLE (D.basis.repr (b i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hb i j).trans ((show p+1 ≤ p+3 by linarith).trans
      (le_self_pow₀ hq (by decide))))
  have hei (i j) : RationalHeightLE (b.repr (D.basis i) j) (intrinsicHeight p) :=
    rationalHeightLE_ceil_exp ((hi i j).trans (pow_le_pow_right₀ hq (by decide)))
  have hcard : Fintype.card (Fin (finrank ℚ L)) = d := by
    simp only [Fintype.card_fin, finrank_eq_card_basis D.basis]
  have h' := ho D.filtration b w hf _ hH
    (fun i j k => rationalHeightLE_ceil_exp (hbr i j k))
  rw [hcard] at h'
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  · intro N X a r x y hN ha hx
    have ha' := ha.rebase hN.le b hei
    have hx' := hx.rebase hN.le b hei
    rw [hcard, Fintype.card_fin] at ha' hx'
    have hxy := (h'.prod hN ha' hx').rebase hN.le D.basis hbe
    rw [hcard, Fintype.card_fin] at hxy
    exact hxy.mono (hB d _ X)
  · intro N X P p x y hN hP hp b h
    exact h.progression hN hP hp b

end Chowla.Transport
end
end

-- Chowla.Transport.Native
/-! # Uniform progression transport in the original nilmanifold basis -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport
open Chowla.Sieve

lemma intrinsic_envelope_bound (s C : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d D : ℕ, (d:ℝ) ≤ p → (D:ℝ) ≤ Real.exp p →
      envelope s C C d (intrinsicHeight p) D ≤ cap B p := by
  obtain ⟨K,_,h⟩ := envelope_bound s C C
  let R : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C K)^K
  obtain ⟨B,hB,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨B,hB,?_⟩
  intro p hp d D hd hb
  have hq : 1 ≤ p+3 := by linarith
  have hl : p ≤ (p+3)^11+1 :=
    (show p ≤ p+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have he := h _ (hp.trans hl) d _ D (hd.trans hl) (intrinsicHeight_le hp)
    (hb.trans (Real.exp_le_exp.mpr hl))
  have hR' := hR p hp
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hR'
  exact Nat.cast_le.mp (he.trans ((Real.exp_le_exp.mpr hR').trans (Nat.le_ceil _)))

/-- The input has no requirement that its rational basis be adapted.
The target subspaces may be images of filtration layers in another
nilmanifold of the same complexity, via intrinsic_image_spanned. -/
theorem intrinsic_factor_uniform {s : ℕ} (hs : 1 ≤ s) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      ∀ (P : ℕ) (N : ℝ), 2^((T*cap B u)^w) ≤ P → 1 ≤ N →
        ((2:ℝ)^s+1)*((T*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < N →
        Controlled (progression D.filtration.realification) A.real.group
          (Quality D.filtration D.basis N X)
          (Quality D.filtration D.basis (P*N) (cap B u))
          (Quality D.filtration D.basis N (cap B u)) P T 1 (cap B u) := by
  obtain ⟨C,hC⟩ := intrinsic_operations_exist s
  obtain ⟨B,hB,he⟩ := intrinsic_envelope_bound s C
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu L _ _ d D A hD X hX hA P N hp hN hsml
  have hH : 1 ≤ intrinsicHeight u := one_le_ceil_exp _
  have hF (j : ℕ) := (intrinsic_spanned D hD j).mono (intrinsicHeight_ge hu).1
  have hA' (j : ℕ) := (hA j).mono (intrinsicHeight_ge hu).2
  have h : Operations D.filtration D.basis (productCap C C (Fintype.card (Fin d)) (intrinsicHeight u)) := by
    simpa only [Fintype.card_fin] using hC D u hD
  have hen : envelope s C C (Fintype.card (Fin d)) (intrinsicHeight u) X ≤ cap B u := by
    simpa only [Fintype.card_fin] using he u hu d X hD.1 hX
  have hr := h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp
  exact A.factor_of_operations hs hH hF hA' h hr (cap_pos B u) hen hN
    (Nat.lt_two_pow_self.trans_le hp) (by rwa [Nat.cast_pow])

end Chowla.Transport
end
end

-- Chowla.Transport.UniformMaps
/-! # Uniform height costs for coefficientwise maps and product pairs -/

noncomputable section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Transport

theorem cap_upper (B : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (cap B u : ℝ) ≤ Real.exp ((u+B)^B + 1) :=
  ceil_exp_le_exp_add_one (by positivity)

lemma mapCap_dim_le (s d m H D : ℕ) (hh : 1 ≤ H) :
    mapCap s d m H D ≤ mapCap s (max d m) (max d m) H D := by
  apply max_le_max
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right hh (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)))

lemma mapCap_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ d m D : ℕ, (d:ℝ) ≤ u →
      (m:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      mapCap s d m ⌈Real.exp u⌉₊ D ≤ cap C u := by
  obtain ⟨B,_,h⟩ := (Cost.input.mapCap s).bound
  let Q : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C B)^B
  obtain ⟨C,hC,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C,hC,?_⟩
  intro u hu d m D hd hm hb
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hdm : (↑(max d m):ℝ) ≤ u+1 := by
    rw [Nat.cast_max]
    exact (max_le hd hm).trans hu'
  have hv := h ⟨max d m,⌈Real.exp u⌉₊,D,u+1,hu.trans hu',hdm,
    ceil_exp_le_exp_add_one hu,hb.trans (Real.exp_le_exp.mpr hu')⟩
  have hq := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] at hq
  apply (mapCap_dim_le _ _ _ _ _ (one_le_ceil_exp u)).trans
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq).trans (Nat.le_ceil _)))

theorem Quality.by_degree_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype κ]
      {t D : ℕ} {F : NilpotentLieFiltration L s} {B : NilpotentLieFiltration M t}
      {e : Basis ι ℚ L} {f : Basis κ ℚ M} {N u : ℝ}
      {a r : Orbit F.realification} {x y : Orbit B.realification},
      0 ≤ N → 0 ≤ u → (Fintype.card ι:ℝ) ≤ u → (Fintype.card κ:ℝ) ≤ u →
      (D:ℝ) ≤ Real.exp u → Quality F e N D a r →
      ∀ S : ℕ → L →ₗ[ℚ] M,
      (∀ j, j ≤ s → ∀ i k, rationalLogHeight (f.repr (S j (e i)) k) ≤ u) →
      ByDegree S a x → ByDegree S r y → Quality B f N (cap C u) x y := by
  obtain ⟨C,hC,h⟩ := mapCap_uniform s
  refine ⟨C,hC,?_⟩
  intro L M ι κ _ _ _ _ _ _ t D F B e f N u a r x y hN hu hd hm hb ha S hs hx hy
  exact (ha.by_degree hN S (fun j hj i k => rationalHeightLE_ceil_exp (hs j hj i k))
    hx hy).mono (h u hu _ _ _ hd hm hb)

lemma productCap_uniform (C K : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ u : ℝ, 0 ≤ u → ∀ d D : ℕ, (d:ℝ) ≤ u → (D:ℝ) ≤ Real.exp u →
      productCap C K d (intrinsicHeight u) D ≤ cap B u := by
  obtain ⟨J,_,h⟩ := (Cost.input.product C K).bound
  let Q : Polynomial ℕ := ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C J)^J
  obtain ⟨B,hB,hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨B,hB,?_⟩
  intro u hu d D hd hb
  have hq : 1 ≤ u+3 := by linarith
  have hl : u ≤ (u+3)^11+1 :=
    (show u ≤ u+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hv := h ⟨d,intrinsicHeight u,D,(u+3)^11+1,hu.trans hl,hd.trans hl,intrinsicHeight_le hu,
    hb.trans (Real.exp_le_exp.mpr hl)⟩
  have hq' := hQ u hu
  simp only [Q, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hq'
  exact Nat.cast_le.mp (hv.trans ((Real.exp_le_exp.mpr hq').trans (Nat.le_ceil _)))

theorem Quality.product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {N u : ℝ} {X : ℕ}
      {a r x y : Orbit D.filtration.realification},
      0 < N → D.GeometryComplexityLE u → (X:ℝ) ≤ Real.exp u →
      Quality D.filtration D.basis N X a r → Quality D.filtration D.basis N X x y →
      Quality D.filtration D.basis N (cap C u) (a*x) (r*y) := by
  obtain ⟨K,hK⟩ := intrinsic_operations_exist s
  obtain ⟨C,hC,h⟩ := productCap_uniform K K
  refine ⟨C,hC,?_⟩
  intro L _ _ d D N u X a r x y hN hD hx h₁ h₂
  have h₁' : Quality D.filtration D.basis N X a y := ⟨h₁.1,h₂.2⟩
  have h₂' : Quality D.filtration D.basis N X x r := ⟨h₂.1,h₁.2⟩
  exact ((hK D u hD).prod hN h₁' h₂').mono
    (h u ((Nat.cast_nonneg d).trans hD.1) d X hD.1 hx)

end Chowla.Transport
end
end

-- Chowla.Transport.Room
/-! # Converting the transport scales to the lower log-P condition -/

noncomputable section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

lemma Cost.cap (B : ℕ) : Cost (fun u => Transport.cap B u.p) := by
  refine ⟨(Polynomial.X + Polynomial.C B)^B + 1, fun u => ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
  exact ceil_exp_le_exp_add_one (pow_nonneg (add_nonneg u.hp (Nat.cast_nonneg _)) _)

lemma Cost.exp : Cost (fun u => ⌈Real.exp u.p⌉₊) := by
  refine ⟨Polynomial.X + 1, fun u => ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  exact ceil_exp_le_exp_add_one u.hp

def repeatCount (R : ℕ) (u : ℝ) := R + ⌈Real.exp u⌉₊

def roomSize (s w R B : ℕ) (u : ℝ) :=
  let X := cap B u
  let W := (repeatCount R u * X)^w
  X + W + ((2^s+1)*W*X^2) + 1

lemma room_cost (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      ((roomSize s w R B u : ℕ):ℝ)^20 ≤ Real.exp ((u+C)^C) := by
  have hX := Cost.cap B
  have hW := (((Cost.const R).add Cost.exp).mul hX).pow w
  have hr : Cost (fun v => roomSize s w R B v.p) :=
    ((hX.add hW).add (((Cost.const (2^s+1)).mul hW).mul (hX.pow 2))).add (Cost.const 1)
  obtain ⟨C,hC,h⟩ := (hr.pow 20).bound
  refine ⟨C,hC,?_⟩
  intro u hu
  let v : Data := ⟨0,0,0,u,hu,by simpa using hu,by simp [Real.exp_nonneg],by simp [Real.exp_nonneg]⟩
  rw [← Nat.cast_pow]
  exact h v

lemma two_pow_of_le_log {P W : ℕ} (hw : 0 < W) (hl : (W:ℝ) ≤ Real.log P) :
    2^W ≤ P := by
  have hp : 0 < (P:ℝ) := by
    by_contra! hn
    have hp := le_antisymm hn (Nat.cast_nonneg _)
    rw [hp,Real.log_zero] at hl
    exact (Nat.cast_pos.mpr hw).not_ge hl
  have h : (2:ℝ)^W ≤ P := by
    calc
      _ ≤ Real.exp 1 ^ W :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp W := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  exact_mod_cast h

lemma finite_room (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      cap B u ≤ cap C u ∧ 2^((repeatCount R u*cap B u)^w) ≤ P ∧ 1 ≤ (H:ℝ) ∧
      ((2:ℝ)^s+1)*((repeatCount R u*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < H := by
  obtain ⟨C,hC,h⟩ := room_cost s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he
  let X := cap B u
  let W := (repeatCount R u*X)^w
  let Y := roomSize s w R B u
  have hX : 0 < X := cap_pos _ _
  have hT : 0 < repeatCount R u := (show 0 < ⌈Real.exp u⌉₊ from one_le_ceil_exp u).trans_le (Nat.le_add_left _ _)
  have hW : 0 < W := pow_pos (Nat.mul_pos hT hX) w
  have hY : Y = X + W + (2^s+1)*W*X^2 + 1 := rfl
  have hy : Y ≤ Y^20 := le_self_pow₀ (by omega) (by decide)
  have hb : Y^20 ≤ cap C u :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact (h u hu).trans (Nat.le_ceil _))
  have h₀ : (Y:ℝ)^20 ≤ H₀ := (h u hu).trans he
  have h₁ : Y^20 ≤ H₀ := by exact_mod_cast h₀
  have h₂ : (Y:ℝ) ≤ Real.log P := by
    have h' := Real.rpow_le_rpow (by positivity) h₀ (show 0 ≤ (1/20:ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((20:ℕ):ℝ)*(1/20) = 1 by
      norm_num, Real.rpow_one] at h'
    exact h'.trans hl
  refine ⟨(show X ≤ Y by omega).trans (hy.trans hb),
    two_pow_of_le_log hW ((Nat.cast_le.mpr (show W ≤ Y by omega)).trans h₂), ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ H by omega)
  · have : (2^s+1)*W*X^2 < H := by omega
    unfold W X at this
    exact_mod_cast this

end Chowla.Transport
end
end

-- Chowla.Transport.Period
/-! # Quantitative rational extension of a residual coset -/

noncomputable section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d p q : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification} {u v : ℝ}

def SmallGrid (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (u : ℝ)
    (r : Orbit F.realification) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Real.exp u ∧ Gridded F e q r

lemma SmallGrid.mono (h : SmallGrid F e u r) (h' : u ≤ v) : SmallGrid F e v r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb.trans (Real.exp_le_exp.mpr h'),hr⟩

lemma SmallGrid.reindex (h : SmallGrid F e u r) (a c : ℕ) :
    SmallGrid F e u (F.realification.polynomialOrbitSubstitute
      (affineSub a c) (affine_degree a c) r) := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,hr.reindex a c⟩

lemma SmallGrid.progression_inv (h : SmallGrid F e u r) (b : Fin p) :
    SmallGrid F e u (progression F.realification p b r)⁻¹ := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,(hr.progression b).inv⟩

lemma SmallGrid.quality (h : SmallGrid F e u r) :
    Quality F e 1 ⌈Real.exp u⌉₊ 1 r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨(quality_one F e 1 (one_le_ceil_exp _)).1,q,hq,
    Nat.cast_le.mp (hb.trans (Nat.le_ceil _)),hr⟩

def gridLoss (C : ℕ) (u : ℝ) := (u+1+C)^C + 1

lemma gridLoss_ge {C : ℕ} (hC : 2 ≤ C) (hu : 0 ≤ u) : u ≤ gridLoss C u := by
  have h₁ : u ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have h₂ : 1 ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  exact h₁.trans ((le_self_pow₀ h₂ (by omega)).trans (le_add_of_nonneg_right zero_le_one))

theorem grid_product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {r y : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u r → SmallGrid D.filtration D.basis u y →
    SmallGrid D.filtration D.basis (gridLoss C u) (r*y) := by
  obtain ⟨C,hC,h⟩ := Quality.product_uniform s
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u r y hD hr hy
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hx := h D zero_lt_one (hD.mono _ hu') (ceil_exp_le_exp_add_one hu)
    hr.quality hy.quality
  obtain ⟨q,hq,hb,ht⟩ := hx.2
  exact ⟨q,hq,(Nat.cast_le.mpr hb).trans (cap_upper C (hu.trans hu')),ht⟩

theorem period_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {R₀ r : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u R₀ → SmallGrid D.filtration D.basis u r →
    ∀ {p : ℕ} (b : Fin p),
      let z := (progression D.filtration.realification p b R₀)⁻¹ * r
      SmallGrid D.filtration D.basis ((u+C)^C) z ∧
        ∀ a c : ℕ, SmallGrid D.filtration D.basis ((u+C)^C)
          (R₀ * D.filtration.realification.polynomialOrbitSubstitute
            (affineSub a c) (affine_degree a c) z) := by
  obtain ⟨K,hK,h⟩ := grid_product_uniform s
  let R : Polynomial ℕ := ((Polynomial.X + 1 + Polynomial.C K)^K + 1 + 1 + Polynomial.C K)^K + 1
  obtain ⟨C,hC,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u R₀ r hD h₀ hr p b
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have h₁ := gridLoss_ge hK hu
  have h₂ : gridLoss K (gridLoss K u) ≤ (u+C)^C := by
    simpa only [R, gridLoss, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] using hR u hu
  have hz := h D hD (h₀.progression_inv b) hr
  refine ⟨hz.mono ((gridLoss_ge hK (hu.trans h₁)).trans h₂),?_⟩
  intro a c
  exact (h D (hD.mono _ h₁) (h₀.mono h₁) (hz.reindex a c)).mono h₂

end Chowla.Transport
end
end

-- Chowla.Transport.Finite
/-! # Finite transport at the scales of the lift comparison -/

noncomputable section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport

lemma controlled_weaken {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s P T T' X Y Z : ℕ} {N : ℝ} {F : NilpotentLieFiltration L s}
    {G : Subgroup (Orbit F.realification)} {e : Basis ι ℚ L}
    (h : Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Y) (Quality F e N Y) P T 1 Y)
    (ht : T' ≤ T) (hy : Y ≤ Z) :
    Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Z) (Quality F e N Z) P T' 1 Z := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,(Nat.mul_le_mul_right _ ht).trans he,S,hS.trans hy,?_,?_⟩
  · intro z hz
    exact ⟨(hs z hz).1.mono hy, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr,hres⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr,hres.mono hy⟩

theorem intrinsic_factor_finite {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      ∀ T : ℕ, (T:ℝ) ≤ Real.exp u →
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      Controlled (progression D.filtration.realification) A.real.group
        (Quality D.filtration D.basis H X)
        (Quality D.filtration D.basis ((P:ℝ)*H) (cap C u))
        (Quality D.filtration D.basis H (cap C u)) P T 1 (cap C u) := by
  obtain ⟨B,w,_,_,h⟩ := intrinsic_factor_uniform hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,hroom⟩ := finite_room s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he T hT L _ _ d D A hD X hX hA
  obtain ⟨hy,hp,hn,hsmall⟩ := hroom u hu P H₀ H hH hl he
  have ht : T ≤ repeatCount R u :=
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _))).trans (Nat.le_add_left _ _)
  exact controlled_weaken (hR (repeatCount R u) (Nat.le_add_right _ _) u hu D A hD X hX hA
    P H hp hn hsmall) ht hy

end Chowla.Transport
end
end

-- Chowla.LocalLift.Section
/-! # Lifting through the actual image of each layer

Each coefficient is lifted by a rational linear map chosen for its
own degree. These maps need not agree on intersections. Requiring a
homomorphic section, or surjectivity onto the entire ambient target,
would be unnecessarily strong.
-/

noncomputable section
noncomputable section

open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def sectionHeight (p : ℝ) : ℝ := (((p+2)^4+3)^7+2)^4

/-- A section on the image with an extension to all coordinates. -/
theorem layer_section (a : Data D B π k p) (hp : 0 ≤ p) (i : Fin (s+1)) :
    ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer (i.val+1)) ∧
      (∀ x ∈ D.filtration.layer (i.val+1), π (S (π x)) = π x) ∧
      ∀ j l, rationalLogHeight (D.basis.repr (S (B.basis j)) l) ≤ sectionHeight p := by
  let U := (D.filtration.layerIdeal (i.val+1)).toLieSubalgebra
  let f := π.toLinearMap.comp U.incl.toLinearMap
  let b : Basis (Fin (finrank ℚ U)) ℚ U := D.layerBasis i
  have hd : (Fintype.card (Fin d) : ℝ) ≤ p := by simpa using a.source.1
  have hm : (Fintype.card (Fin e) : ℝ) ≤ p := by simpa using a.target.1
  have hn : (Fintype.card (Fin (finrank ℚ U)) : ℝ) ≤ p := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis U)).trans hd
  let q := (p+2)^4
  have hq : 0 ≤ q := by unfold q; positivity
  have hpq : p ≤ q := le_power_budget hp (by decide : 1 ≤ 4)
  have hcoord (j l) : rationalLogHeight (B.basis.repr (f (b l)) j) ≤ q :=
    linearMap_coordinate_logHeight D.basis B.basis π.toLinearMap hp hd
      (fun i j => a.height j i) _ (a.source.2.2.2 i l) j
  obtain ⟨σ,hσ,hvals⟩ := exists_bounded_linear_image_section b B.basis f
    (one_le_ceil_exp q) (fun j l => rationalHeightLE_ceil_exp (hcoord j l))
  have hbound : (rationalKernelHeight (Fintype.card (Fin e)) ⌈Real.exp q⌉₊ : ℝ)
      ≤ Real.exp ((q+3)^7) := by
    rw [show q+3 = q+1+2 by ring]
    exact rationalKernelHeight_le_budget _ _ (by positivity)
      ((hm.trans hpq).trans (le_add_of_nonneg_right zero_le_one)) (ceil_exp_le_exp_add_one hq)
  have hr : p ≤ (q+3)^7 := by
    rw [show q+3 = q+1+2 by ring]
    exact (hpq.trans (le_add_of_nonneg_right zero_le_one)).trans
      (le_power_budget (by positivity) (by decide : 1 ≤ 7))
  refine ⟨U.incl.toLinearMap.comp σ,fun y => (σ y).property,?_,?_⟩
  · intro x hx
    exact DFunLike.congr_fun hσ (⟨x,hx⟩ : U)
  · intro j l
    exact linearMap_coordinate_logHeight b D.basis U.incl.toLinearMap (hp.trans hr) (hn.trans hr)
      (fun w z => (a.source.2.2.2 i w z).trans hr) (σ (B.basis j))
      (fun w => rationalLogHeight_le_of_height (hvals w j) hbound) l

def Sections (D : RationalFilteredNilmanifold L s d) (B : RationalFilteredNilmanifold M s e)
    (π : L →ₗ⁅ℚ⁆ M) (S : ℕ → M →ₗ[ℚ] L) (p : ℝ) : Prop :=
  ∀ j,
    (∀ y, S j y ∈ D.filtration.layer j) ∧
    (∀ x ∈ D.filtration.layer j, π (S j (π x)) = π x) ∧
    ∀ i l, rationalLogHeight (D.basis.repr (S j (B.basis i)) l) ≤ p

theorem Data.sections (a : Data D B π k p) (hp : 0 ≤ p) :
    ∃ S : ℕ → M →ₗ[ℚ] L, Sections D B π S (sectionHeight p) := by
  classical
  suffices h : ∀ j, ∃ S : M →ₗ[ℚ] L,
      (∀ y, S y ∈ D.filtration.layer j) ∧
      (∀ x ∈ D.filtration.layer j, π (S (π x)) = π x) ∧
      ∀ i l, rationalLogHeight (D.basis.repr (S (B.basis i)) l) ≤ sectionHeight p by
    choose S hS using h
    exact ⟨S,hS⟩
  intro j
  rcases j with _|j
  · have hzero : D.filtration.layer 0 = D.filtration.layer 1 := by
      have h := D.filtration.antitone (Nat.zero_le 1)
      rw [D.filtration.one_eq_top] at h ⊢
      exact top_unique h
    rw [hzero]
    exact layer_section a hp ⟨0, Nat.succ_pos _⟩
  by_cases hj : j ≤ s
  · exact layer_section a hp ⟨j,Nat.lt_succ_of_le hj⟩
  · refine ⟨0,fun y => Submodule.zero_mem _,?_,?_⟩
    · intro x hx
      have hm := D.filtration.antitone (show s+1 ≤ j+1 by omega) hx
      rw [D.filtration.terminal,Submodule.mem_bot] at hm
      rw [hm]; rfl
    · intro i l
      have hq : 0 ≤ sectionHeight p := by unfold sectionHeight; positivity
      have ht : ((1:ℕ):ℝ) ≤ Real.exp (sectionHeight p) := by
        rw [Nat.cast_one]
        exact Real.one_le_exp_iff.mpr hq
      simpa using rationalLogHeight_le_of_height (rationalHeightLE_zero
        (by decide : 1 ≤ 1)) ht

namespace Sections

open Transport (deg ByDegree Quality mapCap)
variable {S : ℕ → M →ₗ[ℚ] L} {q : ℝ}

theorem real (hs : Sections D B π S q) {j : ℕ}
    {x : ℝ ⊗[ℚ] L} (hx : x ∈ D.filtration.realification.layer j) :
    (S j).baseChange ℝ (realificationLieHom π x) ∈ D.filtration.realification.layer j ∧
      realificationLieHom π ((S j).baseChange ℝ (realificationLieHom π x)) =
        realificationLieHom π x := by
  obtain ⟨hy,hx',_⟩ := hs j
  let U := D.filtration.layer j
  let f := π.toLinearMap
  have hm : (⊤ : Submodule ℚ M) ≤ U.comap (S j) := fun y _ => hy y
  have h₁ := Submodule.baseChange_mono ℝ hm
  rw [Submodule.baseChange_top,realification_comap] at h₁
  refine ⟨h₁ (Submodule.mem_top : realificationLieHom π x ∈ ⊤),?_⟩
  have he : U ≤ LinearMap.ker ((f.comp (S j)).comp f - f) :=
    fun y h => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx' y h))
  have he' := Submodule.baseChange_mono ℝ he
  rw [real_baseChange_ker,LinearMap.baseChange_sub,
    LinearMap.baseChange_comp,LinearMap.baseChange_comp] at he'
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (he' hx))

theorem lift (hs : Sections D B π S q) (a : Data D B π k p)
    {y : Transport.Orbit B.filtration.realification}
    (hy : y ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range) :
    ∃ x, Direct.projectOrbit D.filtration B.filtration π a.layers x = y ∧ ByDegree S y x := by
  rw [projection_range,mem_target] at hy
  let P := fun α (v : ℝ ⊗[ℚ] L) =>
    v = (S (deg α)).baseChange ℝ (coefficients y.log α)
  have haux (α) : ∃ v ∈ D.filtration.realification.layer (deg α),
      realificationLieHom π v = coefficients y.log α ∧ P α v := by
    obtain ⟨x,hx,hx'⟩ := hy α
    obtain ⟨hm,he⟩ := hs.real hx
    exact ⟨_,hm,he.trans hx',by unfold P; rw [hx']⟩
  obtain ⟨x,hx,hx'⟩ := lift_coefficients _ _ _ a.layers y
    (fun α v => realificationLieHom π v = coefficients y.log α → P α v)
    (fun α h => by unfold P; rw [← h,map_zero,map_zero])
    (fun α => by obtain ⟨v,hv,hv',hP⟩ := haux α; exact ⟨v,hv,hv',fun _ => hP⟩)
  refine ⟨x,hx,fun α => hx' α ?_⟩
  rw [← hx,Direct.projectOrbit_log,coefficients_map]
  rfl

theorem lift_pair (hs : Sections D B π S q) (a : Data D B π k p)
    {N : ℝ} (hN : 0 ≤ N) {A : ℕ}
    {u v : Transport.Orbit B.filtration.realification}
    (hu : u ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (hv : v ∈ (Direct.projectOrbit D.filtration B.filtration π a.layers).range)
    (h : Quality B.filtration B.basis N A u v) :
    ∃ x y, Direct.projectOrbit D.filtration B.filtration π a.layers x = u ∧
      Direct.projectOrbit D.filtration B.filtration π a.layers y = v ∧
      Quality D.filtration D.basis N (mapCap s e d ⌈Real.exp q⌉₊ A) x y := by
  obtain ⟨x,hx,hx'⟩ := hs.lift a hu
  obtain ⟨y,hy,hy'⟩ := hs.lift a hv
  refine ⟨x,y,hx,hy,?_⟩
  simpa only [Fintype.card_fin] using h.by_degree (f := D.basis) hN S
    (fun j _ i l => rationalHeightLE_ceil_exp ((hs j).2.2 i l)) hx' hy'

end Sections

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.ProjectionBounds
/-! # Bounds on the two corrections to a local factorization

We lift each discrepancy into the subgroup using a section for each
degree. Only the actual images of the layers are used. The factors
do not have to lie in any chosen coordinate complement.
-/

noncomputable section
noncomputable section

open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift
open Direct (projectOrbit)
open Transport (Quality ByDegree cap cap_upper)

def power (C : ℕ) (u : ℝ) := (u+C)^C

lemma power_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) : u ≤ power C u := by
  have ht : (2:ℝ) ≤ C := by exact_mod_cast hC
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+C) (by omega : C ≠ 0))

lemma cap_ge {C : ℕ} (hC : 2 ≤ C) {u : ℝ} (hu : 0 ≤ u) {X : ℕ}
    (hx : (X:ℝ) ≤ Real.exp u) : X ≤ cap C u :=
  Nat.cast_le.mp (hx.trans ((Real.exp_le_exp.mpr (power_ge hC hu)).trans (Nat.le_ceil _)))

def mapExponent (s : ℕ) : ℕ := Classical.choose (Quality.by_degree_uniform.{0,0,0,0} s)
def productExponent (s : ℕ) : ℕ := Classical.choose (Quality.product_uniform.{0} s)

lemma mapExponent_two (s : ℕ) : 2 ≤ mapExponent s :=
  (Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).1

lemma productExponent_two (s : ℕ) : 2 ≤ productExponent s :=
  (Classical.choose_spec (Quality.product_uniform.{0} s)).1

def mapHeight (s : ℕ) (u : ℝ) := power (mapExponent s) u + 1

lemma mapHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ mapHeight s u :=
  (power_ge (mapExponent_two s) hu).trans (le_add_of_nonneg_right zero_le_one)

lemma sectionHeight_ge {u : ℝ} (hu : 0 ≤ u) : u ≤ sectionHeight u := by
  have h := le_power_budget hu (by decide : 1 ≤ 4)
  have h' := le_power_budget (by positivity : 0 ≤ (u+2)^4+1) (by decide : 1 ≤ 7)
  rw [show (u+2)^4+1+2=(u+2)^4+3 by ring] at h'
  exact ((h.trans (le_add_of_nonneg_right zero_le_one)).trans h').trans
    (le_power_budget (by positivity) (by decide : 1 ≤ 4))

def liftHeight (s : ℕ) (u : ℝ) := mapHeight s (sectionHeight u)
def pushedHeight (s : ℕ) (u : ℝ) := mapHeight s (liftHeight s u)
def adjustHeight (s : ℕ) (u : ℝ) := power (productExponent s) (pushedHeight s u) + 1

lemma liftHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ liftHeight s u :=
  (sectionHeight_ge hu).trans (mapHeight_ge s (hu.trans (sectionHeight_ge hu)))

lemma pushedHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ pushedHeight s u :=
  (liftHeight_ge s hu).trans (mapHeight_ge s (hu.trans (liftHeight_ge s hu)))

lemma adjustHeight_ge {u : ℝ} (s : ℕ) (hu : 0 ≤ u) : u ≤ adjustHeight s u :=
  ((pushedHeight_ge s hu).trans (power_ge (productExponent_two s)
    (hu.trans (pushedHeight_ge s hu)))).trans (le_add_of_nonneg_right zero_le_one)

variable {L M V : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing V] [LieAlgebra ℚ V]
  {s d e n k X Y : ℕ} {u N : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {E : RationalFilteredNilmanifold V s n} {π : L →ₗ⁅ℚ⁆ M} {ι : V →ₗ⁅ℚ⁆ L}

theorem quality_project (hD : D.GeometryComplexityLE u) (hB : B.GeometryComplexityLE u)
    (he : ∀ i j, rationalLogHeight (B.basis.repr (π (D.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ D.filtration.layer j, π x ∈ B.filtration.layer j)
    (hN : 0 ≤ N) (hx : (X:ℝ) ≤ Real.exp u)
    {a r} (h : Quality D.filtration D.basis N X a r) :
    let f := projectOrbit D.filtration B.filtration π hf
    Quality B.filtration B.basis N (cap (mapExponent s) u) (f a) (f r) := by
  have hu := (Nat.cast_nonneg d).trans hD.1
  refine (Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).2
    (F := D.filtration) (B := B.filtration) (e := D.basis) (f := B.basis) hN hu (by rw [Fintype.card_fin]; exact hD.1)
    (by rw [Fintype.card_fin]; exact hB.1) hx h (fun _ => π.toLinearMap)
    (fun _ _ => he) ?_ ?_
  all_goals
    intro α
    rw [Direct.projectOrbit_log,coefficients_map]
    rfl

theorem Data.quality_lift (A : Data D B π k u)
    (hN : 0 ≤ N) (hx : (X:ℝ) ≤ Real.exp u)
    {x y} (ha : x ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (hb : y ∈ (projectOrbit D.filtration B.filtration π A.layers).range)
    (h : Quality B.filtration B.basis N X x y) :
    ∃ a r, projectOrbit D.filtration B.filtration π A.layers a = x ∧
      projectOrbit D.filtration B.filtration π A.layers r = y ∧
      Quality D.filtration D.basis N (cap (mapExponent s) (sectionHeight u)) a r := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have he := sectionHeight_ge hu
  obtain ⟨S,hS⟩ := A.sections hu
  obtain ⟨a,h₁,h₁'⟩ := hS.lift A ha
  obtain ⟨r,h₂,h₂'⟩ := hS.lift A hb
  refine ⟨a,r,h₁,h₂,(Classical.choose_spec (Quality.by_degree_uniform.{0,0,0,0} s)).2
    (F := B.filtration) (B := D.filtration) (e := B.basis) (f := D.basis)
    hN (hu.trans he) (by rw [Fintype.card_fin]; exact A.target.1.trans he)
    (by rw [Fintype.card_fin]; exact A.source.1.trans he)
    (hx.trans (Real.exp_le_exp.mpr he)) h S (fun j _ => (hS j).2.2) h₁' h₂'⟩

theorem quality_combine (hD : D.GeometryComplexityLE u) (hN : 0 < N)
    (hx : (X:ℝ) ≤ Real.exp u)
    {a r x y} (h : Quality D.filtration D.basis N X a r)
    (h' : Quality D.filtration D.basis N X x y) :
    Quality D.filtration D.basis N (cap (productExponent s) u) (a*x) (y⁻¹*r) := by
  obtain ⟨hs,q,hq,hq',hr⟩ := h'
  exact (Classical.choose_spec (Quality.product_uniform.{0} s)).2 D hN hD hx
    ⟨h.1,q,hq,hq',hr.inv⟩ ⟨hs,h.2⟩

theorem Data.adjusts (A : Data D B π (k+1) u) (A' : Data E B (π.comp ι) k u)
    (he : ∀ i j, rationalLogHeight (D.basis.repr (ι (E.basis i)) j) ≤ u)
    (hf : ∀ j, ∀ x ∈ E.filtration.layer j, ι x ∈ D.filtration.layer j)
    (hN : 0 < N) (hx : (X:ℝ) ≤ Real.exp u) (hy : (Y:ℝ) ≤ Real.exp u) :
    Adjusts (projectOrbit D.filtration B.filtration π A.layers)
      (projectOrbit E.filtration D.filtration ι hf)
      (Quality D.filtration D.basis N X) (Quality B.filtration B.basis N Y)
      (Quality D.filtration D.basis N (cap (productExponent s) (pushedHeight s u))) := by
  have hu := (Nat.cast_nonneg d).trans A.source.1
  have hl := liftHeight_ge s hu
  have hm := mapHeight_ge s (hu.trans hl)
  have hcomp := projection_comp E.filtration D.filtration B.filtration ι π hf
    A.layers A'.layers (fun _ => rfl)
  intro a r har x hx₀ y hy₀ hxy
  rw [hcomp] at hx₀ hy₀
  obtain ⟨b,c,hb,hc,hbc⟩ := A'.quality_lift hN.le hy hx₀ hy₀ hxy
  have h₁ := quality_project (A'.source.mono _ hl) (A.source.mono _ hl)
    (fun i j => (he i j).trans hl) hf hN.le
    (cap_upper (mapExponent s) (hu.trans (sectionHeight_ge hu))) hbc
  refine ⟨b,c,(DFunLike.congr_fun hcomp b).trans hb,(DFunLike.congr_fun hcomp c).trans hc,?_⟩
  exact quality_combine (A.source.mono _ (hl.trans hm)) hN
    (cap_upper (mapExponent s) (hu.trans hl))
    (har.mono (cap_ge (mapExponent_two s) (hu.trans hl)
      (hx.trans (Real.exp_le_exp.mpr hl)))) h₁

end Chowla.LocalLift
end
end

-- Chowla.LocalLift.Projected
/-! # Finite transport on the projection of a restricted orbit

The actual image of the new source is used in the transport theorem.
No ambient quotient or change of the original target is required.
-/

noncomputable section
noncomputable section

open OAI.Erdos3
namespace Chowla.LocalLift

open Transport (intrinsic_factor_finite intrinsic_image_spanned Controlled progression Quality cap)
open Direct (projectOrbit)
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k X P H₀ H t : ℕ} {u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

def moveExponent (hs : 1 ≤ s) : ℕ := Classical.choose (intrinsic_factor_finite.{0} hs)

theorem moveExponent_two (hs : 1 ≤ s) : 2 ≤ moveExponent hs :=
  (Classical.choose_spec (intrinsic_factor_finite.{0} hs)).1

theorem Data.controlled (hs : 1 ≤ s) (A : Data D B π k u)
    (hH : H₀ ≤ H) (hlog : (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P)
    (hroom : Real.exp (power (moveExponent hs) u) ≤ H₀)
    (ht : (t:ℝ) ≤ Real.exp u) (hX : (X:ℝ) ≤ Real.exp u) :
    Controlled (progression B.filtration.realification)
      (projectOrbit D.filtration B.filtration π A.layers).range
      (Quality B.filtration B.basis H X)
      (Quality B.filtration B.basis ((P:ℝ)*H) (cap (moveExponent hs) u))
      (Quality B.filtration B.basis H (cap (moveExponent hs) u))
      P t 1 (cap (moveExponent hs) u) := by
  rw [projection_range]
  have hu := (Nat.cast_nonneg d).trans A.source.1
  exact (Classical.choose_spec (intrinsic_factor_finite.{0} hs)).2 u hu P H₀ H hH hlog
    hroom t ht B _ A.target X hX (intrinsic_image_spanned D A.source π.toLinearMap
      (fun i j => A.height j i))

end Chowla.LocalLift
end
end
