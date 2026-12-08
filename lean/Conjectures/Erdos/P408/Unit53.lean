import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit36
import Conjectures.Erdos.P408.Unit37
import Conjectures.Erdos.P408.Unit38
import Conjectures.Erdos.P408.Unit39
import Conjectures.Erdos.P408.Unit40
import Conjectures.Erdos.P408.Unit41
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit49
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit52
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.DiophantineApproximation.Basic

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
section Defs
variable (q x: ℝ) (d: Data K) (Y d₀ u v r: ℝ) (B N: ℕ)
variable {x d Y d₀ u v r B} in
def rawWeight (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℝ :=
  ∏ i, if (c.2.2.2.1 i).2 then
    (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (s.2.2.1 xp : ℝ) else 0) /
      primeMass x d (c.2.2.2.1 i).1
  else primeWeight q x d N (c.2.2.2.1 i).1
variable {x d Y d₀ u v r B} in
def RawDet (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): Prop :=
  edgeDet s c = (edgePad s c : ℤ) *
    (((∏ i, edgeSrc s c i (Fin.last _) : ℕ) : ℤ) - ((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℤ))
open scoped Classical in
variable {x d Y d₀ u v r B} in
def rawAmp (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℝ :=
  if EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c then
    (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c
  else 0
def rawChoices (S I: Finset (Fin K)): Finset (EdgeChoice x d Y d₀ u v r) :=
  (edgeChoices x d Y d₀ u v r).filter fun c =>
    c.2.1 = S ∧ univ.filter (fun i => (c.2.2.2.1 i).2 = true) = I
def labChoices (I: Finset (Fin K)): Finset (Fin K → ℕ × Bool) :=
  (Fintype.piFinset fun i => band x (d.a i) ×ˢ (univ : Finset Bool)).filter fun lab =>
    univ.filter (fun i => (lab i).2 = true) = I
end Defs
def freshOf (I: Finset (Fin K)) (lab: Fin K → ℕ × Bool): Fin K → ℕ :=
  fun i => if i ∈ I then 1 else (lab i).1
def selOf (I: Finset (Fin K)) (i: Fin K) (lab: Fin K → ℕ × Bool): Fin K → ℕ :=
  fun j => if j ∈ I.erase i then (lab j).1 else 1
def omitOf {M: ℕ} (σ: Fin K → Equiv.Perm (Fin (M + 1))): Fin K → Fin (M + 1) :=
  fun i => σ i (Fin.last M)
section Facts
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (x d) in
def memAt (S: Particle x d → ℕ) (y: ℕ × ℕ): ℕ :=
  ∑ xp : Particle x d, if xp.1 = y then S xp else 0
theorem memAt_eq (S: Particle x d → ℕ) (y: ℕ × ℕ) :
    memAt x d S y = if h : y ∈ particles x d then S ⟨y, h⟩ else 0 := by
  unfold memAt
  split_ifs with h
  · refine (Fintype.sum_eq_single (f := fun xp : Particle x d => if xp.1 = y then S xp else 0)
      (⟨y, h⟩ : Particle x d) fun xp hne => ite_eq_right_iff.2 fun hxy =>
        absurd (Subtype.ext hxy) hne).trans ?_
    simp
  · exact sum_eq_zero fun xp _ => ite_eq_right_iff.2 fun hxy => absurd (hxy ▸ xp.2) h
theorem sum_ite_eq_memAt (S: Particle x d → ℕ) (y: ℕ × ℕ) :
    (∑ xp : Particle x d, if xp.1 = y then (S xp : ℝ) else 0) = memAt x d S y := by
  unfold memAt
  push_cast
  rfl
variable (x d) in
def rawMult (S: Particle x d → ℕ) (p: ℕ): ℝ :=
  ∑ xp : Particle x d, if xp.1.1 = p then (S xp : ℝ) else 0
theorem rawMult_nonneg (S: Particle x d → ℕ) (p: ℕ): 0 ≤ rawMult x d S p :=
  sum_nonneg fun xp _ => by split_ifs <;> positivity
theorem sum_rawMult_le (S: Particle x d → ℕ) (T: Finset ℕ) :
    ∑ p ∈ T, rawMult x d S p ≤ memSize S := by
  classical
  unfold rawMult memSize
  rw [sum_comm, Nat.cast_sum]
  refine sum_le_sum fun xp _ => ?_
  rw [sum_ite_eq]
  split_ifs
  exacts [le_rfl, by positivity]
theorem memAt_le_rawMult (S: Particle x d → ℕ) (y: ℕ × ℕ) :
    (memAt x d S y : ℝ) ≤ rawMult x d S y.1 := by
  rw [← sum_ite_eq_memAt]
  refine sum_le_sum fun xp _ => ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact absurd (congrArg Prod.fst h₁) h₂
  · positivity
  · exact le_rfl
theorem edgePad_eq_omitProd (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    edgePad s c = omitProd s.2.1.1 (omitOf c.1) := by
  unfold edgePad omitProd omitOf
  refine prod_congr rfl fun i _ => ?_
  have hD : 0 < ∏ h, s.2.1.1 i h :=
    prod_pos fun h _ => (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i h)).pos
  have h₁ := Fin.prod_univ_castSucc (fun h => edgeSrc s c i h)
  rw [show ∏ h, edgeSrc s c i h = ∏ h, s.2.1.1 i h from
    Equiv.prod_comp (c.1 i) (fun h => s.2.1.1 i h)] at h₁
  have h₂ := prod_erase_mul univ (fun h => s.2.1.1 i h) (mem_univ (c.1 i (Fin.last _)))
  have hl : 0 < s.2.1.1 i (c.1 i (Fin.last _)) :=
    (TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i _)).pos
  refine Nat.eq_of_mul_eq_mul_right hl ?_
  exact h₁.symm.trans h₂.symm
theorem prod_edgeSrc_last (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    ∏ i, edgeSrc s c i (Fin.last _) = ∏ i, s.2.1.1 i (omitOf c.1 i) := rfl
theorem prod_lab_eq {I: Finset (Fin K)} {i: Fin K} (hi: i ∈ I) (lab: Fin K → ℕ × Bool) :
    ∏ j, (lab j).1 = (lab i).1 * (∏ j, selOf I i lab j) * ∏ j, freshOf I lab j := by
  calc ∏ j, (lab j).1 = ∏ j, ((if j = i then (lab j).1 else 1) * selOf I i lab j *
        freshOf I lab j) := by
        refine prod_congr rfl fun j _ => ?_
        simp only [selOf, freshOf, mem_erase]
        by_cases hj : j = i
        · subst hj
          simp [hi]
        · by_cases hjI : j ∈ I <;> simp [hj, hjI]
    _ = _ := by
        rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq']
        simp
end Facts
theorem card_perm_apply_eq {α: Type*} [Fintype α] [DecidableEq α] (a b: α) :
    (univ.filter fun τ : Equiv.Perm α => τ a = b).card * Fintype.card α =
      (Fintype.card α).factorial := by
  have hfib : ∀ c, (univ.filter fun τ : Equiv.Perm α => τ a = c).card =
      (univ.filter fun τ : Equiv.Perm α => τ a = a).card := by
    intro c
    refine card_nbij' (fun τ => Equiv.swap a c * τ) (fun τ => Equiv.swap a c * τ) ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hτ ⊢
      simp [Equiv.Perm.mul_apply, hτ]
    · intro τ hτ
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hτ ⊢
      simp [Equiv.Perm.mul_apply, hτ]
    · intro τ _
      simp [← mul_assoc]
    · intro τ _
      simp [← mul_assoc]
  have hsum := card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm α => τ a)
    (s := univ) (t := univ) (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_perm] at hsum
  rw [hsum, hfib b]
  simp only [hfib, sum_const, card_univ, smul_eq_mul, mul_comm]
theorem card_omitOf_eq {M: ℕ} (o: Fin K → Fin (M + 1)) :
    ((univ.filter fun σ : Fin K → Equiv.Perm (Fin (M + 1)) => omitOf σ = o).card : ℝ) =
      ((M + 1).factorial / (M + 1) : ℝ) ^ K := by
  have hset : (univ.filter fun σ : Fin K → Equiv.Perm (Fin (M + 1)) => omitOf σ = o) =
      Fintype.piFinset fun i => univ.filter fun τ : Equiv.Perm (Fin (M + 1)) =>
        τ (Fin.last M) = o i := by
    ext σ
    simp [omitOf, funext_iff]
  have hcard : ∀ i, ((univ.filter fun τ : Equiv.Perm (Fin (M + 1)) =>
      τ (Fin.last M) = o i).card : ℝ) = (M + 1).factorial / (M + 1) := by
    intro i
    have h := card_perm_apply_eq (Fin.last M) (o i)
    rw [Fintype.card_fin] at h
    rw [eq_div_iff (by positivity)]
    exact_mod_cast h
  rw [hset, Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun i _ => hcard i, prod_const,
    card_univ, Fintype.card_fin]
section Choices
variable {x: ℝ} {d: Data K} {Y d₀ u v r: ℝ}
theorem sum_rawChoices (S I: Finset (Fin K)) (F: EdgeChoice x d Y d₀ u v r → ℝ) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S I, F c =
      ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I, ∑ σ', F (σ, S, z', lab, σ') := by
  rw [show (∑ σ, ∑ z', ∑ lab ∈ labChoices x d I, ∑ σ', F (σ, S, z', lab, σ')) =
      ∑ t ∈ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
        ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ
          (labChoices x d I ×ˢ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))))),
        F (t.1, S, t.2.1, t.2.2.1, t.2.2.2) by simp only [sum_product]]
  refine sum_nbij' (fun c => (c.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2))
    (fun t => (t.1, S, t.2.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [rawChoices, edgeChoices, mem_filter, mem_product, mem_univ, true_and,
      and_true] at hc
    simp only [labChoices, mem_filter, mem_product, mem_univ, true_and, and_true]
    exact ⟨hc.1, hc.2.2⟩
  · intro t ht
    simp only [labChoices, mem_filter, mem_product, mem_univ, true_and, and_true] at ht
    simp only [rawChoices, edgeChoices, mem_filter, mem_product, mem_univ, true_and,
      and_true]
    exact ⟨ht.1, ht.2⟩
  · intro c hc
    rw [← (mem_filter.1 hc).2.1]
  · intro t _
    rfl
  · intro c hc
    rw [← (mem_filter.1 hc).2.1]
theorem mem_band_lab {c: EdgeChoice x d Y d₀ u v r} (hc: c ∈ edgeChoices x d Y d₀ u v r)
    (i : Fin K) : (c.2.2.2.1 i).1 ∈ band x (d.a i) := by
  simp only [edgeChoices, mem_product, Fintype.mem_piFinset, mem_univ, true_and,
    and_true] at hc
  exact hc i
theorem mem_band_of_mem_labChoices {I: Finset (Fin K)} {lab: Fin K → ℕ × Bool}
    (hlab : lab ∈ labChoices x d I) (i : Fin K) : (lab i).1 ∈ band x (d.a i) :=
  (mem_product.1 (Fintype.mem_piFinset.1 (mem_filter.1 hlab).1 i)).1
theorem flag_iff_of_mem_labChoices {I: Finset (Fin K)} {lab: Fin K → ℕ × Bool}
    (hlab : lab ∈ labChoices x d I) (i : Fin K) : (lab i).2 = true ↔ i ∈ I := by
  rw [← (mem_filter.1 hlab).2, mem_filter]
  simp
end Choices
section Damping
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B: ℕ}
def dampConst (q: ℝ): ℝ := 1 / (1 - pendingWeight q) ^ 2
theorem pendingWeight_pos (hq: 0 < q): 0 < pendingWeight q := Real.rpow_pos_of_pos hq _
theorem pendingWeight_lt_one (hq: 0 < q) (hq₁: q < 1): pendingWeight q < 1 :=
  Real.rpow_lt_one hq.le hq₁ (by norm_num)
theorem one_le_dampConst (hq: 0 < q) (hq₁: q < 1): 1 ≤ dampConst q := by
  have h₀ := pendingWeight_pos hq
  have h₁ := pendingWeight_lt_one hq hq₁
  unfold dampConst
  rw [le_div_iff₀ (by nlinarith), one_mul]
  nlinarith
theorem mul_pow_le_dampConst (hq: 0 < q) (hq₁: q < 1) (n: ℕ) :
    (n : ℝ) * pendingWeight q ^ (n - 1) ≤ dampConst q := by
  have h₀ := pendingWeight_pos hq
  have h₁ := pendingWeight_lt_one hq hq₁
  rcases n with _ | n
  · simp only [Nat.cast_zero, zero_mul]
    exact zero_le_one.trans (one_le_dampConst hq hq₁)
  · have hsum := hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖pendingWeight q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos h₀])
    have hle := le_hasSum hsum (n + 1) fun j _ => by positivity
    simp only [Nat.add_sub_cancel]
    unfold dampConst
    rw [pow_succ, ← mul_assoc, div_eq_mul_one_div] at hle
    exact le_of_mul_le_mul_right (by rwa [mul_comm (pendingWeight q)] at hle) h₀
theorem sub_one_le_edgeMem (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (xp : Particle x d) :
    s.2.2.1 xp - 1 ≤ edgeMem s c xp := by
  classical
  have hP : (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ 1 :=
    card_le_one.2 fun i hi j hj => by
      by_contra hij
      have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm)
      change (c.2.2.2.1 i).1 = (c.2.2.2.1 j).1 at hij'
      exact disjoint_left.1 (hdisj i j hij) (mem_band_lab hc i) (hij' ▸ mem_band_lab hc j)
  unfold edgeMem
  omega
theorem pow_hits_mul_prod_le (hq: 0 < q) (hq₁: q < 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (J : Finset (Fin K)) :
    pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
        ∏ i ∈ J, (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) ≤ dampConst q ^ J.card := by
  classical
  set S := s.2.2.1 with hS
  set S' := edgeMem s c with hS'
  set y : Fin K → ℕ × ℕ := fun i => edgePromoted c i with hy
  have h₀ := pendingWeight_pos hq
  have h₁ := pendingWeight_lt_one hq hq₁
  have hmem : ∀ i, memAt x d S (y i) - 1 ≤ memAt x d S' (y i) := by
    intro i
    rw [memAt_eq, memAt_eq]
    split_ifs
    · exact sub_one_le_edgeMem hdisj hc _
    · exact Nat.zero_le _
  have hcard : ∀ xp : Particle x d, (J.filter fun i => y i = xp.1).card ≤ 1 := fun xp =>
    card_le_one.2 fun i hi j hj => by
      by_contra hij
      have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
      change (c.2.2.2.1 i).1 = (c.2.2.2.1 j).1 at hij'
      exact disjoint_left.1 (hdisj i j hij) (mem_band_lab hc i) (hij' ▸ mem_band_lab hc j)
  have hhits : ∑ i ∈ J, memAt x d S' (y i) ≤ pendingHits x d c.2.2.1.1 S' := by
    unfold memAt pendingHits
    rw [sum_comm]
    refine sum_le_sum fun xp _ => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos (J.filter fun i => xp.1 = y i).card with h0 | hpos
    · rw [h0, zero_mul]
      exact Nat.zero_le _
    · obtain ⟨i, hi⟩ := card_pos.1 hpos
      have hxi := (mem_filter.1 hi).2
      have hline : lineOf xp.1.1 c.2.2.1.1 = xp.1.2 := by rw [hxi]; rfl
      rw [ite_eq_left_iff.2 (fun h => absurd hline h)]
      have : (J.filter fun i => xp.1 = y i).card ≤ 1 := by
        simpa only [eq_comm] using hcard xp
      calc (J.filter fun i => xp.1 = y i).card * S' xp ≤ 1 * S' xp :=
            Nat.mul_le_mul_right _ this
        _ = S' xp := one_mul _
  have hexp : ∑ i ∈ J, (memAt x d S (y i) - 1) ≤ pendingHits x d c.2.2.1.1 S' :=
    (sum_le_sum fun i _ => hmem i).trans hhits
  calc pendingWeight q ^ pendingHits x d c.2.2.1.1 S' * ∏ i ∈ J, (memAt x d S (y i) : ℝ)
      ≤ pendingWeight q ^ (∑ i ∈ J, (memAt x d S (y i) - 1)) *
          ∏ i ∈ J, (memAt x d S (y i) : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h₀.le h₁.le hexp)
          (prod_nonneg fun _ _ => by positivity)
    _ = ∏ i ∈ J, ((memAt x d S (y i) : ℝ) * pendingWeight q ^ (memAt x d S (y i) - 1)) := by
        rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => mul_comm _ _
    _ ≤ ∏ _i ∈ J, dampConst q :=
        prod_le_prod₀ (fun i _ => by positivity) fun i _ => mul_pow_le_dampConst hq hq₁ _
    _ = dampConst q ^ J.card := prod_const _
end Damping
section Measure
variable {q x: ℝ} {d: Data K} {N: ℕ}
theorem primeMass_eq_of_mem_band
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j))) {i : Fin K} {p : ℕ}
    (hp : p ∈ band x (d.a i)) : primeMass x d p = harmonicMass (band x (d.a i)) := by
  unfold primeMass
  rw [Fintype.sum_eq_single i fun j hji =>
    ite_eq_right_iff.2 fun hpj => absurd hp (disjoint_left.1 (hdisj j i hji) hpj)]
  exact ite_eq_left hp
theorem primeWeight_nonneg_of (hV: ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (p : ℕ) :
    0 ≤ primeWeight q x d N p := by
  have hV0 : 0 ≤ primeMass x d p :=
    sum_nonneg fun i _ => by split_ifs; linarith [hV i]; exact le_rfl
  unfold primeWeight
  by_cases hp : p ∈ bandPrimes x d
  · have := hb p hp
    exact one_div_nonneg.2 (mul_nonneg (mul_nonneg hV0 (by positivity)) (by linarith))
  · have h0 : primeMass x d p = 0 :=
      sum_eq_zero fun i _ => ite_eq_right fun hpi => hp (mem_biUnion.2 ⟨i, mem_univ i, hpi⟩)
    rw [h0]
    simp
theorem primeWeight_le_two
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {i : Fin K} {p : ℕ}
    (hp : p ∈ band x (d.a i)) :
    0 < primeWeight q x d N p ∧
      primeWeight q x d N p ≤ 2 * (1 / (p * harmonicMass (band x (d.a i)))) := by
  have hVi := hV i
  have hb₁ := hb p (mem_biUnion.2 ⟨i, mem_univ i, hp⟩)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (TypeII.band_prime hp).pos
  unfold primeWeight
  rw [primeMass_eq_of_mem_band hdisj hp]
  refine ⟨one_div_pos.2 (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)), ?_⟩
  rw [show 2 * (1 / (p * harmonicMass (band x (d.a i)))) =
    1 / (harmonicMass (band x (d.a i)) * p * (1 / 2)) by field_simp]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : (p : ℝ) * (1 / 2) ≤ ((p : ℝ) + 1) * baseline q N p := by nlinarith
  calc harmonicMass (band x (d.a i)) * p * (1 / 2)
      = harmonicMass (band x (d.a i)) * ((p : ℝ) * (1 / 2)) := by ring
    _ ≤ harmonicMass (band x (d.a i)) * (((p : ℝ) + 1) * baseline q N p) :=
        mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring
theorem sum_primeWeight_band_le_two
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (i : Fin K) :
    ∑ p ∈ band x (d.a i), primeWeight q x d N p ≤ 2 := by
  have hVi : 0 < harmonicMass (band x (d.a i)) := by linarith [hV i]
  calc ∑ p ∈ band x (d.a i), primeWeight q x d N p
      ≤ ∑ p ∈ band x (d.a i), 2 * (1 / (p * harmonicMass (band x (d.a i)))) :=
        sum_le_sum fun p hp => (primeWeight_le_two hdisj hV hb hp).2
    _ = 2 / harmonicMass (band x (d.a i)) * harmonicMass (band x (d.a i)) := by
        nth_rewrite 3 [harmonicMass]
        rw [mul_sum]
        refine sum_congr rfl fun p _ => ?_
        field_simp
    _ = 2 := by field_simp
theorem sum_freshDraws_le
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (I : Finset (Fin K)) :
    ∑ T ∈ freshDraws x d I, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) ≤ 2 ^ K := by
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  calc ∑ T ∈ freshDraws x d I, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
      = ∑ T ∈ freshDraws x d I, ∏ i, if i ∈ I then 1 else primeWeight q x d N (T i) := by
        refine sum_congr rfl fun T _ => ?_
        rw [prod_filter]
        exact prod_congr rfl fun i _ => by split_ifs <;> rfl
    _ = ∏ i, ∑ t ∈ (if i ∈ I then {1} else band x (d.a i)),
          if i ∈ I then 1 else primeWeight q x d N t := by
        rw [freshDraws, prod_univ_sum]
    _ ≤ ∏ _i : Fin K, (2 : ℝ) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun t _ => ?_) fun i _ => ?_
        · split_ifs
          exacts [zero_le_one, hν _]
        split_ifs with hi
        · simp
        · exact sum_primeWeight_band_le_two hdisj hV hb i
    _ = 2 ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
open scoped Classical in
theorem sum_bad_le (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) {d₀ rr : ℝ} {J : ℕ} {p : Lists K J}
    (hgood : GoodSecond x d d₀ rr p) {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
        ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) ≤
      2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4) := by
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  calc ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
        ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
      ≤ ∑ T ∈ (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T),
          2 ^ K * freshWeight x d I T := by
        refine sum_le_sum fun T hT => ?_
        have hT' := Fintype.mem_piFinset.1 (mem_filter.1 hT).1
        unfold freshWeight
        calc ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
            ≤ ∏ i ∈ univ.filter (· ∉ I), 2 * (1 / ((T i : ℝ) * harmonicMass (band x (d.a i)))) :=
              prod_le_prod₀ (fun i _ => hν _) fun i hi => by
                have hTi := hT' i
                rw [ite_eq_right (mem_filter.1 hi).2] at hTi
                exact (primeWeight_le_two hdisj hV hb hTi).2
          _ = 2 ^ (univ.filter (· ∉ I)).card *
                ∏ i ∈ univ.filter (· ∉ I), 1 / ((T i : ℝ) * harmonicMass (band x (d.a i))) := by
              rw [prod_mul_distrib, prod_const]
          _ ≤ 2 ^ K *
                ∏ i ∈ univ.filter (· ∉ I), 1 / ((T i : ℝ) * harmonicMass (band x (d.a i))) := by
              refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
                (prod_nonneg fun i _ => one_div_nonneg.2 (mul_nonneg (by positivity)
                  (by linarith [hV i])))
              exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin])
    _ = 2 ^ K * ∑ T ∈ (freshDraws x d I).filter
          (fun T => ¬ Separated x d d₀ I (I.max' hI) rr p T), freshWeight x d I T := by
        rw [mul_sum]
    _ ≤ 2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4) :=
        mul_le_mul_of_nonneg_left (hgood I hI) (by positivity)
end Measure
theorem sum_labChoices_le {x: ℝ} {d: Data K} (I: Finset (Fin K)) (E: Finset (Fin K → ℕ))
    {ω : ℕ × Bool → ℝ} (hω : ∀ l, 0 ≤ ω l) {Bm : ℝ}
    (hB : ∀ i ∈ I, ∑ p ∈ band x (d.a i), ω (p, true) ≤ Bm) :
    ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E), ∏ i, ω (lab i) ≤
      Bm ^ I.card * ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), ω (T i, false) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := freshOf I) (t := E) (fun lab hlab => (mem_filter.1 hlab).2),
    mul_sum]
  refine sum_le_sum fun T _ => ?_
  set g : Fin K → ℕ × Bool → ℝ := fun i l =>
    if i ∈ I then (if l.2 then ω l else 0) else (if l = (T i, false) then ω l else 0) with hg
  have hg0 : ∀ i l, 0 ≤ g i l := fun i l => by
    simp only [hg]
    split_ifs <;> first | exact hω _ | exact le_rfl
  calc ∑ lab ∈ ((labChoices x d I).filter fun lab => freshOf I lab ∈ E).filter
        (fun lab => freshOf I lab = T), ∏ i, ω (lab i)
      = ∑ lab ∈ ((labChoices x d I).filter fun lab => freshOf I lab ∈ E).filter
          (fun lab => freshOf I lab = T), ∏ i, g i (lab i) := by
        refine sum_congr rfl fun lab hlab => prod_congr rfl fun i _ => ?_
        obtain ⟨⟨hlab, -⟩, hT⟩ := mem_filter.1 hlab |>.imp_left mem_filter.1
        have hf := flag_iff_of_mem_labChoices hlab i
        simp only [hg]
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi, ite_eq_left (hf.2 hi)]
        · rw [ite_eq_right hi]
          have hl : lab i = (T i, false) := by
            refine Prod.ext ?_ ?_
            · rw [← hT]
              simp [freshOf, hi]
            · simpa [hi] using hf
          rw [ite_eq_left hl]
    _ ≤ ∑ lab ∈ Fintype.piFinset (fun i => band x (d.a i) ×ˢ (univ : Finset Bool)),
          ∏ i, g i (lab i) :=
        sum_le_sum_of_subset_of_nonneg (fun lab hlab =>
          (mem_filter.1 (mem_filter.1 (mem_filter.1 hlab).1).1).1)
          fun lab _ _ => prod_nonneg fun i _ => hg0 i _
    _ = ∏ i, ∑ l ∈ band x (d.a i) ×ˢ (univ : Finset Bool), g i l := (prod_univ_sum _ _).symm
    _ ≤ ∏ i, if i ∈ I then Bm else ω (T i, false) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun l _ => hg0 i l) fun i _ => ?_
        by_cases hi : i ∈ I
        · rw [ite_eq_left hi]
          simp only [hg, ite_eq_left hi, sum_product, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, add_zero]
          exact hB i hi
        · rw [ite_eq_right hi]
          simp only [hg, ite_eq_right hi]
          rw [sum_ite_eq']
          split_ifs
          exacts [le_rfl, hω _]
    _ = Bm ^ I.card * ∏ i ∈ univ.filter (· ∉ I), ω (T i, false) := by
        rw [prod_ite, prod_const, filter_mem_eq_inter, univ_inter]
section Crude
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (q x d N) in
def labWeight (S: Particle x d → ℕ) (l: ℕ × Bool): ℝ :=
  if l.2 then 2 * rawMult x d S l.1 else primeWeight q x d N l.1
theorem labWeight_nonneg (hν: ∀ p, 0 ≤ primeWeight q x d N p) (S: Particle x d → ℕ)
    (l : ℕ × Bool) : 0 ≤ labWeight q x d N S l := by
  unfold labWeight
  split_ifs
  exacts [mul_nonneg zero_le_two (rawMult_nonneg _ _), hν _]
def rawN (s: ChainState x d Y d₀ u v r B) (σ: Fin K → Equiv.Perm (Fin (padCount x + 1)))
    (lab : Fin K → ℕ × Bool) : ℤ :=
  (omitProd s.2.1.1 (omitOf σ) : ℤ) *
    (((∏ i, s.2.1.1 i (omitOf σ i) : ℕ) : ℤ) - ((∏ i, (lab i).1 : ℕ) : ℤ))
theorem rawDet_iff (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    RawDet s c ↔ s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 = rawN s c.1 c.2.2.2.1 := by
  unfold RawDet rawN
  rw [edgePad_eq_omitProd, prod_edgeSrc_last]
  rfl
theorem rawAmp_le_crude (hq: 0 < q) (hq₁: q < 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) :
    rawAmp q N s c ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      (∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i)) *
      (if s.1.1.1 * c.2.2.1.1.2 - s.1.1.2 * c.2.2.1.1.1 = rawN s c.1 c.2.2.2.1 then 1 else 0) := by
  classical
  have hρ0 := (pendingWeight_pos hq).le
  have hρ1 := (pendingWeight_lt_one hq hq₁).le
  have hω0 : 0 ≤ ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) :=
    prod_nonneg fun i _ => labWeight_nonneg hν _ _
  unfold rawAmp
  split_ifs with hv hdet hdet
  · rw [mul_one]
    have hW : rawWeight q N s c ≤ ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) := by
      refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · split_ifs
        · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
            (by rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i)]; linarith [hV i])
        · exact hν _
      · unfold labWeight
        split_ifs with hf
        · have hVi := hV i
          rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i), sum_ite_eq_memAt,
            div_le_iff₀ (by linarith)]
          have h₁ := memAt_le_rawMult s.2.2.1 (edgePromoted c i)
          have h₂ := rawMult_nonneg s.2.2.1 (c.2.2.2.1 i).1
          change (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) ≤ rawMult x d s.2.2.1 (c.2.2.2.1 i).1
            at h₁
          nlinarith
        · exact le_rfl
    have hW0 : 0 ≤ rawWeight q N s c := prod_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
          (by rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i)]; linarith [hV i])
      · exact hν _
    calc (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
          pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
          pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c
        ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * 1 * 1 *
            ∏ i, labWeight q x d N s.2.2.1 (c.2.2.2.1 i) := by
          gcongr
          · exact pow_le_one₀ hρ0 hρ1
          · exact pow_le_one₀ hρ0 hρ1
      _ = _ := by ring
  · exact absurd ((rawDet_iff s c).1 hv.2) hdet
  · rw [mul_one]
    exact mul_nonneg (by positivity) hω0
  · rw [mul_zero]
theorem sum_target_le (hU: 0 < d₀ * Y * d.Hm) (s: ChainState x d Y d₀ u v r B) (n: ℤ) :
    ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      (if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = n then (1 : ℝ) else 0) ≤ 16 := by
  rw [sum_coe_sort (rootPositions (d₀ * Y * d.Hm) d.Hn u v r)
    (fun z' => if s.1.1.1 * z'.2 - s.1.1.2 * z'.1 = n then (1 : ℝ) else 0), sum_boole]
  exact_mod_cast card_filter_det_le hU s.1.2 n
theorem card_edgeSymm :
    (Fintype.card (Fin K → Equiv.Perm (Fin (padCount x + 1))) : ℝ) =
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ) := by
  simp [Fintype.card_perm]
theorem sum_rawAmp_fresh_le (hq: 0 < q) (hq₁: q < 1) (hU: 0 < d₀ * Y * d.Hm)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S I : Finset (Fin K)) (E : Finset (Fin K → ℕ)) :
    ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ E),
        rawAmp q N s c ≤
      16 * (2 * B) ^ I.card * ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) := by
  classical
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set ω := labWeight q x d N s.2.2.1 with hω
  set Wsum := ∑ T ∈ E, ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i) with hWsum
  have hr0 : 0 ≤ r₀ := by positivity
  have hω0 : ∀ l, 0 ≤ ω l := labWeight_nonneg hν _
  have hlab : ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E),
      ∏ i, ω (lab i) ≤ (2 * B) ^ I.card * Wsum := by
    refine sum_labChoices_le I E hω0 fun i _ => ?_
    simp only [hω, labWeight, ↓reduceIte, ← mul_sum]
    have h₁ := sum_rawMult_le s.2.2.1 (band x (d.a i))
    have h₂ : (memSize s.2.2.1 : ℝ) ≤ B := by exact_mod_cast mem_memStates.1 s.2.2.2
    linarith
  have hinner : ∀ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
      ∑ lab ∈ labChoices x d I, ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)),
        (if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) *
          (if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab then 1 else 0) else 0) ≤
      (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * (16 * ((2 * B) ^ I.card * Wsum))) := by
    intro σ
    simp only [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_comm]
    calc ∑ lab ∈ labChoices x d I, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
          (if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) *
            (if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab then 1 else 0) else 0)
        ≤ ∑ lab ∈ labChoices x d I, if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) * 16
            else 0 := by
          refine sum_le_sum fun lab _ => ?_
          split_ifs
          · rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_target_le hU s _)
              (mul_nonneg hr0 (prod_nonneg fun i _ => hω0 _))
          · simp
      _ = r₀ * 16 * ∑ lab ∈ (labChoices x d I).filter (fun lab => freshOf I lab ∈ E),
            ∏ i, ω (lab i) := by
          rw [sum_filter, mul_sum]
          exact sum_congr rfl fun lab _ => by split_ifs <;> ring
      _ ≤ r₀ * 16 * ((2 * B) ^ I.card * Wsum) := mul_le_mul_of_nonneg_left hlab (by positivity)
      _ = r₀ * (16 * ((2 * B) ^ I.card * Wsum)) := by ring
  calc ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ E),
        rawAmp q N s c
      = ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I, ∑ σ',
          if freshOf I lab ∈ E then rawAmp q N s (σ, S, z', lab, σ') else 0 := by
        rw [sum_filter, sum_rawChoices]
    _ ≤ ∑ σ, ∑ z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r),
          ∑ lab ∈ labChoices x d I, ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)),
            (if freshOf I lab ∈ E then r₀ * (∏ i, ω (lab i)) *
              (if s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab then 1 else 0) else 0) := by
        refine sum_le_sum fun σ _ => sum_le_sum fun z' _ => sum_le_sum fun lab hlab =>
          sum_le_sum fun σ' _ => ?_
        by_cases hE : freshOf I lab ∈ E
        · simp only [hE, ↓reduceIte]
          refine rawAmp_le_crude hq hq₁ hdisj hV hν s ?_
          simp only [edgeChoices, mem_product, mem_univ, true_and, and_true]
          exact (mem_filter.1 hlab).1
        · simp only [hE, ↓reduceIte, le_refl]
    _ ≤ ∑ _σ : Fin K → Equiv.Perm (Fin (padCount x + 1)),
          (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * (r₀ * (16 * ((2 * B) ^ I.card * Wsum))) :=
        sum_le_sum fun σ _ => hinner σ
    _ = 16 * (2 * B) ^ I.card * Wsum := by
        have hf : (((padCount x + 1).factorial ^ K : ℕ) : ℝ) ≠ 0 := by positivity
        rw [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, hr₀]
        field_simp
end Crude
section Anchored
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
def AnchorCond (s: ChainState x d Y d₀ u v r B)
    (σ : Fin K → Equiv.Perm (Fin (padCount x + 1)))
    (z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) (lab : Fin K → ℕ × Bool) : Prop :=
  d₀ ≤ (omitProd s.2.1.1 (omitOf σ) : ℝ) ∧ (omitProd s.2.1.1 (omitOf σ) : ℝ) < 2 * d₀ ∧
    (∀ i i' h, (lab i).1 ≠ s.2.1.1 i' h) ∧
    s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s σ lab
theorem anchorCond_of_valid {s: ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h : EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c) : AnchorCond s c.1 c.2.2.1 c.2.2.2.1 := by
  obtain ⟨hv, hdet⟩ := h
  obtain ⟨-, hban, hD₁, hD₂, -⟩ := hv
  rw [edgePad_eq_omitProd] at hD₁ hD₂
  exact ⟨hD₁, hD₂, hban, (rawDet_iff s c).1 hdet⟩
open scoped Classical in
theorem rawAmp_le_anchor (hq: 0 < q) (hq₁: q < 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {S I : Finset (Fin K)} (hI : I.Nonempty)
    {c : EdgeChoice x d Y d₀ u v r} (hc : c ∈ rawChoices x d Y d₀ u v r S I) :
    rawAmp q N s c ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 * (2 * dampConst q) ^ K *
      (memAt x d s.2.2.1 (edgePromoted c (I.max' hI)) : ℝ) *
      (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (c.2.2.2.1 i).1) *
      (if EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c then 1 else 0) := by
  classical
  obtain ⟨hc, -, hflag⟩ := mem_filter.1 hc
  set i₀ := I.max' hI with hi₀
  have hi₀I : i₀ ∈ I := I.max'_mem hI
  have hρ0 := (pendingWeight_pos hq).le
  have hρ1 := (pendingWeight_lt_one hq hq₁).le
  have hdC := one_le_dampConst hq hq₁
  have hVa : ∀ i, 1 / 2 ≤ primeMass x d (c.2.2.2.1 i).1 := fun i => by
    rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i)]
    exact hV i
  set m : Fin K → ℝ := fun i => (memAt x d s.2.2.1 (edgePromoted c i) : ℝ) with hm
  set F := ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (c.2.2.2.1 i).1 with hF
  have hF0 : 0 ≤ F := prod_nonneg fun i _ => hν _
  have hm0 : ∀ i, 0 ≤ m i := fun i => Nat.cast_nonneg _
  unfold rawAmp
  split_ifs with h
  · rw [mul_one]
    have hW : rawWeight q N s c ≤ 2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) * F := by
      have hsplit : rawWeight q N s c = (∏ i ∈ I, m i / primeMass x d (c.2.2.2.1 i).1) * F := by
        unfold rawWeight
        rw [prod_ite, hflag]
        congr 1
        · exact prod_congr rfl fun i _ => by rw [sum_ite_eq_memAt]
        · rw [hF]
          refine prod_congr (filter_congr fun i _ => ?_) fun i _ => rfl
          rw [← hflag, mem_filter]
          simp
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ hF0
      calc ∏ i ∈ I, m i / primeMass x d (c.2.2.2.1 i).1 ≤ ∏ i ∈ I, 2 * m i :=
            prod_le_prod₀ (fun i _ => div_nonneg (hm0 i) (by linarith [hVa i])) fun i _ => by
              rw [div_le_iff₀ (by linarith [hVa i])]
              nlinarith [hVa i, hm0 i]
        _ = 2 ^ I.card * ∏ i ∈ I, m i := by rw [prod_mul_distrib, prod_const]
        _ ≤ 2 ^ K * ∏ i ∈ I, m i := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_)
              (prod_nonneg fun i _ => hm0 i)
            exact (card_le_univ I).trans (by rw [Fintype.card_fin])
        _ = 2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) := by rw [mul_prod_erase I m hi₀I]
    have hdamp := pow_hits_mul_prod_le hq hq₁ hdisj (s := s) hc (I.erase i₀)
    have hdamp' : pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
        ∏ i ∈ I.erase i₀, m i ≤ dampConst q ^ K :=
      hdamp.trans (pow_le_pow_right₀ hdC ((card_le_univ _).trans (by rw [Fintype.card_fin])))
    have hW0 : 0 ≤ rawWeight q N s c := prod_nonneg fun i _ => by
      split_ifs
      · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
          (by linarith [hVa i])
      · exact hν _
    set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
    have hr0 : 0 ≤ r₀ := by positivity
    set ρh := pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) with hρh
    have hρh0 : 0 ≤ ρh := pow_nonneg hρ0 _
    calc r₀ * pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 * ρh * rawWeight q N s c
        ≤ r₀ * 1 * ρh * (2 ^ K * (m i₀ * ∏ i ∈ I.erase i₀, m i) * F) := by
          gcongr
          exact pow_le_one₀ hρ0 hρ1
      _ = r₀ * 2 ^ K * m i₀ * F * (ρh * ∏ i ∈ I.erase i₀, m i) := by ring
      _ ≤ r₀ * 2 ^ K * m i₀ * F * dampConst q ^ K :=
          mul_le_mul_of_nonneg_left hdamp' (by have := hm0 i₀; positivity)
      _ = r₀ * (2 * dampConst q) ^ K * m i₀ * F := by ring
  · rw [mul_zero]
open scoped Classical in
theorem card_anchor_le (hU: 0 < d₀ * Y * d.Hm) (hu: 0 < u)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (s : ChainState x d Y d₀ u v r B) {I : Finset (Fin K)} (hI : I.Nonempty) {T : Fin K → ℕ}
    (hsep : Separated x d d₀ I (I.max' hI) (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T)
    (xp : Particle x d) :
    ((((univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
        ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I)).filter
        fun t : (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
            ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) =>
          freshOf I t.2.2 = T ∧
          xp.1 = ((t.2.2 (I.max' hI)).1, lineOf (t.2.2 (I.max' hI)).1 t.2.1.1) ∧
          AnchorCond s t.1 t.2.1 t.2.2).card : ℝ) ≤
      16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K := by
  classical
  set i₀ := I.max' hI with hi₀
  have hi₀I : i₀ ∈ I := I.max'_mem hI
  set F := ((univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
      ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I)).filter
      fun t : (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
          ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) =>
        freshOf I t.2.2 = T ∧
        xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) ∧ AnchorCond s t.1 t.2.1 t.2.2
    with hFdef
  rcases F.eq_empty_or_nonempty with hF | ⟨t₀, ht₀⟩
  · rw [hF, card_empty, Nat.cast_zero]
    positivity
  have hprime : ∀ i h, (s.2.1.1 i h).Prime := fun i h =>
    TypeII.band_prime (mem_band_of_mem_lists s.2.1.2 i h)
  have hdata : ∀ t ∈ F, t.2.2 ∈ labChoices x d I ∧ freshOf I t.2.2 = T ∧
      xp.1.1 = (t.2.2 i₀).1 ∧ lineOf xp.1.1 t.2.1.1 = xp.1.2 ∧ AnchorCond s t.1 t.2.1 t.2.2 := by
    intro t ht
    obtain ⟨hmem, hT, hxp, hcond⟩ := mem_filter.1 ht
    refine ⟨(mem_product.1 (mem_product.1 hmem).2).2, hT, congrArg Prod.fst hxp, ?_, hcond⟩
    rw [hxp]
  have hsel : ∀ t ∈ F, selOf I i₀ t.2.2 ∈ selections x d I i₀ := by
    intro t ht
    refine Fintype.mem_piFinset.2 fun j => ?_
    unfold selOf
    split_ifs with hj
    · exact mem_band_of_mem_labChoices (hdata t ht).1 j
    · exact mem_singleton_self 1
  have hselban : ∀ t ∈ F, ∀ j i h, selOf I i₀ t.2.2 j ≠ s.2.1.1 i h := by
    intro t ht j i h
    unfold selOf
    split_ifs
    · exact (hdata t ht).2.2.2.2.2.2.1 j i h
    · exact (hprime i h).one_lt.ne
  have hdet : ∀ t ∈ F, s.1.1.1 * t.2.1.1.2 - s.1.1.2 * t.2.1.1.1 =
      (omitProd s.2.1.1 (omitOf t.1) : ℤ) * ((∏ i, s.2.1.1 i (omitOf t.1 i) : ℕ) -
        (xp.1.1 * (∏ j, selOf I i₀ t.2.2 j) * ∏ j, T j : ℕ)) := by
    intro t ht
    obtain ⟨-, hT, hp, -, hcond⟩ := hdata t ht
    rw [hcond.2.2.2, rawN, prod_lab_eq hi₀I, hT, hp]
  have huniq : ∀ t ∈ F, omitOf t.1 = omitOf t₀.1 ∧ t.2.2 = t₀.2.2 := by
    intro t ht
    obtain ⟨hlab, hT, hp, hline, hcond⟩ := hdata t ht
    obtain ⟨hlab₀, hT₀, hp₀, hline₀, hcond₀⟩ := hdata t₀ ht₀
    have hps : xp.1.1 ∈ band x (d.a i₀) := hp ▸ mem_band_of_mem_labChoices hlab i₀
    obtain ⟨ho, hZ⟩ := anchor_unique hU hu hdisj s.2.1.2 s.1.2 hI hsep hps
      (fun i h => hp ▸ hcond.2.2.1 i₀ i h) (hsel t ht) (hsel t₀ ht₀) (hselban t ht)
      (hselban t₀ ht₀) hcond.1 hcond.2.1 hcond₀.1 hcond₀.2.1 t.2.1.2 t₀.2.1.2
      (hline.trans hline₀.symm) (hdet t ht) (hdet t₀ ht₀)
    refine ⟨ho, funext fun j => Prod.ext ?_ ?_⟩
    · by_cases hj : j = i₀
      · rw [hj, ← hp, ← hp₀]
      · by_cases hjI : j ∈ I
        · have := congrFun hZ j
          simp only [selOf, mem_erase, hj, ne_eq, not_false_eq_true, hjI, and_self,
            ↓reduceIte] at this
          exact this
        · have := congrFun (hT.trans hT₀.symm) j
          simp only [freshOf, hjI, ↓reduceIte] at this
          exact this
    · rw [Bool.eq_iff_iff, flag_iff_of_mem_labChoices hlab, flag_iff_of_mem_labChoices hlab₀]
  have hsub : F ⊆ (univ.filter fun σ : Fin K → Equiv.Perm (Fin (padCount x + 1)) =>
      omitOf σ = omitOf t₀.1) ×ˢ ((univ.filter
        fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
          s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2) ×ˢ {t₀.2.2}) := by
    intro t ht
    obtain ⟨ho, hl⟩ := huniq t ht
    have hcond := (hdata t ht).2.2.2.2
    refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, ho⟩, mem_product.2 ⟨mem_filter.2
      ⟨mem_univ _, ?_⟩, mem_singleton.2 hl⟩⟩
    rw [hcond.2.2.2]
    unfold rawN
    rw [ho, hl]
  have hz : ((univ.filter fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
      s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2).card : ℝ) ≤ 16 := by
    rw [natCast_card_filter]
    exact sum_target_le hU s _
  calc (F.card : ℝ) ≤ ((univ.filter fun σ : Fin K → Equiv.Perm (Fin (padCount x + 1)) =>
        omitOf σ = omitOf t₀.1).card : ℝ) *
        (((univ.filter fun z' : ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) =>
          s.1.1.1 * z'.1.2 - s.1.1.2 * z'.1.1 = rawN s t₀.1 t₀.2.2).card : ℝ) * 1) := by
        have := card_le_card hsub
        rw [card_product, card_product, card_singleton] at this
        exact_mod_cast this
    _ ≤ (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K * (16 * 1) := by
        rw [card_omitOf_eq]
        gcongr
    _ = 16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K := by ring
open scoped Classical in
theorem sum_anchor_le (hU: 0 < d₀ * Y * d.Hm) (hu: 0 < u)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ t ∈ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
        ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I),
      (if freshOf I t.2.2 ∈ (freshDraws x d I).filter (fun T => Separated x d d₀ I (I.max' hI)
          (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T) then
        (memAt x d s.2.2.1 ((t.2.2 (I.max' hI)).1, lineOf (t.2.2 (I.max' hI)).1 t.2.1.1) : ℝ) *
          (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (t.2.2 i).1) *
          (if AnchorCond s t.1 t.2.1 t.2.2 then 1 else 0)
      else 0) ≤
      B * (16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K * 2 ^ K) := by
  classical
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  set i₀ := I.max' hI with hi₀
  set G := (freshDraws x d I).filter (fun T => Separated x d d₀ I i₀
    (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T) with hG
  set Ω := (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
    ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I) with hΩ
  set C₀ := 16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K with hC₀
  have hC0 : 0 ≤ C₀ := by positivity
  set νF : (Fin K → ℕ) → ℝ := fun T => ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (T i)
    with hνF
  have hνF0 : ∀ T, 0 ≤ νF T := fun T => prod_nonneg fun i _ => hν _
  set P : Particle x d → (Fin K → Equiv.Perm (Fin (padCount x + 1))) ×
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) × (Fin K → ℕ × Bool) → Prop :=
    fun xp t => freshOf I t.2.2 ∈ G ∧
    xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) ∧ AnchorCond s t.1 t.2.1 t.2.2 with hP
  have hxp : ∀ xp : Particle x d, ∑ t ∈ Ω, (if P xp t then νF (freshOf I t.2.2) else 0) ≤
      C₀ * 2 ^ K := by
    intro xp
    rw [← sum_filter, ← sum_fiberwise_of_maps_to (g := fun t => freshOf I t.2.2) (t := G)
      (fun t ht => (mem_filter.1 ht).2.1)]
    calc ∑ T ∈ G, ∑ t ∈ (Ω.filter (P xp)).filter (fun t => freshOf I t.2.2 = T),
          νF (freshOf I t.2.2)
        = ∑ T ∈ G, ((Ω.filter (P xp)).filter (fun t => freshOf I t.2.2 = T)).card * νF T := by
          refine sum_congr rfl fun T _ => ?_
          rw [sum_congr rfl (g := fun _ => νF T) fun t ht => by rw [(mem_filter.1 ht).2],
            sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ G, C₀ * νF T := by
          refine sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (hνF0 T)
          refine le_trans ?_ (card_anchor_le hU hu hdisj s hI (mem_filter.1 hT).2 xp)
          refine Nat.cast_le.2 (card_le_card fun t ht => ?_)
          obtain ⟨ht, hTt⟩ := mem_filter.1 ht
          obtain ⟨htΩ, -, h₁, h₂⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨htΩ, hTt, h₁, h₂⟩
      _ = C₀ * ∑ T ∈ G, νF T := (mul_sum _ _ _).symm
      _ ≤ C₀ * 2 ^ K := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => hνF0 T).trans
            (sum_freshDraws_le hdisj hV hb I)
  calc ∑ t ∈ Ω, (if freshOf I t.2.2 ∈ G then
        (memAt x d s.2.2.1 ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) : ℝ) *
          (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (t.2.2 i).1) *
          (if AnchorCond s t.1 t.2.1 t.2.2 then 1 else 0) else 0)
      = ∑ t ∈ Ω, ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) *
          (if P xp t then νF (freshOf I t.2.2) else 0) := by
        refine sum_congr rfl fun t _ => ?_
        rw [← sum_ite_eq_memAt]
        have hνt : ∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (t.2.2 i).1 =
            νF (freshOf I t.2.2) :=
          prod_congr rfl fun i hi => by
            simp only [freshOf, (mem_filter.1 hi).2, ↓reduceIte]
        rw [hνt, sum_mul, sum_mul]
        by_cases hG' : freshOf I t.2.2 ∈ G
        · rw [ite_eq_left hG']
          refine sum_congr rfl fun xp _ => ?_
          simp only [hP, hG', true_and]
          by_cases h₁ : xp.1 = ((t.2.2 i₀).1, lineOf (t.2.2 i₀).1 t.2.1.1) <;>
            by_cases h₂ : AnchorCond s t.1 t.2.1 t.2.2 <;> simp [h₁, h₂]
        · rw [ite_eq_right hG']
          refine (sum_eq_zero fun xp _ => ?_).symm
          simp [hP, hG']
    _ = ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) *
          ∑ t ∈ Ω, (if P xp t then νF (freshOf I t.2.2) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun xp _ => (mul_sum _ _ _).symm
    _ ≤ ∑ xp : Particle x d, (s.2.2.1 xp : ℝ) * (C₀ * 2 ^ K) :=
        sum_le_sum fun xp _ => mul_le_mul_of_nonneg_left (hxp xp) (Nat.cast_nonneg _)
    _ = (memSize s.2.2.1 : ℝ) * (C₀ * 2 ^ K) := by
        rw [← sum_mul, memSize, Nat.cast_sum]
    _ ≤ B * (C₀ * 2 ^ K) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast mem_memStates.1 s.2.2.2
open scoped Classical in
theorem sum_rawAmp_good_le (hq: 0 < q) (hq₁: q < 1) (hU: 0 < d₀ * Y * d.Hm) (hu: 0 < u)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S : Finset (Fin K)) {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈
        (freshDraws x d I).filter (fun T => Separated x d d₀ I (I.max' hI)
          (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T)), rawAmp q N s c ≤
      16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K := by
  classical
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  set i₀ := I.max' hI with hi₀
  set G := (freshDraws x d I).filter (fun T => Separated x d d₀ I i₀
    (tau r (complement s.1.1) / tau r s.1.1) s.2.1.1 T) with hG
  set r₀ := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 with hr₀
  set κ := r₀ * (2 * dampConst q) ^ K with hκ
  have hκ0 : 0 ≤ κ := by have := one_le_dampConst hq hq₁; positivity
  set H : (Fin K → Equiv.Perm (Fin (padCount x + 1))) →
      ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r) → (Fin K → ℕ × Bool) → ℝ :=
    fun σ z' lab => if freshOf I lab ∈ G then
      (memAt x d s.2.2.1 ((lab i₀).1, lineOf (lab i₀).1 z'.1) : ℝ) *
        (∏ i ∈ univ.filter (· ∉ I), primeWeight q x d N (lab i).1) *
        (if AnchorCond s σ z' lab then 1 else 0) else 0 with hH
  have hA := sum_anchor_le hU hu hdisj hV hb s hI (q := q) (N := N)
  calc ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ G),
        rawAmp q N s c
      ≤ ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ G),
          κ * H c.1 c.2.2.1 c.2.2.2.1 := by
        refine sum_le_sum fun c hc => ?_
        obtain ⟨hc, hcG⟩ := mem_filter.1 hc
        refine (rawAmp_le_anchor hq hq₁ hdisj hV hν s hI hc).trans ?_
        simp only [hH, hcG, ↓reduceIte, hκ]
        have hm := (Nat.cast_nonneg (α := ℝ) (memAt x d s.2.2.1 (edgePromoted c i₀)))
        have hF := prod_nonneg fun i (_ : i ∈ univ.filter (· ∉ I)) => hν (c.2.2.2.1 i).1
        split_ifs with h₁ h₂ h₂
        · exact le_of_eq (by simp only [edgePromoted]; ring)
        · exact absurd (anchorCond_of_valid h₁) h₂
        · rw [mul_zero]
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hm hF) zero_le_one)
        · simp
    _ = ∑ σ, ∑ z', ∑ lab ∈ labChoices x d I,
          ∑ _σ' : Fin K → Equiv.Perm (Fin (padCount x + 1)), κ * H σ z' lab := by
        rw [sum_filter, sum_rawChoices]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun z' _ => sum_congr rfl fun lab _ =>
          sum_congr rfl fun σ' _ => ?_
        by_cases hG' : freshOf I lab ∈ G
        · rw [ite_eq_left hG']
        · rw [ite_eq_right hG']
          simp [hH, hG']
    _ = (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * κ *
          ∑ t ∈ (univ : Finset (Fin K → Equiv.Perm (Fin (padCount x + 1)))) ×ˢ
            ((univ : Finset ↥(rootPositions (d₀ * Y * d.Hm) d.Hn u v r)) ×ˢ labChoices x d I),
            H t.1 t.2.1 t.2.2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, card_edgeSymm, sum_product, mul_sum]
        refine sum_congr rfl fun σ _ => sum_congr rfl fun z' _ => sum_congr rfl fun lab _ => ?_
        ring
    _ ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ) * κ *
          (B * (16 * (((padCount x + 1).factorial / (padCount x + 1) : ℝ)) ^ K * 2 ^ K)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K := by
        have hf : ((padCount x + 1).factorial : ℝ) ≠ 0 := by positivity
        have hM : ((padCount x : ℝ) + 1) ≠ 0 := by positivity
        rw [hκ, hr₀, div_pow, show (4 * dampConst q) ^ K = 2 ^ K * (2 * dampConst q) ^ K by
          rw [← mul_pow]; ring]
        push_cast
        field_simp
end Anchored
section Rows
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
theorem freshOf_mem_freshDraws {S I: Finset (Fin K)} {c: EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ rawChoices x d Y d₀ u v r S I) : freshOf I c.2.2.2.1 ∈ freshDraws x d I := by
  refine Fintype.mem_piFinset.2 fun i => ?_
  unfold freshOf
  split_ifs
  · exact mem_singleton_self 1
  · exact mem_band_lab (mem_filter.1 hc).1 i
theorem sum_rawAmp_le_of_empty (hq: 0 < q) (hq₁: q < 1) (hU: 0 < d₀ * Y * d.Hm)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S : Finset (Fin K)) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S ∅, rawAmp q N s c ≤ 16 * 2 ^ K := by
  have h := sum_rawAmp_fresh_le hq hq₁ hU hdisj hV hb s S ∅ (freshDraws x d ∅)
  rw [filter_true_of_mem fun c hc => freshOf_mem_freshDraws hc, card_empty, pow_zero,
    mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_freshDraws_le hdisj hV hb ∅) (by norm_num))
theorem rawAmp_nonneg (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) : 0 ≤ rawAmp q N s c := by
  have hρ0 := (pendingWeight_pos hq).le
  unfold rawAmp
  split_ifs
  · refine mul_nonneg (by positivity) (prod_nonneg fun i _ => ?_)
    split_ifs
    · exact div_nonneg (sum_nonneg fun xp _ => by split_ifs <;> positivity)
        (by rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i)]; linarith [hV i])
    · exact hν _
  · exact le_rfl
theorem sum_rawAmp_le_of_nonempty (hq: 0 < q) (hq₁: q < 1) (hU: 0 < d₀ * Y * d.Hm)
    (hu : 0 < u) (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (s : ChainState x d Y d₀ u v r B)
    (S : Finset (Fin K)) {I : Finset (Fin K)} (hI : I.Nonempty) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S I, rawAmp q N s c ≤
      16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K +
        16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)) := by
  classical
  have hν := primeWeight_nonneg_of hV hb (q := q) (N := N)
  have hdC := one_le_dampConst hq hq₁
  have hR0 : 0 ≤ 16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K +
      16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-Real.log x ^ d.a (I.max' hI) / 4)) := by
    positivity
  set rr := tau r (complement s.1.1) / tau r s.1.1 with hrr
  by_cases hgood : GoodSecond x d d₀ rr s.2.1.1
  · set G := (freshDraws x d I).filter (fun T => Separated x d d₀ I (I.max' hI) rr s.2.1.1 T)
      with hG
    set Bad := (freshDraws x d I).filter (fun T => ¬ Separated x d d₀ I (I.max' hI) rr s.2.1.1 T)
      with hBad
    rw [← sum_filter_add_sum_filter_not _ (fun c => freshOf I c.2.2.2.1 ∈ G)]
    refine add_le_add (sum_rawAmp_good_le hq hq₁ hU hu hdisj hV hb s S hI) ?_
    have hset : (rawChoices x d Y d₀ u v r S I).filter (fun c => ¬ freshOf I c.2.2.2.1 ∈ G) =
        (rawChoices x d Y d₀ u v r S I).filter (fun c => freshOf I c.2.2.2.1 ∈ Bad) :=
      filter_congr fun c hc => by
        simp only [hG, hBad, mem_filter, freshOf_mem_freshDraws hc, true_and]
    rw [hset]
    refine (sum_rawAmp_fresh_le hq hq₁ hU hdisj hV hb s S I Bad).trans ?_
    have hpow : (2 * (B : ℝ)) ^ I.card ≤ (2 * B + 1) ^ K :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
          ((card_le_univ I).trans (by rw [Fintype.card_fin])))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (sum_bad_le hdisj hV hb hgood hI)
      (sum_nonneg fun T _ => prod_nonneg fun i _ => hν _) (by positivity)
  ·
    refine le_trans (le_of_eq (sum_eq_zero fun c _ => ?_)) hR0
    unfold rawAmp
    exact ite_eq_right fun h => absurd h.1.2.2.2.2.2.1.2 hgood
end Rows
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
section Reversal
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
def revChoice (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r) :
    EdgeChoice x d Y d₀ u v r :=
  (fun i => (c.2.2.2.2 i).symm, univ.filter (fun i => (c.2.2.2.1 i).2 = true), s.1,
    fun i => (edgeSrc s c i (Fin.last _), decide (i ∈ c.2.1)), fun i => (c.1 i).symm)
private theorem chainEdgeOut_of_valid' {s: ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (hv : EdgeValid x d Y d₀ u v r B s c) :
    chainEdgeOut x d Y d₀ u v r B s c =
      (c.2.2.1, ⟨edgeTgt s c, hv.1⟩, ⟨edgeMem s c, hv.2.2.2.2.2.2.2.2.2⟩) := by
  unfold chainEdgeOut
  rw [dite_eq_left hv]
private theorem edgeTgt_symm' (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r)
    (i : Fin K) (h : Fin (padCount x + 1)) :
    edgeTgt s c i ((c.2.2.2.2 i).symm h) =
      if h = Fin.last _ then (c.2.2.2.1 i).1 else edgeSrc s c i h := by
  simp only [edgeTgt, Equiv.apply_symm_apply]
theorem edgeSrc_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₂ : s'.2.1.1 = edgeTgt s c) (i : Fin K) (h : Fin (padCount x + 1)) :
    edgeSrc s' (revChoice s c) i h =
      if h = Fin.last _ then (c.2.2.2.1 i).1 else edgeSrc s c i h := by
  change s'.2.1.1 i ((c.2.2.2.2 i).symm h) = _
  rw [h₂, edgeTgt_symm']
theorem edgeTgt_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₂ : s'.2.1.1 = edgeTgt s c) : edgeTgt s' (revChoice s c) = s.2.1.1 := by
  funext i h
  change (if (c.1 i).symm h = Fin.last _ then edgeSrc s c i (Fin.last _)
    else edgeSrc s' (revChoice s c) i ((c.1 i).symm h)) = _
  rw [edgeSrc_revChoice h₂]
  split_ifs with hh
  · change s.2.1.1 i (c.1 i (Fin.last _)) = _
    rw [← hh, Equiv.apply_symm_apply]
  · change s.2.1.1 i (c.1 i ((c.1 i).symm h)) = _
    rw [Equiv.apply_symm_apply]
theorem edgePad_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₂ : s'.2.1.1 = edgeTgt s c) : edgePad s' (revChoice s c) = edgePad s c := by
  unfold edgePad
  simp only [edgeSrc_revChoice h₂, Fin.castSucc_ne_last, ↓reduceIte]
theorem prod_edgeSrc_revChoice {s s' : ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (h₂ : s'.2.1.1 = edgeTgt s c) :
    ∏ i, edgeSrc s' (revChoice s c) i (Fin.last _) = ∏ i, (c.2.2.2.1 i).1 := by
  simp only [edgeSrc_revChoice h₂, ↓reduceIte]
theorem edgeDet_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₁ : s'.1 = c.2.2.1) : edgeDet s' (revChoice s c) = -edgeDet s c := by
  unfold edgeDet
  change s'.1.1.1 * s.1.1.2 - s'.1.1.2 * s.1.1.1 = _
  rw [h₁]
  ring
theorem edgePromoted_revChoice (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) (i : Fin K) :
    edgePromoted (revChoice s c) i = edgeStored s c i := rfl
theorem edgeStored_revChoice {s s' : ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} (h₁ : s'.1 = c.2.2.1) (h₂ : s'.2.1.1 = edgeTgt s c)
    (i : Fin K) : edgeStored s' (revChoice s c) i = edgePromoted c i := by
  unfold edgeStored edgePromoted
  rw [edgeSrc_revChoice h₂, ite_eq_left rfl, h₁]
private theorem mem_band_edgeSrc' (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) (i : Fin K) (h : Fin (padCount x + 1)) :
    edgeSrc s c i h ∈ band x (d.a i) :=
  mem_band_of_mem_lists s.2.1.2 i _
private theorem card_promoted_le_one'
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {c : EdgeChoice x d Y d₀ u v r} (hc : c ∈ edgeChoices x d Y d₀ u v r) (xp : Particle x d) :
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ 1 :=
  card_le_one.2 fun i hi j hj => by
    by_contra hij
    have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.2.trans (mem_filter.1 hj).2.2.symm)
    change (c.2.2.2.1 i).1 = (c.2.2.2.1 j).1 at hij'
    exact disjoint_left.1 (hdisj i j hij) (mem_band_lab hc i) (hij' ▸ mem_band_lab hc j)
private theorem card_stored_le_one'
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (s : ChainState x d Y d₀ u v r B) (c : EdgeChoice x d Y d₀ u v r) (xp : Particle x d) :
    (c.2.1.filter fun i => edgeStored s c i = xp.1).card ≤ 1 :=
  card_le_one.2 fun i hi j hj => by
    by_contra hij
    have hij' := congrArg Prod.fst ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
    change edgeSrc s c i (Fin.last _) = edgeSrc s c j (Fin.last _) at hij'
    exact disjoint_left.1 (hdisj i j hij) (mem_band_edgeSrc' s c i _)
      (hij' ▸ mem_band_edgeSrc' s c j _)
private theorem card_promoted_le'
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c)
    (xp : Particle x d) :
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card ≤ s.2.2.1 xp := by
  classical
  rcases Nat.eq_zero_or_pos
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card with h0 | hpos
  · rw [h0]
    exact Nat.zero_le _
  · obtain ⟨i, hi⟩ := card_pos.1 hpos
    obtain ⟨hf, he⟩ := (mem_filter.1 hi).2
    obtain ⟨yp, hyp, hS1⟩ := hv.2.2.2.2.2.2.2.1 i hf
    have hyx : yp = xp := Subtype.ext (hyp.trans he)
    rw [← hyx]
    exact (card_promoted_le_one' hdisj hc yp).trans hS1
theorem edgeMem_revChoice (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s s' : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c)
    (h₁ : s'.1 = c.2.2.1) (h₂ : s'.2.1.1 = edgeTgt s c) (h₃ : s'.2.2.1 = edgeMem s c) :
    edgeMem s' (revChoice s c) = s.2.2.1 := by
  classical
  funext xp
  have hP := card_promoted_le' hdisj hc hv xp
  have hQ : (univ.filter fun i => ((revChoice s c).2.2.2.1 i).2 ∧
      edgePromoted (revChoice s c) i = xp.1).card =
        (c.2.1.filter fun i => edgeStored s c i = xp.1).card := by
    congr 1
    ext i
    rw [mem_filter, mem_filter, edgePromoted_revChoice]
    simp only [mem_univ, true_and]
    change (decide (i ∈ c.2.1) = true ∧ _) ↔ _
    rw [decide_eq_true_iff]
  have hP' : ((revChoice s c).2.1.filter fun i => edgeStored s' (revChoice s c) i = xp.1).card =
      (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card := by
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, edgeStored_revChoice h₁ h₂]
    change (i ∈ univ.filter (fun i => (c.2.2.2.1 i).2 = true) ∧ _) ↔ _
    rw [mem_filter]
    simp only [mem_univ, true_and]
  unfold edgeMem
  rw [hQ, hP', h₃]
  unfold edgeMem
  omega
theorem edgeValid_revChoice
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s s' : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c)
    (h₁ : s'.1 = c.2.2.1) (h₂ : s'.2.1.1 = edgeTgt s c) (h₃ : s'.2.2.1 = edgeMem s c) :
    EdgeValid x d Y d₀ u v r B s' (revChoice s c) := by
  classical
  obtain ⟨-, hban, hD₁, hD₂, hdvd, hgood, hgood', hprom, hstore, -⟩ := id hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [edgeTgt_revChoice h₂]
    exact s.2.1.2
  ·
    intro i i' h
    change edgeSrc s c i (Fin.last _) ≠ s'.2.1.1 i' h
    rw [h₂]
    unfold edgeTgt
    dsimp only
    split_ifs with hh
    · exact (hban i' i _).symm
    · intro heq
      change s.2.1.1 i (c.1 i (Fin.last _)) = s.2.1.1 i' (c.1 i' (c.2.2.2.2 i' h)) at heq
      have hii : i = i' := by
        by_contra hii
        exact disjoint_left.1 (hdisj i i' hii) (mem_band_of_mem_lists s.2.1.2 i _)
          (heq ▸ mem_band_of_mem_lists s.2.1.2 i' _)
      subst hii
      exact hh ((c.1 i).injective (injective_of_mem_lists s.2.1.2 i heq)).symm
  · rw [edgePad_revChoice h₂]
    exact hD₁
  · rw [edgePad_revChoice h₂]
    exact hD₂
  · rw [edgePad_revChoice h₂, edgeDet_revChoice h₁]
    exact dvd_neg.2 hdvd
  · rw [h₁, h₂]
    exact hgood'
  · rw [edgeTgt_revChoice h₂]
    exact hgood
  ·
    intro i hi
    have hiS : i ∈ c.2.1 := by simpa [revChoice] using hi
    refine ⟨⟨edgeStored s c i, hstore i hiS⟩, rfl, ?_⟩
    rw [h₃]
    unfold edgeMem
    have : 1 ≤ (c.2.1.filter fun j =>
        edgeStored s c j = (⟨edgeStored s c i, hstore i hiS⟩ : Particle x d).1).card :=
      card_pos.2 ⟨i, mem_filter.2 ⟨hiS, rfl⟩⟩
    omega
  ·
    intro i hi
    have hiI : (c.2.2.2.1 i).2 = true := (mem_filter.1 hi).2
    obtain ⟨xp, hxp, -⟩ := hprom i hiI
    rw [edgeStored_revChoice h₁ h₂, ← hxp]
    exact xp.2
  · rw [edgeMem_revChoice hdisj hc hv h₁ h₂ h₃]
    exact s.2.2.2
theorem chainEdgeOut_revChoice
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    {s s' : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c)
    (h₁ : s'.1 = c.2.2.1) (h₂ : s'.2.1.1 = edgeTgt s c) (h₃ : s'.2.2.1 = edgeMem s c) :
    chainEdgeOut x d Y d₀ u v r B s' (revChoice s c) = s := by
  rw [chainEdgeOut_of_valid' (edgeValid_revChoice hdisj hc hv h₁ h₂ h₃)]
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · exact edgeTgt_revChoice h₂
  · exact edgeMem_revChoice hdisj hc hv h₁ h₂ h₃
theorem rawDet_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₁ : s'.1 = c.2.2.1) (h₂ : s'.2.1.1 = edgeTgt s c) (h : RawDet s c) :
    RawDet s' (revChoice s c) := by
  unfold RawDet at h ⊢
  rw [edgeDet_revChoice h₁, edgePad_revChoice h₂, prod_edgeSrc_revChoice h₂]
  change -edgeDet s c = (edgePad s c : ℤ) * (((∏ i, (c.2.2.2.1 i).1 : ℕ) : ℤ) -
    ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) : ℤ))
  linear_combination -h
theorem revChoice_mem_rawChoices {s: ChainState x d Y d₀ u v r B}
    {c : EdgeChoice x d Y d₀ u v r} {S I : Finset (Fin K)}
    (hc : c ∈ rawChoices x d Y d₀ u v r S I) :
    revChoice s c ∈ rawChoices x d Y d₀ u v r I S := by
  obtain ⟨-, hS, hI⟩ := mem_filter.1 hc
  refine mem_filter.2 ⟨?_, hI, ?_⟩
  · simp only [edgeChoices, mem_product, mem_univ, true_and, and_true]
    exact Fintype.mem_piFinset.2 fun i => mem_product.2
      ⟨mem_band_edgeSrc' s c i _, mem_univ _⟩
  · ext i
    rw [mem_filter, ← hS]
    simp only [mem_univ, true_and]
    change decide (i ∈ c.2.1) = true ↔ _
    rw [decide_eq_true_iff]
private theorem pow_div_factorial_mul_eq' {a P Q: ℕ} (y: ℝ) (hP: P ≤ 1) (hQ: Q ≤ 1)
    (hPa : P ≤ a) :
    y ^ a / (a.factorial : ℝ) * (a : ℝ) ^ P * y ^ Q =
      y ^ (a - P + Q) / ((a - P + Q).factorial : ℝ) * y ^ P * ((a - P + Q : ℕ) : ℝ) ^ Q := by
  interval_cases P <;> interval_cases Q
  · simp
  · rw [Nat.sub_zero, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_zero]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
private theorem memWeight_mul_eq' {X: Type*} [Fintype X] [DecidableEq X] (ν: X → ℝ)
    (S P Q : X → ℕ) (hP : ∀ x, P x ≤ 1) (hQ : ∀ x, Q x ≤ 1) (hPS : ∀ x, P x ≤ S x) :
    memWeight ν S * (∏ x, (S x : ℝ) ^ P x) * ∏ x, ν x ^ Q x =
      memWeight ν (fun x => S x - P x + Q x) * (∏ x, ν x ^ P x) *
        ∏ x, ((S x - P x + Q x : ℕ) : ℝ) ^ Q x := by
  unfold memWeight
  simp only [← prod_mul_distrib]
  exact prod_congr rfl fun x _ => pow_div_factorial_mul_eq' (ν x) (hP x) (hQ x) (hPS x)
private theorem prod_pow_card_filter' {α ι M: Type*} [DecidableEq α] [CommMonoid M]
    {T : Finset α} (F : Finset ι) (g : ι → α) (f : ↥T → M) :
    ∏ y : ↥T, f y ^ (F.filter fun i => g i = y.1).card =
      ∏ i ∈ F, ∏ y : ↥T with y.1 = g i, f y := by
  calc ∏ y : ↥T, f y ^ (F.filter fun i => g i = y.1).card
      = ∏ y : ↥T, ∏ i ∈ F, if g i = y.1 then f y else 1 :=
        prod_congr rfl fun y _ => by rw [← prod_const, prod_filter]
    _ = ∏ i ∈ F, ∏ y : ↥T, if g i = y.1 then f y else 1 := prod_comm
    _ = ∏ i ∈ F, ∏ y : ↥T with y.1 = g i, f y :=
        prod_congr rfl fun i _ => by
          rw [prod_filter]
          exact prod_congr rfl fun y _ => by simp only [eq_comm]
private theorem filter_val_eq' {α: Type*} [DecidableEq α] {T: Finset α} {y: α} (z: ↥T)
    (hz : z.1 = y) : (univ.filter fun w : ↥T => w.1 = y) = {z} := by
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_singleton, ← hz, Subtype.ext_iff]
private theorem prod_edgeTgt_mul' (f: ℕ → ℝ) (s: ChainState x d Y d₀ u v r B)
    (c : EdgeChoice x d Y d₀ u v r) :
    (∏ i, ∏ h, f (s.2.1.1 i h)) * ∏ i, f (c.2.2.2.1 i).1 =
      (∏ i, ∏ h, f (edgeTgt s c i h)) * ∏ i, f (edgeSrc s c i (Fin.last _)) := by
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h₁ : ∏ h, f (s.2.1.1 i h) =
      (∏ h : Fin (padCount x), f (edgeSrc s c i h.castSucc)) * f (edgeSrc s c i (Fin.last _)) := by
    rw [← Fin.prod_univ_castSucc (fun h => f (edgeSrc s c i h))]
    exact (Equiv.prod_comp (c.1 i) (fun h => f (s.2.1.1 i h))).symm
  have h₂ : ∏ h, f (edgeTgt s c i h) =
      (∏ h : Fin (padCount x), f (edgeSrc s c i h.castSucc)) * f (c.2.2.2.1 i).1 := by
    rw [← Equiv.prod_comp (c.2.2.2.2 i).symm, Fin.prod_univ_castSucc]
    simp only [edgeTgt_symm', Fin.castSucc_ne_last, ↓reduceIte]
  rw [h₁, h₂]
  ring
theorem measure_mul_rawWeight_le
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) ∧ harmonicMass (band x (d.a i)) ≤ 1)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p)
    {s : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (hv : EdgeValid x d Y d₀ u v r B s c) :
    (∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
        memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1 *
        rawWeight q N s c ≤
      2 ^ K * ((∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
        memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) *
        ∏ i, if i ∈ c.2.1 then
          (memAt x d (edgeMem s c) (edgeStored s c i) : ℝ) /
            primeMass x d (edgeSrc s c i (Fin.last _))
        else primeWeight q x d N (edgeSrc s c i (Fin.last _))) := by
  classical
  set ν := primeWeight q x d N with hνdef
  set S := s.2.2.1 with hS
  set S' := edgeMem s c with hS'
  set P : Particle x d → ℕ := fun xp =>
    (univ.filter fun i => (c.2.2.2.1 i).2 ∧ edgePromoted c i = xp.1).card with hPdef
  set Q : Particle x d → ℕ := fun xp =>
    (c.2.1.filter fun i => edgeStored s c i = xp.1).card with hQdef
  have hprom := hv.2.2.2.2.2.2.2.1
  have hstore := hv.2.2.2.2.2.2.2.2.1
  have hVa : ∀ i, 1 / 2 ≤ primeMass x d (c.2.2.2.1 i).1 := fun i => by
    rw [primeMass_eq_of_mem_band hdisj (mem_band_lab hc i)]
    exact (hV i).1
  have hVb : ∀ i, 1 / 2 ≤ primeMass x d (edgeSrc s c i (Fin.last _)) ∧
      primeMass x d (edgeSrc s c i (Fin.last _)) ≤ 1 := fun i => by
    rw [primeMass_eq_of_mem_band hdisj (mem_band_edgeSrc' s c i _)]
    exact hV i
  have hP1 : ∀ xp, P xp ≤ 1 := card_promoted_le_one' hdisj hc
  have hQ1 : ∀ xp, Q xp ≤ 1 := card_stored_le_one' hdisj s c
  have hPS : ∀ xp, P xp ≤ S xp := card_promoted_le' hdisj hc hv
  have hfibP : ∀ f : Particle x d → ℝ, ∏ xp, f xp ^ P xp =
      ∏ i, if (c.2.2.2.1 i).2 = true then
        ∏ xp : Particle x d with xp.1 = edgePromoted c i, f xp else 1 := by
    intro f
    have hP' : ∀ xp, P xp = ((univ.filter fun i => (c.2.2.2.1 i).2 = true).filter
        fun i => edgePromoted c i = xp.1).card := fun xp => by rw [filter_filter]
    rw [prod_congr rfl fun xp _ => by rw [hP' xp], prod_pow_card_filter', prod_filter]
  have hii : ∏ xp, (S xp : ℝ) ^ P xp = ∏ i, if (c.2.2.2.1 i).2 = true then
      (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (S xp : ℝ) else 0) else 1 := by
    rw [hfibP]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hf
    · obtain ⟨yp, hyp, -⟩ := hprom i hf
      rw [filter_val_eq' yp hyp, prod_singleton, ← sum_filter, filter_val_eq' yp hyp,
        sum_singleton]
    · rfl
  have hiii : ∏ xp : Particle x d, ν xp.1.1 ^ P xp =
      ∏ i, if (c.2.2.2.1 i).2 = true then ν (c.2.2.2.1 i).1 else 1 := by
    rw [hfibP]
    refine prod_congr rfl fun i _ => ?_
    split_ifs with hf
    · obtain ⟨yp, hyp, -⟩ := hprom i hf
      rw [filter_val_eq' yp hyp, prod_singleton, hyp]
      rfl
    · rfl
  have hiv : ∏ xp : Particle x d, ν xp.1.1 ^ Q xp =
      ∏ i, if i ∈ c.2.1 then ν (edgeSrc s c i (Fin.last _)) else 1 := by
    rw [prod_pow_card_filter', prod_ite_mem, univ_inter]
    refine prod_congr rfl fun i hi => ?_
    rw [filter_val_eq' ⟨_, hstore i hi⟩ rfl, prod_singleton]
    rfl
  have hv' : ∏ xp : Particle x d, ((S' xp : ℕ) : ℝ) ^ Q xp =
      ∏ i, if i ∈ c.2.1 then (memAt x d S' (edgeStored s c i) : ℝ) else 1 := by
    rw [prod_pow_card_filter', prod_ite_mem, univ_inter]
    refine prod_congr rfl fun i hi => ?_
    rw [filter_val_eq' ⟨_, hstore i hi⟩ rfl, prod_singleton, memAt_eq, dite_eq_left (hstore i hi)]
  have hmw := memWeight_mul_eq' (fun xp : Particle x d => ν xp.1.1) S P Q hP1 hQ1 hPS
  change memWeight _ S * _ * _ = memWeight _ S' * _ * ∏ xp, ((S' xp : ℕ) : ℝ) ^ Q xp at hmw
  set A := ∏ i, if (c.2.2.2.1 i).2 = true then
      (∑ xp : Particle x d, if xp.1 = edgePromoted c i then (S xp : ℝ) else 0) else 1 with hAdef
  set T := ∏ i, if i ∈ c.2.1 then ν (edgeSrc s c i (Fin.last _)) else 1 with hTdef
  set Bν := ∏ i, if (c.2.2.2.1 i).2 = true then ν (c.2.2.2.1 i).1 else 1 with hBdef
  set Mm := ∏ i, if i ∈ c.2.1 then (memAt x d S' (edgeStored s c i) : ℝ) else 1 with hMdef
  set mW := memWeight (fun xp : Particle x d => ν xp.1.1) S with hmW
  set mW' := memWeight (fun xp : Particle x d => ν xp.1.1) S' with hmW'
  have hmW'0 : 0 ≤ mW' := memWeight_nonneg (fun xp => hν _) _
  have hA : mW * A * T = mW' * Bν * Mm := by rw [← hii, ← hiv, hmw, hiii, hv']
  set E := ∏ i, if (c.2.2.2.1 i).2 = true then (primeMass x d (c.2.2.2.1 i).1)⁻¹
    else ν (c.2.2.2.1 i).1 with hEdef
  set G := ∏ i, if (c.2.2.2.1 i).2 = true then (primeMass x d (c.2.2.2.1 i).1)⁻¹ else 1
    with hGdef
  set Na := ∏ i, ν (c.2.2.2.1 i).1 with hNa
  set Nb := ∏ i, ν (edgeSrc s c i (Fin.last _)) with hNb
  set Cm := ∏ i, if i ∈ c.2.1 then (memAt x d S' (edgeStored s c i) : ℝ)
    else ν (edgeSrc s c i (Fin.last _)) with hCm
  set Wr := ∏ i, if i ∈ c.2.1 then
      (memAt x d S' (edgeStored s c i) : ℝ) / primeMass x d (edgeSrc s c i (Fin.last _))
    else ν (edgeSrc s c i (Fin.last _)) with hWr
  set Two := ∏ i, if (c.2.2.2.1 i).2 = true then (2 : ℝ) else 1 with hTwo
  have hW : rawWeight q N s c = A * E := by
    rw [hAdef, hEdef, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [div_eq_mul_inv]
    · rw [one_mul]
  have hBE : Bν * E = Na * G := by
    rw [hBdef, hEdef, hNa, hGdef, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · rw [one_mul, mul_one]
  have hNbM : Nb * Mm = Cm * T := by
    rw [hNb, hMdef, hCm, hTdef, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_comm]
    · rfl
  have hG : G ≤ Two := by
    rw [hGdef, hTwo]
    refine prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · split_ifs
      exacts [inv_nonneg.2 (by linarith [hVa i]), zero_le_one]
    · split_ifs
      · have := hVa i
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      · exact le_rfl
  have hTwoK : Two ≤ 2 ^ K := by
    calc Two ≤ ∏ _i : Fin K, (2 : ℝ) :=
          prod_le_prod₀ (fun i _ => by split_ifs <;> norm_num) fun i _ => by
            split_ifs <;> norm_num
      _ = 2 ^ K := by rw [prod_const, card_univ, Fintype.card_fin]
  have hCmWr : Cm ≤ Wr := by
    refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · split_ifs
      exacts [Nat.cast_nonneg _, hν _]
    · split_ifs
      · obtain ⟨h₁, h₂⟩ := hVb i
        rw [le_div_iff₀ (by linarith)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) h₂
      · exact le_rfl
  have hT : 0 < T := prod_pos fun i _ => by
    split_ifs
    exacts [hνpos i _ (mem_band_edgeSrc' s c i _), zero_lt_one]
  have hΛ0 : 0 ≤ ∏ i, ∏ h, ν (s.2.1.1 i h) := prod_nonneg fun i _ => prod_nonneg fun h _ => hν _
  have hΛ'0 : 0 ≤ ∏ i, ∏ h, ν (edgeTgt s c i h) :=
    prod_nonneg fun i _ => prod_nonneg fun h _ => hν _
  have hE0 : 0 ≤ E := prod_nonneg fun i _ => by
    split_ifs
    exacts [inv_nonneg.2 (by linarith [hVa i]), hν _]
  have hCm0 : 0 ≤ Cm := prod_nonneg fun i _ => by
    split_ifs
    exacts [Nat.cast_nonneg _, hν _]
  have hΛ := prod_edgeTgt_mul' ν s c
  rw [← hNa, ← hNb] at hΛ
  rw [hW]
  have hmain : (∏ i, ∏ h, ν (s.2.1.1 i h)) * mW * (A * E) ≤
      (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * (Cm * Two) := by
    refine le_of_mul_le_mul_right ?_ hT
    calc (∏ i, ∏ h, ν (s.2.1.1 i h)) * mW * (A * E) * T
        = (∏ i, ∏ h, ν (s.2.1.1 i h)) * E * (mW * A * T) := by ring
      _ = (∏ i, ∏ h, ν (s.2.1.1 i h)) * E * (mW' * Bν * Mm) := by rw [hA]
      _ = (∏ i, ∏ h, ν (s.2.1.1 i h)) * mW' * Mm * (Bν * E) := by ring
      _ = ((∏ i, ∏ h, ν (s.2.1.1 i h)) * Na) * mW' * G * Mm := by rw [hBE]; ring
      _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * G * (Nb * Mm) := by rw [hΛ]; ring
      _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Cm * T * G := by rw [hNbM]; ring
      _ ≤ (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Cm * T * Two :=
          mul_le_mul_of_nonneg_left hG
            (mul_nonneg (mul_nonneg (mul_nonneg hΛ'0 hmW'0) hCm0) hT.le)
      _ = (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * (Cm * Two) * T := by ring
  refine hmain.trans ?_
  calc (∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * (Cm * Two)
      = Two * ((∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Cm) := by ring
    _ ≤ 2 ^ K * ((∏ i, ∏ h, ν (edgeTgt s c i h)) * mW' * Wr) := by
        gcongr
end Reversal
section Column
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
private theorem out_eq {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (hv : EdgeValid x d Y d₀ u v r B s c) (hs' : chainEdgeOut x d Y d₀ u v r B s c = s') :
    s'.1 = c.2.2.1 ∧ s'.2.1.1 = edgeTgt s c ∧ s'.2.2.1 = edgeMem s c := by
  rw [← hs', chainEdgeOut_of_valid' hv]
  exact ⟨rfl, rfl, rfl⟩
theorem rawWeight_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    (h₃ : s'.2.2.1 = edgeMem s c) :
    rawWeight q N s' (revChoice s c) = ∏ i, if i ∈ c.2.1 then
      (memAt x d (edgeMem s c) (edgeStored s c i) : ℝ) /
        primeMass x d (edgeSrc s c i (Fin.last _))
    else primeWeight q x d N (edgeSrc s c i (Fin.last _)) := by
  unfold rawWeight
  refine prod_congr rfl fun i _ => ?_
  change (if decide (i ∈ c.2.1) = true then _ else _) = _
  rw [edgePromoted_revChoice, sum_ite_eq_memAt, h₃]
  simp only [decide_eq_true_eq]
  rfl
theorem measure_mul_rawAmp_le (hdisj: ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) ∧ harmonicMass (band x (d.a i)) ≤ 1)
    (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p) (hq : 0 < q)
    {s s' : ChainState x d Y d₀ u v r B} {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) (h : EdgeValid x d Y d₀ u v r B s c ∧ RawDet s c)
    (hs' : chainEdgeOut x d Y d₀ u v r B s c = s') :
    chainMeasure q x d Y d₀ u v r B N s * rawAmp q N s c ≤
      2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' * rawAmp q N s' (revChoice s c)) := by
  classical
  obtain ⟨h₁, h₂, h₃⟩ := out_eq h.1 hs'
  have hv' := edgeValid_revChoice hdisj hc h.1 h₁ h₂ h₃
  have hdet' := rawDet_revChoice h₁ h₂ h.2
  have hmem := edgeMem_revChoice hdisj hc h.1 h₁ h₂ h₃
  have hadj := measure_mul_rawWeight_le hdisj hV hν hνpos hc h.1
  rw [← rawWeight_revChoice (q := q) (N := N) h₃] at hadj
  unfold rawAmp chainMeasure
  rw [ite_eq_left h, ite_eq_left ⟨hv', hdet'⟩, hmem, h₁, h₂, h₃]
  change _ ≤ _ * ((∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
    memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) *
      ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
        pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 * rawWeight q N s' (revChoice s c)))
  have hρ0 := (pendingWeight_pos hq).le
  have hk : 0 ≤ (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
      pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
      pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 := by positivity
  calc (∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
        memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1 *
        ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
          pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
          pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c)
      = ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
          pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
          pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1) *
          ((∏ i, ∏ h, primeWeight q x d N (s.2.1.1 i h)) *
            memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) s.2.2.1 *
            rawWeight q N s c) := by ring
    _ ≤ ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
          pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) *
          pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1) *
          (2 ^ K * ((∏ i, ∏ h, primeWeight q x d N (edgeTgt s c i h)) *
            memWeight (fun xp : Particle x d => primeWeight q x d N xp.1.1) (edgeMem s c) *
            rawWeight q N s' (revChoice s c))) := mul_le_mul_of_nonneg_left hadj hk
    _ = _ := by ring
theorem eq_of_revChoice {s s' : ChainState x d Y d₀ u v r B} {c: EdgeChoice x d Y d₀ u v r}
    {S I : Finset (Fin K)} (hc : c ∈ rawChoices x d Y d₀ u v r S I)
    (hv : EdgeValid x d Y d₀ u v r B s c) (hs' : chainEdgeOut x d Y d₀ u v r B s c = s') :
    c = (fun i => ((revChoice s c).2.2.2.2 i).symm, S, s'.1,
      fun i => (s'.2.1.1 i ((revChoice s c).1 i (Fin.last _)), decide (i ∈ I)),
      fun i => ((revChoice s c).1 i).symm) := by
  obtain ⟨h₁, h₂, -⟩ := out_eq hv hs'
  obtain ⟨-, hS, hI⟩ := mem_filter.1 hc
  refine Prod.ext (funext fun i => ?_) (Prod.ext hS (Prod.ext h₁.symm
    (Prod.ext (funext fun i => ?_) (funext fun i => ?_))))
  · exact (Equiv.symm_symm _).symm
  · change c.2.2.2.1 i = (s'.2.1.1 i ((c.2.2.2.2 i).symm (Fin.last _)), decide (i ∈ I))
    rw [h₂, edgeTgt_symm', ite_eq_left rfl]
    refine Prod.ext rfl ?_
    change (c.2.2.2.1 i).2 = decide (i ∈ I)
    rw [← hI]
    cases hf : (c.2.2.2.1 i).2 <;> simp [hf]
  · exact (Equiv.symm_symm _).symm
open scoped Classical in
theorem sum_col_rawAmp_le (hq: 0 < q)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) ∧ harmonicMass (band x (d.a i)) ≤ 1)
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (S I : Finset (Fin K))
    (s' : ChainState x d Y d₀ u v r B) :
    ∑ s, ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter
        (fun c => chainEdgeOut x d Y d₀ u v r B s c = s'),
      chainMeasure q x d Y d₀ u v r B N s * rawAmp q N s c ≤
      2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' *
        ∑ c' ∈ rawChoices x d Y d₀ u v r I S, rawAmp q N s' c') := by
  classical
  have hV' : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV i).1
  have hν := primeWeight_nonneg_of hV' hb (q := q) (N := N)
  have hνpos : ∀ i, ∀ p ∈ band x (d.a i), 0 < primeWeight q x d N p := fun i p hp =>
    (primeWeight_le_two hdisj hV' hb hp).1
  have hμ0 : ∀ t : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N t :=
    fun t => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  set X := ((univ : Finset (ChainState x d Y d₀ u v r B)) ×ˢ
    rawChoices x d Y d₀ u v r S I).filter fun p =>
      chainEdgeOut x d Y d₀ u v r B p.1 p.2 = s' ∧ EdgeValid x d Y d₀ u v r B p.1 p.2 ∧
        RawDet p.1 p.2 with hX
  have hrc : ∀ p ∈ X, p.2 ∈ rawChoices x d Y d₀ u v r S I := fun p hp =>
    (mem_product.1 (mem_filter.1 hp).1).2
  have hLHS : ∑ s, ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter
      (fun c => chainEdgeOut x d Y d₀ u v r B s c = s'),
        chainMeasure q x d Y d₀ u v r B N s * rawAmp q N s c =
      ∑ p ∈ X, chainMeasure q x d Y d₀ u v r B N p.1 * rawAmp q N p.1 p.2 := by
    rw [hX, sum_filter, sum_product]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hout : chainEdgeOut x d Y d₀ u v r B t c = s'
    · by_cases hvd : EdgeValid x d Y d₀ u v r B t c ∧ RawDet t c
      · rw [ite_eq_left hout, ite_eq_left ⟨hout, hvd⟩]
      · rw [ite_eq_left hout, ite_eq_right fun h => hvd h.2]
        unfold rawAmp
        rw [ite_eq_right hvd, mul_zero]
    · rw [ite_eq_right hout, ite_eq_right fun h => hout h.1]
  have hinj : Set.InjOn (fun p : ChainState x d Y d₀ u v r B × EdgeChoice x d Y d₀ u v r =>
      revChoice p.1 p.2) X := by
    intro p hp p' hp' heq
    obtain ⟨hout, hv, -⟩ := (mem_filter.1 hp).2
    obtain ⟨hout', hv', -⟩ := (mem_filter.1 hp').2
    have hc := (mem_filter.1 (hrc p hp)).1
    have hc' := (mem_filter.1 (hrc p' hp')).1
    simp only at heq
    obtain ⟨h₁, h₂, h₃⟩ := out_eq hv hout
    obtain ⟨h₁', h₂', h₃'⟩ := out_eq hv' hout'
    have hs : p.1 = p'.1 := by
      rw [← chainEdgeOut_revChoice hdisj hc hv h₁ h₂ h₃,
        ← chainEdgeOut_revChoice hdisj hc' hv' h₁' h₂' h₃', heq]
    have hcc : p.2 = p'.2 := by
      rw [eq_of_revChoice (hrc p hp) hv hout, eq_of_revChoice (hrc p' hp') hv' hout', heq]
    exact Prod.ext hs hcc
  rw [hLHS]
  calc ∑ p ∈ X, chainMeasure q x d Y d₀ u v r B N p.1 * rawAmp q N p.1 p.2
      ≤ ∑ p ∈ X, 2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' *
          rawAmp q N s' (revChoice p.1 p.2)) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hout, hvd⟩ := (mem_filter.1 hp).2
        exact measure_mul_rawAmp_le hdisj hV hν hνpos hq (mem_filter.1 (hrc p hp)).1 hvd hout
    _ ≤ ∑ c' ∈ rawChoices x d Y d₀ u v r I S,
          2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' * rawAmp q N s' c') := by
        refine sum_le_sum_of_injOn (fun p => revChoice p.1 p.2) hinj (fun c' hc' => ?_)
          (fun p _ => le_rfl) fun c' hc' _ => ?_
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hc'
          exact revChoice_mem_rawChoices (hrc p hp)
        · exact mul_nonneg (by positivity) (mul_nonneg (hμ0 s')
            (rawAmp_nonneg hq hdisj hV' hν s' (mem_filter.1 hc').1))
    _ = 2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' *
          ∑ c' ∈ rawChoices x d Y d₀ u v r I S, rawAmp q N s' c') := by
        rw [← mul_sum, ← mul_sum]
end Column
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Filter Finset Real
variable {K: ℕ}
section Coef
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
variable (q N) in
open scoped Classical in
def rawCoef (s: ChainState x d Y d₀ u v r B) (c: EdgeChoice x d Y d₀ u v r): ℂ :=
  ((if EdgeValid x d Y d₀ u v r B s c then
      ((((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
        pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c *
        (d₀ / edgePad s c) * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
        dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) *
        plateau ((edgeDet s c / edgePad s c : ℤ) / Y))
    else 0 : ℝ) : ℂ) *
    if edgeDet s c / edgePad s c - (∏ i, edgeSrc s c i (Fin.last _) : ℕ) +
        (∏ i, (c.2.2.2.1 i).1 : ℕ) = 0 then 1 else 0
private theorem abs_dyadicBump_le' (y: ℝ): |dyadicBump y| ≤ 1 := by
  unfold dyadicBump
  have h₁ := smoothTransition.nonneg (y - 1)
  have h₂ := smoothTransition.le_one (y - 1)
  have h₃ := smoothTransition.nonneg (y / 2 - 1)
  have h₄ := smoothTransition.le_one (y / 2 - 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem norm_rawCoef_le (hq: 0 < q) (hd₀: 0 < d₀)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i))) (hν : ∀ p, 0 ≤ primeWeight q x d N p)
    (s : ChainState x d Y d₀ u v r B) {c : EdgeChoice x d Y d₀ u v r}
    (hc : c ∈ edgeChoices x d Y d₀ u v r) : ‖rawCoef q N s c‖ ≤ rawAmp q N s c := by
  classical
  have h0 := rawAmp_nonneg hq hdisj hV hν s hc
  unfold rawCoef
  by_cases hv : EdgeValid x d Y d₀ u v r B s c
  · by_cases hsh : edgeDet s c / edgePad s c - (∏ i, edgeSrc s c i (Fin.last _) : ℕ) +
        (∏ i, (c.2.2.2.1 i).1 : ℕ) = 0
    ·
      have hdet : RawDet s c := by
        unfold RawDet
        rw [← Int.mul_ediv_cancel' hv.2.2.2.2.1]
        linear_combination (edgePad s c : ℤ) * hsh
      unfold rawAmp
      rw [ite_eq_left hv, ite_eq_left hsh, ite_eq_left ⟨hv, hdet⟩, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      set w := (((padCount x + 1).factorial ^ K : ℕ) : ℝ)⁻¹ ^ 2 *
        pendingWeight q ^ pendingHits x d s.1.1 s.2.2.1 *
        pendingWeight q ^ pendingHits x d c.2.2.1.1 (edgeMem s c) * rawWeight q N s c with hw
      have hw0 : 0 ≤ w := by
        unfold rawAmp at h0
        rwa [ite_eq_left ⟨hv, hdet⟩] at h0
      have hD : 0 < (edgePad s c : ℝ) := hd₀.trans_le hv.2.2.1
      have hk : |d₀ / edgePad s c * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
          dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) *
          plateau ((edgeDet s c / edgePad s c : ℤ) / Y)| ≤ 1 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (div_pos hd₀ hD),
          abs_of_nonneg (show 0 ≤ plateau ((edgeDet s c / edgePad s c : ℤ) / Y) from
            smoothTransition.nonneg _)]
        have h₁ : d₀ / edgePad s c ≤ 1 := (div_le_one hD).2 hv.2.2.1
        have h₂ := abs_dyadicBump_le' ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y)
        have h₃ := abs_dyadicBump_le' ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y)
        have h₄ := smoothTransition.le_one (5 - |((edgeDet s c / edgePad s c : ℤ) : ℝ) / Y|)
        have h₅ : 0 ≤ d₀ / edgePad s c := (div_pos hd₀ hD).le
        calc d₀ / ↑(edgePad s c) * |dyadicBump _| * |dyadicBump _| * plateau _
            ≤ 1 * 1 * 1 * 1 := by
              gcongr <;> first | exact h₄ | exact smoothTransition.nonneg _
          _ = 1 := by ring
      calc |w * (d₀ / edgePad s c) * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
            dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) *
            plateau ((edgeDet s c / edgePad s c : ℤ) / Y)|
          = w * |d₀ / edgePad s c * dyadicBump ((∏ i, edgeSrc s c i (Fin.last _) : ℕ) / Y) *
              dyadicBump ((∏ i, (c.2.2.2.1 i).1 : ℕ) / Y) *
              plateau ((edgeDet s c / edgePad s c : ℤ) / Y)| := by
            rw [← abs_of_nonneg hw0, ← abs_mul, abs_of_nonneg hw0]
            ring_nf
        _ ≤ w * 1 := mul_le_mul_of_nonneg_left hk hw0
        _ = w := mul_one w
    · rw [ite_eq_right hsh, mul_zero, norm_zero]
      exact h0
  · rw [ite_eq_right hv, Complex.ofReal_zero, zero_mul, norm_zero]
    exact h0
end Coef
section Schur
variable {q x: ℝ} {d: Data K} {Y d₀ u v r: ℝ} {B N: ℕ}
def rawEps (q x: ℝ) (B: ℕ): ℝ :=
  16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K +
    16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-Real.log x ^ (1 / 10 : ℝ) / 4))
theorem rawEps_nonneg (hq: 0 < q) (hq₁: q < 1) (x: ℝ) (B: ℕ): 0 ≤ rawEps (K := K) q x B := by
  have := one_le_dampConst hq hq₁
  unfold rawEps
  positivity
theorem sum_rawAmp_le_rowBound (hq: 0 < q) (hq₁: q < 1) (hU: 0 < d₀ * Y * d.Hm) (hu: 0 < u)
    (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)))
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (ha : ∀ i, 1 / 10 ≤ d.a i)
    (hL : 1 ≤ Real.log x) (s : ChainState x d Y d₀ u v r B) (S I : Finset (Fin K)) :
    ∑ c ∈ rawChoices x d Y d₀ u v r S I, rawAmp q N s c ≤
      if I = ∅ then 16 * 2 ^ K else rawEps (K := K) q x B := by
  split_ifs with hI
  · subst hI
    exact sum_rawAmp_le_of_empty hq hq₁ hU hdisj hV hb s S
  · have hIn := nonempty_iff_ne_empty.2 hI
    refine (sum_rawAmp_le_of_nonempty hq hq₁ hU hu hdisj hV hb s S hIn).trans ?_
    unfold rawEps
    gcongr
    exact ha _
theorem normLe_rawChoiceOp (hq: 0 < q) (hq₁: q < 1) (hd₀: 0 < d₀) (hU: 0 < d₀ * Y * d.Hm)
    (hu : 0 < u) (hdisj : ∀ i j, i ≠ j → Disjoint (band x (d.a i)) (band x (d.a j)))
    (hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) ∧ harmonicMass (band x (d.a i)) ≤ 1)
    (hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q N p) (ha : ∀ i, 1 / 10 ≤ d.a i)
    (hL : 1 ≤ Real.log x) (hε : rawEps (K := K) q x B ≤ 16 * 2 ^ K) {S I : Finset (Fin K)}
    (hSI : (S, I) ≠ (∅, ∅)) :
    NormLe (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (fun s => chainMeasure q x d Y d₀ u v r B N s)
      (choiceOp (rawChoices x d Y d₀ u v r S I) (rawCoef q N) (chainEdgeOut x d Y d₀ u v r B))
      (Real.sqrt (2 ^ K * (16 * 2 ^ K) * rawEps (K := K) q x B)) := by
  classical
  have hV' : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) := fun i => (hV i).1
  have hν := primeWeight_nonneg_of hV' hb (q := q) (N := N)
  have hμ0 : ∀ t : ChainState x d Y d₀ u v r B, 0 ≤ chainMeasure q x d Y d₀ u v r B N t :=
    fun t => mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
  have hε0 := rawEps_nonneg (K := K) hq hq₁ x B
  set ρB : Finset (Fin K) → ℝ := fun J => if J = ∅ then 16 * 2 ^ K else rawEps (K := K) q x B
    with hρB
  have hρB0 : ∀ J, 0 ≤ ρB J := fun J => by
    simp only [hρB]
    split_ifs
    · positivity
    · exact hε0
  have hρBle : ∀ J, ρB J ≤ 16 * 2 ^ K := fun J => by
    simp only [hρB]
    split_ifs
    · exact le_rfl
    · exact hε
  have hrowB := fun s J T => sum_rawAmp_le_rowBound (N := N) (B := B) hq hq₁ hU hu hdisj hV' hb
    ha hL (Y := Y) (d₀ := d₀) (v := v) (r := r) s T J
  have hnorm := normLe_choiceOp (cs := rawChoices x d Y d₀ u v r S I) (a := rawCoef q N)
    (out := chainEdgeOut x d Y d₀ u v r B)
    (μ := fun s => chainMeasure q x d Y d₀ u v r B N s)
    (ν := fun s => chainMeasure q x d Y d₀ u v r B N s) (h := fun _ => 1) (h' := fun _ => 1)
    (R := ρB I) (C := 2 ^ K * ρB S) (hρB0 I) (by have := hρB0 S; positivity) hμ0
    (fun _ => zero_lt_one) (fun s => ?_) (fun s' => ?_)
  · refine fun f => (hnorm f).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) 2)
      (sum_nonneg fun t _ => mul_nonneg (hμ0 t) (sq_nonneg _)))
    by_cases hI : I = ∅
    · have hS : S ≠ ∅ := fun hS => hSI (by rw [hS, hI])
      simp only [hρB, hI, hS, ↓reduceIte]
      exact le_of_eq (by ring)
    · have h₁ : ρB I = rawEps (K := K) q x B := by simp only [hρB, hI, ↓reduceIte]
      rw [h₁]
      have h2 : (0 : ℝ) < 2 ^ K := by positivity
      have h3 := mul_le_mul_of_nonneg_left (hρBle S) (mul_nonneg hε0 h2.le)
      calc rawEps (K := K) q x B * (2 ^ K * ρB S) = rawEps (K := K) q x B * 2 ^ K * ρB S := by
            ring
        _ ≤ rawEps (K := K) q x B * 2 ^ K * (16 * 2 ^ K) := h3
        _ = _ := by ring
  ·
    rw [mul_one]
    refine (sum_le_sum fun c hc => ?_).trans ((hrowB s I S).trans (le_of_eq ?_))
    · rw [mul_one]
      exact norm_rawCoef_le hq hd₀ hdisj hV' hν s (mem_filter.1 hc).1
    · simp only [hρB]
  ·
    rw [mul_one]
    calc ∑ s, ∑ c ∈ rawChoices x d Y d₀ u v r S I with chainEdgeOut x d Y d₀ u v r B s c = s',
          chainMeasure q x d Y d₀ u v r B N s * ‖rawCoef q N s c‖ * 1
        ≤ ∑ s, ∑ c ∈ (rawChoices x d Y d₀ u v r S I).filter
            (fun c => chainEdgeOut x d Y d₀ u v r B s c = s'),
            chainMeasure q x d Y d₀ u v r B N s * rawAmp q N s c := by
          refine sum_le_sum fun s _ => sum_le_sum fun c hc => ?_
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (norm_rawCoef_le hq hd₀ hdisj hV' hν s
            (mem_filter.1 (mem_filter.1 hc).1).1) (hμ0 s)
      _ ≤ 2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' *
            ∑ c' ∈ rawChoices x d Y d₀ u v r I S, rawAmp q N s' c') :=
          sum_col_rawAmp_le hq hdisj hV hb S I s'
      _ ≤ 2 ^ K * (chainMeasure q x d Y d₀ u v r B N s' * ρB S) := by
          gcongr
          · exact hμ0 s'
          · exact hrowB s' S I
      _ = 2 ^ K * ρB S * chainMeasure q x d Y d₀ u v r B N s' := by ring
end Schur
private theorem dampDefect_mem_Icc' {q: ℝ} (hq: 0 < q) (hq₁: q < 1) (N j: ℕ) :
    0 ≤ dampDefect q N j ∧ dampDefect q N j ≤ 1 := by
  have hs : Real.sqrt q ≤ 1 := Real.sqrt_le_one.2 hq₁.le
  unfold dampDefect
  split_ifs <;> constructor <;> linarith [Real.sqrt_nonneg q]
private theorem half_le_baseline' {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {N p: ℕ}
    (hp : 2 * N + 1 ≤ p) : 1 / 2 ≤ baseline q N p := by
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hNp : 2 * ((N : ℝ) + 1) ≤ p + 1 := by exact_mod_cast (show 2 * (N + 1) ≤ p + 1 by omega)
  have hsum : ∑ j ∈ range (N + 1), dampDefect q N j ≤ (N : ℝ) + 1 :=
    calc ∑ j ∈ range (N + 1), dampDefect q N j ≤ ∑ _j ∈ range (N + 1), (1 : ℝ) :=
          sum_le_sum fun j _ => (dampDefect_mem_Icc' hq hq₁ N j).2
      _ = (N : ℝ) + 1 := by simp
  have h₁ : ((p : ℝ) + 1)⁻¹ * ∑ j ∈ range (N + 1), dampDefect q N j ≤ 1 / 2 := by
    rw [inv_mul_le_iff₀ hp1]
    linarith
  unfold baseline
  linarith
private theorem eventually_two_mul_add_one_le' {C CX alo ahi g: ℝ} (halo: 1 / 10 < alo) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d →
      ∀ p ∈ bandPrimes x d, 2 * (2 * momentPower x) + 1 ≤ p := by
  have hL := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_rpow_lt_of_mem_band (by linarith : 0 < alo) 1,
    hL.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hbig hs8 hL0 d hd p hp
  obtain ⟨i, -, hpi⟩ := mem_biUnion.1 hp
  have hLp := hbig (d.a i) (hd.window i).1 p hpi
  rw [Real.rpow_one] at hLp
  set s := Real.log x ^ (1 / 2 : ℝ) with hs
  have hs8' : 8 ≤ s := hs8
  have hss : s * s = Real.log x := by
    rw [hs, ← Real.rpow_add hL0]
    norm_num
  have hR : (momentPower x : ℝ) < s / 2 + 1 := by
    unfold momentPower
    exact Nat.ceil_lt_add_one (by linarith)
  have h8 : 8 * s ≤ s * s := mul_le_mul_of_nonneg_right hs8' (by linarith)
  have : ((2 * (2 * momentPower x) + 1 : ℕ) : ℝ) < p := by
    push_cast
    linarith
  exact_mod_cast this.le
theorem eventually_rawEps_small {q: ℝ} (hq: 0 < q) (hq₁: q < 1) {G: ℝ} (hG: 0 < G)
    (hK : 200 * (G + 3) ≤ (K : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ B : ℕ, (B : ℝ) ≤ Real.log x ^ 3 →
      2 ^ K * (16 * 2 ^ K) * rawEps (K := K) q x B ≤ (Real.log x ^ (-(G + 1))) ^ 2 ∧
        rawEps (K := K) q x B ≤ 16 * 2 ^ K := by
  have hdC := one_le_dampConst hq hq₁
  set κ : ℝ := 2 ^ K * (16 * 2 ^ K) with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    nlinarith
  set c₁ : ℝ := κ * 16 * (4 * dampConst q) ^ K with hc₁
  set c₂ : ℝ := κ * 16 * 3 ^ K * 2 ^ K with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set A : ℝ := 3 * K + 2 * G + 2 with hA
  have hexp := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * A) (1 / 4)
    (by norm_num)).comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      Real.tendsto_log_atTop)).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * c₂) by
        positivity))
  filter_upwards [hexp, Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * c₁))]
    with x hx hLc B hB
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := le_of_max_le_left hLc
  have hLc₁ : 2 * c₁ ≤ L := le_of_max_le_right hLc
  have hL0 : 0 < L := by linarith
  have hx' : L ^ A * Real.exp (-(L ^ (1 / 10 : ℝ)) / 4) < 1 / (2 * c₂) := by
    have h := hx
    simp only [Function.comp] at h
    rw [← Real.rpow_mul hL0.le, show 1 / 10 * (10 * A) = A by ring,
      show -(1 / 4 : ℝ) * L ^ (1 / 10 : ℝ) = -(L ^ (1 / 10 : ℝ)) / 4 by ring] at h
    exact h
  have hM : L ^ (2 * G + 6) ≤ ((padCount x + 1 : ℕ) : ℝ) ^ K := by
    have hM₁ : L ^ (1 / 100 : ℝ) ≤ ((padCount x + 1 : ℕ) : ℝ) := by
      unfold padCount
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc L ^ (2 * G + 6) ≤ L ^ ((K : ℝ) / 100) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ = (L ^ (1 / 100 : ℝ)) ^ K := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
          ring_nf
      _ ≤ ((padCount x + 1 : ℕ) : ℝ) ^ K :=
          pow_le_pow_left₀ (Real.rpow_nonneg hL0.le _) hM₁ K
  have hMpos : 0 < ((padCount x + 1 : ℕ) : ℝ) ^ K := by positivity
  have hpow : ∀ a b : ℝ, L ^ a * L ^ b = L ^ (a + b) := fun a b => (Real.rpow_add hL0 a b).symm
  have hL3 : L ^ 3 = L ^ (3 : ℝ) := (Real.rpow_natCast L 3).symm
  have hsq : (L ^ (-(G + 1))) ^ 2 = L ^ (-(2 * G + 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    ring_nf
  have ht₁ : κ * (16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K) ≤
      L ^ (-(2 * G + 2)) / 2 := by
    have hBM : (B : ℝ) / ((padCount x + 1 : ℕ) : ℝ) ^ K ≤ L ^ (-(2 * G + 3)) := by
      rw [div_le_iff₀ hMpos]
      calc (B : ℝ) ≤ L ^ (3 : ℝ) := hL3 ▸ hB
        _ = L ^ (-(2 * G + 3)) * L ^ (2 * G + 6) := by rw [hpow]; ring_nf
        _ ≤ L ^ (-(2 * G + 3)) * ((padCount x + 1 : ℕ) : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hL0.le _)
    calc κ * (16 * (4 * dampConst q) ^ K * B / ((padCount x + 1 : ℕ) : ℝ) ^ K)
        = c₁ * ((B : ℝ) / ((padCount x + 1 : ℕ) : ℝ) ^ K) := by rw [hc₁]; ring
      _ ≤ c₁ * L ^ (-(2 * G + 3)) := mul_le_mul_of_nonneg_left hBM (by positivity)
      _ = c₁ * L ^ (-(1 : ℝ)) * L ^ (-(2 * G + 2)) := by
          rw [mul_assoc c₁ (L ^ (-(1 : ℝ))), hpow]
          ring_nf
      _ ≤ 1 / 2 * L ^ (-(2 * G + 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL0.le _)
          rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hL0]
          linarith
      _ = L ^ (-(2 * G + 2)) / 2 := by ring
  have ht₂ : κ * (16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-L ^ (1 / 10 : ℝ) / 4))) ≤
      L ^ (-(2 * G + 2)) / 2 := by
    have h2B : 2 * (B : ℝ) + 1 ≤ 3 * L ^ 3 := by
      have : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL1
      linarith
    have hLK : (3 * L ^ 3) ^ K = 3 ^ K * L ^ (3 * (K : ℝ)) := by
      rw [mul_pow, ← pow_mul, ← Real.rpow_natCast L (3 * K)]
      push_cast
      ring_nf
    have hE := Real.exp_pos (-L ^ (1 / 10 : ℝ) / 4)
    calc κ * (16 * (2 * B + 1) ^ K * (2 ^ K * Real.exp (-L ^ (1 / 10 : ℝ) / 4)))
        ≤ κ * (16 * (3 * L ^ 3) ^ K * (2 ^ K * Real.exp (-L ^ (1 / 10 : ℝ) / 4))) := by
          gcongr
      _ = c₂ * (L ^ A * Real.exp (-(L ^ (1 / 10 : ℝ)) / 4)) * L ^ (-(2 * G + 2)) := by
          have hLA : L ^ A * L ^ (-(2 * G + 2)) = L ^ (3 * (K : ℝ)) := by
            rw [hpow, hA]
            ring_nf
          rw [show c₂ * (L ^ A * Real.exp (-(L ^ (1 / 10 : ℝ)) / 4)) * L ^ (-(2 * G + 2)) =
            c₂ * Real.exp (-(L ^ (1 / 10 : ℝ)) / 4) * (L ^ A * L ^ (-(2 * G + 2))) by ring,
            hLA, hLK, hc₂, neg_div]
          ring
      _ ≤ c₂ * (1 / (2 * c₂)) * L ^ (-(2 * G + 2)) := by gcongr
      _ = L ^ (-(2 * G + 2)) / 2 := by field_simp
  have hmain : κ * rawEps (K := K) q x B ≤ (L ^ (-(G + 1))) ^ 2 := by
    rw [hsq, rawEps, mul_add]
    linarith
  refine ⟨hmain, ?_⟩
  have h1 : (L ^ (-(G + 1))) ^ 2 ≤ 1 :=
    pow_le_one₀ (Real.rpow_nonneg hL0.le _) (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith))
  have hε0 := rawEps_nonneg (K := K) hq hq₁ x B
  have : rawEps (K := K) q x B ≤ 1 := by nlinarith
  have : (1 : ℝ) ≤ 16 * 2 ^ K := by
    have : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
    linarith
  linarith
theorem eventually_rawChoiceOp_normLe {q C CX alo ahi Dstar g: ℝ} (hq: 0 < q) (hq₁: q < 1)
    (hC : 0 < C) (hD : 0 < Dstar) (halo : 1 / 10 < alo) (hK : bandThreshold Dstar C ≤ K)
    (hg : 0 < g) :
    ∀ᶠ x : ℝ in atTop, ∀ d : Data K, Admissible C CX alo ahi g x d → ∀ j k : ℕ, ∀ u v r : ℝ,
      (2 : ℝ) ^ k * 2 ^ j * d.Hm ≤ u →
      ∀ B N : ℕ, (B : ℝ) ≤ Real.log x ^ 3 → N = 2 * momentPower x →
      ∀ S I : Finset (Fin K), (S, I) ≠ (∅, ∅) →
        NormLe (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (fun s => chainMeasure q x d (2 ^ j) (2 ^ k) u v r B N s)
          (choiceOp (rawChoices x d (2 ^ j) (2 ^ k) u v r S I) (rawCoef q N)
            (chainEdgeOut x d (2 ^ j) (2 ^ k) u v r B))
          (Real.log x ^ (-(edgePrec Dstar C + 1))) := by
  set G := edgePrec Dstar C with hGdef
  have hG : 0 < G := by
    rw [hGdef]
    unfold edgePrec momentPrec squarePrec
    linarith
  have hK' : 200 * (G + 3) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK)
  filter_upwards [eventually_rawEps_small (K := K) hq hq₁ hG hK',
    eventually_band_disjoint hg, eventually_harmonicMass_band halo.le,
    eventually_two_mul_add_one_le' (C := C) (CX := CX) (ahi := ahi) (g := g) halo,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with x hsmall hdisjx hVx hbig hL1 hx0 d hd j k u v r hu B N hB hN S I hSI
  subst hN
  obtain ⟨hκε, hε⟩ := hsmall B hB
  have hdisj : ∀ i i', i ≠ i' → Disjoint (band x (d.a i)) (band x (d.a i')) := by
    intro i i' hii
    rcases lt_or_gt_of_ne hii with h | h
    · exact hdisjx _ _ (hd.gap i i' h)
    · exact (hdisjx _ _ (hd.gap i' i h)).symm
  have hV : ∀ i, 1 / 2 ≤ harmonicMass (band x (d.a i)) ∧ harmonicMass (band x (d.a i)) ≤ 1 :=
    fun i => hVx _ (hd.window i).1
  have hb : ∀ p ∈ bandPrimes x d, 1 / 2 ≤ baseline q (2 * momentPower x) p :=
    fun p hp => half_le_baseline' hq hq₁ (hbig d hd p hp)
  have ha : ∀ i, 1 / 10 ≤ d.a i := fun i => halo.le.trans (hd.window i).1
  have hHm : 0 < d.Hm := (Real.rpow_pos_of_pos hx0 _).trans_le hd.Hm_ge
  have hU : 0 < (2 : ℝ) ^ k * 2 ^ j * d.Hm := by positivity
  have hnorm := normLe_rawChoiceOp (N := 2 * momentPower x) (v := v) (r := r) hq hq₁
    (by positivity : (0 : ℝ) < 2 ^ k) hU (hU.trans_le hu) hdisj hV hb ha hL1 hε hSI
  have hL0 : 0 < Real.log x := by linarith
  refine fun f => (hnorm f).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ 2)
    (sum_nonneg fun t _ => mul_nonneg ?_ (sq_nonneg _)))
  · rw [← Real.sqrt_sq (Real.rpow_nonneg hL0.le (-(G + 1)))]
    exact Real.sqrt_le_sqrt hκε
  · have hν := primeWeight_nonneg_of (fun i => (hV i).1) hb (q := q)
    exact mul_nonneg (prod_nonneg fun i _ => prod_nonneg fun h _ => hν _)
      (memWeight_nonneg (fun xp => hν _) _)
end Erdos408.OneSided
end
end

section
noncomputable section
namespace Erdos408.OneSided
open Finset Real
variable {K: ℕ}
def VisitBad (x: ℝ) (d: Data K) (Y U V: ℝ) {J: ℕ} (p: Lists K J) (n: ℕ) (z: ℤ × ℤ)
    (i : ℕ × ℕ × ℕ) : Prop :=
  Int.gcd z.1 z.2 = 1 ∧ (UFace U n z i ∨ VFace U V n z i ∨ Breakpoint x d Y p n z i)
theorem add_one_div_le {i m n: ℕ} (hn: 1 ≤ n) (hi: i < m * n) :
    ((i : ℝ) + 1) / n ≤ m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  exact_mod_cast (show i + 1 ≤ m * n by omega)
theorem lineMap_mem_Ico {a b y y' t: ℝ} (hy: a ≤ y) (hy' : y < b) (hz: a ≤ y')
    (hz' : y' < b) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : a ≤ y + t * (y' - y) ∧ y + t * (y' - y) < b := by
  constructor
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 hz), mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 hy)]
  · rcases ht₀.eq_or_lt with rfl | ht
    · linarith
    · nlinarith [mul_pos ht (sub_pos.2 hz'), mul_nonneg (sub_nonneg.2 ht₁) (sub_pos.2 hy').le]
theorem inCube_lineMap {U V: ℝ} {n: ℕ} {i: ℕ × ℕ × ℕ} {u v r u' v' r' t: ℝ}
    (hP : InCube U V n i u v r) (hQ : InCube U V n i u' v' r') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InCube U V n i (u + t * (u' - u)) (v + t * (v' - v)) (r + t * (r' - r)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hP
  obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆'⟩ := hQ
  obtain ⟨hu, hu'⟩ := lineMap_mem_Ico h₁ h₂ h₁' h₂' ht.1 ht.2
  obtain ⟨hv, hv'⟩ := lineMap_mem_Ico h₃ h₄ h₃' h₄' ht.1 ht.2
  obtain ⟨hr, hr'⟩ := lineMap_mem_Ico h₅ h₆ h₅' h₆' ht.1 ht.2
  exact ⟨hu, hu', hv, hv', hr, hr'⟩
theorem inCube_bounds {U V: ℝ} (hU: 0 < U) (hV: 0 < V) {n: ℕ} (hn: 1 ≤ n)
    {i : ℕ × ℕ × ℕ} (hi₁ : i.1 < 15 * n) (hi₂ : i.2.1 < n) (hi₃ : i.2.2 < n) {u v r : ℝ}
    (hP : InCube U V n i u v r) :
    U ≤ u ∧ u ≤ 16 * U ∧ V ≤ v ∧ v ≤ 2 * V ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hP
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ := add_one_div_le hn hi₁
  have e₂ := add_one_div_le hn (show i.2.1 < 1 * n by omega)
  have e₃ := add_one_div_le hn (show i.2.2 < 1 * n by omega)
  have f₁ : (0 : ℝ) ≤ i.1 / n := by positivity
  have f₂ : (0 : ℝ) ≤ i.2.1 / n := by positivity
  have f₃ : (0 : ℝ) ≤ i.2.2 / n := by positivity
  push_cast at e₁ e₂ e₃
  refine ⟨?_, ?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
theorem tau_mem_of_uCond {U u τ: ℝ} (hU: 0 < U) (hu: U ≤ u) (hu' : u ≤ 16 * U)
    (h₁ : U ≤ u * τ) (h₂ : u * τ ≤ 16 * U) : 1 / 16 ≤ τ ∧ τ ≤ 16 := by
  have hu0 : 0 < u := by linarith
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hu0]
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_left hc hu0]
set_option maxHeartbeats 800000 in
theorem visitBad_of_ne {x: ℝ} {d: Data K} {Y d₀ U V: ℝ} (hU: 0 < U) (hV: 0 < V) {J: ℕ}
    {p : Lists K J} {n : ℕ} (hn : 1 ≤ n) {i : ℕ × ℕ × ℕ} (hi₁ : i.1 < 15 * n)
    (hi₂ : i.2.1 < n) (hi₃ : i.2.2 < n) (z : ℤ × ℤ) {u v r u' v' r' : ℝ}
    (hP : InCube U V n i u v r) (hQ : InCube U V n i u' v' r')
    (hne : ¬((z ∈ rootPositions U V u v r ∧ GoodFirst Y d₀ (tau r (complement z) / tau r z) p ∧
        GoodSecond x d d₀ (tau r (complement z) / tau r z) p) ↔
      (z ∈ rootPositions U V u' v' r' ∧ GoodFirst Y d₀ (tau r' (complement z) / tau r' z) p ∧
        GoodSecond x d d₀ (tau r' (complement z) / tau r' z) p))) :
    VisitBad x d Y U V p n z i := by
  obtain ⟨hu₁, hu₂, -, -, -, -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ hP
  obtain ⟨hu₁', hu₂', -, -, -, -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ hQ
  have hmem : ∀ u v r, z ∈ rootPositions U V u v r ↔
      ((z ∈ Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ
          Icc (-(rootBound U V : ℤ)) (rootBound U V) ∧ Int.gcd z.1 z.2 = 1) ∧
        (U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U) ∧
        (V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V)) := by
    intro u v r
    simp only [rootPositions, mem_filter]
    tauto
  simp only [hmem] at hne
  by_cases hB : z ∈ Icc (-(rootBound U V : ℤ)) (rootBound U V) ×ˢ
      Icc (-(rootBound U V : ℤ)) (rootBound U V) ∧ Int.gcd z.1 z.2 = 1
  swap
  · exact absurd (iff_of_false (fun h => hB h.1.1) fun h => hB h.1.1) hne
  refine ⟨hB.2, ?_⟩
  by_cases hu : (U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U) ↔
      (U ≤ u' * tau r' z ∧ u' * tau r' z ≤ 16 * U)
  swap
  ·
    left
    have hcont : ContinuousOn (fun t : ℝ => (u + t * (u' - u)) * tau (r + t * (r' - r)) z)
        (Set.Icc 0 1) := by
      unfold tau
      fun_prop
    obtain ⟨t, ht, hft⟩ := exists_eq_of_mem_Icc_ne hcont (lo := U) (hi := 16 * U)
      (by simpa using hu)
    obtain ⟨h₁, h₂, -, -, h₅, h₆⟩ := inCube_lineMap hP hQ ht
    exact ⟨_, _, h₁, h₂, h₅, h₆, hft⟩
  by_cases huc : U ≤ u * tau r z ∧ u * tau r z ≤ 16 * U
  swap
  · exact absurd (iff_of_false (fun h => huc h.1.2.1) fun h => huc (hu.2 h.1.2.1)) hne
  have huc' := hu.1 huc
  obtain ⟨hτ₁, hτ₂⟩ := tau_mem_of_uCond hU hu₁ hu₂ huc.1 huc.2
  obtain ⟨hτ₁', hτ₂'⟩ := tau_mem_of_uCond hU hu₁' hu₂' huc'.1 huc'.2
  by_cases hv : (V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V) ↔
      (V ≤ v' * tau r' z + z.2 / u' ∧ v' * tau r' z + z.2 / u' ≤ 2 * V)
  swap
  ·
    right; left
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t * (u' - u) ≠ 0 := fun t ht => by
      obtain ⟨h₁, -, -, -, -, -⟩ := inCube_lineMap hP hQ ht
      obtain ⟨h₁', -⟩ := inCube_bounds hU hV hn hi₁ hi₂ hi₃ (inCube_lineMap hP hQ ht)
      linarith
    have hcont : ContinuousOn (fun t : ℝ => (v + t * (v' - v)) * tau (r + t * (r' - r)) z +
        z.2 / (u + t * (u' - u))) (Set.Icc 0 1) := by
      have hd : Continuous (fun t : ℝ => u + t * (u' - u)) := continuous_const.add (continuous_id.mul continuous_const)
      have hn : Continuous (fun t : ℝ => (v + t * (v' - v)) * tau (r + t * (r' - r)) z) := by unfold tau; fun_prop
      exact hn.continuousOn.add ((continuousOn_const : ContinuousOn (fun _ : ℝ => (z.2 : ℝ)) (Set.Icc 0 1)).div hd.continuousOn hpos)
    obtain ⟨t, ht, hft⟩ := exists_eq_of_mem_Icc_ne hcont (lo := V) (hi := 2 * V)
      (by simpa using hv)
    refine ⟨_, _, _, inCube_lineMap hP hQ ht, ?_, hft⟩
    rw [tau_lineMap]
    nlinarith [ht.1, ht.2]
  by_cases hvc : V ≤ v * tau r z + z.2 / u ∧ v * tau r z + z.2 / u ≤ 2 * V
  swap
  · exact absurd (iff_of_false (fun h => hvc h.1.2.2) fun h => hvc (hv.2 h.1.2.2)) hne
  right; right
  have hne' := fun h => hne (and_congr (iff_of_true ⟨hB, huc, hvc⟩ ⟨hB, huc', hv.1 hvc⟩) h)
  have hτ : ∀ s ∈ Set.uIcc r r', 1 / 16 ≤ tau s z := fun s hs =>
    (le_min hτ₁ hτ₁').trans (min_le_tau_of_mem_uIcc hs z)
  obtain ⟨a, ha, s, hs, hbr⟩ := exists_breakpoint d₀ (fun s hs => by linarith [hτ s hs]) hne'
  obtain ⟨-, -, -, -, h₅, h₆⟩ := hP
  obtain ⟨-, -, -, -, h₅', h₆'⟩ := hQ
  rw [Set.mem_uIcc] at hs
  refine ⟨a, ha, s, ?_, ?_, hτ s (Set.mem_uIcc.2 hs), hbr⟩
  · rcases hs with ⟨hs, -⟩ | ⟨hs, -⟩ <;> linarith
  · rcases hs with ⟨-, hs⟩ | ⟨-, hs⟩ <;> linarith
open scoped Classical in
theorem card_filter_prod_eq {a b c: ℕ} (P: ℕ × ℕ × ℕ → Prop) :
    (((range a ×ˢ range b ×ˢ range c).filter P).card : ℝ) =
      ∑ i₁ ∈ range a, ∑ i₂ ∈ range b, ∑ i₃ ∈ range c, if P (i₁, i₂, i₃) then 1 else 0 := by
  rw [card_filter, Nat.cast_sum, sum_product]
  refine sum_congr rfl fun i₁ _ => ?_
  rw [sum_product]
  push_cast
  rfl
open scoped Classical in
theorem card_filter_prod_le₁ {a b c: ℕ} {P: ℕ × ℕ × ℕ → Prop} {B: ℝ}
    (h : ∀ i₂ i₃, (((range a).filter fun i₁ => P (i₁, i₂, i₃)).card : ℝ) ≤ B) :
    (((range a ×ˢ range b ×ˢ range c).filter P).card : ℝ) ≤ b * c * B := by
  rw [card_filter_prod_eq, sum_comm]
  calc ∑ i₂ ∈ range b, ∑ i₁ ∈ range a, ∑ i₃ ∈ range c,
        (if P (i₁, i₂, i₃) then (1 : ℝ) else 0)
      = ∑ i₂ ∈ range b, ∑ i₃ ∈ range c,
          (((range a).filter fun i₁ => P (i₁, i₂, i₃)).card : ℝ) := by
        refine sum_congr rfl fun i₂ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i₃ _ => ?_
        rw [card_filter, Nat.cast_sum]
        push_cast
        rfl
    _ ≤ ∑ _i₂ ∈ range b, ∑ _i₃ ∈ range c, B := sum_le_sum fun i₂ _ => sum_le_sum fun i₃ _ => h i₂ i₃
    _ = b * c * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
open scoped Classical in
theorem card_filter_prod_le₂ {a b c: ℕ} {P: ℕ × ℕ × ℕ → Prop} {B: ℝ}
    (h : ∀ i₁ i₃, (((range b).filter fun i₂ => P (i₁, i₂, i₃)).card : ℝ) ≤ B) :
    (((range a ×ˢ range b ×ˢ range c).filter P).card : ℝ) ≤ a * c * B := by
  rw [card_filter_prod_eq]
  calc ∑ i₁ ∈ range a, ∑ i₂ ∈ range b, ∑ i₃ ∈ range c,
        (if P (i₁, i₂, i₃) then (1 : ℝ) else 0)
      = ∑ i₁ ∈ range a, ∑ i₃ ∈ range c,
          (((range b).filter fun i₂ => P (i₁, i₂, i₃)).card : ℝ) := by
        refine sum_congr rfl fun i₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i₃ _ => ?_
        rw [card_filter, Nat.cast_sum]
        push_cast
        rfl
    _ ≤ ∑ _i₁ ∈ range a, ∑ _i₃ ∈ range c, B := sum_le_sum fun i₁ _ => sum_le_sum fun i₃ _ => h i₁ i₃
    _ = a * c * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
open scoped Classical in
theorem card_filter_prod_le₃ {a b c: ℕ} {P: ℕ × ℕ × ℕ → Prop} {B: ℝ}
    (h : ∀ i₁ i₂, (((range c).filter fun i₃ => P (i₁, i₂, i₃)).card : ℝ) ≤ B) :
    (((range a ×ˢ range b ×ˢ range c).filter P).card : ℝ) ≤ a * b * B := by
  rw [card_filter_prod_eq]
  calc ∑ i₁ ∈ range a, ∑ i₂ ∈ range b, ∑ i₃ ∈ range c,
        (if P (i₁, i₂, i₃) then (1 : ℝ) else 0)
      = ∑ i₁ ∈ range a, ∑ i₂ ∈ range b,
          (((range c).filter fun i₃ => P (i₁, i₂, i₃)).card : ℝ) := by
        refine sum_congr rfl fun i₁ _ => sum_congr rfl fun i₂ _ => ?_
        rw [card_filter, Nat.cast_sum]
        push_cast
        rfl
    _ ≤ ∑ _i₁ ∈ range a, ∑ _i₂ ∈ range b, B := sum_le_sum fun i₁ _ => sum_le_sum fun i₂ _ => h i₁ i₂
    _ = a * b * B := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
theorem abs_sub_le_of_mem_cell {n i: ℕ} {s t: ℝ} (hs: (i: ℝ) / n ≤ s)
    (hs' : s < ((i : ℝ) + 1) / n) (ht : (i : ℝ) / n ≤ t) (ht' : t < ((i : ℝ) + 1) / n) :
    |s - t| ≤ 1 / n := by
  have h : ((i : ℝ) + 1) / n = i / n + 1 / n := by ring
  rw [abs_le]
  constructor <;> linarith
theorem abs_sub_le_of_mem_cell' {n i: ℕ} {U s t: ℝ} (hs: (1 + (i: ℝ) / n) * U ≤ s)
    (hs' : s < (1 + ((i : ℝ) + 1) / n) * U) (ht : (1 + (i : ℝ) / n) * U ≤ t)
    (ht' : t < (1 + ((i : ℝ) + 1) / n) * U) : |s - t| ≤ U / n := by
  have h : (1 + ((i : ℝ) + 1) / n) * U = (1 + i / n) * U + U / n := by ring
  rw [abs_le]
  constructor <;> linarith
end Erdos408.OneSided
end
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
