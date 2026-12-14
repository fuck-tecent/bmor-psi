import Mathlib

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.Combinatorics.Distances.PolynomialIsolation
noncomputable section
namespace OAI
noncomputable section
open scoped BigOperators Topology
namespace ErdosDistinctDistances
abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
def distances {d : ℕ} (P : Finset (Point d)) : Finset ℝ := by
  classical
  exact P.offDiag.image (fun pq => dist pq.1 pq.2)
variable {d : ℕ} {P Q : Finset (Point d)}
@[simp] theorem mem_distances {r : ℝ} :
    r ∈ distances P ↔ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ dist p q = r := by
  classical
  simp only [distances, Finset.mem_image, Finset.mem_offDiag]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq, hpq⟩, hr⟩
    exact ⟨p, hp, q, hq, hpq, hr⟩
  · rintro ⟨p, hp, q, hq, hpq, hr⟩
    exact ⟨(p, q), ⟨hp, hq, hpq⟩, hr⟩
theorem coe_distances (P : Finset (Point d)) :
    (distances P : Set ℝ) =
      {r | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ‖p - q‖ = r} := by
  ext r
  simp [mem_distances, dist_eq_norm]
theorem distance_pos {r : ℝ} (hr : r ∈ distances P) : 0 < r := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := mem_distances.mp hr
  exact dist_pos.mpr hpq
@[simp] theorem zero_not_mem_distances (P : Finset (Point d)) :
    (0 : ℝ) ∉ distances P := by
  intro h
  exact (lt_irrefl (0 : ℝ)) (distance_pos h)
theorem distances_mono (h : P ⊆ Q) : distances P ⊆ distances Q := by
  intro r hr
  obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_distances.mp hr
  exact mem_distances.mpr ⟨p, h hp, q, h hq, hpq, rfl⟩
theorem distances_nonempty (hP : 2 ≤ P.card) : (distances P).Nonempty := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hP
  exact ⟨dist p q, mem_distances.mpr ⟨p, hp, q, hq, hpq, rfl⟩⟩
theorem one_le_card_distances (hP : 2 ≤ P.card) : 1 ≤ (distances P).card :=
  (distances_nonempty hP).card_pos
theorem failure_gives_regime (hd : 3 ≤ d)
    (hfail : ¬ ∃ c : ℝ, 0 < c ∧
      ∀ P : Finset (Point d), 2 ≤ P.card →
        c * (P.card : ℝ) ^ (2 / (d : ℝ)) ≤ (distances P).card) :
    ∃ P : ℕ → Finset (Point d),
      (∀ k, 2 ≤ (P k).card) ∧
      Filter.Tendsto (fun k => (P k).card) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun k => (1 + ((distances (P k)).card : ℝ)) /
          ((P k).card : ℝ) ^ (2 / (d : ℝ)))
        Filter.atTop (𝓝 0) := by
  classical
  have hf : ∀ c : ℝ, 0 < c → ∃ P : Finset (Point d),
      2 ≤ P.card ∧ (distances P).card < c * (P.card : ℝ) ^ (2 / (d : ℝ)) := by
    push Not at hfail
    exact hfail
  have hchoice : ∀ k : ℕ, ∃ P : Finset (Point d), 2 ≤ P.card ∧
      (distances P).card < (1 / ((k : ℝ) + 1)) *
        (P.card : ℝ) ^ (2 / (d : ℝ)) := by
    intro k
    exact hf _ (by positivity)
  choose P hP hm using hchoice
  have hn (k : ℕ) : (2 : ℝ) ≤ (P k).card := by exact_mod_cast hP k
  have hA (k : ℕ) : 0 < ((P k).card : ℝ) ^ (2 / (d : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith [hn k]) _
  have hM (k : ℕ) : (1 : ℝ) ≤ (distances (P k)).card := by
    exact_mod_cast one_le_card_distances (hP k)
  have he : 2 / (d : ℝ) ≤ 1 := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    apply (div_le_one (by linarith : (0 : ℝ) < d)).mpr
    linarith
  have hkA (k : ℕ) : (k : ℝ) + 1 < ((P k).card : ℝ) ^ (2 / (d : ℝ)) := by
    have h : (1 : ℝ) < ((P k).card : ℝ) ^ (2 / (d : ℝ)) / ((k : ℝ) + 1) := by
      simpa [div_eq_mul_inv, mul_comm] using lt_of_le_of_lt (hM k) (hm k)
    simpa using (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mp h
  have hkn (k : ℕ) : k ≤ (P k).card := by
    have hpow := Real.rpow_le_self_of_one_le (by linarith [hn k] : (1 : ℝ) ≤ (P k).card) he
    have : (k : ℝ) ≤ (P k).card := by linarith [hkA k]
    exact_mod_cast this
  refine ⟨P, hP, Filter.tendsto_atTop_mono hkn Filter.tendsto_id, ?_⟩
  apply squeeze_zero
  · intro k
    exact div_nonneg (by positivity) (hA k).le
  · intro k
    apply le_of_lt
    apply (div_lt_iff₀ (hA k)).mpr
    calc
      1 + ((distances (P k)).card : ℝ) ≤ 2 * (distances (P k)).card := by
        linarith [hM k]
      _ < 2 * ((1 / ((k : ℝ) + 1)) * ((P k).card : ℝ) ^ (2 / (d : ℝ))) :=
        mul_lt_mul_of_pos_left (hm k) (by norm_num)
      _ = (2 / ((k : ℝ) + 1)) * ((P k).card : ℝ) ^ (2 / (d : ℝ)) := by ring
  · convert tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ) using 1 <;>
      simp [div_eq_mul_inv]
theorem regime_precludes_bound (P : ℕ → Finset (Point d))
    (hP : ∀ k, 2 ≤ (P k).card)
    (hlim : Filter.Tendsto
      (fun k => (1 + ((distances (P k)).card : ℝ)) /
        ((P k).card : ℝ) ^ (2 / (d : ℝ))) Filter.atTop (𝓝 0)) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ Q : Finset (Point d), 2 ≤ Q.card →
        c * (Q.card : ℝ) ^ (2 / (d : ℝ)) ≤ (distances Q).card := by
  rintro ⟨c, hc, hb⟩
  have hcle : c ≤ 0 := ge_of_tendsto' hlim fun k => by
    have hn : (0 : ℝ) < (P k).card := by
      exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hP k)
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn _)).mpr
    linarith [hb (P k) (hP k)]
  exact (not_le_of_gt hc) hcle
def complexPoint (p : Point d) : Fin d → ℂ := fun i => (p i : ℂ)
def squaredDistancePolynomial (p : Point d) : MvPolynomial (Fin d) ℂ :=
  ∑ i : Fin d, (MvPolynomial.X i - MvPolynomial.C ((p i : ℝ) : ℂ)) ^ 2
theorem eval_squaredDistancePolynomial (p q : Point d) :
    MvPolynomial.eval (complexPoint q) (squaredDistancePolynomial p) =
      (dist p q : ℂ) ^ 2 := by
  simp only [squaredDistancePolynomial, map_sum, map_pow, map_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C, complexPoint]
  norm_cast
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sub_sq_comm]
theorem degree_squaredDistancePolynomial (p : Point d) :
    (squaredDistancePolynomial p).totalDegree ≤ 2 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  have h : (MvPolynomial.X i - MvPolynomial.C ((p i : ℝ) : ℂ)).totalDegree ≤ 1 := by
    simpa using MvPolynomial.totalDegree_sub
      (MvPolynomial.X i) (MvPolynomial.C ((p i : ℝ) : ℂ))
  calc
    _ ≤ 2 * (MvPolynomial.X i - MvPolynomial.C ((p i : ℝ) : ℂ)).totalDegree :=
      MvPolynomial.totalDegree_pow _ _
    _ ≤ 2 * 1 := Nat.mul_le_mul_left _ h
    _ = 2 := rfl
def separatorFactor (p : Point d) (r : ℝ) : MvPolynomial (Fin d) ℂ :=
  (squaredDistancePolynomial p - MvPolynomial.C ((r : ℂ) ^ 2)) *
    MvPolynomial.C ((-((r : ℂ) ^ 2))⁻¹)
def physicalSeparator (P : Finset (Point d)) (p : Point d) : MvPolynomial (Fin d) ℂ :=
  ∏ r ∈ distances P, separatorFactor p r
theorem degree_separatorFactor (p : Point d) (r : ℝ) :
    (separatorFactor p r).totalDegree ≤ 2 := by
  have h := MvPolynomial.totalDegree_sub (squaredDistancePolynomial p)
    (MvPolynomial.C ((r : ℂ) ^ 2))
  simp only [MvPolynomial.totalDegree_C, max_eq_left (Nat.zero_le _)] at h
  calc
    _ ≤ (squaredDistancePolynomial p - MvPolynomial.C ((r : ℂ) ^ 2)).totalDegree +
      (MvPolynomial.C ((-((r : ℂ) ^ 2))⁻¹)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ = (squaredDistancePolynomial p - MvPolynomial.C ((r : ℂ) ^ 2)).totalDegree := by
      simp
    _ ≤ (squaredDistancePolynomial p).totalDegree := h
    _ ≤ 2 := degree_squaredDistancePolynomial p
theorem degree_physicalSeparator (P : Finset (Point d)) (p : Point d) :
    (physicalSeparator P p).totalDegree ≤ 2 * (distances P).card := by
  calc
    _ ≤ ∑ r ∈ distances P, (separatorFactor p r).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _ ∈ distances P, 2 := Finset.sum_le_sum fun r _ => degree_separatorFactor p r
    _ = 2 * (distances P).card := by simp [Nat.mul_comm]
theorem eval_physicalSeparator_self (P : Finset (Point d)) (p : Point d) :
    MvPolynomial.eval (complexPoint p) (physicalSeparator P p) = 1 := by
  classical
  rw [physicalSeparator, map_prod]
  apply Finset.prod_eq_one
  intro r hr
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (distance_pos hr)
  simp [separatorFactor, eval_squaredDistancePolynomial, hr0]
theorem eval_physicalSeparator_ne {p q : Point d} (hp : p ∈ P) (hq : q ∈ P) (hpq : p ≠ q) :
    MvPolynomial.eval (complexPoint q) (physicalSeparator P p) = 0 := by
  classical
  rw [physicalSeparator, map_prod]
  apply Finset.prod_eq_zero (mem_distances.mpr ⟨p, hp, q, hq, hpq, rfl⟩)
  simp [separatorFactor, eval_squaredDistancePolynomial]
theorem eval_physicalSeparator {p q : Point d} (hp : p ∈ P) (hq : q ∈ P) :
    MvPolynomial.eval (complexPoint q) (physicalSeparator P p) = if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · subst q
    simp [eval_physicalSeparator_self]
  · simp [h, eval_physicalSeparator_ne hp hq h]
def isolationPolynomials (P : Finset (Point d)) : Finset (MvPolynomial (Fin d) ℂ) := by
  classical
  exact insert (1 - ∑ p ∈ P, physicalSeparator P p)
    ((P.product Finset.univ).image (fun pj =>
      (MvPolynomial.X pj.2 - MvPolynomial.C (complexPoint pj.1 pj.2)) *
        physicalSeparator P pj.1))
theorem degree_isolationPolynomials {f : MvPolynomial (Fin d) ℂ}
    (hf : f ∈ isolationPolynomials P) :
    f.totalDegree ≤ 2 * (distances P).card + 1 := by
  classical
  rcases Finset.mem_insert.mp hf with rfl | hf
  · have hs : (∑ p ∈ P, physicalSeparator P p).totalDegree ≤ 2 * (distances P).card :=
      MvPolynomial.totalDegree_finsetSum_le fun p _ => degree_physicalSeparator P p
    have ht := MvPolynomial.totalDegree_sub (1 : MvPolynomial (Fin d) ℂ)
      (∑ p ∈ P, physicalSeparator P p)
    simp only [MvPolynomial.totalDegree_one, zero_le, max_eq_right] at ht
    exact (ht.trans hs).trans (Nat.le_add_right _ _)
  · obtain ⟨⟨p, j⟩, _, rfl⟩ := Finset.mem_image.mp hf
    have hl : (MvPolynomial.X j - MvPolynomial.C (complexPoint p j)).totalDegree ≤ 1 := by
      simpa using MvPolynomial.totalDegree_sub (MvPolynomial.X j)
        (MvPolynomial.C (complexPoint p j))
    calc
      _ ≤ (MvPolynomial.X j - MvPolynomial.C (complexPoint p j)).totalDegree +
          (physicalSeparator P p).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + 2 * (distances P).card := Nat.add_le_add hl (degree_physicalSeparator P p)
      _ = 2 * (distances P).card + 1 := Nat.add_comm _ _
theorem isolation_zero_iff (P : Finset (Point d)) (z : Fin d → ℂ) :
    (∀ f ∈ isolationPolynomials P, MvPolynomial.eval z f = 0) ↔
      ∃ p ∈ P, complexPoint p = z := by
  classical
  constructor
  · intro hzero
    have hsum : ∑ p ∈ P, MvPolynomial.eval z (physicalSeparator P p) = 1 := by
      have hz := hzero _ (Finset.mem_insert_self _ _)
      simp only [map_sub, map_one, map_sum] at hz
      exact (sub_eq_zero.mp hz).symm
    have hsum0 : ∑ p ∈ P, MvPolynomial.eval z (physicalSeparator P p) ≠ 0 := by
      rw [hsum]
      exact one_ne_zero
    obtain ⟨p, hp, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
    refine ⟨p, hp, ?_⟩
    funext j
    have hj : (MvPolynomial.X j - MvPolynomial.C (complexPoint p j)) *
        physicalSeparator P p ∈ isolationPolynomials P := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      exact ⟨(p, j), Finset.mem_product.mpr ⟨hp, Finset.mem_univ j⟩, rfl⟩
    have hz := hzero _ hj
    simp only [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hs)).symm
  · rintro ⟨p, hp, rfl⟩ f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · rw [map_sub, map_one, map_sum]
      have hsum : ∑ q ∈ P, MvPolynomial.eval (complexPoint p) (physicalSeparator P q) = 1 := by
        rw [Finset.sum_eq_single p]
        · exact eval_physicalSeparator_self P p
        · intro q hq hqp
          exact eval_physicalSeparator_ne hq hp hqp
        · exact fun h => (h hp).elim
      simp [hsum]
    · obtain ⟨⟨q, j⟩, hqj, rfl⟩ := Finset.mem_image.mp hf
      have hq : q ∈ P := (Finset.mem_product.mp hqj).1
      by_cases hqp : q = p
      · subst q
        simp
      · simp [eval_physicalSeparator_ne hq hp hqp]
theorem linearIndependent_physicalSeparator (P : Finset (Point d)) :
    LinearIndependent ℂ (fun p : P => physicalSeparator P p) := by
  classical
  rw [linearIndependent_iff']
  intro s a hs p hp
  have h := congrArg (MvPolynomial.eval (complexPoint (p : Point d))) hs
  simp only [map_sum, MvPolynomial.smul_eval, map_zero] at h
  have heq : ∑ q ∈ s, a q *
      MvPolynomial.eval (complexPoint (p : Point d)) (physicalSeparator P q) = a p := by
    rw [Finset.sum_eq_single p]
    · simp [eval_physicalSeparator_self]
    · intro q _ hqp
      have hqp' : (q : Point d) ≠ (p : Point d) := fun h => hqp (Subtype.ext h)
      simp [eval_physicalSeparator_ne q.property p.property hqp']
    · exact fun h => (h hp).elim
  exact heq.symm.trans h
theorem finrank_restrictDegree (d L : ℕ) :
    Module.finrank ℂ (MvPolynomial.restrictDegree (Fin d) ℂ L) = (L + 1) ^ d := by
  classical
  let e : {n : Fin d →₀ ℕ // ∀ i, n i ≤ L} ≃ (Fin d → Fin (L + 1)) :=
    { toFun := fun n i => ⟨n.1 i, Nat.lt_succ_iff.mpr (n.2 i)⟩
      invFun := fun n => ⟨Finsupp.equivFunOnFinite.symm (fun i => (n i).val),
        fun i => by simpa using Nat.lt_succ_iff.mp (n i).isLt⟩
      left_inv := fun n => by
        apply Subtype.ext
        ext i
        simp
      right_inv := fun n => by
        funext i
        apply Fin.ext
        simp }
  let : Fintype {n : Fin d →₀ ℕ // ∀ i, n i ≤ L} := Fintype.ofEquiv _ e.symm
  calc
    _ = Fintype.card {n : Fin d →₀ ℕ // ∀ i, n i ≤ L} :=
      Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport ℂ {n : Fin d →₀ ℕ | ∀ i, n i ≤ L})
    _ = Fintype.card (Fin d → Fin (L + 1)) := Fintype.card_congr e
    _ = (L + 1) ^ d := by simp
theorem elementary_card_bound (P : Finset (Point d)) :
    P.card ≤ (2 * (distances P).card + 1) ^ d := by
  classical
  let V := MvPolynomial.restrictDegree (Fin d) ℂ (2 * (distances P).card)
  have hv (p : P) : physicalSeparator P p ∈ V :=
    MvPolynomial.restrictTotalDegree_le_restrictDegree _ _ _
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (degree_physicalSeparator P p))
  let v : P → V := fun p => ⟨physicalSeparator P p, hv p⟩
  have hlin : LinearIndependent ℂ v :=
    LinearIndependent.of_comp V.subtype (linearIndependent_physicalSeparator P)
  have hcard := hlin.fintype_card_le_finrank
  simpa [V, finrank_restrictDegree] using hcard
def lengthFiber (S : Finset (Point d × Point d)) (r : ℝ) : Finset (Point d × Point d) := by
  classical
  exact S.filter (fun pq => dist pq.1 pq.2 = r)
def equalLengthPairs (S : Finset (Point d × Point d)) :
    Finset ((Point d × Point d) × (Point d × Point d)) := by
  classical
  exact (S.product S).filter (fun ab => dist ab.1.1 ab.1.2 = dist ab.2.1 ab.2.2)
theorem sum_lengthFiber_card (S : Finset (Point d × Point d)) (hS : S ⊆ P.offDiag) :
    ∑ r ∈ distances P, (lengthFiber S r).card = S.card := by
  classical
  change ∑ r ∈ distances P, (S.filter (fun pq => dist pq.1 pq.2 = r)).card = S.card
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro pq hpq
  exact Finset.mem_image.mpr ⟨pq, hS hpq, rfl⟩
theorem equalLengthPairs_card (S : Finset (Point d × Point d)) (hS : S ⊆ P.offDiag) :
    (equalLengthPairs S).card = ∑ r ∈ distances P, (lengthFiber S r).card ^ 2 := by
  classical
  have hfib (r : ℝ) :
      ((equalLengthPairs S).filter (fun ab => dist ab.1.1 ab.1.2 = r)) =
        (lengthFiber S r).product (lengthFiber S r) := by
    ext ab
    simp only [equalLengthPairs, lengthFiber, Finset.mem_filter]
    aesop
  have hcover : ((equalLengthPairs S).filter
      (fun ab => dist ab.1.1 ab.1.2 ∈ distances P)) = equalLengthPairs S := by
    apply Finset.filter_eq_self.mpr
    intro ab hab
    have ha : ab.1 ∈ S := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
    exact Finset.mem_image.mpr ⟨ab.1, hS ha, rfl⟩
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (equalLengthPairs S)
    (distances P) (fun ab => dist ab.1.1 ab.1.2)
  rw [hcover] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro r _
  rw [hfib r]
  exact (Finset.card_product _ _).trans (pow_two _).symm
theorem equalLengthPairs_lower_bound (S : Finset (Point d × Point d)) (hS : S ⊆ P.offDiag) :
    S.card ^ 2 ≤ (distances P).card * (equalLengthPairs S).card := by
  classical
  have h := Finset.sum_mul_sq_le_sq_mul_sq (distances P)
    (fun _ => (1 : ℕ)) (fun r => (lengthFiber S r).card)
  simpa only [one_mul, one_pow, Finset.sum_const, smul_eq_mul, mul_one,
    sum_lengthFiber_card S hS, ← equalLengthPairs_card S hS] using h
theorem equalLengthPairs_lower_bound_real (S : Finset (Point d × Point d)) (hS : S ⊆ P.offDiag) :
    (S.card : ℝ) ^ 2 / (1 + ((distances P).card : ℝ)) ≤ (equalLengthPairs S).card := by
  have h : (S.card : ℝ) ^ 2 ≤ (distances P).card * (equalLengthPairs S).card := by
    exact_mod_cast equalLengthPairs_lower_bound S hS
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + ((distances P).card : ℝ))).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) (equalLengthPairs S).card]
end ErdosDistinctDistances
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.StabilizedColonPowers
noncomputable section
namespace OAI
namespace PiExponentJets.W06
section ColonPowers
variable {R : Type*} [CommRing R]
@[simp] theorem colon_pow_zero (I : Ideal R) (x : R) :
    I.colon {x ^ (0 : ℕ)} = I := by
  ext a
  simp [Submodule.mem_colon_singleton, smul_eq_mul]
theorem colon_pow_succ (I : Ideal R) (x : R) (j : ℕ) :
    I.colon {x ^ (j + 1)} = (I.colon {x ^ j}).colon {x} := by
  ext a
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ,
    mul_assoc, mul_comm, mul_left_comm]
theorem colon_powers_monotone (I : Ideal R) (x : R) :
    Monotone (fun j : ℕ => I.colon {x ^ j}) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [colon_pow_succ]
  exact Ideal.le_colon
theorem colon_pow_add_eq_of_succ_eq (I : Ideal R) (x : R) (m : ℕ)
    (hstable : I.colon {x ^ (m + 1)} = I.colon {x ^ m}) (j : ℕ) :
    I.colon {x ^ (m + j)} = I.colon {x ^ m} := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.add_succ, colon_pow_succ, ih]
      simpa only [colon_pow_succ] using hstable
theorem exists_colon_powers_eventually_constant [IsNoetherianRing R]
    (I : Ideal R) (x : R) :
    ∃ m : ℕ, ∀ j : ℕ, m ≤ j → I.colon {x ^ j} = I.colon {x ^ m} := by
  let chain : ℕ →o Submodule R R :=
    ⟨fun j => I.colon {x ^ j}, colon_powers_monotone I x⟩
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) chain
  exact ⟨m, fun j hj => (hm j hj).symm⟩
theorem exists_colon_pow_stable [IsNoetherianRing R] (I : Ideal R) (x : R) :
    ∃ m : ℕ, I.colon {x ^ (m + 1)} = I.colon {x ^ m} := by
  obtain ⟨m, hm⟩ := exists_colon_powers_eventually_constant I x
  exact ⟨m, hm (m + 1) (Nat.le_succ m)⟩
end ColonPowers
local instance ddLocal34x41z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]
theorem homogeneous_colon_pow (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k))
    {d : ℕ} {f : MvPolynomial σ k} (hf : f.IsHomogeneous d) (j : ℕ) :
    (I.colon {f ^ j}).IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k) := by
  intro n a ha
  apply Submodule.mem_colon_singleton.mpr
  have haf : a * f ^ j ∈ I := by
    simpa only [smul_eq_mul] using Submodule.mem_colon_singleton.mp ha
  have h := hI (n + d * j) haf
  rw [DirectSum.coe_decompose_mul_add_of_right_mem
    (MvPolynomial.homogeneousSubmodule σ k) (hf.pow j)] at h
  exact h
theorem homogeneous_colon_variable_pow (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (i : σ) (j : ℕ) :
    (I.colon {(MvPolynomial.X i) ^ j}).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule σ k) :=
  homogeneous_colon_pow I hI (MvPolynomial.isHomogeneous_X k i) j
theorem exists_homogeneous_stable_colon_variable [Finite σ]
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ k)) (i : σ) :
    ∃ m : ℕ,
      (I.colon {(MvPolynomial.X i) ^ m}).IsHomogeneous
        (MvPolynomial.homogeneousSubmodule σ k) ∧
      I.colon {(MvPolynomial.X i) ^ (m + 1)} = I.colon {(MvPolynomial.X i) ^ m} ∧
      ∀ j : ℕ, m ≤ j →
        I.colon {(MvPolynomial.X i) ^ j} = I.colon {(MvPolynomial.X i) ^ m} := by
  obtain ⟨m, hm⟩ := exists_colon_powers_eventually_constant I (MvPolynomial.X i)
  exact ⟨m, homogeneous_colon_variable_pow I hI i m,
    hm (m + 1) (Nat.le_succ m), hm⟩
end PiExponentJets.W06
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.Derivations
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
open Polynomial
local instance ddLocal384x6z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
open scoped Classical
open scoped Classical
def mvCoeffDerivation {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (D : Derivation K A A) : Derivation K (MvPolynomial σ A) (MvPolynomial σ A) where
  toFun := AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom
  map_add' p q := by ext m; simp
  map_smul' k p := by ext m; simp
  map_one_eq_zero' := by
    ext m
    simp [MvPolynomial.coeff_one, apply_ite D]
  leibniz' p q := by
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [add_mul, map_add, add_smul, smul_add, hp, hq]
      abel
    | monomial m a =>
      induction q using MvPolynomial.induction_on' with
      | add p q hp hq =>
        simp only [mul_add, map_add, add_smul, smul_add, hp, hq]
        abel
      | monomial n b =>
        have hm (u : σ →₀ ℕ) (c : A) :
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial u c) =
              MvPolynomial.monomial u (D c) := by
          ext t
          simp [MvPolynomial.coeff_monomial, apply_ite D]
        change AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom
            (MvPolynomial.monomial m a * MvPolynomial.monomial n b) =
          MvPolynomial.monomial m a *
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial n b) +
          MvPolynomial.monomial n b *
            AddMonoidAlgebra.map D.toLinearMap.toAddMonoidHom (MvPolynomial.monomial m a)
        rw [MvPolynomial.monomial_mul_monomial, hm, hm, hm, D.leibniz]
        simp only [smul_eq_mul, map_add, MvPolynomial.monomial_mul_monomial, add_comm n m]
@[simp] theorem mvCoeffDerivation_coeff {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (p : MvPolynomial σ A) (m) :
    (mvCoeffDerivation D p).coeff m = D (p.coeff m) := rfl
@[simp] theorem mvCoeffDerivation_C {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (a : A) :
    mvCoeffDerivation (σ := σ) D (MvPolynomial.C a) = MvPolynomial.C (D a) := by
  ext m
  simp [MvPolynomial.coeff_C, apply_ite D]
@[simp] theorem mvCoeffDerivation_X {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] (D : Derivation K A A) (i : σ) :
    mvCoeffDerivation D (MvPolynomial.X i) = 0 := by
  ext m
  simp [MvPolynomial.coeff_X, apply_ite D]
@[simp] theorem mvCoeffDerivation_algebraMap {K A σ : Type*}
    [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (p : MvPolynomial σ K) :
    mvCoeffDerivation D (algebraMap (MvPolynomial σ K) (MvPolynomial σ A) p) = 0 := by
  ext m
  simp [MvPolynomial.coeff_map]
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem finiteType_rationalPoint {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.FiniteType K A] :
    Nonempty (A →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact ⟨(IsAlgClosed.lift : (A ⧸ m) →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m)⟩
theorem finiteType_point_nonvanishing {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    (a : A) (ha : a ≠ 0) : ∃ f : A →ₐ[K] K, f a ≠ 0 := by
  let C := Localization.Away a
  have hs : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro x ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n ha)
  let : IsDomain C := IsLocalization.isDomain_localization hs
  obtain ⟨φ⟩ := finiteType_rationalPoint (K := K) (A := C)
  let j : A →ₐ[K] C := IsScalarTower.toAlgHom K A C
  refine ⟨φ.comp j, ?_⟩
  exact ((IsLocalization.map_units C (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)).map
    φ.toMonoidHom).ne_zero
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri
noncomputable section
open scoped TensorProduct
variable {F A B : Type} [Field F] [CommRing A] [CommRing B]
  [Algebra F A] [Algebra F B]
def tensorSpecialize (φ : A →ₐ[F] F) : A ⊗[F] B →ₐ[F] B :=
  (Algebra.TensorProduct.lid F B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id F B))
lemma tensorSpecialize_repr {ι : Type} (b : Module.Basis ι F B)
    (φ : A →ₐ[F] F) (z : A ⊗[F] B) (i : ι) :
    b.repr (tensorSpecialize φ z) i = φ ((b.baseChange A).repr z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [tensorSpecialize, Module.Basis.baseChange_repr_tmul, map_smul, mul_comm]
  | add x y hx hy => simp_all
theorem tensorProduct_isDomain [IsAlgClosed F]
    [IsDomain A] [IsDomain B] [Algebra.FiniteType F A] : IsDomain (A ⊗[F] B) := by
  classical
  let b := Module.Basis.ofVectorSpace F B
  have hex (z : A ⊗[F] B) (hz : z ≠ 0) :
      ∃ i, (b.baseChange A).repr z i ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    apply (b.baseChange A).repr.injective
    ext i
    simpa using h i
  let : Nontrivial (A ⊗[F] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain F A B
      (algebraMap F A).injective (algebraMap F B).injective
  let : NoZeroDivisors (A ⊗[F] B) := ⟨fun {x y} hxy => by
    by_contra h
    push Not at h
    obtain ⟨i, hi⟩ := hex x h.1
    obtain ⟨j, hj⟩ := hex y h.2
    obtain ⟨ψ, hψ⟩ := BertiniIntegral.finiteType_point_nonvanishing (K := F)
      ((b.baseChange A).repr x i * (b.baseChange A).repr y j) (mul_ne_zero hi hj)
    rw [map_mul, mul_ne_zero_iff] at hψ
    have hx : tensorSpecialize (B := B) ψ x ≠ 0 := by
      intro heq
      have := tensorSpecialize_repr b ψ x i
      rw [heq, map_zero, Finsupp.zero_apply] at this
      exact hψ.1 this.symm
    have hy : tensorSpecialize (B := B) ψ y ≠ 0 := by
      intro heq
      have := tensorSpecialize_repr b ψ y j
      rw [heq, map_zero, Finsupp.zero_apply] at this
      exact hψ.2 this.symm
    have := congrArg (tensorSpecialize (B := B) ψ) hxy
    simp only [map_mul, map_zero, mul_eq_zero, hx, hy, or_self] at this⟩
  exact NoZeroDivisors.to_isDomain _
end
end MaximalSeshadri
end
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.GeometricDomains
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
theorem tensorProduct_isDomain_general {K A B : Type}
    [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra K A] [Algebra K B] : IsDomain (A ⊗[K] B) := by
  classical
  let : Nontrivial (A ⊗[K] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain K A B
      (algebraMap K A).injective (algebraMap K B).injective
  let : NoZeroDivisors (A ⊗[K] B) := ⟨fun {x y} hxy => by
    obtain ⟨s, hx⟩ := TensorProduct.exists_finset x
    obtain ⟨t, hy⟩ := TensorProduct.exists_finset y
    let u : Finset A := (s ∪ t).image Prod.fst
    let C := Algebra.adjoin K (u : Set A)
    let : Algebra.FiniteType K C := Algebra.FiniteType.adjoin_of_finite u.finite_toSet
    let : IsDomain (C ⊗[K] B) := MaximalSeshadri.tensorProduct_isDomain
    let ψ : C ⊗[K] B →ₐ[K] A ⊗[K] B :=
      Algebra.TensorProduct.map C.val (AlgHom.id K B)
    have hi : Function.Injective ψ :=
      TensorProduct.map_injective_of_flat_flat C.val.toLinearMap
        (AlgHom.id K B).toLinearMap Subtype.val_injective Function.injective_id
    have hr (v : Finset (A × B)) (hv : v ⊆ s ∪ t) :
        (∑ q ∈ v, q.1 ⊗ₜ[K] q.2) ∈ ψ.range := by
      apply Subalgebra.sum_mem
      intro q hq
      have hqc : q.1 ∈ C := Algebra.subset_adjoin
        (Finset.mem_image.mpr ⟨q, hv hq, rfl⟩)
      exact ⟨(⟨q.1, hqc⟩ : C) ⊗ₜ[K] q.2, rfl⟩
    obtain ⟨x', hx'⟩ := hx.symm ▸ hr s Finset.subset_union_left
    obtain ⟨y', hy'⟩ := hy.symm ▸ hr t Finset.subset_union_right
    change ψ x' = x at hx'
    change ψ y' = y at hy'
    have hz : x' * y' = 0 := hi (by simpa only [map_mul, map_zero, hx', hy'] using hxy)
    obtain hxz | hyz := mul_eq_zero.mp hz
    · left
      rw [← hx', hxz, map_zero]
    · right
      rw [← hy', hyz, map_zero]⟩
  exact NoZeroDivisors.to_isDomain _
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.LinearForms
noncomputable section
namespace OAI
section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
variable {R : Type*} [CommRing R] [IsDomain R]
end
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
def homogeneousLinearForm (v : σ → R) : MvPolynomial σ R :=
  ∑ i, C (v i) * X i
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped nonZeroDivisors
open MvPolynomial
local instance ddLocal389x214z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {R σ : Type*} [CommRing R] [IsDomain R] [Fintype σ]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct nonZeroDivisors
end
end MaximalSeshadri.BertiniIntegral
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.GenericHyperplanes
noncomputable section
namespace OAI
section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance ddLocal390x6z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance incidenceTensorRing {K R F σ : Type*}
    [CommRing K] [CommRing R] [CommRing F] [Algebra K R]
    [Algebra (MvPolynomial σ K) F] (I : Ideal (MvPolynomial σ R)) :
    CommRing (F ⊗[MvPolynomial σ K] (MvPolynomial σ R ⧸ I)) :=
  Algebra.TensorProduct.instCommRing
local instance incidenceTensorAlgebra {K R F σ : Type*}
    [CommRing K] [CommRing R] [CommRing F] [Algebra K R]
    [Algebra (MvPolynomial σ K) F] (I : Ideal (MvPolynomial σ R)) :
    Algebra F (F ⊗[MvPolynomial σ K] (MvPolynomial σ R ⧸ I)) :=
  Algebra.TensorProduct.leftAlgebra
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped Classical
open scoped nonZeroDivisors
open MvPolynomial
variable {R σ : Type*} [CommRing R] [Fintype σ]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open MvPolynomial
local instance ddLocal390x120z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
variable {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B]
def mvPolynomialMapOver (f : A →ₐ[R] B) : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ B) where
  __ := MvPolynomial.map f.toRingHom
  commutes' p := by
    change MvPolynomial.map f.toRingHom (MvPolynomial.map (algebraMap R A) p) =
      MvPolynomial.map (algebraMap R B) p
    rw [MvPolynomial.map_map]
    have hf : f.toRingHom.comp (algebraMap R A) = algebraMap R B := by
      ext z
      exact f.commutes z
    rw [hf]
@[simp] lemma mvPolynomialMapOver_C (f : A →ₐ[R] B) (a : A) :
    mvPolynomialMapOver (σ := σ) f (C a) = C (f a) := map_C f.toRingHom a
@[simp] lemma mvPolynomialMapOver_X (f : A →ₐ[R] B) (i : σ) :
    mvPolynomialMapOver f (X i) = X i := map_X f.toRingHom i
def mvPolynomialTensorTo : ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ (A ⊗[R] B)) :=
  Algebra.TensorProduct.lift (mvPolynomialMapOver Algebra.TensorProduct.includeLeft)
    (mvPolynomialMapOver Algebra.TensorProduct.includeRight) (fun _ _ => Commute.all _ _)
abbrev mvPolynomialTensorCoeff : (A ⊗[R] B) →ₐ[R] ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) :=
  Algebra.TensorProduct.lift
    (((Algebra.TensorProduct.includeLeft : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] _).restrictScalars R).comp (IsScalarTower.toAlgHom R A (MvPolynomial σ A)))
    (((Algebra.TensorProduct.includeRight : (MvPolynomial σ B) →ₐ[(MvPolynomial σ R)] _).restrictScalars R).comp (IsScalarTower.toAlgHom R B (MvPolynomial σ B)))
    (fun _ _ => Commute.all _ _)
def mvPolynomialTensorFrom : (MvPolynomial σ (A ⊗[R] B)) →ₐ[R]
    (MvPolynomial σ A ⊗[MvPolynomial σ R] MvPolynomial σ B) where
  __ := MvPolynomial.eval₂Hom mvPolynomialTensorCoeff.toRingHom
    (fun i => (X i : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B))
  commutes' r := by
    change MvPolynomial.eval₂Hom mvPolynomialTensorCoeff.toRingHom _
      (C (algebraMap R (A ⊗[R] B) r)) = _
    rw [eval₂Hom_C]
    exact mvPolynomialTensorCoeff.commutes r
lemma mvPolynomialTensorTo_left (p : (MvPolynomial σ A)) :
    mvPolynomialTensorTo (p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p := by
  simp [mvPolynomialTensorTo]
lemma mvPolynomialTensorTo_right (p : (MvPolynomial σ B)) :
    mvPolynomialTensorTo ((1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] p) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) p := by
  simp [mvPolynomialTensorTo]
@[simp] lemma mvPolynomialTensorFrom_C_tmul (a : A) (b : B) :
    mvPolynomialTensorFrom (C (a ⊗ₜ[R] b)) = (C a) ⊗ₜ[(MvPolynomial σ R)] (C b) := by
  simp [mvPolynomialTensorFrom, mvPolynomialTensorCoeff]
@[simp] lemma mvPolynomialTensorFrom_X (i : σ) :
    mvPolynomialTensorFrom (R := R) (A := A) (B := B) (X i) =
      (X i : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B) := by
  simp [mvPolynomialTensorFrom]
lemma mvPolynomialTensorTo_tmul (p : MvPolynomial σ A) (q : MvPolynomial σ B) :
    mvPolynomialTensorTo (R := R) (p ⊗ₜ[MvPolynomial σ R] q) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p *
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) q :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _
lemma mvPolynomialTensorFrom_left :
    mvPolynomialTensorFrom.comp ((mvPolynomialMapOver
      (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B)).restrictScalars R) =
      (Algebra.TensorProduct.includeLeft : (MvPolynomial σ A) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)).restrictScalars R := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro a
    change mvPolynomialTensorFrom
      (mvPolynomialMapOver Algebra.TensorProduct.includeLeft (C a)) =
      (C a) ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ B)
    rw [mvPolynomialMapOver_C]
    change mvPolynomialTensorFrom (C (a ⊗ₜ[R] (1 : B))) = _
    simp
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, mvPolynomialMapOver_X]
    change mvPolynomialTensorFrom (X i) = X i ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))
    simp [mvPolynomialTensorFrom]
lemma mvPolynomialTensorFrom_right :
    mvPolynomialTensorFrom.comp ((mvPolynomialMapOver
      (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B)).restrictScalars R) =
      (Algebra.TensorProduct.includeRight : (MvPolynomial σ B) →ₐ[(MvPolynomial σ R)] (MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)).restrictScalars R := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro b
    change mvPolynomialTensorFrom
      (mvPolynomialMapOver Algebra.TensorProduct.includeRight (C b)) =
      (1 : MvPolynomial σ A) ⊗ₜ[MvPolynomial σ R] (C b)
    rw [mvPolynomialMapOver_C]
    change mvPolynomialTensorFrom (C ((1 : A) ⊗ₜ[R] b)) = _
    simp
  · intro i
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, mvPolynomialMapOver_X]
    change mvPolynomialTensorFrom (X i) = (1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] (X i)
    rw [show mvPolynomialTensorFrom (X i) = (X i : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B)) by
      simp [mvPolynomialTensorFrom]]
    have h := Algebra.TensorProduct.algebraMap_apply'
      (R := (MvPolynomial σ R)) (A := (MvPolynomial σ A)) (B := (MvPolynomial σ B)) (X i)
    simpa using h
lemma mvPolynomialTensorFrom_to :
    mvPolynomialTensorFrom.comp (mvPolynomialTensorTo.restrictScalars R) =
      AlgHom.id R ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) := by
  apply AlgHom.ext
  intro t
  change mvPolynomialTensorFrom (mvPolynomialTensorTo t) = t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul p q =>
    rw [mvPolynomialTensorTo_tmul, map_mul]
    have hl := DFunLike.congr_fun (mvPolynomialTensorFrom_left (R := R) (A := A) (B := B)) p
    have hr := DFunLike.congr_fun (mvPolynomialTensorFrom_right (R := R) (A := A) (B := B)) q
    change mvPolynomialTensorFrom (mvPolynomialMapOver Algebra.TensorProduct.includeLeft p) =
      p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B)) at hl
    change mvPolynomialTensorFrom (mvPolynomialMapOver Algebra.TensorProduct.includeRight q) =
      (1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] q at hr
    rw [hl, hr]
    simp
lemma mvPolynomialTensorTo_from :
    (mvPolynomialTensorTo.restrictScalars R).comp mvPolynomialTensorFrom =
      AlgHom.id R (MvPolynomial σ (A ⊗[R] B)) := by
  apply MvPolynomial.algHom_ext'
  · apply AlgHom.ext
    intro t
    change mvPolynomialTensorTo (mvPolynomialTensorFrom (C t)) = C t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      rw [mvPolynomialTensorFrom_C_tmul]
      rw [mvPolynomialTensorTo, Algebra.TensorProduct.lift_tmul]
      rw [mvPolynomialMapOver_C, mvPolynomialMapOver_C, ← C_mul]
      change C ((a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b)) = C (a ⊗ₜ[R] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · intro i
    change mvPolynomialTensorTo (R := R) (A := A) (B := B)
      (mvPolynomialTensorFrom (R := R) (A := A) (B := B) (X i)) = X i
    rw [mvPolynomialTensorFrom_X, mvPolynomialTensorTo_left, mvPolynomialMapOver_X]
def mvPolynomialTensorEquiv : ((MvPolynomial σ A) ⊗[(MvPolynomial σ R)] (MvPolynomial σ B)) ≃ₐ[R] (MvPolynomial σ (A ⊗[R] B)) :=
  AlgEquiv.ofAlgHom (mvPolynomialTensorTo.restrictScalars R) mvPolynomialTensorFrom
    mvPolynomialTensorTo_from mvPolynomialTensorFrom_to
@[simp] lemma mvPolynomialTensorEquiv_left (p : (MvPolynomial σ A)) :
    mvPolynomialTensorEquiv (p ⊗ₜ[(MvPolynomial σ R)] (1 : (MvPolynomial σ B))) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) p :=
  mvPolynomialTensorTo_left p
@[simp] lemma mvPolynomialTensorEquiv_right (p : (MvPolynomial σ B)) :
    mvPolynomialTensorEquiv ((1 : (MvPolynomial σ A)) ⊗ₜ[(MvPolynomial σ R)] p) =
      mvPolynomialMapOver (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) p :=
  mvPolynomialTensorTo_right p
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance ddLocal390x343z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
open scoped Classical
end
end MaximalSeshadri.BertiniIntegral
noncomputable section
end
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.HyperplaneFamilies
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial
open scoped TensorProduct
local instance ddLocal391x8z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
abbrev hyperplaneFamilyAlgebra {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype σ] (v : σ → A) :
    Algebra (MvPolynomial σ K)[X] (MvPolynomial σ A) :=
  (Polynomial.aeval (homogeneousLinearForm v) :
    (MvPolynomial σ K)[X] →ₐ[MvPolynomial σ K] MvPolynomial σ A).toRingHom.toAlgebra
instance hyperplaneFamilyAlgebra_tower {K A σ : Type*} [CommRing K] [CommRing A]
    [Algebra K A] [Fintype σ] (v : σ → A) :
    let := hyperplaneFamilyAlgebra (K := K) v
    IsScalarTower (MvPolynomial σ K) (MvPolynomial σ K)[X] (MvPolynomial σ A) := by
  let := hyperplaneFamilyAlgebra (K := K) v
  apply IsScalarTower.of_algebraMap_eq
  intro p
  change algebraMap (MvPolynomial σ K) (MvPolynomial σ A) p =
    Polynomial.aeval (homogeneousLinearForm v) (Polynomial.C p)
  rw [Polynomial.aeval_C]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open MvPolynomial
local instance ddLocal391x57z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
theorem mvPolynomial_parameter_tensor {R K A σ : Type*}
    [CommRing R] [CommRing K] [CommRing A] [Algebra R K] [Algebra R A]
    [Algebra (MvPolynomial σ R) K] [IsScalarTower R (MvPolynomial σ R) K] :
    ∃ e : (K ⊗[MvPolynomial σ R] MvPolynomial σ A) ≃ₐ[K] (K ⊗[R] A),
      (∀ k a, e (k ⊗ₜ[MvPolynomial σ R] C a) = k ⊗ₜ[R] a) ∧
      ∀ i, e (1 ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A)) =
        (algebraMap (MvPolynomial σ R) K (X i)) ⊗ₜ[R] 1 := by
  let D := K ⊗[R] A
  let Q := K ⊗[MvPolynomial σ R] MvPolynomial σ A
  let α : σ → K := fun i => algebraMap (MvPolynomial σ R) K (X i)
  let ev : MvPolynomial σ A →ₐ[R] D :=
    { MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : A →ₐ[R] D).toRingHom
        (fun i => α i ⊗ₜ[R] (1 : A)) with
      commutes' := fun r => by
        simp only [MvPolynomial.algebraMap_apply]
        change MvPolynomial.eval₂
          (Algebra.TensorProduct.includeRight : A →ₐ[R] D).toRingHom
          (fun i => α i ⊗ₜ[R] (1 : A)) (C (algebraMap R A r)) = _
        rw [MvPolynomial.eval₂_C]
        exact (Algebra.TensorProduct.includeRight : A →ₐ[R] D).commutes r }
  have heC (a : A) : ev (C a) = (1 : K) ⊗ₜ[R] a := by
    simp only [ev, AlgHom.coe_mk, coe_eval₂Hom, eval₂_C]
    rfl
  have heX (i : σ) : ev (X i) = α i ⊗ₜ[R] (1 : A) := by simp [ev]
  have hemap : ev.toRingHom.comp (algebraMap (MvPolynomial σ R) (MvPolynomial σ A)) =
      algebraMap (MvPolynomial σ R) D := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_C]
      change ev (C (algebraMap R A r)) = algebraMap (MvPolynomial σ R) D (C r)
      rw [heC]
      change (1 : K) ⊗ₜ[R] algebraMap R A r =
        algebraMap (MvPolynomial σ R) D (algebraMap R (MvPolynomial σ R) r)
      rw [← IsScalarTower.algebraMap_apply]
      change (1 : K) ⊗ₜ[R] algebraMap R A r = (algebraMap R K r) ⊗ₜ[R] (1 : A)
      simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
      change ev (X i) = algebraMap (MvPolynomial σ R) D (X i)
      rw [heX]
      rfl
  let evP : MvPolynomial σ A →ₐ[MvPolynomial σ R] D :=
    ⟨ev.toRingHom, fun p => DFunLike.congr_fun hemap p⟩
  let f : Q →ₐ[MvPolynomial σ R] D := Algebra.TensorProduct.lift
    (IsScalarTower.toAlgHom (MvPolynomial σ R) K D) evP (fun _ _ => Commute.all _ _)
  let lc : K →ₐ[R] Q :=
    (Algebra.TensorProduct.includeLeft : K →ₐ[MvPolynomial σ R] Q).restrictScalars R
  let rc : A →ₐ[R] Q :=
    ((Algebra.TensorProduct.includeRight : MvPolynomial σ A →ₐ[MvPolynomial σ R] Q).restrictScalars R).comp
      (IsScalarTower.toAlgHom R A (MvPolynomial σ A))
  let g : D →ₐ[R] Q := Algebra.TensorProduct.lift lc rc (fun _ _ => Commute.all _ _)
  have hgt (k : K) (a : A) : g (k ⊗ₜ[R] a) = k ⊗ₜ[MvPolynomial σ R] C a := by
    change (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) *
      ((1 : K) ⊗ₜ[MvPolynomial σ R] C a) = _
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hft (k : K) (p : MvPolynomial σ A) :
      f (k ⊗ₜ[MvPolynomial σ R] p) = (k ⊗ₜ[R] (1 : A)) * ev p := rfl
  have hfC (k : K) (a : A) : f (k ⊗ₜ[MvPolynomial σ R] C a) = k ⊗ₜ[R] a := by
    rw [hft, heC]
    change (k ⊗ₜ[R] (1 : A)) * ((1 : K) ⊗ₜ[R] a) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfX (i : σ) : f (1 ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A)) =
      α i ⊗ₜ[R] (1 : A) := by
    rw [hft, heX]
    change ((1 : K) ⊗ₜ[R] (1 : A)) * (α i ⊗ₜ[R] (1 : A)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  have hgX (i : σ) : g (ev (X i)) = (1 : K) ⊗ₜ[MvPolynomial σ R] (X i : MvPolynomial σ A) := by
    rw [heX, hgt, map_one]
    have h := TensorProduct.smul_tmul (R := MvPolynomial σ R)
      (X i : MvPolynomial σ R) (1 : K) (1 : MvPolynomial σ A)
    simpa only [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_def, MvPolynomial.map_X] using h
  have hgC (p : MvPolynomial σ A) : g (ev p) = (1 : K) ⊗ₜ[MvPolynomial σ R] p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [heC, hgt]
    | add p q hp hq => simp only [map_add, hp, hq, TensorProduct.tmul_add]
    | mul_X p i hp =>
      rw [map_mul, map_mul, hp, hgX]
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hgf : ∀ x : Q, g (f x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k p =>
      rw [hft, map_mul, hgt, hgC, map_one]
      change (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) *
        ((1 : K) ⊗ₜ[MvPolynomial σ R] p) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hfg : ∀ x : D, f (g x) = x := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul k a => rw [hgt, hfC]
  let fK : Q →ₐ[K] D :=
    { f.toRingHom with
      commutes' := by
        intro k
        change f (k ⊗ₜ[MvPolynomial σ R] (1 : MvPolynomial σ A)) = k ⊗ₜ[R] (1 : A)
        simpa only [map_one] using hfC k 1 }
  let e := AlgEquiv.ofBijective fK ⟨Function.LeftInverse.injective hgf,
    Function.RightInverse.surjective hfg⟩
  exact ⟨e, hfC, hfX⟩
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
open Polynomial
local instance ddLocal391x257z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
local instance ddLocal391x258z0 (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end

-- OAI.AlgebraicGeometry.Seshadri.Bertini.EtaleCoordinates
noncomputable section
namespace OAI
section
noncomputable section
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open Polynomial RingTheory
open scoped Pointwise
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open MvPolynomial
open scoped TensorProduct
variable {K σ : Type*} [CommRing K]
abbrev coordinateDifference : MvPolynomial σ K →ₐ[K]
    MvPolynomial σ K ⊗[K] MvPolynomial σ K :=
  aeval fun i => (X i : MvPolynomial σ K) ⊗ₜ[K] (1 : MvPolynomial σ K) -
    (1 : MvPolynomial σ K) ⊗ₜ[K] (X i : MvPolynomial σ K)
def chartDifference {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) : MvPolynomial σ K →ₐ[K] A ⊗[K] A :=
  (Algebra.TensorProduct.map φ φ).comp coordinateDifference
@[simp] lemma chartDifference_X {A : Type*} [CommRing A] [Algebra K A]
    (φ : MvPolynomial σ K →ₐ[K] A) (i : σ) :
    chartDifference φ (X i) = φ (X i) ⊗ₜ[K] (1 : A) -
      (1 : A) ⊗ₜ[K] φ (X i) := by
  simp [chartDifference]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open KaehlerDifferential
open scoped TensorProduct
variable {K A σ : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [Algebra (MvPolynomial σ K) A] [IsScalarTower K (MvPolynomial σ K) A]
  [Algebra.FormallyEtale (MvPolynomial σ K) A]
def etaleCotangentCoordinate (j : σ) : Ω[A⁄K] →ₗ[A] A :=
  (((mvPolynomialBasis K σ).baseChange A).coord j).comp
    (tensorKaehlerEquivOfFormallyEtale K (MvPolynomial σ K) A).symm.toLinearMap
@[simp] theorem etaleCotangentCoordinate_X [DecidableEq σ] (i j : σ) :
    etaleCotangentCoordinate (K := K) (A := A) j
      (D K A (algebraMap (MvPolynomial σ K) A (MvPolynomial.X i))) =
        if i = j then 1 else 0 := by
  rw [etaleCotangentCoordinate, LinearMap.comp_apply, LinearEquiv.coe_coe,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  rw [← mvPolynomialBasis_apply, ← Module.Basis.baseChange_apply]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]
end
end MaximalSeshadri.BertiniIntegral
namespace MaximalSeshadri.BertiniIntegral
noncomputable section
open scoped TensorProduct
local instance ddLocal392x164z0 {R : Type*} {S : Type*} {σ : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] : Algebra (MvPolynomial σ R) (MvPolynomial σ S) := MvPolynomial.algebraMvPolynomial
end
end MaximalSeshadri.BertiniIntegral
end
end
end OAI
end
