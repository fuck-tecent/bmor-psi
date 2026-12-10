import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP3

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def maskedKernel (G : P.states → Prop) (K : P.Space → P.Space → ℂ) (x y : P.Space) : ℂ :=
  if G x.1 ∧ G y.1 then K x y else 0

def maskedMatrix (G : P.states → Prop) (m : ℕ) : P.Space → P.Space → ℂ :=
  P.maskedKernel G (P.matrix m)

theorem maskedKernel_bound (G : P.states → Prop) {K : P.Space → P.Space → ℂ} {B : ℝ}
    (hB : 0 ≤ B) (hK : weightedBound P.weight K B) :
    weightedBound P.weight (P.maskedKernel G K) B := by
  intro x y
  let mask (a : P.Space → ℂ) (u : P.Space) := if G u.1 then a u else 0
  have hpair : pairing P.weight x (matVec (P.maskedKernel G K) y) =
      pairing P.weight (mask x) (matVec K (mask y)) := by
    rw [pairing_double_sum, pairing_double_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : G u.1 <;> by_cases hv : G v.1 <;> simp [maskedKernel, mask, hu, hv]
  have hnorm (a : P.Space → ℂ) : length₂ P.weight (mask a) ≤ length₂ P.weight a := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro u _
    by_cases hu : G u.1
    · simp [mask, hu]
    · simp only [mask, ite_eq_right hu, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
      exact mul_nonneg (P.weight_nonneg u) (sq_nonneg _)
  rw [hpair]
  exact (hK (mask x) (mask y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm x) hB) (hnorm y)
      (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _)))

def maskedBoundary (G : P.states → Prop) (x : P.Space) : ℂ :=
  if G x.1 then P.boundary x else 0

/-- The original path weights with the strengthened test required at each vertex. -/
def maskedMoment (G : P.states → Prop) (n : ℕ) : ℂ :=
  ∑ γ : Fin (n + 1) → P.states,
    let γ' : Fin (n + 1) → Vertex := fun j => (γ j).val
    if (∀ j, G (γ j)) ∧ P.closedWalk γ' ∧ agreeLines γ' then
      (P.κ : ℂ) * (∏ p ∈ pathPrimes γ', (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
        ∏ j : Fin n, P.edge (γ' j.castSucc) (γ' j.succ)
    else 0

theorem maskedMoment_filtered_states (G : Vertex → Prop) (n : ℕ) :
    P.maskedMoment (fun u => G u.val) n =
      ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (n + 1) => P.states.filter G)).filter
        (fun γ => P.closedWalk γ ∧ agreeLines γ),
        (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
          ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ) := by
  let f (γ : Fin (n + 1) → Vertex) : ℂ :=
    (P.κ : ℂ) * (∏ p ∈ pathPrimes γ, (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      ∏ j : Fin n, P.edge (γ j.castSucc) (γ j.succ)
  let q (γ : Fin (n + 1) → Vertex) := P.closedWalk γ ∧ agreeLines γ
  have hfilter : Fintype.piFinset (fun _ : Fin (n + 1) => P.states.filter G) =
      (Fintype.piFinset (fun _ : Fin (n + 1) => P.states)).filter (fun γ => ∀ j, G (γ j)) := by
    ext γ
    simp only [Fintype.mem_piFinset, Finset.mem_filter, forall_and]
  calc
    _ = ∑ γ ∈ Fintype.piFinset (fun _ : Fin (n + 1) => P.states),
        if (∀ j, G (γ j)) ∧ q γ then f γ else 0 :=
      (sum_subtype_paths P.states (fun γ => if (∀ j : Fin (n + 1), G (γ j)) ∧ q γ then f γ else 0)).symm
    _ = _ := by
      rw [hfilter, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      by_cases h : ∀ j, G (γ j) <;> simp [h, f, q]

private def maskedTransfer (G : P.states → Prop) (u : P.states) (z : P.Memory)
    (v : P.states) (t : P.Memory) : ℂ :=
  if G u ∧ G v then P.transfer u.val z v.val t else 0

private def maskedStart (G : P.states → Prop) (u : P.states) : ℂ :=
  if G u then P.startWeight u.val else 0

private def maskedFinish (G : P.states → Prop) (u : P.states) (t : P.Memory) : ℂ :=
  if G u then P.finishWeight u.val t else 0

private def maskedRestricted (G : P.states → Prop) (m : ℕ) (u : P.states) (z : P.Memory)
    (v : P.states) (t : P.Memory) : ℂ :=
  if G u ∧ G v then P.restricted m u z v t else 0

theorem maskedMoment_transfer (G : P.states → Prop) (n : ℕ) :
    P.maskedMoment G n = ∑ γ : Fin (n + 1) → P.states,
      let γ' : Fin (n + 1) → Vertex := fun j => (γ j).val
      if (∀ j, G (γ j)) ∧ P.closedWalk γ' then
        (P.κ : ℂ) * (P.density γ' : ℂ) * ∏ j : Fin n, P.edge (γ' j.castSucc) (γ' j.succ)
      else 0 := by
  unfold maskedMoment
  refine Finset.sum_congr rfl fun γ _ => ?_
  let γ' : Fin (n + 1) → Vertex := fun j => (γ j).val
  change (if (∀ j, G (γ j)) ∧ P.closedWalk γ' ∧ agreeLines γ' then _ else _) =
    (if (∀ j, G (γ j)) ∧ P.closedWalk γ' then _ else _)
  have hγ (j : Fin (n + 1)) := P.state_props (γ j).property
  have hcov (p : ℕ) (hp : p ∈ pathPrimes γ') : ∃ q : P.primes, q.val = p := by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hp
    exact ⟨⟨p, Finset.mem_biUnion.mpr ⟨γ' j, (γ j).property, hj⟩⟩, rfl⟩
  rw [density, path_density_eq_frozen _ Subtype.val_injective γ'
    (fun j => (hγ j).1) (fun j => (hγ j).2.1) hcov]
  by_cases hG : ∀ j, G (γ j) <;> by_cases hc : P.closedWalk γ' <;>
    by_cases ha : agreeLines γ' <;> simp [hG, hc, ha, Complex.ofReal_prod, γ']

private theorem masked_transfer_on_path (G : P.states → Prop) {n : ℕ}
    (γ : Fin (n + 1) → P.states) :
    P.maskedStart G (γ 0) * propagate (P.maskedTransfer G) (P.maskedFinish G (γ (Fin.last n)))
      (List.ofFn (fun j : Fin n => γ j.succ)) (γ 0) P.vacuum =
      let γ' : Fin (n + 1) → Vertex := fun j => (γ j).val
      if (∀ j, G (γ j)) ∧ P.closedWalk γ' then
        (P.κ : ℂ) * (P.density γ' : ℂ) * ∏ j : Fin n, P.edge (γ' j.castSucc) (γ' j.succ)
      else 0 := by
  let γ' : Fin (n + 1) → Vertex := fun j => (γ j).val
  let xs := List.ofFn (fun j : Fin n => γ j.succ)
  let edgeMask (u v : P.states) : ℂ := if G u ∧ G v then 1 else 0
  let K (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) : ℂ :=
    P.transfer u.val z v.val t
  let b := P.finishWeight (γ (Fin.last n)).val
  let q : ℂ := if G (γ (Fin.last n)) then 1 else 0
  have heq : P.maskedTransfer G = fun u z v t => edgeMask u v * K u z v t := by
    funext u z v t
    by_cases h : G u ∧ G v <;> simp [maskedTransfer, edgeMask, K, h]
  have hb : P.maskedFinish G (γ (Fin.last n)) = fun t => q * b t := by
    funext t
    by_cases h : G (γ (Fin.last n)) <;> simp [maskedFinish, q, b, h]
  rw [heq, hb, propagate_boundary_scalar, propagate_scalar, edgeProduct_fin]
  change P.maskedStart G (γ 0) * (q * ((∏ j : Fin n, edgeMask (γ j.castSucc) (γ j.succ)) *
    propagate K b xs (γ 0) P.vacuum)) =
    (if (∀ j, G (γ j)) ∧ P.closedWalk γ' then _ else _)
  by_cases hG : ∀ j, G (γ j)
  · have hp : (∏ j : Fin n, edgeMask (γ j.castSucc) (γ j.succ)) = 1 :=
      Finset.prod_eq_one fun j _ => ite_eq_left ⟨hG _, hG _⟩
    have hq : q = 1 := ite_eq_left (hG (Fin.last n))
    have hstart : P.maskedStart G (γ 0) = P.startWeight (γ' 0) := ite_eq_left (hG 0)
    have hall : ((∀ j, G (γ j)) ∧ P.closedWalk γ') = P.closedWalk γ' := propext (and_iff_right hG)
    rw [hp, hq, hstart]
    simp only [one_mul, hall]
    have hmap : (List.ofFn (fun j : Fin n => γ' j.succ)) = xs.map Subtype.val := by
      rw [List.map_ofFn]
      rfl
    have he := propagate_map Subtype.val P.transfer b xs (γ 0) P.vacuum
    change propagate P.transfer b (xs.map Subtype.val) (γ' 0) P.vacuum =
      propagate K b xs (γ 0) P.vacuum at he
    rw [← he, ← hmap]
    exact P.transfer_on_path γ'
  · by_cases h₀ : G (γ 0)
    · obtain ⟨j, hj⟩ := not_forall.mp (show ¬ ∀ j : Fin n, G (γ j.castSucc) ∧ G (γ j.succ) from
        fun h => hG (fun j => Fin.cases h₀ (fun i => (h i).2) j))
      have hp : (∏ i : Fin n, edgeMask (γ i.castSucc) (γ i.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
      simp [hp, hG]
    · simp [maskedStart, h₀, hG]

private theorem masked_matrix_moment (G : P.states → Prop) (n : ℕ) :
    P.maskedMoment G n = ∑ x : P.states, P.maskedStart G x *
      kernelIter (P.maskedTransfer G) (P.maskedFinish G) n x P.vacuum := by
  rw [P.maskedMoment_transfer,
    ← sum_walk_operator (P.maskedTransfer G) (P.maskedStart G) (P.maskedFinish G) n P.vacuum]
  exact Finset.sum_congr rfl fun γ _ => (P.masked_transfer_on_path G γ).symm

private theorem masked_bounded_matrix_moment (G : P.states → Prop)
    (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.maskedMoment G n = ∑ x : P.states, P.maskedStart G x *
      kernelIter (P.maskedRestricted G (P.k * n)) (P.maskedFinish G) n x P.vacuum := by
  rw [P.masked_matrix_moment]
  have hstep (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory)
      (h : P.maskedTransfer G u z v t ≠ 0) : (P.support t).card ≤ (P.support z).card + P.k := by
    apply P.support_step (v := v.val) (z := z) (t := t) hH hJ u.property
    intro hz
    exact h (by simp [maskedTransfer, hz])
  have heq : (fun (u : P.states) (z : P.Memory) (v : P.states) (t : P.Memory) =>
      if (P.support z).card ≤ P.k * n ∧ (P.support t).card ≤ P.k * n then P.maskedTransfer G u z v t else 0) =
      P.maskedRestricted G (P.k * n) := by
    funext u z v t
    by_cases h : G u ∧ G v <;> by_cases hm : (P.support z).card ≤ P.k * n ∧ (P.support t).card ≤ P.k * n <;>
      simp [maskedTransfer, maskedRestricted, restricted, h, hm]
  refine Finset.sum_congr rfl fun x _ => congrArg (P.maskedStart G x * ·) ?_
  have hh := restrict_kernelIter (P.maskedTransfer G) (fun t => (P.support t).card)
    P.k hstep (P.maskedFinish G) (P.k * n) n x P.vacuum (by simp [P.support_vacuum])
  rwa [heq] at hh

theorem maskedMoment_pairing (G : P.states → Prop) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k) (n : ℕ) :
    P.maskedMoment G n = pairing P.weight (P.maskedBoundary G)
      ((matVec (P.maskedMatrix G (P.k * n)))^[n] (P.maskedBoundary G)) := by
  rw [P.masked_bounded_matrix_moment G hH hJ, pairing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single P.vacuum]
  · rw [kernelIter_eq_matVec, P.vacuum_weight]
    let v := (matVec (P.maskedMatrix G (P.k * n)))^[n] (P.maskedBoundary G) (u, P.vacuum)
    change P.maskedStart G u * v =
      ((P.κ * P.initialWeight u.val : ℝ) : ℂ) * (star (P.maskedBoundary G (u, P.vacuum)) * v)
    rw [maskedBoundary, P.boundary_eq]
    by_cases h : G u <;> by_cases hu : u.val.1 = (1, 0) <;>
      simp [maskedStart, startWeight, positionIndicator, h, hu]
  · intro z _ hz
    simp [maskedBoundary, P.boundary_eq, hz]
  · simp

theorem maskedMoment_bound_of_contraction
    (G : P.states → Prop) (hH : 4 ≤ P.H) (hJ : P.Jp.card = P.k)
    (hv : 0 < VV P.lam P.H P.Jp) (F : ℝ) (n : ℕ)
    (h : weightedBound P.weight (P.maskedMatrix G (P.k * n)) (LL P.H ^ (-F))) :
    ‖P.maskedMoment G n‖ ≤ LL P.H ^ (-(n : ℝ) * F) := by
  have hpos : 0 < LL P.H := zero_lt_one.trans (VJ_one_lt_log_of_four_le hH)
  have hb : energy P.weight (P.maskedBoundary G) ≤ 1 := by
    refine (Finset.sum_le_sum (fun x _ => ?_)).trans (P.boundary_energy hH hJ hv)
    by_cases hp : G x.1
    · simp [maskedBoundary, hp]
    · simp only [maskedBoundary, ite_eq_right hp, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        mul_zero]
      exact mul_nonneg (P.weight_nonneg x) (sq_nonneg _)
  rw [P.maskedMoment_pairing G hH hJ]
  have ha := (pairing_iterate_bound P.weight_nonneg (Real.rpow_pos_of_pos hpos _).le h
    (P.maskedBoundary G) n).trans
      (mul_le_mul_of_nonneg_left hb (pow_nonneg (Real.rpow_pos_of_pos hpos _).le n))
  rw [mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    show -F * (n : ℝ) = -(n : ℝ) * F by ring] at ha
  exact ha

end

end KcThm26.CM.MomentParams
