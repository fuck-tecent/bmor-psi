import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.SubspaceReduction

namespace AP

open NumberField Height Finset

variable {ι K : Type} [Fintype ι] [Nonempty ι] [Field K] [NumberField K]

/-- For a vector of nonzero units outside a fixed finite set, the coordinate
forms contribute exactly one inverse height per coordinate. -/
private theorem unit_coords (x : ι → K) (S : Finset (FinitePlace K))
    (hx : ∀ i, x i ≠ 0) (hu : ∀ v : FinitePlace K, v ∉ S → ∀ i, v (x i) = 1) :
    approxProd univ S (fun v => v) (fun _ i => LinearMap.proj i) x =
      1 / mulHeight x ^ Fintype.card ι := by
  have hnx : x ≠ 0 := fun h => hx (Classical.arbitrary ι) (congrFun h _)
  have hprim (v : FinitePlace K) (hv : v ∉ S) : (⨆ i, v (x i)) = 1 := by
    simp only [hu v hv, ciSup_const]
  have hpf (i : ι) :
      (∏ w : InfinitePlace K, w (x i) ^ w.mult) * ∏ v ∈ S, v (x i) = 1 := by
    have hfin : (∏ᶠ v : FinitePlace K, v (x i)) = ∏ v ∈ S, v (x i) :=
      finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
        by_contra hvS
        exact hv (hu v hvS i)
    rw [← hfin]
    exact prod_abs_eq_one (hx i)
  have hfac (i : ι) :
      (∏ w : InfinitePlace K, (w (x i) / ⨆ j, w (x j)) ^ w.mult) *
       ∏ v ∈ S, v (x i) / ⨆ j, v (x j) = 1 / mulHeight x := by
    simp only [div_pow, prod_div_distrib]
    rw [div_mul_div_comm, hpf i, mulHeight_eq_prod_of_forall_iSup_eq_one hnx hprim]
  rw [approxProd_univ_self_eq]
  simp only [LinearMap.proj_apply, ← prod_pow]
  have hi : (∏ w : InfinitePlace K, ∏ i, (w (x i) / ⨆ j, w (x j)) ^ w.mult) =
      ∏ i, ∏ w : InfinitePlace K, (w (x i) / ⨆ j, w (x j)) ^ w.mult := prod_comm
  have hf : (∏ v ∈ S, ∏ i, v (x i) / ⨆ j, v (x j)) =
      ∏ i, ∏ v ∈ S, v (x i) / ⨆ j, v (x j) := prod_comm
  rw [hi, hf, ← prod_mul_distrib]
  simp only [hfac, prod_const, card_univ]
  rw [div_pow, one_pow]

/-- The exceptional finite places of all coefficients and bases suffice
simultaneously for every power in the sequence. -/
theorem schmidt_unit (a z : ι → K) (ha : ∀ i, a i ≠ 0) (hz : ∀ i, z i ≠ 0) :
    ∃ S : Finset (FinitePlace K), ∀ n : ℕ,
      let x := fun i => a i * z i ^ n
      approxProd univ S (fun v => v) (fun _ i => LinearMap.proj i) x =
        1 / mulHeight x ^ Fintype.card ι := by
  classical
  have haS : (⋃ i : ι, {v : FinitePlace K | v (a i) ≠ 1}).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (ha i)
  have hzS : (⋃ i : ι, {v : FinitePlace K | v (z i) ≠ 1}).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hz i)
  refine ⟨(haS.union hzS).toFinset, fun n =>
    unit_coords (fun i => a i * z i ^ n) _ (fun i => mul_ne_zero (ha i) (pow_ne_zero _ (hz i))) ?_⟩
  intro v hv i
  have h₁ : v (a i) = 1 := by
    by_contra h
    exact hv ((haS.union hzS).mem_toFinset.mpr (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)))
  have h₂ : v (z i) = 1 := by
    by_contra h
    exact hv ((haS.union hzS).mem_toFinset.mpr (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)))
  rw [map_mul, map_pow, h₁, h₂, one_pow, mul_one]

end AP
