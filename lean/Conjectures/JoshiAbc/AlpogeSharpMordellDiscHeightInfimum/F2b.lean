import Mathlib

namespace DNUB

theorem coeff_C_mul {K : Type} [Field K] (c : K) (x : LaurentSeries K) (n : ℤ) :
    (HahnSeries.C c * x).coeff n = c * x.coeff n := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem alg_eq_C {K : Type} [Field K] (c : K) :
    algebraMap K (LaurentSeries K) c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem order_eq_of_coeff {K : Type} [Field K] {x : LaurentSeries K} {m : ℤ}
    (hm : x.coeff m ≠ 0) (hlt : ∀ n < m, x.coeff n = 0) : x.order = m := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hm) ?_
  by_contra h
  push Not at h
  have hx : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  exact (HahnSeries.coeff_order_eq_zero.not.2 hx) (hlt _ h)

/-- 阶两两不同的非零族：任意非平凡有限组合，在某个出现项的阶处系数非零。 -/
theorem key_coeff {K : Type} [Field K] {ι : Type*} (v : ι → LaurentSeries K)
    (hv : ∀ i, v i ≠ 0) (hinj : ∀ i j, (v i).order = (v j).order → i = j)
    (s : Finset ι) (g : ι → K) (hs : ∃ i ∈ s, g i ≠ 0) :
    ∃ i ∈ s, g i ≠ 0 ∧ (∑ j ∈ s, HahnSeries.C (g j) * v j).coeff (v i).order ≠ 0 := by
  classical
  have hne : (s.filter fun i => g i ≠ 0).Nonempty := by
    obtain ⟨i, hi, hgi⟩ := hs
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => (v i).order) hne
  rw [Finset.mem_filter] at hi
  refine ⟨i, hi.1, hi.2, ?_⟩
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi.1]
  · rw [coeff_C_mul, ← HahnSeries.leadingCoeff_eq]
    exact mul_ne_zero hi.2 (HahnSeries.leadingCoeff_ne_zero.2 (hv i))
  · intro j hj hji
    rw [coeff_C_mul]
    by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hle := hmin j (Finset.mem_filter.2 ⟨hj, hgj⟩)
      have hlt : (v i).order < (v j).order :=
        lt_of_le_of_ne hle fun h => hji (hinj j i h.symm)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]

end DNUB

namespace DLF2b

noncomputable section

open scoped TensorProduct

/-- LaurentSeries E 上 F、E 两个代数结构（都是 powerSeriesAlgebra）的塔性质。 -/
instance instTowerLS {F E : Type} [Field F] [Field E] [Algebra F E] :
    @IsScalarTower F E (LaurentSeries E) _ (Algebra.toSMul) (Algebra.toSMul) := by
  refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
  rw [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

/-- 极点阶集合。 -/
def Nset {F : Type} [Field F] (U : Subalgebra F (LaurentSeries F)) : Set ℕ :=
  {n | ∃ u ∈ U, u ≠ 0 ∧ u.order = -(n : ℤ)}

theorem coe_smul_U {F : Type} [Field F] (U : Subalgebra F (LaurentSeries F)) (c : F) (u : U) :
    ((c • u : U) : LaurentSeries F) = HahnSeries.C c * u.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, DNUB.alg_eq_C]

theorem exists_order_basis {F : Type} [Field F] (U : Subalgebra F (LaurentSeries F))
    (hU : ∀ u ∈ U, u ≠ 0 → u.order ≤ 0) :
    ∃ b : Module.Basis (Nset U) F U, ∀ n, (b n).1.order = -(n.1 : ℤ) ∧ (b n).1.leadingCoeff = 1 := by
  classical
  have key : ∀ n : Nset U, ∃ x : U, x.1.order = -(n.1 : ℤ) ∧ x.1.leadingCoeff = 1 := by
    rintro ⟨n, u, hu, hu0, huo⟩
    have hlc : u.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 hu0
    have hc1 : (HahnSeries.C (u.leadingCoeff)⁻¹ * u).coeff (-(n : ℤ)) = 1 := by
      rw [DNUB.coeff_C_mul, ← huo, ← HahnSeries.leadingCoeff_eq, inv_mul_cancel₀ hlc]
    have ho : (HahnSeries.C (u.leadingCoeff)⁻¹ * u).order = -(n : ℤ) := by
      refine DNUB.order_eq_of_coeff (by rw [hc1]; exact one_ne_zero) fun m hm => ?_
      rw [DNUB.coeff_C_mul, HahnSeries.coeff_eq_zero_of_lt_order (huo ▸ hm), mul_zero]
    refine ⟨(u.leadingCoeff)⁻¹ • ⟨u, hu⟩, ?_, ?_⟩
    · rw [coe_smul_U]; exact ho
    · rw [coe_smul_U, HahnSeries.leadingCoeff_eq, ho, hc1]
  choose bv hbo hbl using key
  have hbv0 : ∀ n, (bv n).1 ≠ 0 := fun n h => by
    have := hbl n; rw [h] at this; simp at this
  have hinj : ∀ i j, (bv i).1.order = (bv j).1.order → i = j := by
    intro i j h
    rw [hbo, hbo] at h
    exact Subtype.ext (by omega)
  have hli : LinearIndependent F bv := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    obtain ⟨j, _, _, hc⟩ :=
      DNUB.key_coeff (fun n => (bv n).1) hbv0 hinj s g ⟨i, hi, hgi⟩
    apply hc
    have h0 := congrArg U.val hsum
    rw [map_sum, map_zero] at h0
    simp only [Subalgebra.coe_val, coe_smul_U] at h0
    rw [h0, HahnSeries.coeff_zero]
  have hsp : ⊤ ≤ Submodule.span F (Set.range bv) := by
    have main : ∀ m : ℕ, ∀ u : U, u.1 ≠ 0 → u.1.order = -(m : ℤ) →
        u ∈ Submodule.span F (Set.range bv) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
      intro u hu0 huo
      have hm : m ∈ Nset U := ⟨u.1, u.2, hu0, huo⟩
      set c := u.1.leadingCoeff with hc
      have hbmem : c • bv ⟨m, hm⟩ ∈ Submodule.span F (Set.range bv) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
      by_cases hu' : u - c • bv ⟨m, hm⟩ = 0
      · rw [sub_eq_zero] at hu'
        rw [hu']; exact hbmem
      · have hcoef : ∀ n ≤ -(m : ℤ), (u - c • bv ⟨m, hm⟩).1.coeff n = 0 := by
          intro n hn
          rw [Subalgebra.coe_sub, coe_smul_U, HahnSeries.coeff_sub, DNUB.coeff_C_mul]
          rcases lt_or_eq_of_le hn with hlt | heq
          · rw [HahnSeries.coeff_eq_zero_of_lt_order (huo ▸ hlt),
              HahnSeries.coeff_eq_zero_of_lt_order ((hbo _) ▸ hlt), mul_zero, sub_zero]
          · have h1 := hbl ⟨m, hm⟩
            rw [HahnSeries.leadingCoeff_eq, hbo] at h1
            rw [heq, h1, mul_one, hc, HahnSeries.leadingCoeff_eq, huo, sub_self]
        have hne : (u - c • bv ⟨m, hm⟩).1 ≠ 0 := fun h => hu' (Subtype.ext h)
        have hgt : -(m : ℤ) < (u - c • bv ⟨m, hm⟩).1.order := by
          by_contra h
          push Not at h
          exact (HahnSeries.coeff_order_eq_zero.not.2 hne) (hcoef _ h)
        have hle0 := hU _ (u - c • bv ⟨m, hm⟩).2 hne
        have hmem := ih (-(u - c • bv ⟨m, hm⟩).1.order).toNat (by omega) _ hne (by omega)
        have := Submodule.add_mem _ hmem hbmem
        rwa [sub_add_cancel] at this
    intro u _
    by_cases hu0 : u.1 = 0
    · have : u = 0 := Subtype.ext hu0
      rw [this]; exact Submodule.zero_mem _
    · have := hU u.1 u.2 hu0
      exact main (-u.1.order).toNat u hu0 (by omega)
  refine ⟨Module.Basis.mk hli hsp, fun n => ?_⟩
  rw [Module.Basis.mk_apply]
  exact ⟨hbo n, hbl n⟩

theorem lift_injective {F E : Type} [Field F] [Field E] [Algebra F E]
    (U : Subalgebra F (LaurentSeries F)) (hU : ∀ u ∈ U, u ≠ 0 → u.order ≤ 0)
    (ι : U →ₐ[F] LaurentSeries E) (μ : E) (hμ : μ ≠ 0)
    (hι : ∀ f : U, (ι f).order = f.1.order ∧
      (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) :
    let ιE : E ⊗[F] U →ₐ[E] LaurentSeries E :=
      Algebra.TensorProduct.lift (Algebra.ofId E (LaurentSeries E)) ι (fun _ _ => Commute.all _ _)
    Function.Injective ιE ∧ ∀ z, ιE z ≠ 0 → (ιE z).order ≤ 0 := by
  classical
  intro ιE
  obtain ⟨b, hb⟩ := exists_order_basis U hU
  let bE := Algebra.TensorProduct.basis E b
  let v : Nset U → LaurentSeries E := fun n => ι (b n)
  have hv : ∀ n, ιE (bE n) = v n := by
    intro n
    simp [bE, v, ιE, Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul]
  have hvo : ∀ n, (v n).order = -(n.1 : ℤ) := fun n => by
    simp only [v]; rw [(hι _).1, (hb n).1]
  have hv0 : ∀ n, v n ≠ 0 := by
    intro n h
    have h1 := (hι (b n)).2
    rw [(hb n).2, map_one, mul_one] at h1
    have : (v n).leadingCoeff = 0 := by rw [h]; simp
    simp only [v] at this
    rw [h1] at this
    exact zpow_ne_zero _ hμ this
  have hinj : ∀ i j, (v i).order = (v j).order → i = j := by
    intro i j h
    rw [hvo, hvo] at h
    exact Subtype.ext (by omega)
  -- ιE z 用基展开
  have hexp : ∀ z, ιE z = ∑ n ∈ (bE.repr z).support, HahnSeries.C (bE.repr z n) * v n := by
    intro z
    conv_lhs => rw [← bE.linearCombination_repr z]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : ιE (bE.repr z n • bE n) =
        algebraMap E (LaurentSeries E) (bE.repr z n) * ιE (bE n) := by
      simp only [bE, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, ιE, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_one, one_mul]
    rw [h1, hv, DNUB.alg_eq_C]
  have hnz : ∀ z, z ≠ 0 → ∃ n : Nset U, (ιE z).coeff (-(n.1 : ℤ)) ≠ 0 := by
    intro z hz
    have hs : ∃ i ∈ (bE.repr z).support, bE.repr z i ≠ 0 := by
      by_contra h
      push Not at h
      apply hz
      have : bE.repr z = 0 := by
        ext i
        by_contra hi
        exact hi (h i (Finsupp.mem_support_iff.2 hi))
      simpa using congrArg bE.repr.symm this
    obtain ⟨n, _, _, hc⟩ := DNUB.key_coeff v hv0 hinj _ _ hs
    exact ⟨n, by rw [hexp]; rwa [hvo] at hc⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    by_contra h
    obtain ⟨n, hn⟩ := hnz z h
    rw [hz, HahnSeries.coeff_zero] at hn
    exact hn rfl
  · intro z hz
    have hz' : z ≠ 0 := fun h => hz (by rw [h, map_zero])
    obtain ⟨n, hn⟩ := hnz z hz'
    exact (HahnSeries.order_le_of_coeff_ne_zero hn).trans (by omega)

end

end DLF2b
