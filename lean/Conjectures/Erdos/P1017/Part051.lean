import Conjectures.Erdos.P1017.Part050

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- PhysicalTriangleExposure
section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Erdos1017.PhysicalTriangleExposure
private theorem clique_cons {Ω : Type*} (G : Ω × Ω → Bool)
    (hsym : ∀ x y, G (x, y) = G (y, x)) {n : ℕ} (v : Fin n → Ω)
    (hv : PhysicalCliqueRepresentative.Clique G v) (z : Ω)
    (hz : ∀ i, G (z, v i) = true) :
    PhysicalCliqueRepresentative.Clique G (Fin.cons z v) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j => exact hz j
  | succ i =>
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_succ, Fin.cons_zero, hsym] using hz i
    | succ j => exact hv i j (fun h => hij (congrArg Fin.succ h))
private theorem clique_two {Ω : Type*} (G : Ω × Ω → Bool)
    (hsym : ∀ x y, G (x, y) = G (y, x)) (x y : Ω) (hxy : G (x, y) = true) :
    PhysicalCliqueRepresentative.Clique G ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [hsym y x]
private theorem charge_eq_tupleCharge {Ω : Type*} (Y : Ω × Ω → ℝ)
    {n : ℕ} (v : Fin n → Ω) :
    PhysicalPrimal.charge Y v = FiniteArity.tupleCharge (fun x y => Y (x, y)) v := by
  have he : Function.uncurry (fun x y => Y (x, y)) = Y := by
    funext p
    cases p
    rfl
  simpa only [he] using MultipartiteHeadPrice.physicalCharge_eq_tupleCharge
    (fun x y => Y (x, y)) v
theorem charge_cons {Ω : Type*} (Y : Ω × Ω → ℝ)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) {n : ℕ} (v : Fin n → Ω) (z : Ω) :
    PhysicalPrimal.charge Y (Fin.cons z v) =
      (∑ i, Y (z, v i)) + PhysicalPrimal.charge Y v := by
  rw [charge_eq_tupleCharge,
    FiniteArity.tupleCharge_cons (fun x y => Y (x, y)) z v
      (fun i => (hsym z (v i)).symm), ← charge_eq_tupleCharge]
theorem charge_comp_equiv {Ω : Type*} (Y : Ω × Ω → ℝ) {n : ℕ}
    (v : Fin n → Ω) (e : Equiv.Perm (Fin n)) :
    PhysicalPrimal.charge Y (fun i => v (e i)) = PhysicalPrimal.charge Y v := by
  rw [charge_eq_tupleCharge, charge_eq_tupleCharge]
  change FiniteArity.tupleCharge (fun x y => Y (x, y))
    (fun i => v (e.toEmbedding i)) = _
  rw [FiniteArity.tupleCharge_subtuple (fun x y => Y (x, y)) v e.toEmbedding,
    Finset.map_univ_equiv]
  rfl
theorem charge_three {Ω : Type*} (Y : Ω × Ω → ℝ)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (x y z : Ω) :
    PhysicalPrimal.charge Y ![x, y, z] = Y (x, y) + Y (x, z) + Y (y, z) := by
  rw [charge_eq_tupleCharge Y]
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
    Fin.sum_univ_succ, hsym y x, hsym z x, hsym z y]
  ring
private theorem charge_cons_three {Ω : Type*} (Y : Ω × Ω → ℝ)
    (hsym : ∀ x y, Y (x, y) = Y (y, x)) (v : Fin 3 → Ω) (z : Ω) :
    PhysicalPrimal.charge Y (Fin.cons z v) = PhysicalPrimal.charge Y v +
      (Y (z, v 0) + Y (z, v 1) + Y (z, v 2)) := by
  rw [charge_cons Y hsym, Fin.sum_univ_three]
  ring
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem insertion_le_majorant_of_pairRegular
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (hGsym : ∀ x y, G (x, y) = G (y, x))
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (hzero : ∀ p, G p = false → Y p = 0)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (ell : ℝ) (v : Fin 3 → Ω) (z : Ω)
    (hv : PhysicalCliqueRepresentative.Clique G v) (htight : PhysicalPrimal.charge Y v = 1)
    (hregular : ∀ i j : Fin 4, i ≠ j →
      PhysicalCliqueRepresentative.PairRegular μ G Y
        ((Fin.cons z v : Fin 4 → Ω) i, (Fin.cons z v : Fin 4 → Ω) j)) :
    Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
      ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
        (if G (z, v 2) then 0 else 1)) ≤
      TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
        (Y (v 0, v 1) + Y (v 1, v 2)) (Y (v 0, v 2) + Y (v 1, v 2))
        (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) := by
  have hold : Y (v 0, v 1) + Y (v 0, v 2) + Y (v 1, v 2) = 1 := by
    have he : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [he, charge_three Y hYsym] at htight
    exact htight
  have hsub (e : Fin 3 ↪ Fin 4)
      (hc : PhysicalCliqueRepresentative.Clique G (fun i => (Fin.cons z v : Fin 4 → Ω) (e i))) :
      PhysicalPrimal.charge Y (fun i => (Fin.cons z v : Fin 4 → Ω) (e i)) ≤ 1 :=
    PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY B hB hbound htest 3 (fun i => (Fin.cons z v : Fin 4 → Ω) (e i)) hc
      (fun i j hij => hregular (e i) (e j) (fun h => hij (e.injective h)))
  apply TriangleInsertion.insertion_le_majorant
  · exact hzero _
  · exact hzero _
  · exact hzero _
  · intro _; exact hcap _
  · intro _; exact hcap _
  · intro _; exact hcap _
  · intro hz0 hz1
    let e : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
    have hc : PhysicalCliqueRepresentative.Clique G ![z, v 0, v 1] :=
      clique_cons G hGsym ![v 0, v 1] (clique_two G hGsym _ _ (hv 0 1 (by decide))) z
        (fun i => by fin_cases i <;> assumption)
    have heq : (fun i => (Fin.cons z v : Fin 4 → Ω) (e i)) = ![z, v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    have hh := hsub e (heq.symm ▸ hc)
    rw [heq, charge_three Y hYsym] at hh
    linarith
  · intro hz0 hz2
    let e : Fin 3 ↪ Fin 4 := ⟨![0, 1, 3], by decide⟩
    have hc : PhysicalCliqueRepresentative.Clique G ![z, v 0, v 2] :=
      clique_cons G hGsym ![v 0, v 2] (clique_two G hGsym _ _ (hv 0 2 (by decide))) z
        (fun i => by fin_cases i <;> assumption)
    have heq : (fun i => (Fin.cons z v : Fin 4 → Ω) (e i)) = ![z, v 0, v 2] := by
      funext i
      fin_cases i <;> rfl
    have hh := hsub e (heq.symm ▸ hc)
    rw [heq, charge_three Y hYsym] at hh
    linarith
  · intro hz1 hz2
    let e : Fin 3 ↪ Fin 4 := ⟨![0, 2, 3], by decide⟩
    have hc : PhysicalCliqueRepresentative.Clique G ![z, v 1, v 2] :=
      clique_cons G hGsym ![v 1, v 2] (clique_two G hGsym _ _ (hv 1 2 (by decide))) z
        (fun i => by fin_cases i <;> assumption)
    have heq : (fun i => (Fin.cons z v : Fin 4 → Ω) (e i)) = ![z, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    have hh := hsub e (heq.symm ▸ hc)
    rw [heq, charge_three Y hYsym] at hh
    linarith
  · intro hz0 hz1 hz2
    have hc := clique_cons G hGsym v hv z (fun i => by fin_cases i <;> assumption)
    have hh := PhysicalCliqueRepresentative.charge_le_of_pairRegular μ hG hY B hB hbound
      htest 4 (Fin.cons z v) hc hregular
    rw [charge_cons_three Y hYsym, htight] at hh
    linarith
theorem ae_insertion_le_majorant_permutations
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (hGsym : ∀ x y, G (x, y) = G (y, x))
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (hzero : ∀ p, G p = false → Y p = 0)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (ell : ℝ) (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique G v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge Y v = 1) :
    ∀ᵐ v ∂ρ, ∀ e : Equiv.Perm (Fin 3), ∀ᵐ z ∂μ,
      Y (z, v (e 0)) + Y (z, v (e 1)) + Y (z, v (e 2)) -
        ell * ((if G (z, v (e 0)) then 0 else 1) + (if G (z, v (e 1)) then 0 else 1) +
          (if G (z, v (e 2)) then 0 else 1)) ≤
        TriangleInsertion.majorant ell (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2))) (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) := by
  have hreg := PhysicalCliqueRepresentative.ae_pairRegular μ hG hY B hbound
  have hfp := PhysicalCliqueRepresentative.freshLaw_pairs_absolutelyContinuous μ
    (by norm_num : 2 ≤ 3) ρ hpairs μ (Measure.absolutelyContinuous_refl μ)
  have hgood : ∀ᵐ w ∂PhysicalCliqueRepresentative.freshLaw μ ρ,
      ∀ i j : Fin 4, i ≠ j → PhysicalCliqueRepresentative.PairRegular μ G Y (w i, w j) := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable ((hfp i j hij).ae_le hreg)
  have hprod : ∀ᵐ p ∂μ.prod ρ, ∀ i j : Fin 4, i ≠ j →
      PhysicalCliqueRepresentative.PairRegular μ G Y
        ((Fin.cons p.1 p.2 : Fin 4 → Ω) i, (Fin.cons p.1 p.2 : Fin 4 → Ω) j) :=
    ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hgood
  have hswap := (Measure.measurePreserving_swap (μ := ρ) (ν := μ)).quasiMeasurePreserving.ae hprod
  filter_upwards [hclique, htight, Measure.ae_ae_of_ae_prod hswap] with v hv ht hr e
  filter_upwards [hr] with z hz
  let E : Fin 4 → Fin 4 := Fin.cases 0 (fun i => (e i).succ)
  have hE : Function.Injective E := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim ((Fin.succ_ne_zero (e j)) hij.symm)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim ((Fin.succ_ne_zero (e i)) hij)
      | succ j => exact congrArg Fin.succ (e.injective (Fin.succ_injective _ hij))
  have hpoint (i : Fin 4) :
      (Fin.cons z (fun j => v (e j)) : Fin 4 → Ω) i = (Fin.cons z v : Fin 4 → Ω) (E i) := by
    cases i using Fin.cases <;> rfl
  apply insertion_le_majorant_of_pairRegular G hG hGsym Y hY hYsym B hB hbound
    hcap hzero htest ell (fun i => v (e i)) z
  · intro i j hij
    exact hv (e i) (e j) (fun h => hij (e.injective h))
  · exact (charge_comp_equiv Y v e).trans ht
  · intro i j hij
    rw [hpoint i, hpoint j]
    exact hz (E i) (E j) (fun h => hij (hE h))
theorem ae_insertion_le_majorant
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (hGsym : ∀ x y, G (x, y) = G (y, x))
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (hzero : ∀ p, G p = false → Y p = 0)
    (htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (ell : ℝ) (ρ : Measure (Fin 3 → Ω)) [IsFiniteMeasure ρ]
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique G v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge Y v = 1) :
    ∀ᵐ v ∂ρ, ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
        TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
          (Y (v 0, v 1) + Y (v 1, v 2)) (Y (v 0, v 2) + Y (v 1, v 2))
          (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) := by
  have hreg := PhysicalCliqueRepresentative.ae_pairRegular μ hG hY B hbound
  have hfp := PhysicalCliqueRepresentative.freshLaw_pairs_absolutelyContinuous μ
    (by norm_num : 2 ≤ 3) ρ hpairs μ (Measure.absolutelyContinuous_refl μ)
  have hgood : ∀ᵐ w ∂PhysicalCliqueRepresentative.freshLaw μ ρ,
      ∀ i j : Fin 4, i ≠ j → PhysicalCliqueRepresentative.PairRegular μ G Y (w i, w j) := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable ((hfp i j hij).ae_le hreg)
  have hprod : ∀ᵐ p ∂μ.prod ρ, ∀ i j : Fin 4, i ≠ j →
      PhysicalCliqueRepresentative.PairRegular μ G Y
        ((Fin.cons p.1 p.2 : Fin 4 → Ω) i, (Fin.cons p.1 p.2 : Fin 4 → Ω) j) :=
    ae_of_ae_map PhysicalCliqueRepresentative.measurable_cons.aemeasurable hgood
  have hswap := (Measure.measurePreserving_swap (μ := ρ) (ν := μ)).quasiMeasurePreserving.ae hprod
  filter_upwards [hclique, htight, Measure.ae_ae_of_ae_prod hswap] with v hv ht hr
  filter_upwards [hr] with z hz
  exact insertion_le_majorant_of_pairRegular G hG hGsym Y hY hYsym B hB hbound
    hcap hzero htest ell v z hv ht hz
omit [MeasurableSpace.CountablyGenerated Ω] in
theorem first_star_pos_of_insertion_and_capacity
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ) (hbound : ∀ p, |Y p| ≤ B)
    (hcap : ∀ p, Y p ≤ 1) (ell ν : ℝ) (hell : ell ∈ Icc (1 / 2 : ℝ) 1)
    (v : Fin 3 → Ω) (I : Set Ω) (hI : MeasurableSet I)
    (hA : 1 / 3 ≤ μ.real I)
    (hmargin : (1 - ell) * (1 - μ.real I) < 3 * (ν - ell))
    (hold : Y (v 0, v 1) + Y (v 0, v 2) + Y (v 1, v 2) = 1)
    (hroot : ∀ᵐ z ∂μ, G (z, v 0) = false ↔ z ∈ I)
    (h1 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 1) = true)
    (h2 : ∀ᵐ z ∂μ, z ∈ I → G (z, v 2) = true)
    (hmean : ∀ i : Fin 3, (∫ z, Y (z, v i) +
      ell * (if G (z, v i) then 1 else 0) ∂μ) = ν)
    (hmissing1 : μ.real {z | G (z, v 1) = false} ≤ 1 - 2 * μ.real I)
    (hmissing2 : μ.real {z | G (z, v 2) = false} ≤ 1 - 2 * μ.real I)
    (hinsertion : ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
        TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
          (Y (v 0, v 1) + Y (v 1, v 2)) (Y (v 0, v 2) + Y (v 1, v 2))
          (G (z, v 0)) (G (z, v 1)) (G (z, v 2))) :
    0 < Y (v 0, v 1) := by
  classical
  by_contra hpos
  let u := Y (v 0, v 1)
  let w := Y (v 0, v 2)
  have hu : u ≤ 0 := le_of_not_gt hpos
  have hell0 : 0 ≤ ell := by linarith [hell.1]
  let F1 := {z | G (z, v 1) = false}
  let F2 := {z | G (z, v 2) = false}
  have hF1 : MeasurableSet F1 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  have hF2 : MeasurableSet F2 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  let L := fun z => Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
    ell * ((if G (z, v 0) then 0 else 1) + (if G (z, v 1) then 0 else 1) +
      (if G (z, v 2) then 0 else 1))
  let R := fun z => I.indicator (fun _ => u + w - ell) z +
    F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => 1 - ell - u) z
  have hle : L ≤ᵐ[μ] R := by
    filter_upwards [hinsertion, hroot, h1, h2] with z hi hr h1 h2
    have hs1 : Y (v 0, v 1) + Y (v 1, v 2) = 1 - w := by dsimp [w]; linarith
    have hs2 : Y (v 0, v 2) + Y (v 1, v 2) = 1 - u := by dsimp [u]; linarith
    rw [hs1, hs2] at hi
    have hm := TriangleInsertion.majorant_le_universal_cover ell u w
      (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) (z ∈ I) hr h1 h2 hell0 hu
    have hh := hi.trans hm
    simpa only [L, R, u, w, F1, F2, Set.indicator, mem_ofPred_eq] using hh
  let f := fun i : Fin 3 => fun z => Y (z, v i) + ell * (if G (z, v i) then 1 else 0)
  have hf (i : Fin 3) : Integrable (f i) μ := by
    have hy : Integrable (fun z => Y (z, v i)) μ := Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hbound (z, v i)))
    have hg : Integrable (fun z => if G (z, v i) then (1 : ℝ) else 0) μ :=
      Integrable.of_bound
        (Measurable.ite ((hG.comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall (fun z => by cases G (z, v i) <;> norm_num))
    exact hy.add (hg.const_mul ell)
  have hL : L = fun z => f 0 z + f 1 z + f 2 z - 3 * ell := by
    funext z
    cases h0 : G (z, v 0) <;> cases h1 : G (z, v 1) <;> cases h2 : G (z, v 2) <;>
      simp [L, f, h0, h1, h2] <;> ring
  have hiL : Integrable L μ := by
    rw [hL]
    exact (((hf 0).add (hf 1)).add (hf 2)).sub (integrable_const (3 * ell))
  have hmeanL : (∫ z, L z ∂μ) = 3 * (ν - ell) := by
    rw [hL, integral_sub, integral_add, integral_add]
    change (∫ z, f 0 z ∂μ) + (∫ z, f 1 z ∂μ) + (∫ z, f 2 z ∂μ) - _ = _
    rw [show (∫ z, f 0 z ∂μ) = ν from hmean 0,
      show (∫ z, f 1 z ∂μ) = ν from hmean 1,
      show (∫ z, f 2 z ∂μ) = ν from hmean 2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
    all_goals first
      | exact integrable_const _
      | exact hf 0
      | exact hf 1
      | exact hf 2
      | exact (hf 0).add (hf 1)
      | exact ((hf 0).add (hf 1)).add (hf 2)
  have hi0 : Integrable (I.indicator (fun _ : Ω => u + w - ell)) μ :=
    (integrable_const _).indicator hI
  have hi1 : Integrable (F1.indicator (fun _ : Ω => max (1 - ell - w) 0)) μ :=
    (integrable_const _).indicator hF1
  have hi2 : Integrable (F2.indicator (fun _ : Ω => 1 - ell - u)) μ :=
    (integrable_const _).indicator hF2
  have hiR : Integrable R μ := (hi0.add hi1).add hi2
  have hmeanR : (∫ z, R z ∂μ) = μ.real I * (u + w - ell) +
      μ.real F1 * max (1 - ell - w) 0 + μ.real F2 * (1 - ell - u) := by
    rw [show R = fun z => I.indicator (fun _ => u + w - ell) z +
      F1.indicator (fun _ => max (1 - ell - w) 0) z +
      F2.indicator (fun _ => 1 - ell - u) z from rfl,
      integral_add, integral_add,
      integral_indicator hI, integral_indicator hF1, integral_indicator hF2]
    simp only [setIntegral_const, smul_eq_mul]
    all_goals first
      | exact hi0
      | exact hi1
      | exact hi2
      | exact hi0.add hi1
  have hh := integral_mono_ae hiL hiR hle
  rw [hmeanL, hmeanR] at hh
  have hm1 := mul_le_mul_of_nonneg_right hmissing1 (le_max_right (1 - ell - w) 0)
  have hm2 := mul_le_mul_of_nonneg_right hmissing2 (show 0 ≤ 1 - ell - u by linarith [hell.2])
  have hscalar := TriangleInsertion.nonpositive_star_capacity hA hell0 hu (hcap (v 0, v 2))
  change 3 * (ν - ell) ≤ μ.real I * (u + w - ell) +
    μ.real {z | G (z, v 1) = false} * max (1 - ell - w) 0 +
    μ.real {z | G (z, v 2) = false} * (1 - ell - u) at hh
  change μ.real I * (u + w - ell) + (1 - 2 * μ.real I) *
    (max (1 - ell - w) 0 + (1 - ell - u)) ≤ (1 - ell) * (1 - μ.real I) at hscalar
  nlinarith
end Erdos1017.PhysicalTriangleExposure
end
end
-- PhysicalDiffuseTriangleStar
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.PhysicalDiffuseTriangleStar
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
private theorem sample_charge_bound
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    {n : ℕ} (htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1)
    (ν : Fin n → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ν i ≪ μ) :
    (∑ ij : PhysicalPrimal.PairIndex n,
      ∫ z, Y z ∂(ν ij.val.1).prod (ν ij.val.2)) / 2 ≤
      1 + ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * B + 1) *
        ∑ ij : PhysicalPrimal.PairIndex n,
          (1 - ∫ z, PhysicalCliqueRepresentative.edgeIndicator G z
            ∂(ν ij.val.1).prod (ν ij.val.2)) := by
  have hac := PhysicalCliqueRepresentative.pi_absolutelyContinuous μ ν hν
  have hp : ∀ᵐ w ∂Measure.pi ν, PhysicalPrimal.charge Y w ≤ 1 +
      ((Fintype.card (PhysicalPrimal.PairIndex n) : ℝ) * B + 1) *
        PhysicalCliqueRepresentative.missingPairs G w := by
    filter_upwards [hac.ae_le htest] with w hw
    exact PhysicalCliqueRepresentative.charge_le_missing_penalty G Y B hB hbound w hw
  have hint : Integrable (PhysicalPrimal.charge Y) (Measure.pi ν) := by
    unfold PhysicalPrimal.charge
    apply Integrable.div_const
    apply integrable_finsetSum
    intro ij _
    exact PhysicalCliqueRepresentative.integrable_of_bounded _
      (hY.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) B
      (fun _ => hbound _)
  have hm : Integrable (PhysicalCliqueRepresentative.missingPairs G) (Measure.pi ν) := by
    unfold PhysicalCliqueRepresentative.missingPairs
    apply integrable_finsetSum
    intro ij _
    apply (integrable_const 1).sub
    apply PhysicalCliqueRepresentative.integrable_of_bounded _
      ((PhysicalCliqueRepresentative.measurable_edgeIndicator hG).comp
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _))) 1
    intro w
    change |PhysicalCliqueRepresentative.edgeIndicator G (w ij.val.1, w ij.val.2)| ≤ 1
    rw [abs_of_nonneg (PhysicalCliqueRepresentative.edgeIndicator_bounds G _).1]
    exact (PhysicalCliqueRepresentative.edgeIndicator_bounds G _).2
  have hle := integral_mono_ae hint ((integrable_const 1).add (hm.const_mul _)) hp
  dsimp only [Pi.add_apply] at hle
  rw [integral_add (integrable_const 1) (hm.const_mul _), integral_const_mul,
    PhysicalCliqueRepresentative.integral_charge_pi ν hY B hbound,
    PhysicalCliqueRepresentative.integral_missingPairs_pi ν hG] at hle
  simpa using hle
private theorem ordered_four {α : Type*} (F : α × α → ℝ) (x y z : α) :
    (∑ ij : PhysicalPrimal.PairIndex 4,
      F ((![x, x, y, z] : Fin 4 → α) ij.val.1, ![x, x, y, z] ij.val.2)) / 2 =
      F (x, x) + F (x, y) + F (y, x) + F (x, z) + F (z, x) +
        (F (y, z) + F (z, y)) / 2 := by
  change PhysicalPrimal.charge F (![x, x, y, z] : Fin 4 → α) = _
  have he := MultipartiteHeadPrice.physicalCharge_eq_tupleCharge
    (fun a b => F (a, b)) (![x, x, y, z] : Fin 4 → α)
  change PhysicalPrimal.charge F _ = _ at he
  rw [he]
  simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
    Fin.sum_univ_succ]
  ring
private theorem repeat_cell_limit {Y : Fin 3 × Fin 3 → ℝ}
    (F H : ℕ → Fin 3 × Fin 3 → ℝ) (ell C : ℝ)
    (hF : ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => F n (i, j)) atTop (nhds (Y (i, j))))
    (hH : ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => H n (i, j)) atTop (nhds (1 : ℝ)))
    (hfloor : ∀ n, -ell ≤ F n (0, 0))
    (hdiag : ∀ n, H n (0, 0) = 1)
    (hsym : ∀ i j : Fin 3, Y (i, j) = Y (j, i))
    (htight : Y (0, 1) + Y (0, 2) + Y (1, 2) = 1)
    (hbound : ∀ n,
      (∑ ij : PhysicalPrimal.PairIndex 4,
        F n ((![(0 : Fin 3), 0, 1, 2] : Fin 4 → Fin 3) ij.val.1,
          ![(0 : Fin 3), 0, 1, 2] ij.val.2)) / 2 ≤
      1 + C * ∑ ij : PhysicalPrimal.PairIndex 4,
        (1 - H n ((![(0 : Fin 3), 0, 1, 2] : Fin 4 → Fin 3) ij.val.1,
          ![(0 : Fin 3), 0, 1, 2] ij.val.2))) :
    Y (0, 1) + Y (0, 2) ≤ ell := by
  let L (n : ℕ) := -ell + F n (0, 1) + F n (1, 0) + F n (0, 2) + F n (2, 0) +
    (F n (1, 2) + F n (2, 1)) / 2
  let R (n : ℕ) := 1 + C * (2 * ((1 - H n (0, 1)) + (1 - H n (1, 0)) +
    (1 - H n (0, 2)) + (1 - H n (2, 0)) +
    ((1 - H n (1, 2)) + (1 - H n (2, 1))) / 2))
  have hle : ∀ n, L n ≤ R n := by
    intro n
    have hb := hbound n
    rw [ordered_four] at hb
    have hm := ordered_four (fun p => 1 - H n p) (0 : Fin 3) 1 2
    have he : (∑ ij : PhysicalPrimal.PairIndex 4,
        (1 - H n ((![(0 : Fin 3), 0, 1, 2] : Fin 4 → Fin 3) ij.val.1,
          ![(0 : Fin 3), 0, 1, 2] ij.val.2))) =
      2 * ((1 - H n (0, 1)) + (1 - H n (1, 0)) +
        (1 - H n (0, 2)) + (1 - H n (2, 0)) +
        ((1 - H n (1, 2)) + (1 - H n (2, 1))) / 2) := by
      rw [hdiag] at hm
      linarith only [hm]
    rw [he] at hb
    dsimp only [L, R]
    linarith only [hb, hfloor n]
  have hleft : Tendsto L atTop (nhds (-ell + 1 + (Y (0, 1) + Y (0, 2)))) := by
    have hc : Tendsto (fun _ : ℕ => -ell) atTop (nhds (-ell)) := tendsto_const_nhds
    have ht := (((((hc.add (hF 0 1 (by decide))).add
      (hF 1 0 (by decide))).add (hF 0 2 (by decide))).add
      (hF 2 0 (by decide))).add
      (((hF 1 2 (by decide)).add (hF 2 1 (by decide))).div_const 2))
    have heq : -ell + Y (0, 1) + Y (1, 0) + Y (0, 2) + Y (2, 0) +
        (Y (1, 2) + Y (2, 1)) / 2 = -ell + 1 + (Y (0, 1) + Y (0, 2)) := by
      rw [hsym 1 0, hsym 2 0, hsym 2 1]
      linarith only [htight]
    rw [heq] at ht
    exact ht
  have hright : Tendsto R atTop (nhds (1 : ℝ)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    have hh (i j : Fin 3) (hij : i ≠ j) := hone.sub (hH i j hij)
    have ht := (((((hh 0 1 (by decide)).add (hh 1 0 (by decide))).add
      (hh 0 2 (by decide))).add (hh 2 0 (by decide))).add
      (((hh 1 2 (by decide)).add (hh 2 1 (by decide))).div_const 2))
    have hc : Tendsto (fun _ : ℕ => C) atTop (nhds C) := tendsto_const_nhds
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    have hr := hone.add (hc.mul (htwo.mul ht))
    simpa only [R, sub_self, add_zero, zero_add, zero_div, mul_zero] using hr
  have hlim := le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall hle)
  linarith only [hlim]
private theorem self_sample_bounds
    (G : Ω × Ω → Bool) (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (B : ℝ) (hbound : ∀ p, |Y p| ≤ B) (D : Set Ω) (ell : ℝ)
    (hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      G p = true ∧ -ell ≤ Y p)
    (ν : Measure Ω) [IsProbabilityMeasure ν] (hν : ν ≪ μ)
    (hνD : ∀ᵐ x ∂ν, x ∈ D) :
    -ell ≤ (∫ z, Y z ∂ν.prod ν) ∧
      (∫ z, PhysicalCliqueRepresentative.edgeIndicator G z ∂ν.prod ν) = 1 := by
  have hp : ∀ᵐ p ∂ν.prod ν, G p = true ∧ -ell ≤ Y p := by
    filter_upwards [(hν.prod hν).ae_le hfloor,
      Measure.quasiMeasurePreserving_fst.ae hνD,
      Measure.quasiMeasurePreserving_snd.ae hνD] with p hf hx hy
    exact hf hx hy
  constructor
  · have hi := PhysicalCliqueRepresentative.integrable_of_bounded (ν.prod ν) hY B hbound
    have hm := integral_mono_ae (integrable_const (-ell)) hi (hp.mono (fun _ h => h.2))
    simpa using hm
  · have he : PhysicalCliqueRepresentative.edgeIndicator G =ᵐ[ν.prod ν]
        (fun _ => (1 : ℝ)) := hp.mono (fun p h => by
      simp only [PhysicalCliqueRepresentative.edgeIndicator, h.1, ↓reduceIte])
    rw [integral_congr_ae he]
    simp
variable [MeasurableSpace.CountablyGenerated Ω]
private theorem star_le_of_refined_cells
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    (D : Set Ω) (hD : MeasurableSet D) (ell : ℝ)
    (hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      G p = true ∧ -ell ≤ Y p)
    (htest : ∀ᵐ w ∂Measure.pi (fun _ : Fin 4 => μ),
      PhysicalCliqueRepresentative.Clique G w → PhysicalPrimal.charge Y w ≤ 1)
    (v : Fin 3 → Ω) (hv : PhysicalCliqueRepresentative.Clique G v)
    (htight : PhysicalPrimal.charge Y v = 1) (hvD : v 0 ∈ D)
    (hcell : ∀ i n, μ (PhysicalRefinedPartitionAverages.refinedCell D n (v i)) ≠ 0)
    (hYlim : ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => PhysicalRefinedPartitionAverages.refinedCellAverage μ D n Y
        (v i, v j)) atTop (nhds (Y (v i, v j))))
    (hGlim : ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => PhysicalRefinedPartitionAverages.refinedCellAverage μ D n
        (PhysicalCliqueRepresentative.edgeIndicator G) (v i, v j)) atTop
          (nhds (PhysicalCliqueRepresentative.edgeIndicator G (v i, v j)))) :
    Y (v 0, v 1) + Y (v 0, v 2) ≤ ell := by
  let ν (n : ℕ) (i : Fin 3) := PhysicalCliqueRepresentative.cellLaw μ
    (PhysicalRefinedPartitionAverages.refinedCell D n (v i))
  let : ∀ n i, IsProbabilityMeasure (ν n i) := fun n i =>
    PhysicalCliqueRepresentative.cellLaw_probability μ _ (hcell i n)
  let F (n : ℕ) (p : Fin 3 × Fin 3) := ∫ z, Y z ∂(ν n p.1).prod (ν n p.2)
  let H (n : ℕ) (p : Fin 3 × Fin 3) := ∫ z,
    PhysicalCliqueRepresentative.edgeIndicator G z ∂(ν n p.1).prod (ν n p.2)
  have havg (f : Ω × Ω → ℝ) (n : ℕ) (i j : Fin 3) :
      (∫ z, f z ∂(ν n i).prod (ν n j)) =
        PhysicalRefinedPartitionAverages.refinedCellAverage μ D n f (v i, v j) :=
    PhysicalCliqueRepresentative.integral_cellLaw_prod μ _ _ (hcell i n) (hcell j n) f
  have hFlim (i j : Fin 3) (hij : i ≠ j) :
      Tendsto (fun n => F n (i, j)) atTop (nhds (Y (v i, v j))) := by
    simpa only [F, havg] using hYlim i j hij
  have hHlim (i j : Fin 3) (hij : i ≠ j) :
      Tendsto (fun n => H n (i, j)) atTop (nhds (1 : ℝ)) := by
    have hg := hGlim i j hij
    have he : PhysicalCliqueRepresentative.edgeIndicator G (v i, v j) = 1 := by
      simp only [PhysicalCliqueRepresentative.edgeIndicator, hv i j hij, ↓reduceIte]
    rw [he] at hg
    simpa only [H, havg] using hg
  have hself (n : ℕ) : -ell ≤ F n (0, 0) ∧ H n (0, 0) = 1 := by
    have hνD : ∀ᵐ x ∂ν n 0, x ∈ D := by
      change ∀ᵐ x ∂(μ (PhysicalRefinedPartitionAverages.refinedCell D n (v 0)))⁻¹ •
        μ.restrict (PhysicalRefinedPartitionAverages.refinedCell D n (v 0)), x ∈ D
      apply Measure.ae_smul_measure
      exact (ae_restrict_mem
        (PhysicalRefinedPartitionAverages.measurableSet_refinedCell D hD n (v 0))).mono
          (fun x hx => PhysicalRefinedPartitionAverages.refinedCell_subset_of_mem
            D n (v 0) hvD hx)
    exact self_sample_bounds G Y hY B hbound D ell hfloor (ν n 0)
      (PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ _) hνD
  have htest' (n : ℕ) := sample_charge_bound G hG Y hY B hB hbound htest
    (fun j : Fin 4 => ν n ((![(0 : Fin 3), 0, 1, 2] : Fin 4 → Fin 3) j))
    (fun _ => PhysicalCliqueRepresentative.cellLaw_absolutelyContinuous μ _)
  have htight' : Y (v 0, v 1) + Y (v 0, v 2) + Y (v 1, v 2) = 1 := by
    have he : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [he, PhysicalTriangleExposure.charge_three Y hYsym] at htight
    exact htight
  exact repeat_cell_limit (Y := fun p : Fin 3 × Fin 3 => Y (v p.1, v p.2)) F H ell
    ((Fintype.card (PhysicalPrimal.PairIndex 4) : ℝ) * B + 1)
    hFlim hHlim (fun n => (hself n).1) (fun n => (hself n).2)
    (fun i j => hYsym (v i) (v j)) htight' htest'
theorem ae_permuted_triangle_star_le
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y)
    (hYsym : ∀ x y, Y (x, y) = Y (y, x))
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ p, |Y p| ≤ B)
    (D : Set Ω) (hD : MeasurableSet D) (ell : ℝ)
    (hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ D → p.2 ∈ D →
      G p = true ∧ -ell ≤ Y p)
    (htest : ∀ᵐ w ∂Measure.pi (fun _ : Fin 4 => μ),
      PhysicalCliqueRepresentative.Clique G w → PhysicalPrimal.charge Y w ≤ 1)
    (ρ : Measure (Fin 3 → Ω))
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique G v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge Y v = 1) :
    ∀ᵐ v ∂ρ, ∀ e : Equiv.Perm (Fin 3), v (e 0) ∈ D →
      Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)) ≤ ell := by
  have hYconv := PhysicalRefinedPartitionAverages.ae_tendsto_refinedCellAverage μ D hD
    (PhysicalCliqueRepresentative.integrable_of_bounded (μ.prod μ) hY B hbound)
    hY.stronglyMeasurable
  have hE := PhysicalCliqueRepresentative.measurable_edgeIndicator hG
  have hGbound (p : Ω × Ω) : |PhysicalCliqueRepresentative.edgeIndicator G p| ≤ 1 := by
    rw [abs_of_nonneg (PhysicalCliqueRepresentative.edgeIndicator_bounds G _).1]
    exact (PhysicalCliqueRepresentative.edgeIndicator_bounds G _).2
  have hGconv := PhysicalRefinedPartitionAverages.ae_tendsto_refinedCellAverage μ D hD
    (PhysicalCliqueRepresentative.integrable_of_bounded (μ.prod μ) hE 1 hGbound)
    hE.stronglyMeasurable
  have hpairY : ∀ᵐ v ∂ρ, ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => PhysicalRefinedPartitionAverages.refinedCellAverage μ D n Y
        (v i, v j)) atTop (nhds (Y (v i, v j))) := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable ((hpairs i j hij).ae_le hYconv)
  have hpairG : ∀ᵐ v ∂ρ, ∀ i j : Fin 3, i ≠ j →
      Tendsto (fun n => PhysicalRefinedPartitionAverages.refinedCellAverage μ D n
        (PhysicalCliqueRepresentative.edgeIndicator G) (v i, v j)) atTop
          (nhds (PhysicalCliqueRepresentative.edgeIndicator G (v i, v j))) := by
    simp only [ae_all_iff]
    intro i j hij
    exact ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable ((hpairs i j hij).ae_le hGconv)
  have hcells : ∀ᵐ v ∂ρ, ∀ i n,
      μ (PhysicalRefinedPartitionAverages.refinedCell D n (v i)) ≠ 0 := by
    simp only [ae_all_iff]
    intro i n
    exact (ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs μ
        (by norm_num : 2 ≤ 3) ρ hpairs i).ae_le
          (PhysicalRefinedPartitionAverages.ae_positive_refinedCells μ D))).mono
            (fun _ hx => hx n)
  filter_upwards [hpairY, hpairG, hcells, hclique, htight] with v hy hg hc hcl ht e hvD
  have hperm : ∀ i j : Fin 3, i ≠ j → e i ≠ e j :=
    fun _ _ hij he => hij (e.injective he)
  exact star_le_of_refined_cells G hG Y hY hYsym B hB hbound D hD ell hfloor htest
    (fun i => v (e i)) (fun i j hij => hcl _ _ (hperm i j hij))
    ((PhysicalTriangleExposure.charge_comp_equiv Y v e).trans ht) hvD
    (fun i n => hc (e i) n) (fun i j hij => hy _ _ (hperm i j hij))
    (fun i j hij => hg _ _ (hperm i j hij))
end Erdos1017.PhysicalDiffuseTriangleStar
end
end
-- SelectedDiffuseTriangleStar
section
noncomputable section
open MeasureTheory Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem ae_permuted_diffuse_triangle_star_le
    (S : SelectedHighLowStructure W m)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (ρ : Measure (Fin 3 → Ω))
    (hpairs : ∀ i j : Fin 3, i ≠ j → ρ.map (fun v => (v i, v j)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂ρ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂ρ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂ρ, ∀ e : Equiv.Perm (Fin 3), v (e 0) ∈ S.D →
      PhysicalRepresentative.charge W m (v (e 0)) (v (e 1)) +
        PhysicalRepresentative.charge W m (v (e 0)) (v (e 2)) ≤ -m := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  have hs := hW.strict_gap_structure hd hgap
  have hfloor : ∀ᵐ p ∂μ.prod μ, p.1 ∈ S.D → p.2 ∈ S.D →
      G p = true ∧ -(-m) ≤ Y p := by
    filter_upwards [S.hDcomplete, hW.moment_mem,
      PhysicalRepresentative.adjacency_moment_ae_eq W m hs.strict_support,
      PhysicalRepresentative.charge_ae_eq W m hs.strict_support]
      with p hc hm ha hy hx hz
    have hA := hc hx hz
    have hG : G p = true := by
      rw [ha] at hA
      cases hg : PhysicalRepresentative.adjacency W m p.1 p.2 with
      | false => simp [hg] at hA
      | true => exact hg
    refine ⟨hG, ?_⟩
    change -(-m) ≤ PhysicalRepresentative.charge W m p.1 p.2
    simp only [neg_neg]
    rw [hy]
    rw [shiftedMoment_eq] at hm
    change m ≤ W.moment CappedColor.charge p
    rw [hc hx hz] at hm
    nlinarith [hm.1]
  have htest : ∀ᵐ v ∂Measure.pi (fun _ : Fin 4 => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m hs.strict_support
      hW.deterministic 4] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  exact PhysicalDiffuseTriangleStar.ae_permuted_triangle_star_le G
    (PhysicalRepresentative.measurable_adjacency W m) Y
    (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_symm W m) 3 (by norm_num)
    (fun p => PhysicalRepresentative.charge_bound W m p.1 p.2)
    S.D S.hD (-m) hfloor htest ρ hpairs hclique htight
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedUpperE2PrivateExposure
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
private theorem triangle_integral_le_private_cover
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (G : Ω × Ω → Bool) (hG : Measurable G)
    (Y : Ω × Ω → ℝ) (hY : Measurable Y) (B : ℝ)
    (hbound : ∀ p, |Y p| ≤ B)
    (ell ν : ℝ) (v : Fin 3 → Ω) (C : Set Ω) (hC : MeasurableSet C)
    (hmean : ∀ i : Fin 3, (∫ z, Y (z, v i) +
      ell * (if G (z, v i) then 1 else 0) ∂μ) = ν)
    (hinsertion : ∀ᵐ z ∂μ,
      Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
        ell * ((if G (z, v 0) then 0 else 1) +
          (if G (z, v 1) then 0 else 1) +
          (if G (z, v 2) then 0 else 1)) ≤
          TriangleInsertion.majorant ell (Y (v 0, v 1) + Y (v 0, v 2))
            (Y (v 0, v 1) + Y (v 1, v 2))
            (Y (v 0, v 2) + Y (v 1, v 2))
            (G (z, v 0)) (G (z, v 1)) (G (z, v 2)))
    (hcover : ∀ᵐ z ∂μ,
      TriangleInsertion.majorant ell
        (Y (v 0, v 1) + Y (v 0, v 2))
        (Y (v 0, v 1) + Y (v 1, v 2))
        (Y (v 0, v 2) + Y (v 1, v 2))
        (G (z, v 0)) (G (z, v 1)) (G (z, v 2)) ≤
          C.indicator (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
            {z | G (z, v 1) = false}.indicator
              (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
            {z | G (z, v 2) = false}.indicator
              (fun _ => 1 - ell - Y (v 0, v 1)) z) :
    3 * (ν - ell) ≤
      μ.real C * (Y (v 0, v 1) + Y (v 0, v 2) - ell) +
        μ.real {z | G (z, v 1) = false} *
          max (1 - ell - Y (v 0, v 2)) 0 +
        μ.real {z | G (z, v 2) = false} *
          (1 - ell - Y (v 0, v 1)) := by
  let F1 := {z | G (z, v 1) = false}
  let F2 := {z | G (z, v 2) = false}
  have hF1 : MeasurableSet F1 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  have hF2 : MeasurableSet F2 := (hG.comp (measurable_id.prodMk measurable_const))
    (measurableSet_singleton false)
  let L := fun z => Y (z, v 0) + Y (z, v 1) + Y (z, v 2) -
    ell * ((if G (z, v 0) then 0 else 1) +
      (if G (z, v 1) then 0 else 1) +
      (if G (z, v 2) then 0 else 1))
  let R := fun z => C.indicator
    (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
    F1.indicator (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
    F2.indicator (fun _ => 1 - ell - Y (v 0, v 1)) z
  have hle : L ≤ᵐ[μ] R := by
    filter_upwards [hinsertion, hcover] with z hi hc
    exact hi.trans hc
  let f := fun i : Fin 3 => fun z => Y (z, v i) +
    ell * (if G (z, v i) then 1 else 0)
  have hf (i : Fin 3) : Integrable (f i) μ := by
    have hy : Integrable (fun z => Y (z, v i)) μ := Integrable.of_bound
      (hY.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
      (Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs] using hbound (z, v i)))
    have hg : Integrable (fun z => if G (z, v i) then (1 : ℝ) else 0) μ :=
      Integrable.of_bound
        (Measurable.ite ((hG.comp (measurable_id.prodMk measurable_const))
          (measurableSet_singleton true)) measurable_const measurable_const).aestronglyMeasurable
        1 (Eventually.of_forall (fun z => by cases G (z, v i) <;> norm_num))
    exact hy.add (hg.const_mul ell)
  have hL : L = fun z => f 0 z + f 1 z + f 2 z - 3 * ell := by
    funext z
    cases h0 : G (z, v 0) <;> cases h1 : G (z, v 1) <;>
      cases h2 : G (z, v 2) <;>
      simp [L, f, h0, h1, h2] <;> ring
  have hiL : Integrable L μ := by
    rw [hL]
    exact (((hf 0).add (hf 1)).add (hf 2)).sub (integrable_const (3 * ell))
  have hmeanL : (∫ z, L z ∂μ) = 3 * (ν - ell) := by
    rw [hL, integral_sub, integral_add, integral_add]
    change (∫ z, f 0 z ∂μ) + (∫ z, f 1 z ∂μ) +
      (∫ z, f 2 z ∂μ) - _ = _
    rw [show (∫ z, f 0 z ∂μ) = ν from hmean 0,
      show (∫ z, f 1 z ∂μ) = ν from hmean 1,
      show (∫ z, f 2 z ∂μ) = ν from hmean 2]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
    all_goals first
      | exact integrable_const _
      | exact hf 0
      | exact hf 1
      | exact hf 2
      | exact (hf 0).add (hf 1)
      | exact ((hf 0).add (hf 1)).add (hf 2)
  have hi0 : Integrable (C.indicator
      (fun _ : Ω => Y (v 0, v 1) + Y (v 0, v 2) - ell)) μ :=
    (integrable_const _).indicator hC
  have hi1 : Integrable (F1.indicator
      (fun _ : Ω => max (1 - ell - Y (v 0, v 2)) 0)) μ :=
    (integrable_const _).indicator hF1
  have hi2 : Integrable (F2.indicator
      (fun _ : Ω => 1 - ell - Y (v 0, v 1))) μ :=
    (integrable_const _).indicator hF2
  have hiR : Integrable R μ := (hi0.add hi1).add hi2
  have hmeanR : (∫ z, R z ∂μ) =
      μ.real C * (Y (v 0, v 1) + Y (v 0, v 2) - ell) +
        μ.real F1 * max (1 - ell - Y (v 0, v 2)) 0 +
        μ.real F2 * (1 - ell - Y (v 0, v 1)) := by
    rw [show R = fun z => C.indicator
      (fun _ => Y (v 0, v 1) + Y (v 0, v 2) - ell) z +
      F1.indicator (fun _ => max (1 - ell - Y (v 0, v 2)) 0) z +
      F2.indicator (fun _ => 1 - ell - Y (v 0, v 1)) z from rfl,
      integral_add, integral_add,
      integral_indicator hC, integral_indicator hF1, integral_indicator hF2]
    simp only [setIntegral_const, smul_eq_mul]
    all_goals first
      | exact hi0
      | exact hi1
      | exact hi2
      | exact hi0.add hi1
  have hh := integral_mono_ae hiL hiR hle
  rw [hmeanL, hmeanR] at hh
  exact hh
private theorem private_NN_root_charge_pos
    (A b ell ν u v F1 F2 : ℝ)
    (hA : 1 / 3 < A) (hb : 0 ≤ b) (hell : ell ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 - ell) * A < 3 * (ν - ell))
    (hv : v ≤ 1) (hF1 : F1 ≤ 1 - 2 * A - b)
    (hF2 : F2 ≤ 1 - 2 * A - b)
    (hint : 3 * (ν - ell) ≤
      (A + b) * (u + v - ell) +
        F1 * max (1 - ell - v) 0 + F2 * (1 - ell - u)) :
    0 < u := by
  by_contra hu
  have hu' : u ≤ 0 := le_of_not_gt hu
  have hR : 1 - 2 * A - b ≤ A + b := by linarith
  have hα : 0 ≤ A + b := by linarith
  have hc1 := mul_le_mul_of_nonneg_right hF1 (le_max_right (1 - ell - v) 0)
  have hc2 := mul_le_mul_of_nonneg_right hF2
    (show 0 ≤ 1 - ell - u by linarith [hell.2, hu'])
  have hcap := TriangleInsertion.private_NN_star_capacity hα hR
    (show 0 ≤ ell by linarith [hell.1]) hu' hv
  have hsmall : (1 - ell) * (1 - A) ≤ 2 * (1 - ell) * A := by
    have hm := mul_le_mul_of_nonneg_left (show 1 - A ≤ 2 * A by linarith)
      (show 0 ≤ 1 - ell by linarith [hell.2])
    nlinarith
  nlinarith [hsmall]
private theorem private_K_root_charge_gt
    (A ell ν u v F1 F2 : ℝ)
    (hA : 0 ≤ A) (hell : 0 ≤ ell)
    (hmargin : 2 * (1 - ell) * A < 3 * (ν - ell))
    (hv : v ≤ 1)
    (hF1 : F1 * max (1 - ell - v) 0 ≤
      A * max (1 - ell - v) 0)
    (hF2 : F2 * (1 - ell - u) ≤ A * (1 - ell - u))
    (hint : 3 * (ν - ell) ≤
      A * (u + v - ell) +
        F1 * max (1 - ell - v) 0 + F2 * (1 - ell - u)) :
    1 - ell < u := by
  by_contra hu
  have hu' : u ≤ 1 - ell := le_of_not_gt hu
  have hcap := TriangleInsertion.private_K_star_capacity
    (A := A) (ell := ell) (u := u) (v := v) hA hell hv
  nlinarith
private theorem majorant_le_private_second_K_cover
    (ell u v : ℝ) (b0 b1 b2 : Bool)
    (i p : Prop) [Decidable i] [Decidable p]
    (h0 : b0 = false ↔ i ∨ p)
    (hI1 : i → b1 = true) (hI2 : i → b2 = true)
    (hP2 : p → b2 = false)
    (hell : (1 / 2 : ℝ) ≤ ell) (hu : u ≤ 0) :
    TriangleInsertion.majorant ell (u + v) (1 - v) (1 - u) b0 b1 b2 ≤
      (if i then u + v - ell else 0) +
        (if b1 = false then max (1 - ell - v) 0 else 0) +
        (if b2 = false then 1 - ell - u else 0) := by
  by_cases hi : i
  · have hb0 := h0.mpr (Or.inl hi)
    simp [TriangleInsertion.majorant, hi, hb0, hI1 hi, hI2 hi]
  · by_cases hp : p
    · have hb0 := h0.mpr (Or.inr hp)
      have hb2 := hP2 hp
      cases b1 <;>
        simp [TriangleInsertion.majorant, hi, hb0, hb2] <;>
        linarith [le_max_right (1 - ell - v) 0]
    · have hb0 : b0 = true := by cases b0 <;> simp_all
      cases b1 <;> cases b2 <;>
        simp only [TriangleInsertion.majorant, hb0, hi,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          zero_add, add_zero] <;>
        linarith [le_max_left (1 - ell - v) 0,
          le_max_right (1 - ell - v) 0]
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
theorem high_atom_closed_missing_lt_common_peak
    (S : SelectedHighLowStructure W m) (i k : S.I) (hki : k ≠ i)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhighI : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hhighK : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.H) :
    μ.real {x | S.ρ x = k.val} +
      μ.real (KernelOperator.wholeFiberMissingSet S.ρ k.val) <
        μ.real {x | S.ρ x = i.val} := by
  have hΔ : 0 < forwardPeakGap d c m :=
    (S.exists_unique_common_forward_peak hW hd hgap).1
  have hnonlow : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∉ S.L :=
    hhighI.mono (fun _ hx hL => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hx hL)
  obtain ⟨q, hq, havoid⟩ := S.exists_fullForwardFlow_avoiding_atom hW hd hgap i
  have hredirect := hq.atomRedirect_of_stationary hW k k.property hhighK
  have hne : (k : Lp ℝ 2 μ) ≠ i := fun he => hki (Subtype.ext he)
  have hstill := S.atomRedirect_avoids k i hne q havoid
  have hmassI := hredirect.classMass_eq_original_of_avoids_nonlow i hnonlow hstill
  have hmassK : S.forwardClassMass (S.atomRedirect k q) k =
      μ.real {x | S.ρ x = k.val} +
        μ.real (KernelOperator.wholeFiberMissingSet S.ρ k.val) := by
    rw [S.forwardClassMass_eq_fiber]
    exact hq.atomRedirect_endpoint_mass hW k k.property hhighK
  have hsep := (hpeak (S.atomRedirect k q) hredirect).2.2 k hki
  rw [hmassI, hmassK] at hsep
  linarith
theorem ae_high_atom_physical_missing_lt_common_peak
    (S : SelectedHighLowStructure W m) (i k : S.I) (hki : k ≠ i)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhighI : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hhighK : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.H) :
    ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} <
        μ.real {z | S.ρ z = i.val} := by
  let Ik := {x | S.ρ x = k.val}
  let Nk := KernelOperator.wholeFiberMissingSet S.ρ k.val
  have hIk := (S.hfibers k.val k.property).1
  have hNk := KernelOperator.measurableSet_wholeFiberMissingSet S.ρ S.hρ k.val
  have hdis : Disjoint Ik Nk := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx)
  have hcomp : (S.rootNeighborhood k)ᶜ = Ik ∪ Nk := by
    ext z
    change (¬(S.ρ z ≠ k.val ∧ 0 < k.val z)) ↔
      (S.ρ z = k.val ∨ (S.ρ z ≠ k.val ∧ k.val z ≤ 0))
    by_cases hz : S.ρ z = k.val <;> simp [hz, not_lt]
  have hmass : μ.real (S.rootNeighborhood k)ᶜ = μ.real Ik + μ.real Nk := by
    rw [hcomp, measureReal_union hdis hNk]
  have hbound := S.high_atom_closed_missing_lt_common_peak i k hki hW hd hgap
    hpeak hhighI hhighK
  have hrow : ∀ᵐ x ∂μ.restrict Ik, ∀ᵐ z ∂μ,
      PhysicalRepresentative.adjacency W m x z = true ↔ z ∈ S.rootNeighborhood k := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ae_of_ae_prod
      (S.ae_root_adjacency k hW hd hgap)), ae_restrict_mem hIk] with x hx hmem
    exact hx.mono (fun z hz => hz hmem)
  filter_upwards [hrow] with x hx
  have hsub : {z | PhysicalRepresentative.adjacency W m x z = false} ≤ᵐ[μ]
      (S.rootNeighborhood k)ᶜ := by
    filter_upwards [hx] with z hz hfalse
    intro hn
    have ht := hz.mpr hn
    rw [hfalse] at ht
    contradiction
  have hle := ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono_ae hsub)
  change μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
    μ.real (S.rootNeighborhood k)ᶜ at hle
  rw [hmass] at hle
  exact lt_of_le_of_lt hle hbound
theorem ae_private_hole_atomic_missing_lt_common_peak
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ, x ∈ (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
      x ∉ S.D →
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} <
        μ.real {z | S.ρ z = i.val} := by
  let : Countable S.I := S.hI.to_subtype
  let K := (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \
    S.rootNeighborhood p)
  have hK := S.ae_private_hole_high i p hip hW hd hgap hhigh hprivate
  have hatom : ∀ᵐ x ∂μ, ∀ k : S.I, S.ρ x = k.val →
      x ∈ K → x ∈ S.H →
      μ.real {z | PhysicalRepresentative.adjacency W m x z = false} <
        μ.real {z | S.ρ z = i.val} := by
    apply ae_all_iff.mpr
    intro k
    let Ik := {x | S.ρ x = k.val}
    have hIk := (S.hfibers k.val k.property).1
    by_cases hki : k = i
    · subst k
      exact Eventually.of_forall (fun x hk hx => False.elim
        (hx.1 (Or.inl hk)))
    have hki : k ≠ i := hki
    rcases S.hfiberClass k.val k.property with hh | hl | hn
    · have hcap := S.ae_high_atom_physical_missing_lt_common_peak i k hki
        hW hd hgap hpeak hhigh hh
      exact (ae_restrict_iff' hIk).mp (hcap.mono (fun x hx _ _ => hx))
    · have hnot : ∀ᵐ x ∂μ.restrict Ik, x ∉ S.H :=
        hl.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.1 hH hx)
      exact (ae_restrict_iff' hIk).mp
        (hnot.mono (fun _ hx _ hH => (hx hH).elim))
    · have hnot : ∀ᵐ x ∂μ.restrict Ik, x ∉ S.H :=
        hn.mono (fun _ hx hH => Set.disjoint_left.mp S.hpartition.2.2.2.2.2.1 hH hx)
      exact (ae_restrict_iff' hIk).mp
        (hnot.mono (fun _ hx _ hH => (hx hH).elim))
  filter_upwards [hatom, (ae_restrict_iff' (((S.hfibers i.val i.property).1.union
    (S.hfibers p.val p.property).1).compl.diff
      (S.measurableSet_rootNeighborhood p))).mp hK] with x ha hH hx hnotD
  have hk : ∃ k : S.I, S.ρ x = k.val := by
    have hmem : x ∈ ⋃ k ∈ S.I, {y | S.ρ y = k} := by
      simpa only [S.hDeq, mem_compl_iff, not_not] using hnotD
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    obtain ⟨hkI, hrow⟩ := mem_iUnion.mp hk
    exact ⟨⟨k, hkI⟩, hrow⟩
  obtain ⟨k, hk⟩ := hk
  exact ha k hk hx (hH hx)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [IsProbabilityMeasure μ]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_all_pairs_private {n : ℕ} (τ : Measure (Fin n → Ω))
    (hpairs : ∀ a b, a ≠ b → τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (P : Ω × Ω → Prop) (hP : ∀ᵐ p ∂μ.prod μ, P p) :
    ∀ᵐ v ∂τ, ∀ a b, a ≠ b → P (v a, v b) := by
  simp only [ae_all_iff]
  intro a b hab
  exact ae_of_ae_map ((measurable_pi_apply a).prodMk
    (measurable_pi_apply b)).aemeasurable ((hpairs a b hab).ae_le hP)
omit [StandardBorelSpace Ω] [MeasurableEq Ω]
  [NullSingletonClass μ] [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem ae_all_coordinates_private {n : ℕ} (hn : 2 ≤ n)
    (τ : Measure (Fin n → Ω))
    (hpairs : ∀ a b, a ≠ b → τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (P : Ω → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ v ∂τ, ∀ a, P (v a) := by
  simp only [ae_all_iff]
  intro a
  exact ae_of_ae_map (measurable_pi_apply a).aemeasurable
    ((PhysicalCliqueRepresentative.coordinate_absolutelyContinuous_of_pairs
      μ hn τ hpairs a).ae_le hP)
private theorem ae_private_physical_columns
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ x ∂μ,
      (S.ρ x = i.val → ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m z x = false ↔
          S.ρ z = i.val ∨ S.ρ z = p.val) ∧
      (S.ρ x ≠ i.val ∧ S.ρ x ≠ p.val → ∀ᵐ z ∂μ,
        S.ρ z = i.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∈ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∉ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = false) := by
  have hroot : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      (PhysicalRepresentative.adjacency W m q.1 q.2 = false ↔
        S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val) := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)]
      with q hg hmem hi
    have he : PhysicalRepresentative.adjacency W m q.1 q.2 = true ↔
        S.ρ q.2 ≠ i.val ∧ S.ρ q.2 ≠ p.val := (hg hi).trans hmem
    constructor
    · intro hfalse
      by_contra hnot
      have hn : S.ρ q.2 ≠ i.val ∧ S.ρ q.2 ≠ p.val := by
        simpa only [not_or, not_not] using hnot
      have ht := he.mpr hn
      rw [hfalse] at ht
      contradiction
    · intro hor
      cases hh : PhysicalRepresentative.adjacency W m q.1 q.2 with
      | false => rfl
      | true =>
        have hn := he.mp hh
        exact False.elim (hor.elim hn.1 hn.2)
  have hsecond : ∀ᵐ q ∂μ.prod μ, S.ρ q.2 = p.val →
      (PhysicalRepresentative.adjacency W m q.2 q.1 = true ↔
        q.1 ∈ S.rootNeighborhood p) := by
    have hsw := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_root_adjacency p hW hd hgap)
    filter_upwards [hsw] with q hq hp
    exact hq hp
  filter_upwards [Measure.ae_ae_of_ae_prod hroot,
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
      (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hroot),
    Measure.ae_ae_of_ae_prod hsecond] with x hr hi hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hi
    exact hr.mono (fun z hz => by
      have hh := hz hi
      rw [PhysicalRepresentative.adjacency_symm W m x z] at hh
      exact hh)
  · intro hx
    exact hi.mono (fun z hz hzI => by
      have hh := hz hzI
      change PhysicalRepresentative.adjacency W m z x = false ↔
        S.ρ x = i.val ∨ S.ρ x = p.val at hh
      cases hg : PhysicalRepresentative.adjacency W m z x with
      | false =>
        exact False.elim ((hh.mp hg).elim hx.1 hx.2)
      | true => rfl)
  · intro hx
    exact hp.mono (fun z hz hpz => (hz hpz).mpr hx)
  · intro hnot
    exact hp.mono (fun z hz hpz => by
      cases he : PhysicalRepresentative.adjacency W m z x with
      | false => rfl
      | true => exact False.elim (hnot ((hz hpz).mp he)))
private theorem ae_private_physical_vertex_data
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hell : -m < 1) :
    ∀ᵐ x ∂μ,
      (∫ z, PhysicalRepresentative.charge W m z x +
        (-m) * (if PhysicalRepresentative.adjacency W m z x then 1 else 0) ∂μ) =
          2 * (c - m * d) ∧
      (S.ρ x = i.val → ∀ᵐ z ∂μ,
        PhysicalRepresentative.adjacency W m z x = false ↔
          S.ρ z = i.val ∨ S.ρ z = p.val) ∧
      (S.ρ x ≠ i.val ∧ S.ρ x ≠ p.val → ∀ᵐ z ∂μ,
        S.ρ z = i.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∈ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = true) ∧
      (x ∉ S.rootNeighborhood p → ∀ᵐ z ∂μ,
        S.ρ z = p.val → PhysicalRepresentative.adjacency W m z x = false) ∧
      (x ∈ (({z | S.ρ z = i.val} ∪ {z | S.ρ z = p.val})ᶜ ∩
        S.rootNeighborhood p) →
        μ.real {z | PhysicalRepresentative.adjacency W m x z = false} ≤
          1 - 2 * μ.real {z | S.ρ z = i.val} -
            μ.real {z | S.ρ z = p.val}) ∧
      (x ∈ (({z | S.ρ z = i.val} ∪ {z | S.ρ z = p.val})ᶜ \
        S.rootNeighborhood p) → x ∉ S.D →
        μ.real {z | PhysicalRepresentative.adjacency W m x z = false} <
          μ.real {z | S.ρ z = i.val}) := by
  filter_upwards [S.ae_physical_shifted_column_stationary hW hd hgap,
    S.ae_private_physical_columns i p hW hd hgap hprivate,
    S.ae_private_neighbor_missing_capacity i p hip hW hd hgap hell hhigh hprivate,
    S.ae_private_hole_atomic_missing_lt_common_peak i p hip
      hW hd hgap hpeak hhigh hprivate] with x hmean hcolumns hN hK
  exact ⟨by
      convert hmean using 1
      congr 1
      funext z
      cases PhysicalRepresentative.adjacency W m z x <;> simp
      ring,
    hcolumns.1, hcolumns.2.1, hcolumns.2.2.1,
    hcolumns.2.2.2, hN, hK⟩
theorem ae_permuted_private_triangle_exposure
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m))
    (τ : Measure (Fin 3 → Ω)) [IsFiniteMeasure τ]
    (hpairs : ∀ a b : Fin 3, a ≠ b →
      τ.map (fun v => (v a, v b)) ≪ μ.prod μ)
    (hclique : ∀ᵐ v ∂τ, PhysicalCliqueRepresentative.Clique
      (Function.uncurry (PhysicalRepresentative.adjacency W m)) v)
    (htight : ∀ᵐ v ∂τ, PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1) :
    ∀ᵐ v ∂τ, ∀ e : Equiv.Perm (Fin 3), S.ρ (v (e 0)) = i.val →
      0 < S.rootChargeRow i (v (e 1)) ∧
      (v (e 1) ∈ (({x | S.ρ x = i.val} ∪
        {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) →
        1 + m < S.rootChargeRow i (v (e 1))) := by
  let G := Function.uncurry (PhysicalRepresentative.adjacency W m)
  let Y := Function.uncurry (PhysicalRepresentative.charge W m)
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let V := Eᶜ
  let N := V ∩ S.rootNeighborhood p
  let K := V \ S.rootNeighborhood p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hdis : Disjoint I P :=
    Set.disjoint_left.mpr (fun _ hx hy =>
      hip (Subtype.ext (hx.symm.trans hy)))
  have hEreal : μ.real E = μ.real I + μ.real P := by
    exact measureReal_union hdis hP
  have htest : ∀ n, 2 ≤ n → ∀ᵐ v ∂Measure.pi (fun _ : Fin n => μ),
      PhysicalCliqueRepresentative.Clique G v → PhysicalPrimal.charge Y v ≤ 1 := by
    intro n _
    filter_upwards [PhysicalRepresentative.full_feasible W hW.full m
      (hW.strict_gap_structure hd hgap).strict_support hW.deterministic n] with v hv hc
    change PhysicalPrimal.charge (Function.uncurry
      (PhysicalRepresentative.charge W m)) v ≤ 1
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    exact hv hc
  have hins := PhysicalTriangleExposure.ae_insertion_le_majorant_permutations G
    (PhysicalRepresentative.measurable_adjacency W m)
    (PhysicalRepresentative.adjacency_symm W m) Y
    (PhysicalRepresentative.measurable_charge W m)
    (PhysicalRepresentative.charge_symm W m) 3 (by norm_num)
    (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
    (fun q => (PhysicalRepresentative.charge_mem_Icc W m q.1 q.2).2)
    (fun q => PhysicalRepresentative.charge_zero_of_nonedge W m q.1 q.2)
    htest (-m) τ hpairs hclique htight
  have hvertex := S.ae_private_physical_vertex_data i p hip hW hd hgap
    hpeak hhigh hprivate hell.2
  have hcoords := ae_all_coordinates_private (by norm_num : 2 ≤ 3)
    τ hpairs _ hvertex
  have hrootPairs := ae_all_pairs_private τ hpairs _
    (S.ae_root_adjacency i hW hd hgap)
  have hchargePairs := ae_all_pairs_private τ hpairs _
    (S.ae_root_charge i hW hd hgap)
  have hVevent := ae_all_coordinates_private (by norm_num : 2 ≤ 3)
    τ hpairs _ (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)
  have hdiff := S.ae_permuted_diffuse_triangle_star_le hW hd hgap
    τ hpairs hclique htight
  filter_upwards [hins, hcoords, hrootPairs, hchargePairs, hVevent, hdiff,
    hclique, htight] with v hi hc hr hY hV hdif hv ht e hv0
  have he01 : e 0 ≠ e 1 :=
    fun h => (by decide : (0 : Fin 3) ≠ 1) (e.injective h)
  have he02 : e 0 ≠ e 2 :=
    fun h => (by decide : (0 : Fin 3) ≠ 2) (e.injective h)
  have hv1 : v (e 1) ∈ V := by
    have hn := (hr (e 0) (e 1) he01 hv0).mp (hv _ _ he01)
    simpa [V, E, I, P, not_or] using (hV (e 1)).mp hn
  have hv2 : v (e 2) ∈ V := by
    have hn := (hr (e 0) (e 2) he02 hv0).mp (hv _ _ he02)
    simpa [V, E, I, P, not_or] using (hV (e 2)).mp hn
  have hv1' : S.ρ (v (e 1)) ≠ i.val ∧ S.ρ (v (e 1)) ≠ p.val := by
    simpa [V, E, I, P, not_or] using hv1
  have hv2' : S.ρ (v (e 2)) ≠ i.val ∧ S.ρ (v (e 2)) ≠ p.val := by
    simpa [V, E, I, P, not_or] using hv2
  have hold : Y (v (e 0), v (e 1)) +
      Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) = 1 := by
    have ht' := (PhysicalTriangleExposure.charge_comp_equiv Y v e).trans ht
    have he : (fun j => v (e j)) = ![v (e 0), v (e 1), v (e 2)] := by
      funext j
      fin_cases j <;> rfl
    rw [he, PhysicalTriangleExposure.charge_three Y
      (PhysicalRepresentative.charge_symm W m)] at ht'
    exact ht'
  have hmean (j : Fin 3) :
      (∫ z, Y (z, v (e j)) +
        (-m) * (if G (z, v (e j)) then 1 else 0) ∂μ) =
          2 * (c - m * d) := (hc (e j)).1
  have hstar1D : v (e 1) ∈ S.D →
      Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) ≤ -m := by
    intro hD
    have hh := hdif ((Equiv.swap 0 1).trans e) hD
    change Y (v (e 1), v (e 0)) + Y (v (e 1), v (e 2)) ≤ -m at hh
    rw [show Y (v (e 1), v (e 0)) = Y (v (e 0), v (e 1)) from
      PhysicalRepresentative.charge_symm W m _ _] at hh
    exact hh
  have hstar2D : v (e 2) ∈ S.D →
      Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) ≤ -m := by
    intro hD
    have hh := hdif ((Equiv.swap 0 2).trans e) hD
    change Y (v (e 2), v (e 1)) + Y (v (e 2), v (e 0)) ≤ -m at hh
    rw [show Y (v (e 2), v (e 1)) = Y (v (e 1), v (e 2)) from
      PhysicalRepresentative.charge_symm W m _ _,
      show Y (v (e 2), v (e 0)) = Y (v (e 0), v (e 2)) from
      PhysicalRepresentative.charge_symm W m _ _] at hh
    linarith
  have hFsym (j : Fin 3) :
      μ.real {z | G (z, v (e j)) = false} =
        μ.real {z | PhysicalRepresentative.adjacency W m (v (e j)) z = false} := by
    congr 1
    ext z
    change (PhysicalRepresentative.adjacency W m z (v (e j)) = false) ↔
      (PhysicalRepresentative.adjacency W m (v (e j)) z = false)
    rw [PhysicalRepresentative.adjacency_symm W m z (v (e j))]
  have hFcap (j : Fin 3) (hvj : v (e j) ∈ V) (hnotD : v (e j) ∉ S.D) :
      μ.real {z | G (z, v (e j)) = false} ≤ μ.real I := by
    rw [hFsym]
    by_cases hn : v (e j) ∈ S.rootNeighborhood p
    · have hh := (hc (e j)).2.2.2.2.2.1 ⟨hvj, hn⟩
      have hp0 : 0 ≤ μ.real P := measureReal_nonneg
      linarith [hA]
    · exact le_of_lt ((hc (e j)).2.2.2.2.2.2 ⟨hvj, hn⟩ hnotD)
  have hcoef1 :
      μ.real {z | G (z, v (e 1)) = false} *
          max (1 + m - Y (v (e 0), v (e 2))) 0 ≤
        μ.real I * max (1 + m - Y (v (e 0), v (e 2))) 0 := by
    by_cases hD : v (e 1) ∈ S.D
    · have hz : max (1 + m - Y (v (e 0), v (e 2))) 0 = 0 :=
        max_eq_right (by linarith [hold, hstar1D hD])
      simp only [hz, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hFcap 1 hv1 hD)
        (le_max_right _ _)
  have hcoef2 (hu : Y (v (e 0), v (e 1)) ≤ 1 + m) :
      μ.real {z | G (z, v (e 2)) = false} *
          (1 + m - Y (v (e 0), v (e 1))) ≤
        μ.real I * (1 + m - Y (v (e 0), v (e 1))) := by
    by_cases hD : v (e 2) ∈ S.D
    · have hz : 1 + m - Y (v (e 0), v (e 1)) = 0 := by
        linarith [hold, hstar2D hD]
      simp only [hz, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (hFcap 2 hv2 hD) (by linarith)
  have hNN : v (e 1) ∈ N → v (e 2) ∈ N →
      0 < Y (v (e 0), v (e 1)) := by
    intro hN1 hN2
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 0 := le_of_not_gt hu
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          E.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 1)).2.2.2.1 hN1.2,
        (hc (e 2)).2.2.2.1 hN2.2] with z hroot hI1 hI2 hP1 hP2
      have hr : G (z, v (e 0)) = false ↔ z ∈ E := by
        simpa [G, E, I, P] using hroot
      have hleaf1 : z ∈ E → G (z, v (e 1)) = true := by
        rintro (hzI | hzP)
        · exact hI1 hzI
        · exact hP1 hzP
      have hleaf2 : z ∈ E → G (z, v (e 2)) = true := by
        rintro (hzI | hzP)
        · exact hI2 hzI
        · exact hP2 hzP
      have hh := TriangleInsertion.majorant_le_universal_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ E) hr hleaf1 hleaf2 (by linarith [hell.1]) hu'
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) E hE hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hF1 := (hc (e 1)).2.2.2.2.2.1 hN1
    have hF2 := (hc (e 2)).2.2.2.2.2.1 hN2
    have hF1' : μ.real {z | G (z, v (e 1)) = false} ≤
        1 - 2 * μ.real I - μ.real P := by
      convert hF1 using 1
      congr 1
      ext z
      change (PhysicalRepresentative.adjacency W m z (v (e 1)) = false) ↔
        (PhysicalRepresentative.adjacency W m (v (e 1)) z = false)
      rw [PhysicalRepresentative.adjacency_symm W m z (v (e 1))]
    have hF2' : μ.real {z | G (z, v (e 2)) = false} ≤
        1 - 2 * μ.real I - μ.real P := by
      convert hF2 using 1
      congr 1
      ext z
      change (PhysicalRepresentative.adjacency W m z (v (e 2)) = false) ↔
        (PhysicalRepresentative.adjacency W m (v (e 2)) z = false)
      rw [PhysicalRepresentative.adjacency_symm W m z (v (e 2))]
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hb : 0 ≤ μ.real P := measureReal_nonneg
    have hh := private_NN_root_charge_pos (μ.real I) (μ.real P) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      hA hb hell (by simpa only [sub_neg_eq_add] using hmargin)
      hv' hF1' hF2' (by
        rw [hEreal] at hint
        simpa only [sub_neg_eq_add] using hint)
    exact hu hh
  have hKfirst : v (e 1) ∈ K →
      1 + m < Y (v (e 0), v (e 1)) := by
    intro hK1
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 1 + m := le_of_not_gt hu
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          I.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 1)).2.2.2.2.1 hK1.2] with z hroot hI1 hI2 hP1
      have hr : G (z, v (e 0)) = false ↔ z ∈ I ∨ z ∈ P := by
        simpa [G, I, P] using hroot
      have hh := TriangleInsertion.majorant_le_private_K_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ I) (z ∈ P) hr hI1 hI2 hP1
        (by linarith [hell.1])
        (by simpa only [sub_neg_eq_add] using hu')
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) I hI hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hh := private_K_root_charge_gt (μ.real I) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      (measureReal_nonneg) (by linarith [hell.1])
      (by simpa only [sub_neg_eq_add] using hmargin)
      hv' (by simpa only [sub_neg_eq_add] using hcoef1)
      (by simpa only [sub_neg_eq_add] using hcoef2 hu')
      (by simpa only [sub_neg_eq_add] using hint)
    exact hu (by simpa only [sub_neg_eq_add] using hh)
  have hKsecond : v (e 2) ∈ K →
      0 < Y (v (e 0), v (e 1)) := by
    intro hK2
    by_contra hu
    have hu' : Y (v (e 0), v (e 1)) ≤ 0 := le_of_not_gt hu
    have huδ : Y (v (e 0), v (e 1)) ≤ 1 + m := by
      linarith [hell.2]
    have hs1 : Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 2)) := by linarith [hold]
    have hs2 : Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)) =
        1 - Y (v (e 0), v (e 1)) := by linarith [hold]
    have hcover : ∀ᵐ z ∂μ,
        TriangleInsertion.majorant (-m)
          (Y (v (e 0), v (e 1)) + Y (v (e 0), v (e 2)))
          (Y (v (e 0), v (e 1)) + Y (v (e 1), v (e 2)))
          (Y (v (e 0), v (e 2)) + Y (v (e 1), v (e 2)))
          (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2))) ≤
          I.indicator (fun _ => Y (v (e 0), v (e 1)) +
            Y (v (e 0), v (e 2)) + m) z +
          {z | G (z, v (e 1)) = false}.indicator
            (fun _ => max (1 + m - Y (v (e 0), v (e 2))) 0) z +
          {z | G (z, v (e 2)) = false}.indicator
            (fun _ => 1 + m - Y (v (e 0), v (e 1))) z := by
      filter_upwards [(hc (e 0)).2.1 hv0,
        (hc (e 1)).2.2.1 hv1', (hc (e 2)).2.2.1 hv2',
        (hc (e 2)).2.2.2.2.1 hK2.2] with z hroot hI1 hI2 hP2
      have hr : G (z, v (e 0)) = false ↔ z ∈ I ∨ z ∈ P := by
        simpa [G, I, P] using hroot
      have hh := majorant_le_private_second_K_cover (-m)
        (Y (v (e 0), v (e 1))) (Y (v (e 0), v (e 2)))
        (G (z, v (e 0))) (G (z, v (e 1))) (G (z, v (e 2)))
        (z ∈ I) (z ∈ P) hr hI1 hI2 hP2
        (by linarith [hell.1]) hu'
      simpa only [hs1, hs2, Set.indicator, mem_ofPred_eq,
        sub_neg_eq_add] using hh
    have hint := triangle_integral_le_private_cover G
      (PhysicalRepresentative.measurable_adjacency W m) Y
      (PhysicalRepresentative.measurable_charge W m) 3
      (fun q => PhysicalRepresentative.charge_bound W m q.1 q.2)
      (-m) (2 * (c - m * d)) (fun j => v (e j)) I hI hmean
      (hi e) (by simpa only [sub_neg_eq_add] using hcover)
    have hv' := (PhysicalRepresentative.charge_mem_Icc W m
      (v (e 0)) (v (e 2))).2
    have hh := private_K_root_charge_gt (μ.real I) (-m)
      (2 * (c - m * d)) (Y (v (e 0), v (e 1)))
      (Y (v (e 0), v (e 2)))
      (μ.real {z | G (z, v (e 1)) = false})
      (μ.real {z | G (z, v (e 2)) = false})
      (measureReal_nonneg) (by linarith [hell.1])
      (by simpa only [sub_neg_eq_add] using hmargin)
      hv' (by simpa only [sub_neg_eq_add] using hcoef1)
      (by simpa only [sub_neg_eq_add] using hcoef2 huδ)
      (by simpa only [sub_neg_eq_add] using hint)
    exact (not_lt_of_ge hu') (lt_of_le_of_lt (by linarith [hell.2]) hh)
  have hrow : Y (v (e 0), v (e 1)) = S.rootChargeRow i (v (e 1)) :=
    hY (e 0) (e 1) he01 hv0
  have hpositive : 0 < Y (v (e 0), v (e 1)) := by
    by_cases hk1 : v (e 1) ∈ K
    · exact lt_trans (by linarith [hell.2]) (hKfirst hk1)
    have hn1 : v (e 1) ∈ N := by
      refine ⟨hv1, ?_⟩
      by_contra hnot
      exact hk1 ⟨hv1, hnot⟩
    by_cases hk2 : v (e 2) ∈ K
    · exact hKsecond hk2
    have hn2 : v (e 2) ∈ N := by
      refine ⟨hv2, ?_⟩
      by_contra hnot
      exact hk2 ⟨hv2, hnot⟩
    exact hNN hn1 hn2
  rw [← hrow]
  refine ⟨hpositive, ?_⟩
  intro hk
  exact hKfirst hk
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- UniversalRootColumnCount
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
theorem orderRootLeaves_mass (n : ℕ) (ρ : Measure (Fin n → Ω))
    (I : Set Ω) (hI : MeasurableSet I) :
    orderRootLeaves n ρ I univ = (n - 1 : ℕ) * orderFirstOccupation n ρ I := by
  rw [orderRootLeaves_eq_snd_restrict n ρ I hI, Measure.snd_apply MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ]
  have hset : I ×ˢ (univ : Set Ω) = Prod.fst ⁻¹' I := by ext p; simp
  rw [hset, ← Measure.fst_apply hI, fst_orderOccupation]
  simp only [Measure.smul_apply, nsmul_eq_mul]
theorem mass_le_orderFirstOccupation_of_has_root (n : ℕ) (ρ : Measure (Fin n → Ω))
    (I : Set Ω) (hI : MeasurableSet I)
    (hroot : ∀ᵐ v ∂ρ, ∃ i : Fin n, v i ∈ I) :
    ρ univ ≤ orderFirstOccupation n ρ I := by
  have hmass : ρ (⋃ i : Fin n, {v : Fin n → Ω | v i ∈ I}) = ρ univ := by
    apply measure_congr
    filter_upwards [hroot] with v hv
    exact ⟨fun _ => trivial, fun _ => by simpa only [mem_iUnion, mem_ofPred_eq] using hv⟩
  rw [← hmass]
  have h := measure_iUnion_le (μ := ρ) (fun i : Fin n => {v : Fin n → Ω | v i ∈ I})
  have heq : orderFirstOccupation n ρ I = ∑ i : Fin n, ρ {v : Fin n → Ω | v i ∈ I} := by
    rw [orderFirstOccupation, Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact Measure.map_apply (measurable_pi_apply i) hI
  rw [heq]
  simpa only [tsum_fintype] using h
theorem twice_mass_le_orderRootLeaves (n : ℕ) (hn : 3 ≤ n)
    (ρ : Measure (Fin n → Ω)) (I : Set Ω) (hI : MeasurableSet I)
    (hroot : ∀ᵐ v ∂ρ, ∃ i : Fin n, v i ∈ I) :
    2 * ρ univ ≤ orderRootLeaves n ρ I univ := by
  rw [orderRootLeaves_mass n ρ I hI]
  have hn' : (2 : ℝ≥0∞) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
  exact (mul_le_mul_of_nonneg_left
    (mass_le_orderFirstOccupation_of_has_root n ρ I hI hroot) (by norm_num : (0 : ℝ≥0∞) ≤ 2)).trans
    (mul_le_mul_of_nonneg_right hn' (show (0 : ℝ≥0∞) ≤ orderFirstOccupation n ρ I from zero_le))
theorem cost_le_half_rootLeaves_mass (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I : Set Ω) (hI : MeasurableSet I) [IsFiniteMeasure (rootLeaves η I)]
    (hsmall : ∀ n, n < 3 → η n = 0)
    (hroot : ∀ n, ∀ᵐ v ∂η n, ∃ i : Fin n, v i ∈ I) :
    cost η ≤ (rootLeaves η I).real univ / 2 := by
  have hord (n : ℕ) : 2 * η n univ ≤ orderRootLeaves n (η n) I univ := by
    by_cases hn : 3 ≤ n
    · exact twice_mass_le_orderRootLeaves n hn (η n) I hI (hroot n)
    · rw [hsmall n (by omega)]
      simp only [Measure.coe_zero, Pi.zero_apply, mul_zero]
      exact zero_le
  have htotal : 2 * (∑' n, η n univ) ≤ rootLeaves η I univ := by
    rw [← ENNReal.tsum_mul_left, rootLeaves, Measure.sum_apply_of_countable]
    exact ENNReal.tsum_le_tsum hord
  have hreal := ENNReal.toReal_mono (measure_ne_top (rootLeaves η I) univ) htotal
  have hcost : (∑' n, η n univ).toReal = cost η := by
    simpa only [cost, measureReal_def] using
      ENNReal.tsum_toReal_eq (fun n => measure_ne_top (η n) univ)
  rw [ENNReal.toReal_mul, hcost] at hreal
  norm_num only [ENNReal.toReal_ofNat] at hreal
  change cost η ≤ (rootLeaves η I univ).toReal / 2
  linarith
theorem cost_le_universal_root_quota (η : Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    (hbalance : occupation η = graphDemand μ E) (I : Set Ω) (hI : MeasurableSet I)
    (hrow : ∀ᵐ p ∂(μ.restrict I).prod μ, p ∈ E ↔ p.2 ∉ I)
    (hsmall : ∀ n, n < 3 → η n = 0)
    (hroot : ∀ n, ∀ᵐ v ∂η n, ∃ i : Fin n, v i ∈ I) :
    cost η ≤ μ.real I * (1 - μ.real I) / 2 := by
  have hleaves := rootLeaves_graphDemand_homogeneous η μ E hE hbalance I Iᶜ hI hrow
  have : IsFiniteMeasure (rootLeaves η I) := by
    constructor
    rw [hleaves, Measure.smul_apply, Measure.restrict_apply_univ]
    change μ I * μ Iᶜ < ∞
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (measure_ne_top μ I) (measure_ne_top μ Iᶜ))
  have hm : (rootLeaves η I).real univ = μ.real I * (1 - μ.real I) := by
    rw [measureReal_def, hleaves, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.toReal_mul]
    change μ.real I * μ.real Iᶜ = _
    rw [measureReal_compl hI, probReal_univ]
  rw [← hm]
  exact cost_le_half_rootLeaves_mass η I hI hsmall hroot
end Erdos1017.PhysicalPrimal
end
end
-- RootLeafDegreeIncidence
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
theorem orderRootLeaves_le_orderFirstOccupation (n : ℕ)
    (ρ : Measure (Fin n → Ω)) (I : Set Ω) (hI : MeasurableSet I)
    (hunique : ∀ᵐ v ∂ρ, ∀ i j, v i ∈ I → v j ∈ I → i = j) :
    orderRootLeaves n ρ I ≤ orderFirstOccupation n ρ := by
  classical
  have hd := PhysicalRootReplacement.rootedLaw_decomposition I hI ρ hunique
  have hm : (∑ i : Fin n, PhysicalRootReplacement.rootedLaw ρ I i) ≤ ρ := by
    intro s
    have h := congrArg (fun ν : Measure (Fin n → Ω) => ν s) hd
    rw [Measure.add_apply] at h
    exact (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤
      PhysicalRootReplacement.noRootLaw ρ I s from zero_le)).trans_eq h
  apply Measure.le_iff.mpr
  intro B hB
  let a := fun i j : Fin n => ρ ((fun v : Fin n → Ω => v j) ⁻¹' B ∩ {v | v i ∈ I})
  have ha (j : Fin n) : (∑ i : Fin n, a i j) ≤ ρ ((fun v : Fin n → Ω => v j) ⁻¹' B) := by
    have h := hm ((fun v : Fin n → Ω => v j) ⁻¹' B)
    have hT : MeasurableSet ((fun v : Fin n → Ω => v j) ⁻¹' B) :=
      hB.preimage (measurable_pi_apply j)
    simpa only [Measure.finsetSum_apply, PhysicalRootReplacement.rootedLaw,
      Measure.restrict_apply hT, a] using h
  have hleaves : orderRootLeaves n ρ I B = ∑ ij : PairIndex n, a ij.val.1 ij.val.2 := by
    rw [orderRootLeaves, Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro ij _
    rw [Measure.map_apply (measurable_pi_apply _) hB,
      Measure.restrict_apply ((measurable_pi_apply _) hB)]
  have hsum : (∑ ij : PairIndex n, a ij.val.1 ij.val.2) =
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a i j else 0 := by
    rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
      if ij.1 ≠ ij.2 then a ij.1 ij.2 else 0), ← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun ij : Fin n × Fin n => ij.1 ≠ ij.2)
      (Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 ≠ ij.2)) (by simp)
      (fun ij => a ij.1 ij.2)).symm
  rw [hleaves, hsum]
  calc
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then a i j else 0) ≤
        ∑ i : Fin n, ∑ j : Fin n, a i j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split_ifs
      · exact le_rfl
      · exact zero_le
    _ = ∑ j : Fin n, ∑ i : Fin n, a i j := Finset.sum_comm
    _ ≤ ∑ j : Fin n, ρ ((fun v : Fin n → Ω => v j) ⁻¹' B) :=
      Finset.sum_le_sum (fun j _ => ha j)
    _ = orderFirstOccupation n ρ B := by
      rw [orderFirstOccupation, Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact (Measure.map_apply (measurable_pi_apply j) hB).symm
theorem three_rootLeaves_le_degree (η : Laws Ω) (I : Set Ω) (hI : MeasurableSet I)
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j, v i ∈ I → v j ∈ I → i = j)
    (B : Set Ω) (hsmall : ∀ n, n < 4 → orderRootLeaves n (η n) I B = 0) :
    3 * rootLeaves η I B ≤ (occupation η).fst B := by
  have hord (n : ℕ) : 3 * orderRootLeaves n (η n) I B ≤ (orderOccupation n (η n)).fst B := by
    by_cases hn : 4 ≤ n
    · have h := orderRootLeaves_le_orderFirstOccupation n (η n) I hI (hunique n) B
      rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
      have hn' : (3 : ℝ≥0∞) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 3 ≤ n - 1 by omega)
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ≥0∞) ≤ 3)).trans
        (mul_le_mul_of_nonneg_right hn' (show (0 : ℝ≥0∞) ≤
          orderFirstOccupation n (η n) B from zero_le))
    · rw [hsmall n (by omega), mul_zero]
      exact zero_le
  rw [rootLeaves, Measure.sum_apply_of_countable, ← ENNReal.tsum_mul_left,
    occupation, Measure.fst_sum, Measure.sum_apply_of_countable]
  exact ENNReal.tsum_le_tsum hord
theorem null_event_of_small_root_incidence (η : Laws Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    (hbalance : occupation η = graphDemand μ E) (I : Set Ω) (hI : MeasurableSet I)
    (hrow : ∀ᵐ p ∂(μ.restrict I).prod μ, p ∈ E ↔ p.2 ∉ I)
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j, v i ∈ I → v j ∈ I → i = j)
    (B : Set Ω) (hB : MeasurableSet B) (hBI : B ⊆ Iᶜ)
    (hsmall : ∀ n, n < 4 → orderRootLeaves n (η n) I B = 0)
    (hA : 1 / 3 < μ.real I) : μ B = 0 := by
  have h := three_rootLeaves_le_degree η I hI hunique B hsmall
  rw [hbalance] at h
  have hd := graphDemand_fst_le μ E B
  have hleaves := rootLeaves_graphDemand_homogeneous η μ E hE hbalance I Iᶜ hI hrow
  have htotal : 3 * (μ I * μ B) ≤ μ B := by
    rw [hleaves, Measure.smul_apply, Measure.restrict_apply hB,
      inter_eq_left.mpr hBI, smul_eq_mul] at h
    exact h.trans hd
  have hr := ENNReal.toReal_mono (measure_ne_top μ B) htotal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hr
  by_contra hnull
  have hBpos : 0 < (μ B).toReal := ENNReal.toReal_pos hnull (measure_ne_top μ B)
  have hcoef : 0 < 3 * (μ I).toReal - 1 := by change 0 < 3 * μ.real I - 1; linarith
  nlinarith [mul_pos hcoef hBpos]
end Erdos1017.PhysicalPrimal
end
end
-- SelectedPrivatePhysicalPrimal
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
structure PrivatePhysicalPrimal (S : SelectedHighLowStructure W m) (i p : S.I) (c : ℝ) where
  orderCap : ℕ
  orderCap_ge_two : 2 ≤ orderCap
  distinct_roots : i ≠ p
  laws : PhysicalPrimal.Laws Ω
  finite : ∀ n, IsFiniteMeasure (laws n)
  capped : ∀ n, n < 2 ∨ orderCap < n → laws n = 0
  feasible : PhysicalPrimal.Feasible
    (fun x y => PhysicalRepresentative.adjacency W m x y = true)
    (PhysicalPrimal.graphDemand μ {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true}) laws
  cost : PhysicalPrimal.cost laws = c
  distinct : ∀ n, ∀ᵐ v ∂laws n, Function.Injective v
  tight_original : ∀ n, ∀ᵐ v ∂laws n,
    PhysicalPrimal.charge (Function.uncurry (chargeKernel W)) v = 1
  tight_physical : ∀ n, ∀ᵐ v ∂laws n,
    PhysicalPrimal.charge (Function.uncurry (PhysicalRepresentative.charge W m)) v = 1
  leaves_first : PhysicalPrimal.rootLeaves laws {x | S.ρ x = i.val} =
    μ {x | S.ρ x = i.val} •
      μ.restrict ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ
  leaves_second : PhysicalPrimal.rootLeaves laws {x | S.ρ x = p.val} =
    μ {x | S.ρ x = p.val} • μ.restrict (S.rootNeighborhood p)
  unique_roots : ∀ n, ∀ᵐ v ∂laws n, ∀ j k,
    (S.ρ (v j) = i.val ∨ S.ρ (v j) = p.val) →
      (S.ρ (v k) = i.val ∨ S.ρ (v k) = p.val) → j = k
variable [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
private theorem private_physical_blocks
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let E := {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
    (∀ᵐ z ∂(μ.restrict I).prod μ, z ∈ E ↔ z.2 ∉ I ∪ P) ∧
      (∀ᵐ z ∂(μ.restrict P).prod μ, z ∈ E ↔ z.2 ∈ S.rootNeighborhood p) ∧
        (μ.prod μ) (E ∩ ((I ∪ P) ×ˢ (I ∪ P))) = 0 := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hrowI : ∀ᵐ z ∂μ.prod μ, z.1 ∈ I → (z ∈ E ↔ z.2 ∉ I ∪ P) := by
    filter_upwards [S.ae_root_adjacency i hW hd hgap,
      Measure.quasiMeasurePreserving_snd.ae
        (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate)]
      with z hr hn hx
    exact (hr hx).trans (by simpa only [I, P, mem_union, mem_ofPred_eq, not_or] using hn)
  constructor
  · filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl) hrowI,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI)] with z hz hx
    exact hz hx
  constructor
  · filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl)
      (S.ae_root_adjacency p hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hP)] with z hz hx
    exact hz hx
  · have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hrowI, hswap.ae hrowI,
      S.ae_root_fiber_physical_independent p hW hd hgap] with z hi hir hp hz
    rcases hz.2.1 with hx | hx
    · exact (hi hx).mp hz.1 hz.2.2
    · rcases hz.2.2 with hy | hy
      · have hr := hir hy
        have hG : PhysicalRepresentative.adjacency W m z.2 z.1 = true := by
          rw [PhysicalRepresentative.adjacency_symm W m z.2 z.1]
          exact hz.1
        exact hr.mp hG (Or.inr hx)
      · have hfalse := hp hx hy
        have htrue : PhysicalRepresentative.adjacency W m z.1 z.2 = true := hz.1
        rw [hfalse] at htrue
        exact Bool.false_ne_true htrue
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_private_physical_primal
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    Nonempty (S.PrivatePhysicalPrimal i p c) := by
  have hs := (hW.strict_gap_structure hd hgap).strict_support
  obtain ⟨N, hN2, heq, _, _⟩ := hW.exists_physical_primal_of_strict_gap hd.2 hgap
  have hvalue : capValue Ω μ N (density W) = FractionalGraph.densityLimit (density W) := by
    simpa only [hW.density_eq] using heq
  obtain ⟨η, hfinite, hcap, _, hfeasible, hcost, hdistinct, htight⟩ :=
    exists_physical_primal_of_finite_order_equality W hW.full
      (by rw [hW.objective_eq, hW.density_eq]; exact hW.optimal) m hs hW.deterministic N hN2 hvalue
  have hE : MeasurableSet {z : Ω × Ω |
      PhysicalRepresentative.adjacency W m z.1 z.2 = true} :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hb := S.private_physical_blocks i p hW hd hgap hprivate
  refine ⟨⟨N, hN2, hip, η, hfinite, hcap, hfeasible, hcost.trans hW.objective_eq,
    hdistinct, htight, ?_, ?_, ?_, ?_⟩⟩
  · intro n
    filter_upwards [htight n,
      ae_physical_charge_eq_original W m hs η hfeasible.2.2.2 n] with v hv he
    exact he.trans hv
  · exact PhysicalPrimal.rootLeaves_graphDemand_homogeneous η μ _ hE hfeasible.2.2.2
      {x | S.ρ x = i.val} ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ
      (S.hfibers i.val i.property).1 hb.1
  · exact PhysicalPrimal.rootLeaves_graphDemand_homogeneous η μ _ hE hfeasible.2.2.2
      {x | S.ρ x = p.val} (S.rootNeighborhood p) (S.hfibers p.val p.property).1 hb.2.1
  · exact PhysicalPrimal.ae_at_most_one_root_graphDemand η μ _ hfeasible.2.2.2
      ({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})
      ((S.hfibers i.val i.property).1.union (S.hfibers p.val p.property).1) hb.2.2
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedPrivateRootIncidence
section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017.PhysicalPrimal
variable {Ω : Type*} [MeasurableSpace Ω]
theorem orderRootLeaves_union (n : ℕ) (ρ : Measure (Fin n → Ω))
    (I P : Set Ω) (hP : MeasurableSet P) (hdis : Disjoint I P) :
    orderRootLeaves n ρ (I ∪ P) =
      orderRootLeaves n ρ I + orderRootLeaves n ρ P := by
  classical
  unfold orderRootLeaves
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ij _
  have hd : Disjoint {v : Fin n → Ω | v ij.val.1 ∈ I}
      {v : Fin n → Ω | v ij.val.1 ∈ P} := by
    rw [Set.disjoint_left]
    intro v hvI hvP
    exact Set.disjoint_left.mp hdis hvI hvP
  have hm : MeasurableSet {v : Fin n → Ω | v ij.val.1 ∈ P} :=
    hP.preimage (measurable_pi_apply _)
  change (ρ.restrict
      ({v : Fin n → Ω | v ij.val.1 ∈ I} ∪
        {v : Fin n → Ω | v ij.val.1 ∈ P})).map
      (fun v => v ij.val.2) =
      (ρ.restrict {v : Fin n → Ω | v ij.val.1 ∈ I}).map
        (fun v => v ij.val.2) +
      (ρ.restrict {v : Fin n → Ω | v ij.val.1 ∈ P}).map
        (fun v => v ij.val.2)
  rw [Measure.restrict_union hd hm, Measure.map_add _ _ (measurable_pi_apply _)]
theorem three_rootLeaves_add_second_le_degree_add_order_three
    (η : Laws Ω) (I P : Set Ω) (hI : MeasurableSet I)
    (hP : MeasurableSet P) (hdis : Disjoint I P)
    (hunique : ∀ n, ∀ᵐ v ∂η n, ∀ i j,
      v i ∈ I ∪ P → v j ∈ I ∪ P → i = j)
    (hI2 : orderRootLeaves 2 (η 2) I = 0)
    (B : Set Ω) :
    3 * rootLeaves η I B + rootLeaves η P B ≤
      (occupation η).fst B + orderRootLeaves 3 (η 3) I B := by
  have hord (n : ℕ) :
      3 * orderRootLeaves n (η n) I B +
          orderRootLeaves n (η n) P B ≤
        (orderOccupation n (η n)).fst B +
          if n = 3 then orderRootLeaves n (η n) I B else 0 := by
    have hsplit := orderRootLeaves_union n (η n) I P hP hdis
    have hroot := orderRootLeaves_le_orderFirstOccupation n (η n)
      (I ∪ P) (hI.union hP) (hunique n) B
    rw [hsplit] at hroot
    rw [Measure.add_apply] at hroot
    by_cases hn4 : 4 ≤ n
    · have hnum : (3 : ℝ≥0∞) ≤ (n - 1 : ℕ) := by
        exact_mod_cast (show 3 ≤ n - 1 by omega)
      rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
      simp only [show n ≠ 3 by omega, ↓reduceIte, add_zero]
      have hP3 : orderRootLeaves n (η n) P B ≤
          3 * orderRootLeaves n (η n) P B := by
        simpa only [one_mul] using
          mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 3 by norm_num)
            (orderRootLeaves n (η n) P B)
      calc
        3 * orderRootLeaves n (η n) I B + orderRootLeaves n (η n) P B ≤
            3 * (orderRootLeaves n (η n) I B +
              orderRootLeaves n (η n) P B) := by
          simp only [mul_add]
          simpa only [add_comm] using add_le_add_left hP3 (3 * orderRootLeaves n (η n) I B)
        _ ≤ 3 * orderFirstOccupation n (η n) B :=
          mul_le_mul_right hroot _
        _ ≤ (n - 1 : ℕ) * orderFirstOccupation n (η n) B :=
          mul_le_mul_left hnum _
    · interval_cases n
      · simp [orderRootLeaves, orderOccupation]
      · have he : (Finset.univ : Finset (PairIndex 1)) = ∅ := by
          ext ij
          exact False.elim (ij.property (Subsingleton.elim _ _))
        simp [orderRootLeaves, orderOccupation, he]
      · rw [hI2] at hroot ⊢
        rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
        simpa using hroot
      · rw [fst_orderOccupation, Measure.smul_apply, nsmul_eq_mul]
        simp only [↓reduceIte]
        have hP2 : orderRootLeaves 3 (η 3) P B ≤
            2 * orderRootLeaves 3 (η 3) P B := by
          simpa only [one_mul] using
            mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
              (orderRootLeaves 3 (η 3) P B)
        calc
          3 * orderRootLeaves 3 (η 3) I B +
              orderRootLeaves 3 (η 3) P B ≤
              2 * (orderRootLeaves 3 (η 3) I B +
                orderRootLeaves 3 (η 3) P B) +
                orderRootLeaves 3 (η 3) I B := by
              calc
                _ ≤ 3 * orderRootLeaves 3 (η 3) I B +
                    2 * orderRootLeaves 3 (η 3) P B :=
                  by
                    simpa only [add_comm] using add_le_add_left hP2 (3 * orderRootLeaves 3 (η 3) I B)
                _ = _ := by simp only [mul_add]; ring
          _ ≤ 2 * orderFirstOccupation 3 (η 3) B +
                orderRootLeaves 3 (η 3) I B :=
            by
              simpa only [add_comm] using add_le_add_right (mul_le_mul_right hroot 2)
                  (orderRootLeaves 3 (η 3) I B)
  rw [rootLeaves, Measure.sum_apply_of_countable,
    rootLeaves, Measure.sum_apply_of_countable,
    occupation, Measure.fst_sum, Measure.sum_apply_of_countable]
  calc
    3 * (∑' n, orderRootLeaves n (η n) I B) +
        ∑' n, orderRootLeaves n (η n) P B =
        ∑' n, (3 * orderRootLeaves n (η n) I B +
          orderRootLeaves n (η n) P B) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    _ ≤ ∑' n, ((orderOccupation n (η n)).fst B +
        if n = 3 then orderRootLeaves n (η n) I B else 0) :=
      ENNReal.tsum_le_tsum hord
    _ = (∑' n, (orderOccupation n (η n)).fst B) +
        orderRootLeaves 3 (η 3) I B := by
      rw [ENNReal.tsum_add]
      simp
theorem graphDemand_degree_add_missing_rectangle_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set (Ω × Ω)) (hE : MeasurableSet E)
    (P K B : Set Ω) (hB : MeasurableSet B)
    (hzero : ∀ᵐ z ∂μ.prod μ, z.1 ∈ K → z.2 ∈ P → z ∉ E) :
    (graphDemand μ E).fst B + μ P * μ (B ∩ K) ≤ μ B := by
  have hle : (μ.prod μ) ((B ∩ K) ×ˢ P) ≤
      (μ.prod μ) (Eᶜ ∩ (B ×ˢ univ)) := by
    apply measure_mono_ae
    filter_upwards [hzero] with z hz hrect
    exact ⟨hz hrect.1.2 hrect.2, ⟨hrect.1.1, trivial⟩⟩
  rw [Measure.prod_prod] at hle
  have hpart := congrArg (fun ν : Measure (Ω × Ω) => ν (B ×ˢ univ))
    (Measure.restrict_add_restrict_compl hE (μ := μ.prod μ))
  rw [Measure.add_apply,
    Measure.restrict_apply (hB.prod MeasurableSet.univ),
    Measure.restrict_apply (hB.prod MeasurableSet.univ),
    Measure.prod_prod] at hpart
  rw [inter_comm (B ×ˢ univ) E, inter_comm (B ×ˢ univ) Eᶜ] at hpart
  have hdegree : (graphDemand μ E).fst B =
      (μ.prod μ) (E ∩ (B ×ˢ univ)) := by
    rw [Measure.fst_apply hB, graphDemand,
      Measure.restrict_apply (measurable_fst hB)]
    congr 1
    ext z
    simp [and_comm]
  rw [hdegree]
  calc
    (μ.prod μ) (E ∩ (B ×ˢ univ)) + μ P * μ (B ∩ K) ≤
        (μ.prod μ) (E ∩ (B ×ˢ univ)) +
          (μ.prod μ) (Eᶜ ∩ (B ×ˢ univ)) := by
      simpa only [mul_comm] using add_le_add_right hle ((μ.prod μ) (E ∩ (B ×ˢ univ)))
    _ = μ B := by simpa only [measure_univ, mul_one] using hpart
end Erdos1017.PhysicalPrimal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem PrivatePhysicalPrimal.ae_original_pairs
    {S : SelectedHighLowStructure W m} {r u : S.I} {c : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (F : Ω × Ω → Prop) (hF : ∀ᵐ p ∂μ.prod μ, F p) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i j, i ≠ j → F (v i, v j) := by
  apply PhysicalPrimal.ae_all_pairs_of_balance P.laws _ P.feasible.2.2.2 F _ n
  exact Measure.absolutelyContinuous_restrict.ae_le hF
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem PrivatePhysicalPrimal.ae_original_vertices
    {S : SelectedHighLowStructure W m} {r u : S.I} {c : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (F : Ω → Prop) (hF : ∀ᵐ x ∂μ, F x) (n : ℕ) :
    ∀ᵐ v ∂P.laws n, ∀ i, F (v i) := by
  simp only [ae_all_iff]
  intro i
  have hc := PhysicalPrimal.coordinate_marginal_absolutelyContinuous_of_balance
    P.laws _ P.feasible.1 P.feasible.2.1 P.feasible.2.2.2 n i
  have hd := (PhysicalPrimal.graphDemand_fst_le μ
    {p | PhysicalRepresentative.adjacency W m p.1 p.2 = true}).absolutelyContinuous
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable ((hc.trans hd).ae_le hF)
omit [StandardBorelSpace Ω] [MeasurableEq Ω] in
private theorem orderRootLeaves_eq_zero_of_no_incidence
    {n : ℕ} (ρ : Measure (Fin n → Ω)) (I B : Set Ω) (hB : MeasurableSet B)
    (hno : ∀ᵐ v ∂ρ, ∀ i j, i ≠ j → v i ∈ I → v j ∈ B → False) :
    PhysicalPrimal.orderRootLeaves n ρ I B = 0 := by
  rw [PhysicalPrimal.orderRootLeaves, Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro ij _
  rw [Measure.map_apply (measurable_pi_apply _) hB,
    Measure.restrict_apply (hB.preimage (measurable_pi_apply _))]
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hno] with v hv hm
  exact hv ij.val.1 ij.val.2 ij.property hm.2 hm.1
theorem PrivatePhysicalPrimal.orderRootLeaves_two_first_eq_zero
    {S : SelectedHighLowStructure W m} {r u : S.I} {c d : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H) :
    PhysicalPrimal.orderRootLeaves 2 (P.laws 2) {x | S.ρ x = r.val} = 0 := by
  have hslack := P.ae_original_vertices _
    (S.ae_rootChargeRow_lt_one_of_high_fiber r hW hd hgap hell hhigh) 2
  have hrow := P.ae_original_pairs _ (S.ae_root_charge r hW hd hgap) 2
  apply Measure.ext
  intro B hB
  apply orderRootLeaves_eq_zero_of_no_incidence (P.laws 2) _ B hB
  filter_upwards [hslack, hrow, P.tight_physical 2]
    with v hs hr ht i j hij hi _
  have hcharge : PhysicalPrimal.charge
      (Function.uncurry (PhysicalRepresentative.charge W m)) v =
      PhysicalRepresentative.charge W m (v 0) (v 1) := by
    rw [MultipartiteHeadPrice.physicalCharge_eq_tupleCharge]
    simp [FiniteArity.tupleCharge, FiniteArity.pairCharge, FiniteArity.crossSum,
      Fin.sum_univ_succ, PhysicalRepresentative.charge_symm W m (v 1) (v 0)]
  have hpair : ∀ a b : Fin 2, a ≠ b →
      PhysicalRepresentative.charge W m (v a) (v b) = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim (hab rfl)
    · exact hcharge.symm.trans ht
    · exact (PhysicalRepresentative.charge_symm W m (v 1) (v 0)).trans
        (hcharge.symm.trans ht)
    · exact False.elim (hab rfl)
  have hlt := hs j
  have he := hr i j hij hi
  linarith [hpair i j hij]
theorem PrivatePhysicalPrimal.private_root_incidence_bound
    {S : SelectedHighLowStructure W m} {r u : S.I} {c d : ℝ}
    (P : S.PrivatePhysicalPrimal r u c)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = r.val}, x ∈ S.H)
    (B : Set Ω) (hB : MeasurableSet B)
    (hBV : B ⊆ ({x | S.ρ x = r.val} ∪ {x | S.ρ x = u.val})ᶜ) :
    (3 * μ.real {x | S.ρ x = r.val} +
        μ.real {x | S.ρ x = u.val} - 1) * μ.real B ≤
      (PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
        {x | S.ρ x = r.val}).real B := by
  let I := {x | S.ρ x = r.val}
  let U := {x | S.ρ x = u.val}
  let V := (I ∪ U)ᶜ
  let N := S.rootNeighborhood u
  let K := V \ N
  let E := {z : Ω × Ω | PhysicalRepresentative.adjacency W m z.1 z.2 = true}
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hU : MeasurableSet U := (S.hfibers u.val u.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood u
  have hE : MeasurableSet E :=
    (PhysicalRepresentative.measurable_adjacency W m) (measurableSet_singleton true)
  have hdis : Disjoint I U := by
    rw [Set.disjoint_left]
    intro x hx hy
    exact P.distinct_roots (Subtype.ext (hx.symm.trans hy))
  have hunique (n : ℕ) :
      ∀ᵐ v ∂P.laws n, ∀ a b,
        v a ∈ I ∪ U → v b ∈ I ∪ U → a = b := by
    filter_upwards [P.unique_roots n] with v hv a b ha hb
    exact hv a b ha hb
  have hI2 := P.orderRootLeaves_two_first_eq_zero hW hd hgap hell hhigh
  have hcount := PhysicalPrimal.three_rootLeaves_add_second_le_degree_add_order_three
    P.laws I U hI hU hdis hunique hI2 B
  rw [P.leaves_first, P.leaves_second, P.feasible.2.2.2,
    Measure.smul_apply, Measure.restrict_apply hB,
    Measure.smul_apply, Measure.restrict_apply hB] at hcount
  have hBV' : B ∩ V = B := Set.inter_eq_left.mpr hBV
  rw [hBV'] at hcount
  simp only [smul_eq_mul] at hcount
  have hzero : ∀ᵐ z ∂μ.prod μ, z.1 ∈ K → z.2 ∈ U → z ∉ E := by
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    filter_upwards [hswap.ae (S.ae_root_adjacency u hW hd hgap)]
      with z hz hk hu he
    have hrev : PhysicalRepresentative.adjacency W m z.2 z.1 = true := by
      rw [PhysicalRepresentative.adjacency_symm W m z.2 z.1]
      exact he
    exact hk.2 ((hz hu).mp hrev)
  have hdegree := PhysicalPrimal.graphDemand_degree_add_missing_rectangle_le
    μ E hE U K B hB hzero
  have hBK : B ∩ K = B ∩ Nᶜ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff]
    exact and_congr_right (fun hx => and_iff_right (hBV hx))
  have hsplit : μ (B ∩ N) + μ (B ∩ K) = μ B := by
    rw [hBK]
    have hs := congrArg (fun ν : Measure Ω => ν B)
      (Measure.restrict_add_restrict_compl hN (μ := μ))
    simpa only [Measure.add_apply, Measure.restrict_apply hB,
      inter_comm] using hs
  have hraw : 3 * (μ I * μ B) + μ U * μ B ≤
      μ B + PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B := by
    calc
      3 * (μ I * μ B) + μ U * μ B =
          (3 * (μ I * μ B) + μ U * μ (B ∩ N)) +
            μ U * μ (B ∩ K) := by
          calc
            _ = 3 * (μ I * μ B) +
                μ U * (μ (B ∩ N) + μ (B ∩ K)) := by rw [hsplit]
            _ = _ := by rw [mul_add]; ac_rfl
      _ ≤ ((PhysicalPrimal.graphDemand μ E).fst B +
          PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B) +
            μ U * μ (B ∩ K) := add_le_add_left hcount _
      _ ≤ μ B + PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B := by
        calc
          _ = ((PhysicalPrimal.graphDemand μ E).fst B +
              μ U * μ (B ∩ K)) +
                PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B := by ac_rfl
          _ ≤ μ B + PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B := add_le_add_left hdegree _
  have : IsFiniteMeasure (P.laws 3) := P.finite 3
  have hfinRoot : PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B ≠ ⊤ := by
    unfold PhysicalPrimal.orderRootLeaves
    exact measure_ne_top _ B
  have hfin : μ B + PhysicalPrimal.orderRootLeaves 3 (P.laws 3) I B ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ B, hfinRoot⟩
  have hreal := ENNReal.toReal_mono hfin hraw
  have hfinI : μ I ≠ ⊤ := measure_ne_top μ I
  have hfinU : μ U ≠ ⊤ := measure_ne_top μ U
  have hfinB : μ B ≠ ⊤ := measure_ne_top μ B
  have hfinA : 3 * (μ I * μ B) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top hfinI hfinB)
  have hfinUB : μ U * μ B ≠ ⊤ := ENNReal.mul_ne_top hfinU hfinB
  rw [ENNReal.toReal_add hfinA hfinUB,
    ENNReal.toReal_add hfinB hfinRoot] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hreal
  dsimp only [I, U] at hreal ⊢
  change 3 * (μ.real {x | S.ρ x = r.val} * μ.real B) +
      μ.real {x | S.ρ x = u.val} * μ.real B ≤
        μ.real B + (PhysicalPrimal.orderRootLeaves 3 (P.laws 3)
          {x | S.ρ x = r.val}).real B at hreal
  nlinarith
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedPrivateHoleMass
section
noncomputable section
open MeasureTheory Filter Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem wholeRowDegree_eq_rootNeighborhood
    (S : SelectedHighLowStructure W m) (r : S.I) :
    wholeRowDegree r.val = μ.real (S.rootNeighborhood r) := by
  have hN := S.measurableSet_rootNeighborhood r
  have heq : (fun x => if 0 < (r.val : Ω → ℝ) x then (1 : ℝ) else 0) =ᵐ[μ]
      (S.rootNeighborhood r).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [S.ae_rootNeighborhood_iff r] with x hx
    by_cases hr : 0 < (r.val : Ω → ℝ) x
    · simp [hr, (hx.mpr hr)]
    · simp [hr, (not_iff_not.mpr hx).mpr hr]
  rw [wholeRowDegree, integral_congr_ae heq]
  exact integral_indicator_one hN
private theorem ae_private_second_root_off_first
    (S : SelectedHighLowStructure W m) (i p : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    ∀ᵐ y ∂μ.restrict {x | S.ρ x = i.val}, y ∉ S.rootNeighborhood p := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hpair : ∀ᵐ q ∂μ.prod μ, q.1 ∈ P → q.2 ∈ I →
      q.2 ∉ S.rootNeighborhood p := by
    filter_upwards [hswap.ae hprivate, adjacencyKernel_symm W,
      PhysicalRepresentative.adjacency_moment_ae_eq W m
        (hW.strict_gap_structure hd hgap).strict_support,
      S.ae_root_adjacency p hW hd hgap] with q hpriv hsym hphys hroot hp hi hn
    have hzero := hpriv hi
    change adjacencyKernel W q.2 q.1 =
      (if S.ρ q.1 = i.val ∨ S.ρ q.1 = p.val then 0 else 1) at hzero
    have hp' : S.ρ q.1 = p.val := hp
    simp only [hp', or_true, ite_true] at hzero
    have hz : adjacencyKernel W q.1 q.2 = 0 := hsym.trans hzero
    have hfalse : PhysicalRepresentative.adjacency W m q.1 q.2 = false := by
      cases he : PhysicalRepresentative.adjacency W m q.1 q.2
      · rfl
      · have hphys' := hphys
        simp only [he, ↓reduceIte] at hphys'
        change adjacencyKernel W q.1 q.2 = 1 at hphys'
        exact False.elim (by linarith only [hz, hphys'])
    have htrue := (hroot hp).mpr hn
    rw [hfalse] at htrue
    cases htrue
  obtain ⟨x, hx, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne'
    ((ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair)).and
      (ae_restrict_mem (S.hfibers p.val p.property).1))
  filter_upwards [ae_restrict_of_ae hgood.1,
    ae_restrict_mem (S.hfibers i.val i.property).1] with y hy hi
  exact hy hgood.2 hi
private theorem private_wholeRowDegrees
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ q ∂μ.prod μ, S.ρ q.1 = i.val →
      adjacencyKernel W q.1 q.2 =
        if S.ρ q.2 = i.val ∨ S.ρ q.2 = p.val then 0 else 1) :
    let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    let E := I ∪ P
    let K := Eᶜ \ S.rootNeighborhood p
    wholeRowDegree i.val = 1 - μ.real I - μ.real P ∧
      wholeRowDegree p.val = 1 - μ.real I - μ.real P - μ.real K := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let E := I ∪ P
  let N := S.rootNeighborhood p
  let K := Eᶜ \ N
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood p
  have hK : MeasurableSet K := hE.compl.diff hN
  have hdis : Disjoint I P := disjoint_left.mpr (fun _ hi hp =>
    hip (Subtype.ext (hi.symm.trans hp)))
  have hNi : S.rootNeighborhood i =ᵐ[μ] Eᶜ :=
    (S.ae_private_rootNeighborhood_iff i p hW hd hgap hprivate).mono
      (fun _ hx => (by simpa only [E, I, P, mem_compl_iff, mem_union,
        mem_ofPred_eq, not_or] using hx))
  have hNpI := S.ae_private_second_root_off_first i p hW hd hgap hprivate
  have hNpE : ∀ᵐ x ∂μ, x ∈ N → x ∉ E := by
    filter_upwards [(ae_restrict_iff' hI).mp hNpI] with x hx hn he
    rcases he with hi | hp
    · exact hx hi hn
    · exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint p) hp hn
  have hclip : N =ᵐ[μ] Eᶜ ∩ N := by
    filter_upwards [hNpE] with x hx
    exact ⟨(fun hn => ⟨hx hn, hn⟩), And.right⟩
  have hunion : Eᶜ = (Eᶜ ∩ N) ∪ K := by
    ext x
    simp only [K, mem_compl_iff, mem_union, mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdis' : Disjoint (Eᶜ ∩ N) K := disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)
  have hEreal : μ.real Eᶜ = 1 - μ.real I - μ.real P := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    ring
  have hNreal : μ.real N = 1 - μ.real I - μ.real P - μ.real K := by
    have hpart : μ.real Eᶜ = μ.real (Eᶜ ∩ N) + μ.real K := by
      calc
        μ.real Eᶜ = μ.real ((Eᶜ ∩ N) ∪ K) := congrArg μ.real hunion
        _ = μ.real (Eᶜ ∩ N) + μ.real K :=
          measureReal_union hdis' hK (measure_ne_top μ _) (measure_ne_top μ _)
    rw [← measureReal_congr hclip] at hpart
    linarith [hEreal]
  constructor
  · rw [S.wholeRowDegree_eq_rootNeighborhood i, measureReal_congr hNi]
    exact hEreal
  · rw [S.wholeRowDegree_eq_rootNeighborhood p]
    exact hNreal
theorem rootNeighborhood_measure_pos
    (S : SelectedHighLowStructure W m) (r : S.I)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c) :
    0 < μ (S.rootNeighborhood r) := by
  by_contra hn
  have hz : μ (S.rootNeighborhood r) = 0 := le_antisymm (le_of_not_gt hn) zero_le
  have hnot : ∀ᵐ x ∂μ, x ∉ S.rootNeighborhood r :=
    measure_eq_zero_iff_ae_notMem.mp hz
  have hzero : ∀ᵐ x ∂μ, (r.val : Ω → ℝ) x = 0 := by
    filter_upwards [hnot, S.ae_rootNeighborhood_iff r, S.ae_whole_row_nonneg r hW]
      with x hn hi hp
    exact le_antisymm (le_of_not_gt (fun h => hn (hi.mpr h))) hp
  have hpos := (hW.strict_gap_structure hd hgap).stationary_pos
  rw [← S.row_integral_of_stationary r hW, integral_congr_ae hzero] at hpos
  simp at hpos
theorem private_hole_measure_pos
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    0 < μ (({x | S.ρ x = i.val} ∪ {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p) := by
  let I := {x | S.ρ x = i.val}
  let P := {x | S.ρ x = p.val}
  let K := (I ∪ P)ᶜ \ S.rootNeighborhood p
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet P := (S.hfibers p.val p.property).1
  by_contra hk
  have hz : μ K = 0 := le_antisymm (le_of_not_gt hk) zero_le
  have hreal : μ.real K = 0 := by simp only [measureReal_def, hz, ENNReal.toReal_zero]
  have hdegrees := S.private_wholeRowDegrees i p hip hW hd hgap hprivate
  change wholeRowDegree i.val = 1 - μ.real I - μ.real P ∧
    wholeRowDegree p.val = 1 - μ.real I - μ.real P - μ.real K at hdegrees
  have heq : wholeRowDegree i.val = wholeRowDegree p.val := by
    rw [hreal] at hdegrees
    linarith only [hdegrees.1, hdegrees.2]
  have hzero : ∀ᵐ z ∂μ.prod μ, z.1 ∈ I → z.2 ∈ P → shiftedKernel W m z.1 z.2 = 0 := by
    filter_upwards [hprivate, (hW.strict_gap_structure hd hgap).strict_support,
      hW.moment_mem] with z hp hs hm hi hj
    have hA := hp hi
    simp only [show S.ρ z.2 = p.val from hj, or_true, ite_true] at hA
    change adjacencyKernel W z.1 z.2 =
      (if 0 < shiftedKernel W m z.1 z.2 then 1 else 0) at hs
    have hn : ¬0 < shiftedKernel W m z.1 z.2 := by
      intro hpos
      rw [ite_eq_left hpos] at hs
      linarith only [hA, hs]
    exact le_antisymm (le_of_not_gt hn) hm.1
  have hle : (μ.restrict I).prod (μ.restrict P) ≤ μ.prod μ :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  have hfalse : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict P), False := by
    filter_upwards [ae_mono hle hzero, ae_mono hle S.hdegreeNe,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP),
      Measure.quasiMeasurePreserving_fst.ae
        (wholeRowFiber_degree W m S.ρ i.val (S.hfibers i.val i.property).2.2.2),
      Measure.quasiMeasurePreserving_snd.ae
        (wholeRowFiber_degree W m S.ρ p.val (S.hfibers p.val p.property).2.2.2)]
      with z hz hn hi hp hgi hgp
    have hne : S.ρ z.1 ≠ S.ρ z.2 := fun he => hip (Subtype.ext (hi.symm.trans (he.trans hp)))
    exact (hn ⟨hz hi hp, hne⟩) (hgi.trans (heq.trans hgp.symm))
  obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers i.val i.property).2.1.ne' (Measure.ae_ae_of_ae_prod hfalse)
  obtain ⟨y, _, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers p.val p.property).2.1.ne' hx
  exact hy
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
