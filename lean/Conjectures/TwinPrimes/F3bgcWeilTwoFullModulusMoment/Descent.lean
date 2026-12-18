import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Relative


namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i j : I}
    {D : I → Module.End K V} {p : V →ₗ[K] W} {e : Order I}

def induced (D : I → Module.End K V) (hp : Function.Surjective p) (i : I) :
    Module.End K W :=
  p.comp ((D i).comp (LinearMap.exists_rightInverse_of_surjective p
    (LinearMap.range_eq_top.mpr hp)).choose)

omit [Fintype I] in
lemma induced_commutes (hp : Function.Surjective p) (i : I)
    (h : ∀ y, p y = 0 → p (D i y) = 0) (x : V) :
    p (D i x) = induced D hp i (p x) := by
  obtain ⟨g,hg⟩ := (show ∃ g, p.comp g = LinearMap.id ∧
    ∀ j, induced D hp j = p.comp ((D j).comp g) from
    ⟨_,(LinearMap.exists_rightInverse_of_surjective p
      (LinearMap.range_eq_top.mpr hp)).choose_spec,fun _ => rfl⟩)
  rw [hg.2,LinearMap.comp_apply,LinearMap.comp_apply]
  have hzero : p (x - g (p x)) = 0 := by
    rw [map_sub,← LinearMap.comp_apply,hg.1,LinearMap.id_apply,sub_self]
  have hh := h _ hzero
  rwa [map_sub,map_sub,sub_eq_zero] at hh

lemma induced_step (hf : Flat e A D) (hi : i ∈ A) (hinj : Function.Injective (D i))
    (hp : Function.Surjective p) (hex : ∀ x, p x = 0 ↔ ∃ y, D i y = x) :
    Step A i D (induced D hp) p := by
  refine ⟨hi,hinj,hp,hex,fun k hk => induced_commutes hp k ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := (hex x).mp hx
  exact (hex _).mpr ⟨D k y,hf.commute hi (mem_of_mem_erase hk) y⟩

lemma induced_pair (hf : Flat e A D) (hi : i ∈ A) (hj : j ∈ A.erase i)
    (hinj : Function.Injective (D i))
    (hreg : ∀ x y, D i x + D j y = 0 → ∃ z, D i z = y)
    (hp : Function.Surjective p) (hex : ∀ x, p x = 0 ↔ ∃ u v, D i u + D j v = x) :
    Pair A i j D (induced D hp) p := by
  refine ⟨hi,hj,hinj,hreg,hp,hex,fun k hk => induced_commutes hp k ?_⟩
  intro x hx
  have hka := mem_of_mem_erase (mem_of_mem_erase hk)
  obtain ⟨u,v,rfl⟩ := (hex x).mp hx
  refine (hex _).mpr ⟨D k u,D k v,?_⟩
  rw [map_add,hf.commute hi hka,hf.commute (mem_of_mem_erase hj) hka]

end
end FullMoment.Forms.Koszul

namespace FullMoment.Forms.Koszul
open FullMoment.Affine Dwork Finset
open scoped Classical
noncomputable section
variable {I L : Type} [Fintype I] {V : Type} [AddCommGroup V] [Module K V]
    {A : Finset I} {y v w : I} {D : I → Module.End K V} {e : Order I}
    {d : L → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D₀ : Polynomial K}

theorem first_step (hf : Flat e A D) (hy : y ∈ A)
    (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (q : V ≃ₗ[K] oc (srcDeg (AuxDeg d) c))
    (hY : ∀ x, (q (D y x)).val = sourceY π P (q x).val) :
    ∃ E, Step A y D E ((firstMap d hc he hp hP hπ).comp q.toLinearMap) := by
  let p := (firstMap d hc he hp hP hπ).comp q.toLinearMap
  have hs : Function.Surjective p := (firstMap_surj d hc he hp hP hπ).comp q.surjective
  refine ⟨_,induced_step hf hy ?_ hs ?_⟩
  · intro x z hx
    apply q.injective
    refine Subtype.ext (sourceY_inj hc he hp hP hπ (q x).property (q z).property ?_)
    rw [← hY,← hY,hx]
  · intro x
    rw [Subtype.ext_iff]
    change firstProj π P (q x).val = 0 ↔ _
    rw [← firstProj_exact hc he hp hP hπ (q x).property]
    constructor
    · rintro ⟨f,hf',heq⟩
      obtain ⟨u,hu⟩ := q.surjective ⟨f,hf'⟩
      refine ⟨u,q.injective (Subtype.ext ?_)⟩
      rw [hY,hu]
      exact heq
    · rintro ⟨u,rfl⟩
      exact ⟨_,(q u).property,(hY u).symm⟩

theorem vw_pair (hf : Flat e A D) (hv : v ∈ A) (hw : w ∈ A.erase v)
    (hd : Mono D₀) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (q : V ≃ₗ[K] oc (srcDeg d 1))
    (hV : ∀ x, (q (D v x)).val = sourceV π D₀ (q x).val)
    (hW : ∀ x, (q (D w x)).val = sourceW π D₀ (q x).val) :
    ∃ E, Pair A v w D E ((vwMap d hd hπ).comp q.toLinearMap) := by
  let p := (vwMap d hd hπ).comp q.toLinearMap
  have hs : Function.Surjective p := (vwMap_surj d hd hπ).comp q.surjective
  refine ⟨_,induced_pair hf hv hw ?_ ?_ hs ?_⟩
  · intro x z hx
    apply q.injective
    refine Subtype.ext (sourceV_inj hd hπ (q x).property (q z).property ?_)
    rw [← hV,← hV,hx]
  · intro x z hx
    have hsum : sourceV π D₀ (q x).val + sourceW π D₀ (q z).val = 0 := by
      rw [← hV,← hW]
      exact congrArg Subtype.val ((map_add q _ _).symm.trans ((congrArg q hx).trans (map_zero q)))
    obtain ⟨a,ha,_,heq⟩ := sourceVW_closed hd hπ (q x).property (q z).property hsum
    obtain ⟨u,hu⟩ := q.surjective ⟨a,ha⟩
    refine ⟨u,q.injective (Subtype.ext ?_)⟩
    rw [hV,hu]
    exact heq.symm
  · intro x
    rw [Subtype.ext_iff]
    change sourceVWProj π D₀ (q x).val = 0 ↔ _
    rw [← sourceVW_exact hd hπ (q x).property]
    constructor
    · rintro ⟨a,b,ha,hb,heq⟩
      obtain ⟨u,hu⟩ := q.surjective ⟨a,ha⟩
      obtain ⟨z,hz⟩ := q.surjective ⟨b,hb⟩
      refine ⟨u,z,q.injective (Subtype.ext ?_)⟩
      rw [map_add,Submodule.coe_add,hV,hW,hu,hz]
      exact heq
    · rintro ⟨u,z,rfl⟩
      refine ⟨_,_,(q u).property,(q z).property,?_⟩
      rw [map_add,Submodule.coe_add,hV,hW]

theorem yvw_reduces (hf : Flat e A D) (hy : y ∈ A) (hv : v ∈ A.erase y)
    (hw : w ∈ (A.erase y).erase v)
    (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D₀) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (q : V ≃ₗ[K] oc (srcDeg (AuxDeg d) c))
    (hY : ∀ x, (q (D y x)).val = sourceY π P (q x).val)
    (hV : ∀ x, (q (D v x)).val = preV π D₀ (q x).val)
    (hW : ∀ x, (q (D w x)).val = preW π D₀ (q x).val) :
    ∃ E : I → Module.End K (oc (uvDeg (outDeg d P.natDegree) D₀)),
      Reduces A D (((A.erase y).erase v).erase w) E 3 ∧
        ∀ i ∈ ((A.erase y).erase v).erase w, ∀ x,
          (E i ⟨secondProj π P D₀ (q x).val,OC.secondProj hc he hp hP hπ hd (q x).property⟩).val =
            secondProj π P D₀ (q (D i x)).val := by
  obtain ⟨F,hF⟩ := first_step hf hy hc he hp hP hπ q hY
  have hV' : ∀ x, (F v x).val = sourceV π D₀ x.val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ hv]
    change firstProj π P (q (D v z)).val = sourceV π D₀ (firstProj π P (q z).val)
    rw [hV,firstProj_V hc he hp hP hπ (q z).property]
  have hW' : ∀ x, (F w x).val = sourceW π D₀ x.val := by
    intro x
    obtain ⟨z,rfl⟩ := hF.surj x
    rw [← hF.commute _ (mem_of_mem_erase hw)]
    change firstProj π P (q (D w z)).val = sourceW π D₀ (firstProj π P (q z).val)
    rw [hW,firstProj_W hc he hp hP hπ (q z).property]
  obtain ⟨E,hE⟩ := vw_pair (hF.flat hf) hv hw hd hπ (LinearEquiv.refl K _) hV' hW'
  refine ⟨E,hF.reduces.trans hE.reduces,fun i hi x => ?_⟩
  let p := (firstMap d hc he hp hP hπ).comp q.toLinearMap
  have h := hE.commute i hi (p x)
  rw [← hF.commute i (mem_of_mem_erase (mem_of_mem_erase hi))] at h
  exact congrArg Subtype.val h.symm

end
end FullMoment.Forms.Koszul
