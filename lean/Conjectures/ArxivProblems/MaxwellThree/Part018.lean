import Conjectures.ArxivProblems.MaxwellThree.Part017

section

noncomputable section
open Set Filter Topology

namespace MaxwellCausticExtremum.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem open_path_count [Nontrivial E] (U : Set (ℝ × E)) (hU : IsOpen U)
    (G : ℝ × E → E)
    (compact : IsCompact {p : ℝ × E | p.1 ∈ Icc 0 1 ∧ p ∈ U ∧ G p=0})
    (smooth : ∀ p ∈ U, ContDiffAt ℝ 1 G p)
    (regular : ∀ p ∈ U, p.1 ∈ Icc 0 1 → G p=0 →
      Function.Injective (fderiv ℝ (fun x => G (p.1,x)) p.2)) :
    {x : E | (0,x) ∈ U ∧ G (0,x)=0}.encard = {x : E | (1,x) ∈ U ∧ G (1,x)=0}.encard := by
  classical
  obtain ⟨c,nc⟩ := exists_ne (0:E)
  let F (p : ℝ × E) := if p ∈ U then (p.1,G p) else (p.1,c)
  let S : Set (ℝ × E) := Icc 0 1 ×ˢ {0}
  have pre (p : ℝ × E) : F p ∈ S ↔ p.1 ∈ Icc 0 1 ∧ p ∈ U ∧ G p=0 := by
    by_cases h : p ∈ U <;> simp [F,S,h,nc]
  have hc : IsCompact (F ⁻¹' S) := by
    convert compact using 1
    exact Set.ext pre
  have inv (p : ℝ × E) (hp : F p ∈ S) :
      ∃ L : (ℝ × E) ≃L[ℝ] (ℝ × E), HasStrictFDerivAt F (L : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
    obtain ⟨ht,hu,hg⟩ := (pre p).mp hp
    let D := fderiv ℝ G p
    let L := (ContinuousLinearMap.fst ℝ ℝ E).prod D
    have d := (smooth p hu).hasStrictFDerivAt_fderiv (by simp)
    have dp : HasStrictFDerivAt (fun q : ℝ × E => (q.1,G q)) L p :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasStrictFDerivAt.prodMk d
    have slice : HasFDerivAt (fun x => G (p.1,x))
        (D.comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      d.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have inj := regular p hu ht hg
    rw [slice.fderiv] at inj
    have li : Function.Injective L := by
      apply (injective_iff_map_eq_zero L).mpr
      rintro ⟨t,x⟩ h
      obtain rfl : t=0 := congrArg Prod.fst h
      have hx : x=0 := (injective_iff_map_eq_zero _).mp inj x (congrArg Prod.snd h)
      simp [hx]
    let e := (LinearEquiv.ofBijective L.toLinearMap
      ⟨li,LinearMap.injective_iff_surjective.mp li⟩).toContinuousLinearEquiv
    refine ⟨e,dp.congr_of_eventuallyEq ?_⟩
    filter_upwards [hU.mem_nhds hu] with q hq
    simp only [F,if_pos hq]
  let lift (t : Set.Icc (0:ℝ) 1) : S := ⟨(t.1,0),t.2,rfl⟩
  let start := lift ⟨0,by simp⟩
  let stop := lift ⟨1,by simp⟩
  let path : Path start stop := ⟨⟨lift,by dsimp [lift]; fun_prop⟩,rfl,rfl⟩
  have tr := regular_level_count hc inv path
  have fiber (t : ℝ) : (F ⁻¹' {(t,(0:E))}).encard = {x : E | (t,x) ∈ U ∧ G (t,x)=0}.encard := by
    let B : Set E := {x | (t,x) ∈ U ∧ G (t,x)=0}
    have eq : F ⁻¹' {(t,(0:E))} = (fun x => (t,x)) '' B := by
      ext ⟨a,x⟩
      by_cases h : (a,x) ∈ U
      · simp [F,h,B,Set.mem_image,Prod.ext_iff]
        grind
      · simp [F,h,B,nc,Set.mem_image,Prod.ext_iff]
        grind
    rw [eq]
    exact (show Function.Injective (fun x : E => (t,x)) from fun _ _ e => congrArg Prod.snd e).encard_image B
  exact (fiber 0).symm.trans (tr.trans (fiber 1))

end MaxwellCausticExtremum.Transport

end
end
