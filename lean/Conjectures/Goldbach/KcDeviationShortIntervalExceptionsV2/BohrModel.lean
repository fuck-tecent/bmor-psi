import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.RankPacking
import Conjectures.Goldbach.KcDeviationShortIntervalExceptionsV2.ProgressionLine

open Finset
open scoped BigOperators Pointwise
namespace ShortIntervalExceptions.BohrModel

def Near {Γ : Type*} (θ : Γ → ℝ) (R : ℝ) (x : ℤ) : Prop :=
  ∀ ξ, ∃ k : ℤ, |θ ξ * (x:ℝ) - (k:ℝ)| ≤ R

private def errorForm {Γ : Type*} (θ : Γ → ℝ) (ξ : Γ) : (ℤ × (Γ → ℤ)) →+ ℝ where
  toFun v := θ ξ*(v.1:ℝ)-(v.2 ξ:ℝ)
  map_zero' := by simp
  map_add' x y := by simp; ring

private def extend {s : ℕ} (f : RankPacking.Lattice s →+ ℝ) :
    (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑ i, f (Pi.single i 1) • LinearMap.proj i

private lemma extend_on_lattice {s : ℕ} (f : RankPacking.Lattice s →+ ℝ) (x : RankPacking.Lattice s) :
    extend f (ProgressionLine.realPoint x) = f x := by
  classical
  have h (i : Fin s) : Pi.single i (x i) = x i • (Pi.single i (1:ℤ) : Fin s → ℤ) := by
    ext k
    by_cases he : i=k
    · subst k; simp [Pi.smul_apply]
    · simp [Pi.single_eq_of_ne (Ne.symm he),Pi.smul_apply]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  simp_rw [h, map_zsmul]
  simp [extend,LinearMap.sum_apply,ProgressionLine.realPoint,zsmul_eq_mul,mul_comm]

/-- Build the convex-progression image of a thin integer Bohr set from its
actual frequencies. A lift records the integer nearest to each phase; the
phase error is an additive real functional on the generated integral lattice. -/
theorem build {Γ : Type*} (θ : Γ → ℝ) (B F : Finset ℤ) {ε d K D : ℝ} {n : ℕ}
    (hε : 0 ≤ ε) (hthin : ∀ x, x ∈ B ↔ Near θ ε x)
    (hwide : ∀ x, Near θ (1/8) x → x ∈ F)
    (hd : 2 ≤ d) (hD : d ≤ D*Real.log (2*K)) (hg : d^(1/4:ℝ) ≤ (2:ℝ)^n)
    (hwidth : ((2:ℝ)^n + (⌈400*d⌉₊:ℝ)*(2:ℝ)^n)*ε ≤ 1/8)
    (hvol : (F.card:ℝ) ≤ B.card*(16*Real.exp (81*d*Real.log d))) :
    ∃ s : ℕ, ∃ C : ProgressionLine.Body s, ∃ φ : RankPacking.Lattice s →+ ℤ,
      (s:ℝ) ≤ (400*D)*Real.log (2*K) ∧ ProgressionLine.image C φ = B := by
  classical
  have hwε : ε ≤ 1/8 := by
    have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) hε,
      mul_nonneg (show 0 ≤ (⌈400*d⌉₊:ℝ)*(2:ℝ)^n by positivity) hε]
  have chooseInt (x : B) (ξ) := (hthin _).mp x.property ξ
  choose k hk using chooseInt
  let lift (x : B) : ℤ × (Γ → ℤ) := (x.val,k x)
  let Λ := Submodule.span ℤ (Set.range lift)
  let : Module.Finite ℤ Λ := Module.Finite.span_of_finite ℤ (Set.finite_range lift)
  let s := Module.finrank ℤ Λ
  let e : Λ ≃ₗ[ℤ] RankPacking.Lattice s := (Module.finBasis ℤ Λ).equivFun
  let f : RankPacking.Lattice s →ₗ[ℤ] (ℤ × (Γ → ℤ)) := Λ.subtype.comp e.symm.toLinearMap
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  let repr (x : B) := e ⟨lift x,Submodule.subset_span (Set.mem_range_self _)⟩
  have frep (x : B) : f (repr x) = lift x := by simp [f,repr]
  let P := univ.image repr
  let π := (AddMonoidHom.fst ℤ (Γ → ℤ)).comp f.toAddMonoidHom
  let phase := fun ξ => (errorForm θ ξ).comp f.toAddMonoidHom
  have hπrep (x : B) : π (repr x) = x.val := by change (f (repr x)).1 = _; rw [frep]
  have hPrep (x : B) : repr x ∈ P := mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have hcard : P.card = B.card := by
    rw [show P = univ.image repr from rfl,card_image_of_injective]
    · simp
    · intro x y h
      exact Subtype.ext (by simpa only [hπrep] using congrArg π h)
  have hgen : Submodule.span ℤ (P : Set (RankPacking.Lattice s)) = ⊤ := by
    apply Submodule.map_injective_of_injective hf
    rw [Submodule.map_span,Finset.coe_image,Finset.coe_univ,Set.image_univ,← Set.range_comp]
    have hrs : f ∘ repr = lift := funext frep
    rw [hrs]
    change Λ = Submodule.map (Λ.subtype.comp e.symm.toLinearMap) ⊤
    rw [Submodule.map_comp]
    rw [Submodule.map_top,LinearEquiv.range,Submodule.map_subtype_top]
  have hphase (v) (ξ) : phase ξ v = θ ξ*((π v:ℤ):ℝ)-((f v).2 ξ:ℝ) := rfl
  have hthinP (v) (hv : v ∈ P) (ξ) : |phase ξ v| ≤ ε := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    rw [hphase,hπrep,frep]
    exact hk x ξ
  have hwideP (v) (hv : ∀ ξ, |phase ξ v| ≤ 1/8) : π v ∈ F :=
    hwide _ (fun ξ => ⟨(f v).2 ξ,hv ξ⟩)
  have hinj : Set.InjOn π {x | ∀ ξ, |phase ξ x| ≤ 1/8} := by
    intro x hx y hy he
    apply hf
    apply Prod.ext he
    funext ξ
    have h1 := abs_le.mp (hx ξ)
    have h2 := abs_le.mp (hy ξ)
    rw [hphase,he] at h1
    rw [hphase] at h2
    have huw : ((f x).2 ξ : ℝ) < (f y).2 ξ + 1 := by linarith
    have hlw : ((f y).2 ξ : ℝ) < (f x).2 ξ + 1 := by linarith
    have hi : (f x).2 ξ < (f y).2 ξ + 1 := by exact_mod_cast huw
    have hj : (f y).2 ξ < (f x).2 ξ + 1 := by exact_mod_cast hlw
    change (f x).2 ξ = (f y).2 ξ
    omega
  have hB0 : (0:ℤ) ∈ B := (hthin _).mpr (fun ξ => ⟨0,by simpa using hε⟩)
  have hs := RankPacking.linear_rank P F π phase hd hD hg ⟨_,hPrep ⟨0,hB0⟩⟩ hε hgen
    hthinP hwidth hwideP hinj (by rwa [hcard])
  let region : Set (Fin s → ℝ) := ⋂ ξ, (extend (phase ξ)) ⁻¹' Set.Icc (-ε) ε
  have hr v : v ∈ region ↔ ∀ ξ, |extend (phase ξ) v| ≤ ε := by
    simp only [region,Set.mem_iInter,Set.mem_preimage,Set.mem_Icc,abs_le]
  have hreal v : ProgressionLine.realPoint v ∈ region ↔ ∀ ξ, |phase ξ v| ≤ ε := by
    simp only [hr,extend_on_lattice]
  let C : ProgressionLine.Body s := {
    pts := P
    region := region
    convex := convex_iInter (fun ξ => (convex_Icc _ _).linear_preimage (extend (phase ξ)))
    symm := by
      intro x hx
      exact (hr _).mpr fun ξ => by simpa using (hr _).mp hx ξ
    lattice := by
      intro v
      rw [hreal]
      refine ⟨hthinP v,?_⟩
      intro hv
      have hπv := (hthin (π v)).mpr (fun ξ => ⟨(f v).2 ξ,hv ξ⟩)
      let x : B := ⟨π v,hπv⟩
      have hveq : repr x = v := hinj (fun ξ => (hthinP _ (hPrep x) ξ).trans hwε)
        (fun ξ => (hv ξ).trans hwε) (hπrep x)
      exact hveq ▸ hPrep x }
  refine ⟨s,C,π,hs,?_⟩
  ext x
  change x ∈ P.image π ↔ x ∈ B
  constructor
  · rintro hx
    obtain ⟨_,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hp
    rw [hπrep]; exact b.property
  · intro hx; exact mem_image.mpr ⟨_,hPrep ⟨x,hx⟩,hπrep ⟨x,hx⟩⟩

end ShortIntervalExceptions.BohrModel
