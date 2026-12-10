import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CosetIntertwiners
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank

section

open scoped BigOperators Classical

namespace BlomerPascadiResearch

variable {G Q U W : Type*} [Group G] [Group Q] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

def quotientRepresentation (π : G →* Q) (σ : Representation ℂ G W) : Representation ℂ G (Q → W) where
  toFun g := {
    toFun := fun f i => σ g (f ((π g)⁻¹*i))
    map_add' := by intro f f'; ext i; simp
    map_smul' := by intro c f; ext i; simp }
  map_one' := by ext f i; simp
  map_mul' g h := by ext f i; simp [mul_apply_eq_comp,mul_assoc]

def probeOnSource (π : G →* Q) (r : Q → G) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (A : KernelIntertwiner π ρ σ) : U →ₗ[ℂ] (Q → W) where
  toFun v := quotientProbe π r ρ σ v A
  map_add' x y := by ext i; simp [quotientProbe,transportedValue]
  map_smul' a x := by ext i; simp [quotientProbe,transportedValue]

theorem probe_intertwines (π : G →* Q) (r : Q → G) (hr : ∀ i, π (r i)=i)
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (A : KernelIntertwiner π ρ σ) (g : G) (v : U) :
    probeOnSource π r ρ σ A (ρ g v) = quotientRepresentation π σ g (probeOnSource π r ρ σ A v) :=
  funext fun i => quotient_probe_action π r hr ρ σ A v g i

theorem quotient_eigen_multiplicity [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] [Fintype Q]
    (π : G →* Q) (r : Q → G) (hr : ∀ i, π (r i)=i) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (s : Finset G) (w : G → ℂ) (v : U) (μ : ℂ)
    (hv : Submodule.span ℂ (Set.range (fun g : G => ρ g v))=⊤)
    (he : (∑ g ∈ s,w g • ρ g) v=μ • v) :
    Module.finrank ℂ (KernelIntertwiner π ρ σ) ≤
      Module.finrank ℂ (Module.End.eigenspace (∑ g ∈ s,w g • quotientRepresentation π σ g) μ) := by
  let M := ∑ g ∈ s,w g • quotientRepresentation π σ g
  let J := quotientProbe π r ρ σ v
  have hJ (A : KernelIntertwiner π ρ σ) : J A ∈ Module.End.eigenspace M μ := by
    apply Module.End.mem_eigenspace_iff.mpr
    let P := probeOnSource π r ρ σ A
    change M (P v) = μ • P v
    calc
      _ = ∑ g ∈ s, w g • P (ρ g v) := by
        simp only [M,LinearMap.sum_apply,LinearMap.smul_apply,P,probe_intertwines π r hr]
      _ = P ((∑ g ∈ s, w g • ρ g) v) := by simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
      _ = _ := by rw [he,map_smul]
  let E := J.codRestrict (Module.End.eigenspace M μ) hJ
  apply LinearMap.finrank_le_finrank_of_injective (f := E)
  intro A B heq
  apply cyclic_probe_injective π r hr ρ σ v hv
  exact congrArg Subtype.val heq

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical ComplexOrder
open Matrix

namespace BlomerPascadiResearch

theorem psd_trace_eigen_multiplicity {X : Type*} [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} (hA : A.PosSemidef) (μ : ℝ) (n : ℕ) :
    (Module.finrank ℂ (Module.End.eigenspace A.toEuclideanLin (μ : ℂ)) : ℝ)*μ^n ≤ ‖(A^n).trace‖ := by
  let h := hA.isHermitian
  let K := Fin (Fintype.card X)
  let e : K ≃ X := Fintype.equivOfCardEq (Fintype.card_fin _)
  let f : K → ℝ := h.eigenvalues₀
  let S := (Finset.univ : Finset K).filter fun j => (f j : ℂ)=(μ:ℂ)
  have he (j : K) : h.eigenvalues (e j)=f j := by
    change f (e.symm (e j)) = f j
    rw [e.symm_apply_apply]
  have hf0 (j : K) : 0≤f j := (he j) ▸ hA.eigenvalues_nonneg (e j)
  have hc : S.card=Module.finrank ℂ (Module.End.eigenspace A.toEuclideanLin (μ:ℂ)) :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr h).card_filter_eigenvalues_eq finrank_euclideanSpace (μ:ℂ)
  have hsum : (∑ j : K, (f j)^n) = ∑ i : X,(h.eigenvalues i)^n := by
    simpa only [he] using (Equiv.sum_comp e (fun i => (h.eigenvalues i)^n))
  have hs : (∑ j ∈ S,(f j)^n) = (S.card:ℝ)*μ^n := by
    calc
      _ = ∑ _j ∈ S, μ^n := Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x^n) (Complex.ofReal_injective (Finset.mem_filter.mp hj).2))
      _ = _ := by simp
  have htot : 0≤∑ i : X,(h.eigenvalues i)^n := Finset.sum_nonneg fun i _ => pow_nonneg (hA.eigenvalues_nonneg i) _
  rw [trace_power_eigenvalues h n,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg htot,← hc,← hs,← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pow_nonneg (hf0 j) _)

theorem psd_trace_eigen_lower {X V : Type*} [Fintype X] [DecidableEq X] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {A : Matrix X X ℂ} (hA : A.PosSemidef) (μ : ℝ) (n : ℕ) (hμ : 0 ≤ μ)
    (J : V →ₗ[ℂ] (X → ℂ)) (hi : Function.Injective J)
    (hv : ∀ v, A *ᵥ (J v) = (μ:ℂ) • (J v)) : (Module.finrank ℂ V : ℝ)*μ^n ≤ ‖(A^n).trace‖ := by
  let E := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let L := E.toLinearMap.comp J
  have he (v : V) : L v ∈ Module.End.eigenspace A.toEuclideanLin (μ:ℂ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change WithLp.toLp 2 (A *ᵥ (J v)) = (μ:ℂ) • WithLp.toLp 2 (J v)
    rw [hv]
    rfl
  let M := L.codRestrict (Module.End.eigenspace A.toEuclideanLin (μ:ℂ)) he
  have hin : Function.Injective M := by
    intro a b hab
    exact hi (E.injective (congrArg Subtype.val hab))
  have hdim : (Module.finrank ℂ V : ℝ) ≤ (Module.finrank ℂ (Module.End.eigenspace A.toEuclideanLin (μ:ℂ)):ℝ) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective (f := M) hin
  exact (mul_le_mul_of_nonneg_right hdim (pow_nonneg hμ n)).trans (psd_trace_eigen_multiplicity hA μ n)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical ComplexOrder
open Matrix

namespace BlomerPascadiResearch

variable {Q X : Type*} [Group Q] [Fintype Q] [Fintype X]

noncomputable def quotientBlock (q : Q) (A : Matrix X X ℂ) : Matrix (Q × X) (Q × X) ℂ :=
  fun i j => if i.1=q*j.1 then A i.2 j.2 else 0

theorem quotient_block_vector (q : Q) (A : Matrix X X ℂ) (f : Q × X → ℂ) (i : Q) (x : X) :
    (quotientBlock q A *ᵥ f) (i,x) = (A *ᵥ fun y => f (q⁻¹*i,y)) x := by
  classical
  change (∑ j : Q × X, (if i=q*j.1 then A x j.2 else 0)*f j)=_
  rw [Fintype.sum_prod_type,Finset.sum_eq_single (q⁻¹*i)]
  · simp [Matrix.mulVec,dotProduct]
  · intro j _ hj
    have h : i≠q*j := fun he => hj (by rw [he,inv_mul_cancel_left])
    simp [h]
  · simp

theorem quotient_block_trace (q : Q) (A : Matrix X X ℂ) :
    (quotientBlock q A).trace = if q=1 then (Fintype.card Q : ℂ)*A.trace else 0 := by
  classical
  have ht (j : Q) : (j=q*j) ↔ q=1 := by
    constructor
    · intro h
      exact (mul_right_cancel (h.symm.trans (one_mul j).symm) : q=1)
    · intro h; simp [h]
  change (∑ j : Q × X, if j.1=q*j.1 then A j.2 j.2 else 0)=_
  rw [Fintype.sum_prod_type]
  by_cases h : q=1 <;> simp [ht,h,Matrix.trace,Matrix.diag]

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]

def cosetCoordinates (b : Module.Basis X ℂ W) : (Q → W) →ₗ[ℂ] (Q × X → ℂ) where
  toFun f j := b.repr (f j.1) j.2
  map_add' f g := by ext j; simp
  map_smul' c f := by ext j; simp

omit [Group Q] [Fintype Q] [Fintype X] in
theorem coset_coordinates_injective (b : Module.Basis X ℂ W) :
    Function.Injective (cosetCoordinates (Q := Q) b) := by
  intro f g he
  funext i
  apply b.repr.injective
  ext j
  exact congrFun he (i,j)

theorem block_representation_action [DecidableEq X] (b : Module.Basis X ℂ W)
    (π : G →* Q) (σ : Representation ℂ G W) (g : G) (f : Q → W) :
    quotientBlock (π g) (LinearMap.toMatrix b b (σ g)) *ᵥ cosetCoordinates b f =
      cosetCoordinates b (quotientRepresentation π σ g f) := by
  funext j
  rw [show j=(j.1,j.2) from rfl,quotient_block_vector]
  exact congrFun (LinearMap.toMatrix_mulVec_repr b b (σ g) (f ((π g)⁻¹*j.1))) j.2

theorem block_sum_action [DecidableEq X] (b : Module.Basis X ℂ W) (π : G →* Q)
    (σ : Representation ℂ G W) (s : Finset G) (w : G → ℂ) (f : Q → W) :
    (∑ g ∈ s,w g • quotientBlock (π g) (LinearMap.toMatrix b b (σ g))) *ᵥ cosetCoordinates b f =
      cosetCoordinates b ((∑ g ∈ s,w g • quotientRepresentation π σ g) f) := by
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,block_representation_action,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]

theorem block_eigen_trace_bound [DecidableEq Q] [DecidableEq X] [FiniteDimensional ℂ W]
    (b : Module.Basis X ℂ W) (π : G →* Q) (σ : Representation ℂ G W) (s : Finset G) (w : G → ℂ)
    (A : Matrix (Q × X) (Q × X) ℂ) (hA : A.PosSemidef)
    (ha : A=∑ g ∈ s,w g • quotientBlock (π g) (LinearMap.toMatrix b b (σ g))) (μ : ℝ) (hμ : 0≤μ) (n : ℕ) :
    (Module.finrank ℂ (Module.End.eigenspace (∑ g ∈ s,w g • quotientRepresentation π σ g) (μ:ℂ)):ℝ)*μ^n ≤ ‖(A^n).trace‖ := by
  let E := Module.End.eigenspace (∑ g ∈ s,w g • quotientRepresentation π σ g) (μ:ℂ)
  let J := (cosetCoordinates (Q := Q) b).comp E.subtype
  apply psd_trace_eigen_lower hA μ n hμ J ((coset_coordinates_injective b).comp E.injective_subtype)
  intro f
  change A *ᵥ cosetCoordinates b f.val = (μ:ℂ) • cosetCoordinates b f.val
  rw [ha,block_sum_action,Module.End.mem_eigenspace_iff.mp f.property,map_smul]

end BlomerPascadiResearch

end
