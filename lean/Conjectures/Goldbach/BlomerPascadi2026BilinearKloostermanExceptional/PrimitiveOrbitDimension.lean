import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.CosetIntertwiners
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.SpectralCoefficientCompression
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuotientBlockTrace
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalMatrixGeometry
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

noncomputable section

variable {G U I : Type*} [Group G] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [Fintype I] [DecidableEq I]

def representationIsometry (ρ : Representation ℂ G U) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (g : G) :
    U ≃ₗᵢ[ℂ] U where
  toLinearEquiv := LinearEquiv.ofBijective (ρ g) (ρ.apply_bijective g)
  norm_map' := hρ g

def orthonormalCoordinates (ρ : Representation ℂ G U) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (b : OrthonormalBasis I ℂ U) : G →* unitary (Matrix I I ℂ) where
  toFun g := ⟨LinearMap.toMatrix b.toBasis b.toBasis (ρ g), (representationIsometry ρ hρ g).toMatrix_mem_unitaryGroup b b⟩
  map_one' := by apply Subtype.ext; change LinearMap.toMatrix _ _ (ρ 1)=1; rw [map_one,LinearMap.toMatrix_one]
  map_mul' g h := by
    apply Subtype.ext
    change LinearMap.toMatrix _ _ (ρ (g*h)) = LinearMap.toMatrix _ _ (ρ g) * LinearMap.toMatrix _ _ (ρ h)
    rw [map_mul,LinearMap.toMatrix_mul]

theorem commutant_dimension_of_equal_characters {H V W : Type*} [Group H] [Fintype H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ H V) (σ : Representation ℂ H W) (he : ρ.character=σ.character) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) =
      Module.finrank ℂ (Representation.IntertwiningMap σ σ) := by
  have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  letI : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hn
  have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ ρ
  rw [he] at h
  exact_mod_cast h.symm.trans (Representation.card_inv_mul_sum_char_mul_char_eq_finrank σ σ)

theorem isometric_coefficient_rank [Fintype G] [DecidableEq G] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ G U) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (b : OrthonormalBasis I ℂ U) :
    (Module.finrank ℂ U)^2 ≤ (flatCoefficients (fun g => LinearMap.toMatrix b.toBasis b.toBasis (ρ g))).rank *
      Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) := by
  let η := orthonormalCoordinates ρ hρ b
  have hχ : (coefficientRepresentation η).character=ρ.character := by
    funext g
    rw [coefficient_character]
    exact (LinearMap.trace_eq_matrix_trace ℂ b.toBasis (ρ g)).symm
  have hc := commutant_dimension_bound η
  rw [commutant_dimension_of_equal_characters _ _ hχ, ← Module.finrank_eq_card_basis b.toBasis] at hc
  exact hc

end
end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix

namespace BlomerPascadiResearch

theorem subrepresentation_coefficient_rank {G U W I X : Type*} [Group G] [Fintype G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (a : Module.Basis I ℂ U) (b : Module.Basis X ℂ W)
    (J : Representation.IntertwiningMap ρ σ) (hj : Function.Injective J) :
    (flatCoefficients (fun g => LinearMap.toMatrix a a (ρ g))).rank ≤
      (flatCoefficients (fun g => LinearMap.toMatrix b b (σ g))).rank := by
  obtain ⟨p,hp⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hmap (g : G) : ρ g = p.comp ((σ g).comp J.toLinearMap) := by
    rw [← J.isIntertwining' g,← LinearMap.comp_assoc,hp,LinearMap.id_comp]
  have he (g : G) : LinearMap.toMatrix a a (ρ g) =
      LinearMap.toMatrix b a p * (LinearMap.toMatrix b b (σ g) * LinearMap.toMatrix a b J.toLinearMap) := by
    rw [hmap g,LinearMap.toMatrix_comp a b a,LinearMap.toMatrix_comp a b b]
  simp_rw [he]
  exact flat_compression_rank _ _ _

theorem endomorphism_dimension_le_intertwiners {G U W : Type*} [Group G]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (J : Representation.IntertwiningMap ρ σ) (hj : Function.Injective J) :
    Module.finrank ℂ (Representation.IntertwiningMap ρ ρ) ≤
      Module.finrank ℂ (Representation.IntertwiningMap ρ σ) := by
  let L := Representation.IntertwiningMap.llcomp ρ ρ σ J
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  intro A B hAB
  ext v
  apply hj
  exact congrArg (fun f : Representation.IntertwiningMap ρ σ => f v) hAB

theorem spectral_rank_multiplicity {G Q U W X : Type*} [Group G] [Group Q]
    [Fintype Q] [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Fintype X] [DecidableEq X]
    (π : G →* Q) [Fintype π.ker] (r : Q → G) (hr : ∀ i, π (r i)=i)
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (hρ : ∀ g u, ‖ρ g u‖ = ‖u‖)
    (b : Module.Basis X ℂ W) (J : KernelIntertwiner π ρ σ) (hj : Function.Injective J)
    (s : Finset G) (w : G → ℂ) (v : U) (μ : ℂ)
    (hv : Submodule.span ℂ (Set.range (fun g : G => ρ g v))=⊤)
    (he : (∑ g ∈ s,w g • ρ g) v=μ • v) :
    (Module.finrank ℂ U)^2 ≤ (flatCoefficients (fun g : π.ker => LinearMap.toMatrix b b (σ g.val))).rank *
      Module.finrank ℂ (Module.End.eigenspace (∑ g ∈ s,w g • quotientRepresentation π σ g) μ) := by
  classical
  let a := stdOrthonormalBasis ℂ U
  let R := ρ.comp π.ker.subtype
  let S := σ.comp π.ker.subtype
  have h0 := isometric_coefficient_rank R (fun g => hρ g.val) a
  have h1 := subrepresentation_coefficient_rank R S a.toBasis b J hj
  have h2 := endomorphism_dimension_le_intertwiners R S J hj
  have h3 := quotient_eigen_multiplicity π r hr ρ σ s w v μ hv he
  exact h0.trans (Nat.mul_le_mul h1 (h2.trans h3))

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable def unitSquareImage (c : ℕ) [NeZero c] : Finset (ZMod c) :=
  Finset.univ.image (fun u : (ZMod c)ˣ => (u : ZMod c)^2)

theorem unit_square_image_size (c : ℕ) [NeZero c] :
    c.totient ≤ (unitSquareImage c).card*(4*c.divisors.card) := by
  classical
  let f (u : (ZMod c)ˣ) := (u : ZMod c)^2
  have hf (s : ZMod c) (hs : s ∈ unitSquareImage c) :
      (Finset.univ.filter (fun u : (ZMod c)ˣ => f u = s)).card ≤ 4*c.divisors.card := by
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hs
    let t := Finset.univ.filter (fun x : ZMod c => x^2=(1:ZMod c))
    have hle : (Finset.univ.filter (fun u : (ZMod c)ˣ => f u = s)).card ≤ t.card := by
      apply Finset.card_le_card_of_injOn (fun u : (ZMod c)ˣ => (↑(u*v⁻¹) : ZMod c))
      · intro u hu
        have he : (u : ZMod c)^2 = (v : ZMod c)^2 := (Finset.mem_filter.mp hu).2.trans hv.symm
        apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change ((u:ZMod c)*(↑v⁻¹:ZMod c))^2=1
        rw [mul_pow,he,← mul_pow]
        simp
      · intro a _ b _ he
        exact mul_right_cancel (Units.ext he : a*v⁻¹=b*v⁻¹)
    exact hle.trans (by simpa [t,Nat.mul_comm] using fixed_square_roots_count c 1 (by decide))
  calc
    c.totient = (Finset.univ : Finset (ZMod c)ˣ).card := by simp [ZMod.card_units_eq_totient]
    _ = ∑ s ∈ unitSquareImage c, (Finset.univ.filter (fun u : (ZMod c)ˣ => f u=s)).card :=
      Finset.card_eq_sum_card_image f Finset.univ
    _ ≤ ∑ _s ∈ unitSquareImage c, 4*c.divisors.card := Finset.sum_le_sum hf
    _ = _ := by simp

theorem unit_square_eigen_dimension {c : ℕ} [NeZero c] {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (T : Module.End ℂ U) {m : ZMod c} (hm : IsUnit m)
    (h : ∀ z ∈ unitSquareImage c, T.HasEigenvalue (ZMod.stdAddChar (m*z))) :
    c ≤ Module.finrank ℂ U * (4*c.divisors.card^2) := by
  classical
  let S := unitSquareImage c
  let μ (s : S) := ZMod.stdAddChar (m*s.val)
  have hi : Function.Injective μ := fun a b he => Subtype.ext (hm.mul_left_cancel (ZMod.injective_stdAddChar he))
  choose w hw using fun s : S => (h s s.property).exists_hasEigenvector
  have hdim : S.card ≤ Module.finrank ℂ U := by
    simpa only [Fintype.card_coe] using (T.eigenvectors_linearIndependent' μ hi w hw).fintype_card_le_finrank
  calc
    c ≤ c.divisors.card*c.totient := totient_divisor_cover c (Nat.pos_of_ne_zero (NeZero.ne c))
    _ ≤ c.divisors.card*(S.card*(4*c.divisors.card)) := Nat.mul_le_mul_left _ (unit_square_image_size c)
    _ ≤ c.divisors.card*(Module.finrank ℂ U*(4*c.divisors.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdim)
    _ = _ := by ring

def ringDilation {R : Type*} [CommRing R] (u : Rˣ) : SL(2,R) :=
  ⟨!![↑u⁻¹,0;0,↑u],by simp [Matrix.det_fin_two_of]⟩

theorem translation_dilation {R : Type*} [CommRing R] (u : Rˣ) :
    ringTranslation (1:R)*ringDilation u = ringDilation u*ringTranslation ((u:R)^2) := by
  apply Subtype.ext
  change !![1,1;0,1] * !![(↑u⁻¹:R),0;0,↑u] = !![(↑u⁻¹:R),0;0,↑u] * !![1,(↑u:R)^2;0,1]
  simp [pow_two,← mul_assoc]

theorem primitive_translation_dimension {c : ℕ} [NeZero c] {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ SL(2,ZMod c) U)
    {m : ZMod c} (hm : IsUnit m) {v : U} (hv : v ≠ 0)
    (hχ : ∀ a : ZMod c, ρ (ringTranslation a) v = ZMod.stdAddChar (m*a) • v) :
    c ≤ Module.finrank ℂ U * (4*c.divisors.card^2) := by
  apply unit_square_eigen_dimension (ρ (ringTranslation 1)) hm
  intro z hz
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hz
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := ρ (ringDilation u) v)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    calc
      _ = ρ (ringTranslation 1 * ringDilation u) v := by simp [mul_apply_eq_comp]
      _ = _ := by rw [translation_dilation,map_mul]; simp only [mul_apply_eq_comp,hχ,map_smul]
  · intro he
    have hzero := congrArg (ρ (ringDilation u)⁻¹) he
    have hrestore : ρ (ringDilation u)⁻¹ (ρ (ringDilation u) v) = v := by
      change (ρ (ringDilation u)⁻¹ * ρ (ringDilation u)) v = v
      rw [← map_mul,inv_mul_cancel,map_one]; rfl
    exact hv (hrestore.symm.trans (hzero.trans (map_zero _)))

theorem primitive_functional_dimension {c : ℕ} [NeZero c] {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ SL(2,ZMod c) U)
    {m : ZMod c} (hm : IsUnit m) {l : Module.Dual ℂ U} (hl : l ≠ 0)
    (hχ : ∀ a : ZMod c, ∀ w : U, l (ρ (ringTranslation a) w) = ZMod.stdAddChar (m*a)*l w) :
    c ≤ Module.finrank ℂ U * (4*c.divisors.card^2) := by
  have hh := primitive_translation_dimension ρ.dual (m := -m) hm.neg hl (fun a => by
    apply LinearMap.ext
    intro w
    change l (ρ (ringTranslation a)⁻¹ w) = ZMod.stdAddChar (-m*a)*l w
    rw [ring_translation_neg,hχ,mul_neg,neg_mul])
  simpa only [Subspace.dual_finrank_eq] using hh

end BlomerPascadiResearch

end
