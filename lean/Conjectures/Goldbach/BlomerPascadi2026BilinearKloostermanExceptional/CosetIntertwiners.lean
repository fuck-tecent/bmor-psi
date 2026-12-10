import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.HermitianTraceRank
import Mathlib.RepresentationTheory.Character

section

open scoped BigOperators Classical ComplexConjugate
open Matrix

namespace BlomerPascadiResearch

noncomputable def coefficientColumns {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) : Matrix (X × X) G ℂ := fun ij g => (ρ g).val ij.1 ij.2

theorem coefficient_gram_entry {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) (g h : G) :
    ((coefficientColumns ρ).conjTranspose*(coefficientColumns ρ)) g h = (ρ (g⁻¹*h)).val.trace := by
  have hinv : (ρ (g⁻¹)).val = (ρ g).val.conjTranspose := by
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
    rfl
  rw [map_mul,Submonoid.coe_mul,hinv]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,coefficientColumns,Matrix.trace,Matrix.diag,
    Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The matrix-coefficient span controls the squared character mass of a
unitary representation without decomposing it into irreducibles. -/
theorem character_mass_lower {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) :
    (Fintype.card G : ℝ)*(Fintype.card X : ℝ)^2 ≤
      ((coefficientColumns ρ).rank : ℝ)*∑ g : G, ‖(ρ g).val.trace‖^2 := by
  let F := coefficientColumns ρ
  let A := F.conjTranspose*F
  let C (g : G) := (ρ g).val.trace
  have hA : A.IsHermitian := isHermitian_conjTranspose_mul_self _
  have hAgh (g h : G) : A g h=C (g⁻¹*h) := coefficient_gram_entry ρ g h
  have htr : A.trace = (Fintype.card G : ℂ)*(Fintype.card X : ℂ) := by
    change (∑ g, A g g) = _
    simp only [hAgh,inv_mul_cancel,C,map_one,Submonoid.coe_one,trace_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hentry (g h : G) : A g h*A h g = ((‖C (g⁻¹*h)‖^2:ℝ):ℂ) := by
    have he := congrArg (fun M : Matrix G G ℂ => M h g) hA.eq
    change star (A g h) = A h g at he
    rw [← he,hAgh,RCLike.star_def,Complex.mul_conj',Complex.ofReal_pow]
  have hsum (g : G) : (∑ h : G, ‖C (g⁻¹*h)‖^2)=∑ u : G, ‖C u‖^2 :=
    Equiv.sum_comp (Equiv.mulLeft g⁻¹) (fun u => ‖C u‖^2)
  have htr2 : (A^2).trace = ((Fintype.card G : ℝ)*(∑ u : G, ‖C u‖^2):ℝ) := by
    rw [sq]
    simp only [Matrix.trace, Matrix.diag,Matrix.mul_apply,hentry]
    push_cast
    have hs (g : G) : (∑ h : G, (‖C (g⁻¹*h)‖:ℂ)^2) = ∑ u : G,(‖C u‖:ℂ)^2 := by exact_mod_cast hsum g
    simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hr : A.rank ≤ F.rank := Matrix.rank_mul_le_right ..
  have hsum0 : 0 ≤ ∑ u : G, ‖C u‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcG : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have he := hermitian_trace_rank_bound hA
  rw [htr,norm_mul,Complex.norm_natCast,Complex.norm_natCast,htr2,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hcG.le hsum0)] at he
  apply le_of_mul_le_mul_left _ hcG
  calc
    (Fintype.card G : ℝ)*((Fintype.card G : ℝ)*(Fintype.card X : ℝ)^2) =
      ((Fintype.card G : ℝ)*(Fintype.card X : ℝ))^2 := by ring
    _ ≤ _ := he
    _ ≤ (F.rank : ℝ)*((Fintype.card G : ℝ)*∑ u : G, ‖C u‖^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (mul_nonneg hcG.le hsum0)
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical ComplexConjugate
open Matrix

namespace BlomerPascadiResearch

noncomputable def coefficientRepresentation {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) : Representation ℂ G (X → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix X X ℂ ≃ₐ[ℂ] _).toMonoidHom.comp ((unitary (Matrix X X ℂ)).subtype.comp ρ)

theorem coefficient_character {G X : Type*} [Group G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) (g : G) : (coefficientRepresentation ρ).character g = (ρ g).val.trace := by
  change LinearMap.trace ℂ (X → ℂ) (ρ g).val.toLin' = _
  exact Matrix.trace_toLin'_eq _

theorem commutant_dimension_bound {G X : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype X] [DecidableEq X]
    (ρ : G →* unitary (Matrix X X ℂ)) :
    (Fintype.card X)^2 ≤ (coefficientColumns ρ).rank *
      Module.finrank ℂ (Representation.IntertwiningMap (coefficientRepresentation ρ) (coefficientRepresentation ρ)) := by
  let R := coefficientRepresentation ρ
  let P := Module.finrank ℂ (Representation.IntertwiningMap R R)
  let c (g : G) := (ρ g).val.trace
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := G)).ne'
  letI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by simpa only [← Fintype.card_eq_nat_card] using hG)
  have hi (g : G) : R.character g⁻¹=star (c g) := by
    rw [show R.character g⁻¹ = (ρ g⁻¹).val.trace from coefficient_character ρ _,map_inv,← Unitary.star_eq_inv,Unitary.coe_star]
    exact Matrix.trace_conjTranspose _
  have hh := Representation.card_inv_mul_sum_char_mul_char_eq_finrank R R
  have hp (g : G) : R.character g * R.character g⁻¹ = ((‖c g‖^2 : ℝ) : ℂ) := by
    rw [hi, show R.character g = c g from coefficient_character ρ g,RCLike.star_def,Complex.mul_conj',Complex.ofReal_pow]
  simp only [hp,← Fintype.card_eq_nat_card] at hh
  change (Fintype.card G : ℂ)⁻¹* (∑ g : G, ((‖c g‖^2 : ℝ):ℂ)) = (P : ℂ) at hh
  have hsum : (∑ g : G,‖c g‖^2) = (Fintype.card G : ℝ)*P := by
    apply Complex.ofReal_injective
    push_cast
    have hh' := congrArg ((Fintype.card G : ℂ)*·) hh
    simpa only [← mul_assoc,mul_inv_cancel₀ hG,one_mul,Complex.ofReal_pow] using hh'
  have hm := character_mass_lower ρ
  change (Fintype.card G : ℝ)*(Fintype.card X : ℝ)^2 ≤ ((coefficientColumns ρ).rank : ℝ)*∑ g : G,‖c g‖^2 at hm
  rw [hsum,← mul_assoc,mul_comm ((coefficientColumns ρ).rank : ℝ) _,mul_assoc] at hm
  have hGR : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  exact_mod_cast (le_of_mul_le_mul_left hm hGR : (Fintype.card X:ℝ)^2 ≤ ((coefficientColumns ρ).rank:ℝ)*P)

end BlomerPascadiResearch

end

section

open scoped Classical

namespace BlomerPascadiResearch

variable {G Q U W : Type*} [Group G] [Group Q] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

abbrev KernelIntertwiner (π : G →* Q) (ρ : Representation ℂ G U) (σ : Representation ℂ G W) :=
  Representation.IntertwiningMap (ρ.comp π.ker.subtype) (σ.comp π.ker.subtype)

def transportedValue (π : G →* Q) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (A : KernelIntertwiner π ρ σ) (v : U) (g : G) : W := σ g (A (ρ g⁻¹ v))

theorem transported_on_coset (π : G →* Q) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (A : KernelIntertwiner π ρ σ) (v : U) {g h : G} (he : π g=π h) :
    transportedValue π ρ σ A v g = transportedValue π ρ σ A v h := by
  let n : π.ker := ⟨h⁻¹*g,by change π (h⁻¹*g)=1; rw [map_mul,map_inv,he,inv_mul_cancel]⟩
  have hn : h*(n:G)=g := by dsimp only [n]; group
  have hA (w : U) : A (ρ ((n:G)⁻¹) w)=σ ((n:G)⁻¹) (A w) := congrArg (fun T : U →ₗ[ℂ] W => T w) (A.isIntertwining' (n⁻¹))
  calc
    _ = σ h (σ (n:G) (A (ρ ((n:G)⁻¹) (ρ h⁻¹ v)))) := by
      rw [← hn]; simp only [transportedValue,mul_inv_rev,map_mul,mul_apply_eq_comp]
    _ = _ := by rw [hA,σ.self_inv_apply]; rfl

theorem transported_action (π : G →* Q) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (A : KernelIntertwiner π ρ σ) (v : U) (g h : G) :
    transportedValue π ρ σ A (ρ h v) g = σ h (transportedValue π ρ σ A v (h⁻¹*g)) := by
  simp only [transportedValue,mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp,σ.self_inv_apply]

def quotientProbe (π : G →* Q) (r : Q → G) (ρ : Representation ℂ G U) (σ : Representation ℂ G W)
    (v : U) : KernelIntertwiner π ρ σ →ₗ[ℂ] (Q → W) where
  toFun A i := transportedValue π ρ σ A v (r i)
  map_add' A B := by ext i; simp [transportedValue]
  map_smul' c A := by ext i; simp [transportedValue]

theorem quotient_probe_action (π : G →* Q) (r : Q → G) (hr : ∀ i, π (r i)=i)
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (A : KernelIntertwiner π ρ σ) (v : U) (h : G) (i : Q) :
    quotientProbe π r ρ σ (ρ h v) A i = σ h (quotientProbe π r ρ σ v A ((π h)⁻¹*i)) := by
  rw [show quotientProbe π r ρ σ (ρ h v) A i = transportedValue π ρ σ A (ρ h v) (r i) from rfl,
    transported_action]
  apply congrArg (σ h)
  apply transported_on_coset π ρ σ A v
  simp only [map_mul,map_inv,hr]

theorem cyclic_probe_injective (π : G →* Q) (r : Q → G) (hr : ∀ i, π (r i)=i)
    (ρ : Representation ℂ G U) (σ : Representation ℂ G W) (v : U)
    (hv : Submodule.span ℂ (Set.range (fun g : G => ρ g v))=⊤) :
    Function.Injective (quotientProbe π r ρ σ v) := by
  intro A B he
  have hag (g : G) : A (ρ g v)=B (ρ g v) := by
    have hf := congrFun he (π g⁻¹)
    change transportedValue π ρ σ A v (r (π g⁻¹)) = transportedValue π ρ σ B v (r (π g⁻¹)) at hf
    rw [transported_on_coset π ρ σ A v (hr (π g⁻¹)),transported_on_coset π ρ σ B v (hr (π g⁻¹))] at hf
    change σ g⁻¹ (A (ρ (g⁻¹)⁻¹ v)) = σ g⁻¹ (B (ρ (g⁻¹)⁻¹ v)) at hf
    simpa only [inv_inv] using (σ.apply_bijective g⁻¹).injective hf
  have hle : Submodule.span ℂ (Set.range (fun g : G => ρ g v)) ≤ LinearMap.ker (A.toLinearMap-B.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change A (ρ g v)-B (ρ g v)=0
    exact sub_eq_zero.mpr (hag g)
  rw [hv] at hle
  ext w
  exact sub_eq_zero.mp (hle (Submodule.mem_top (R := ℂ) (x := w)))

end BlomerPascadiResearch

end
