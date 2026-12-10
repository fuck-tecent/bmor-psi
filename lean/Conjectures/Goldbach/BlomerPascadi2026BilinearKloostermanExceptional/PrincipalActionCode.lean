import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrimitiveOrbitDimension
import Mathlib.RepresentationTheory.Subrepresentation
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.QuotientBlockTrace
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.PrincipalMatrixGeometry

section

open scoped BigOperators Classical MatrixGroups

namespace BlomerPascadiResearch

variable {G W : Type*} [Group G] [AddCommGroup W] [Module ℂ W]

def orbitSubrepresentation (ρ : Representation ℂ G W) (v : W) : Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ (Set.range fun g : G => ρ g v)
  apply_mem_toSubmodule g := by
    let S := Submodule.span ℂ (Set.range fun k : G => ρ k v)
    change S ≤ S.comap (ρ g)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change ρ g (ρ k v) ∈ S
    have he : ρ g (ρ k v)=ρ (g*k) v := by simp [mul_apply_eq_comp]
    exact he ▸ Submodule.subset_span ⟨g*k,rfl⟩

def orbitGenerator (ρ : Representation ℂ G W) (v : W) : (orbitSubrepresentation ρ v).toSubmodule :=
  ⟨v,Submodule.subset_span ⟨1,by simp⟩⟩

theorem generator_cyclic (ρ : Representation ℂ G W) (v : W) :
    Submodule.span ℂ (Set.range fun g : G => (orbitSubrepresentation ρ v).toRepresentation g (orbitGenerator ρ v))=⊤ := by
  let U := (orbitSubrepresentation ρ v).toSubmodule
  apply Submodule.map_injective_of_injective (f := U.subtype) U.injective_subtype
  rw [Submodule.map_span,← Set.range_comp,Submodule.map_top,Submodule.range_subtype]
  rfl

theorem orbit_generator_eigen (ρ : Representation ℂ G W) (v : W) (s : Finset G) (a : G → ℂ) (μ : ℂ)
    (he : (∑ g ∈ s,a g • ρ g) v=μ • v) :
    (∑ g ∈ s,a g • (orbitSubrepresentation ρ v).toRepresentation g) (orbitGenerator ρ v) =
      μ • orbitGenerator ρ v := by
  apply Subtype.ext
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  change (∑ g ∈ s,a g • (ρ g v)) = μ • v
  simpa only [LinearMap.sum_apply,LinearMap.smul_apply] using he

def orbitInclusion {Q : Type*} [Group Q] (π : G →* Q) (ρ : Representation ℂ G W) (v : W) :
    KernelIntertwiner π (orbitSubrepresentation ρ v).toRepresentation ρ where
  toLinearMap := (orbitSubrepresentation ρ v).toSubmodule.subtype
  isIntertwining' := fun _ => rfl

theorem primitive_orbit_dimension {c : ℕ} [NeZero c] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ SL(2,ZMod c) W) (v : W) {m : ZMod c} (hm : IsUnit m)
    (l : Module.Dual ℂ W) (hl : l v≠0)
    (hχ : ∀ a : ZMod c, ∀ w : W, l (ρ (ringTranslation a) w) = ZMod.stdAddChar (m*a)*l w) :
    c ≤ Module.finrank ℂ (orbitSubrepresentation ρ v).toSubmodule * (4*c.divisors.card^2) := by
  let U := orbitSubrepresentation ρ v
  let l' := l.comp U.toSubmodule.subtype
  have hl' : l'≠0 := by
    intro he
    exact hl (congrArg (fun f : Module.Dual ℂ U.toSubmodule => f (orbitGenerator ρ v)) he)
  exact primitive_functional_dimension U.toRepresentation hm hl' (fun a x => hχ a x.val)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups ComplexOrder
open Matrix

namespace BlomerPascadiResearch

theorem primitive_amplified_trace {c B : ℕ} [NeZero c]
    {Q X W : Type*} [Group Q] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (π : SL(2,ZMod c) →* Q) [Fintype π.ker] (r : Q → SL(2,ZMod c)) (hr : ∀ i,π (r i)=i)
    (σ : Representation ℂ SL(2,ZMod c) W) (hσ : ∀ g w, ‖σ g w‖=‖w‖)
    (b : Module.Basis X ℂ W) (hB : (flatCoefficients (fun g : π.ker => LinearMap.toMatrix b b (σ g.val))).rank ≤ B)
    (s : Finset SL(2,ZMod c)) (a : SL(2,ZMod c) → ℂ) (v : W) (μ : ℝ) (hμ : 0≤μ)
    (hv : (∑ g ∈ s,a g • σ g) v=(μ:ℂ) • v)
    {m : ZMod c} (hm : IsUnit m) (l : Module.Dual ℂ W) (hl : l v≠0)
    (hχ : ∀ t : ZMod c, ∀ w : W, l (σ (ringTranslation t) w) = ZMod.stdAddChar (m*t)*l w)
    (A : Matrix (Q × X) (Q × X) ℂ) (hA : A.PosSemidef)
    (ha : A=∑ g ∈ s,a g • quotientBlock (π g) (LinearMap.toMatrix b b (σ g))) (n : ℕ) :
    (c:ℝ)^2*μ^n ≤ (4*(c.divisors.card:ℝ)^2)^2*(B:ℝ)*‖(A^n).trace‖ := by
  classical
  let U := orbitSubrepresentation σ v
  let V := U.toRepresentation
  let L := orbitInclusion π σ v
  let E := Module.End.eigenspace (∑ g ∈ s,a g • quotientRepresentation π σ g) (μ:ℂ)
  have hu := primitive_orbit_dimension σ v hm l hl hχ
  have hV (g : SL(2,ZMod c)) (x : U.toSubmodule) : ‖V g x‖=‖x‖ := hσ g x.val
  have hm' := spectral_rank_multiplicity π r hr V σ hV b L U.toSubmodule.injective_subtype s a (orbitGenerator σ v)
    (μ:ℂ) (generator_cyclic σ v) (orbit_generator_eigen σ v s a _ hv)
  have hm'' : (Module.finrank ℂ U.toSubmodule)^2 ≤ B*Module.finrank ℂ E :=
    hm'.trans (Nat.mul_le_mul_right _ hB)
  have hfirst : (c:ℝ) ≤ (Module.finrank ℂ U.toSubmodule:ℝ)*(4*(c.divisors.card:ℝ)^2) := by exact_mod_cast hu
  have hsecond : (Module.finrank ℂ U.toSubmodule:ℝ)^2 ≤ (B:ℝ)*(Module.finrank ℂ E:ℝ) := by exact_mod_cast hm''
  have hlast := block_eigen_trace_bound b π σ s a A hA ha μ hμ n
  calc
    _ ≤ ((Module.finrank ℂ U.toSubmodule:ℝ)*(4*(c.divisors.card:ℝ)^2))^2*μ^n := by gcongr
    _ = (4*(c.divisors.card:ℝ)^2)^2*((Module.finrank ℂ U.toSubmodule:ℝ)^2*μ^n) := by ring
    _ ≤ (4*(c.divisors.card:ℝ)^2)^2*((B*(Module.finrank ℂ E:ℝ))*μ^n) := by gcongr
    _ = ((4*(c.divisors.card:ℝ)^2)^2*B)*((Module.finrank ℂ E:ℝ)*μ^n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlast (by positivity)

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

noncomputable def tangentMatrix {e d : ℕ} (g : (principalReduction e d).ker) : Matrix (Fin 2) (Fin 2) (ZMod e) :=
  fun i j => smallReduction e d (principalMatrix e d g i j)

noncomputable def tangentCoordinate {e d : ℕ} (g : (principalReduction e d).ker) (u : SL(2,ZMod e)) :=
  tangentDet (tangentMatrix g) (u.val 0 0) (u.val 1 0)

noncomputable def smallLineImage {e d : ℕ} (x : RingLine (ZMod (e*d))) : RingLine (ZMod e) :=
  QuotientGroup.mk (SpecialLinearGroup.map (smallReduction e d) x.out)

theorem tangent_motion_equal {e d : ℕ} [NeZero d] (hed : e ∣ d) (g h : (principalReduction e d).ker)
    (u : SL(2,ZMod (e*d))) :
    (QuotientGroup.mk (g.val*u) : RingLine (ZMod (e*d))) = QuotientGroup.mk (h.val*u) ↔
      tangentCoordinate g (SpecialLinearGroup.map (smallReduction e d) u) =
      tangentCoordinate h (SpecialLinearGroup.map (smallReduction e d) u) := by
  let R := ZMod (e*d)
  let π := smallReduction e d
  let a := u.val 0 0
  let b := u.val 1 0
  let D := (d:ZMod (e*d))
  let G := principalMatrix e d g
  let J := principalMatrix e d h
  have hnil : D^2=0 := by
    change (d:ZMod (e*d))^2=0
    rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff,pow_two]
    exact mul_dvd_mul_right hed d
  have hcol (k : (principalReduction e d).ker) (i : Fin 2) :
      (k.val*u).val i 0 = u.val i 0 + D*(principalMatrix e d k i 0*a+principalMatrix e d k i 1*b) := by
    change (k.val.val*u.val) i 0=_
    simp only [Matrix.mul_apply,Fin.sum_univ_two,principal_matrix_spec k i 0,principal_matrix_spec k i 1]
    fin_cases i <;> simp [a,b,D,Matrix.one_apply] <;> ring
  have hdet :
      -((g.val*u).val 1 0)*(h.val*u).val 0 0+(g.val*u).val 0 0*(h.val*u).val 1 0 =
        D*(tangentDet J a b - tangentDet G a b) := by
    simp only [hcol]
    change -(b+D*(G 1 0*a+G 1 1*b))*(a+D*(J 0 0*a+J 0 1*b))+
      (a+D*(G 0 0*a+G 0 1*b))*(b+D*(J 1 0*a+J 1 1*b))=_
    dsimp only [tangentDet]
    linear_combination ((G 0 0*a+G 0 1*b)*(J 1 0*a+J 1 1*b)-
      (G 1 0*a+G 1 1*b)*(J 0 0*a+J 0 1*b))*hnil
  have hmap (k : (principalReduction e d).ker) : π (tangentDet (principalMatrix e d k) a b) =
        tangentCoordinate k (SpecialLinearGroup.map π u) := by
    change π (tangentDet _ a b) = tangentDet (tangentMatrix k) (π a) (π b)
    simp only [tangentDet,tangentMatrix,π,map_sub,map_add,map_mul]
  rw [ring_line_eq,hdet]
  change (d:ZMod (e*d))*(tangentDet J a b-tangentDet G a b)=0 ↔ _
  rw [cancel_large_modulus]
  change π (tangentDet J a b-tangentDet G a b)=0 ↔ _
  rw [map_sub,sub_eq_zero,hmap,hmap,eq_comm]

theorem tangent_coordinate_on_line {e d : ℕ} (g h : (principalReduction e d).ker) (v u : SL(2,ZMod e))
    (he : (QuotientGroup.mk v : RingLine (ZMod e))=QuotientGroup.mk u) :
    tangentCoordinate g u = tangentCoordinate h u ↔ tangentCoordinate g v = tangentCoordinate h v := by
  obtain ⟨w,hw⟩ := equal_line_scaled_column v u he
  unfold tangentCoordinate
  rw [hw 0,hw 1,tangent_det_scaled,tangent_det_scaled,(w.isUnit.pow 2).mul_right_inj]

theorem principal_action_code {e d : ℕ} [NeZero d] (hed : e ∣ d) (g h : (principalReduction e d).ker)
    (x : RingLine (ZMod (e*d))) :
    g.val • x = h.val • x ↔ tangentCoordinate g (smallLineImage x).out = tangentCoordinate h (smallLineImage x).out := by
  let u := x.out
  have hx : (QuotientGroup.mk u : RingLine (ZMod (e*d)))=x := QuotientGroup.out_eq' _
  have hgr (k : (principalReduction e d).ker) : k.val • x = (QuotientGroup.mk (k.val*u) : RingLine (ZMod (e*d))) := by
    rw [← hx]; rfl
  rw [hgr,hgr,tangent_motion_equal hed]
  apply tangent_coordinate_on_line
  exact QuotientGroup.out_eq' (smallLineImage x)

end BlomerPascadiResearch

end
