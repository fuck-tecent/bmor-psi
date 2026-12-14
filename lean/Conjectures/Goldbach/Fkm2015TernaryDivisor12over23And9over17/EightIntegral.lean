import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightTransform
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightConstants
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightScales
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.EightReduction

/-!
## Integral form of the two-term expansion

The terms divided by the second scale are integral. The scaled derivative
has coefficient 1/(ud) of norm less than one. All remaining coefficients
are multiples of d or 1/(ud), as the two normalized coordinates are units.
-/
noncomputable section
namespace Dwork.FKM.Reduction
open Matrix

private lemma integral_scaled {F K O k : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing O] [CommRing k] (D : Derivation F K K) (ι : O →+* K) (ρ : O →+* k)
    (D₀ : O → O) (hD : ∀ x, ι (D₀ x) = D (ι x)) (t l d v : O) (u : K)
    (ht : IsUnit t) (hl : IsUnit l) (hv : ι v = (u*ι d)⁻¹) (hd : ρ d = 0)
    (hv' : ρ v = 0) (y : Fin 8 → O) :
    ∃ z : Fin 8 → O, ρ ∘ z = 0 ∧
      scaled D (ι t) (ι l) (ι d) u (ι ∘ y) =
        ι ∘ ((first t l + d • next t l) *ᵥ y + d • z) := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (hl.mul (ht.pow 5))
  have hw' : ι w = (ι l*ι t^5)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← map_pow, ← map_mul, ← map_mul, hw, map_one]
  have hmap : (first t l + d • next t l).map ι =
      first (ι t) (ι l) + ι d • next (ι t) (ι l) := by
    rw [← map_first ι t l, ← map_next ι t l]
    ext i j
    simp
  refine ⟨residual t l d v w y + v • (D₀ ∘ y), ?_, ?_⟩
  · have hs : ρ ∘ residual t l d v w y = 0 := by
      rw [map_residual, hd, hv', residual_zero]
    funext i
    have h₁ := congrFun hs i
    simp only [Function.comp_apply, Pi.zero_apply] at h₁
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
      map_mul, h₁, hv', zero_mul, add_zero, Pi.zero_apply]
  · funext i
    have h₂ := congrFun (map_residual ι t l d v w y) i
    simp only [Function.comp_apply, hv, hw'] at h₂
    simp only [scaled, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      map_add, map_mul, RingHom.map_mulVec, hmap, h₂, hv, hD]

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

private lemma stable_scaled (G : Matrix (Fin 8) (Fin 8) (TateDisk p r))
    {t l d u : FractionRing (TateDisk p r)}
    (ht : t ≠ 0) (hl : l ≠ 0) (hd : d ≠ 0) (hu : u ≠ 0)
    (htD : fractionRingDeriv (tateDiskDeriv p r) t = t)
    (hlD : fractionRingDeriv (tateDiskDeriv p r) l = 0)
    (hdD : fractionRingDeriv (tateDiskDeriv p r) d = 0)
    (huD : fractionRingDeriv (tateDiskDeriv p r) u = 0)
    (hG : G.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) =
      G8 (u^2*t^5) (u^2*d^3*t^3) l) :
    let e := transform ht hl hd hu
    ∀ W, Stable G W → ∀ y ∈ W.map e.symm.toLinearMap,
      scaled (fractionRingDeriv (tateDiskDeriv p r)) t l d u y ∈ W.map e.symm.toLinearMap := by
  intro e W hw y hy
  have hy' : e y ∈ W := by
    obtain ⟨x,hx,rfl⟩ := hy
    simpa using hx
  refine ⟨e (scaled _ _ _ _ _ y), ?_, e.symm_apply_apply _⟩
  rw [show e (scaled _ _ _ _ _ y) = _ from
    transform_scaled (fractionRingDeriv (tateDiskDeriv p r)) ht hl hd hu htD hlD hdD huD y, ← hG]
  exact W.smul_mem _ (hw _ hy')

open Birch

set_option maxHeartbeats 1500000 in
theorem separated_G8 (hp : 101 < p) {a b l : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hl : ‖l‖ = 1) (hl' : ‖1-l‖ = 1) :
    Separated (G8 ((dworkGamma p ^ 2 * a) • (TateDisk.T (p:=p) (r:=rb p) ^ 5))
      ((dworkGamma p ^ 2 * b) • TateDisk.T ^ 3) (algebraMap ℂ_[p] _ l)) := by
  obtain ⟨γ,u,d,hγ,hu,hu',hd,_,hx,hy⟩ := exists_scales hp ha hb
  have hu₀ := norm_pos_iff.mp (zero_lt_one.trans hu)
  have hud := norm_pos_iff.mp (zero_lt_one.trans hu')
  have hd₀ := right_ne_zero_of_mul hud
  have hv : ‖(u*d)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hu'
  obtain ⟨t,L,z,c,ht',hL',hz',ht,hL,hc,hc',hz,hz0,htu,hLu⟩ :=
    disk_constants hγ hd hd₀ hl hl'
  obtain ⟨_,_,v,_,_,_,hv',_,_,_,_,_,hv₀,_⟩ :=
    disk_constants hγ hv (inv_ne_zero hud) hl hl'
  let K := FractionRing (TateDisk p (rb p))
  let ι := (tateFracValSubring p (rb p)).subtype
  let U := algebraMap ℂ_[p] K u
  let D := fractionRingDeriv (tateDiskDeriv p (rb p))
  let D₀ (x : tateFracValSubring p (rb p)) : tateFracValSubring p (rb p) :=
    ⟨D (ι x), fractionRingDeriv_tateFracValSubring_mem x⟩
  have ht₀ : ι t ≠ 0 := (htu.map ι).ne_zero
  have hL₀ : ι L ≠ 0 := (hLu.map ι).ne_zero
  have hz₀ : ι z ≠ 0 := (map_ne_zero_iff _ (tateFracValSubring p (rb p)).subtype_injective).mpr hz
  have hU : U ≠ 0 := (map_ne_zero_iff _ (algebraMap ℂ_[p] K).injective).mpr hu₀
  have htD : D (ι t) = ι t := by
    unfold ι D
    rw [ht', fractionRingDeriv_algebraMap, tateDiskDeriv_apply, map_smul, TateDisk.D_T]
  have hLD : D (ι L) = 0 := by unfold ι; rw [hL', Derivation.map_algebraMap]
  have hzD : D (ι z) = 0 := by unfold ι; rw [hz', Derivation.map_algebraMap]
  have hUD : D U = 0 := Derivation.map_algebraMap _ _
  have hvK : ι v = (U*ι z)⁻¹ := by
    unfold ι U K
    rw [hv',hz', map_inv₀,map_mul]
  rw [hx,hy]
  apply separated hp _ γ hγ t L z c ht hL hc hc' hz hz0 (transform ht₀ hL₀ hz₀ hU).symm
    (scaled D (ι t) (ι L) (ι z) U)
  · apply stable_scaled _ ht₀ hL₀ hz₀ hU htD hLD hzD hUD
    unfold ι U K
    rw [map_G8, ht', hL', hz', Algebra.smul_def, Algebra.smul_def (u^2*d^3)]
    simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  · exact integral_scaled D ι (redFrac γ hγ) D₀ (fun _ => rfl) t L z v U htu hLu hvK hz0 hv₀

end Dwork.FKM.Reduction
