import Conjectures.Goldbach.FctCube10.Zero
import Conjectures.Goldbach.FctCube10.CleanLocalTranslate

open NumberField Polynomial IsDedekindDomain
namespace FctCube10.PureCubic.Five.ZeroSeed.Model
noncomputable section

def bad : Set (HeightOneSpectrum ℤ) :=
  {v | (2:ℤ) ∈ v.asIdeal ∨ (3:ℤ) ∈ v.asIdeal ∨ (5:ℤ) ∈ v.asIdeal}

namespace Pure

private theorem root_rel :
    γ^5-180000*γ^3+48600000*γ^2-4860000000*γ+170100000000 = 0 := by
  simpa only [g,map_sub,map_add,map_mul,map_pow,map_ofNat,aeval_X] using root_g

private def c1 : L := 5*γ^4 - 540000*γ^2 + 97200000*γ - 4860000000
private def c2 : L := 10*γ^3 - 540000*γ + 48600000
private def c3 : L := 10*γ^2 - 180000
private def c4 : L := 5*γ
private def γZ : 𝓞 K := -30*A*(2*A^3 + 3*A^2 + 4*A + 4)

private theorem γZ_spec : algebraMap (𝓞 K) K γZ = γ := by
  simp only [γZ,map_mul,map_add,map_pow,map_neg,map_ofNat]
  rfl

set_option maxHeartbeats 900000 in
private theorem shift_g : ((g ℚ).map (algebraMap ℚ L)).comp (X + C γ) =
    Cube10Local.Quint c1 c2 c3 c4 1 := by
  have h := congrArg C root_rel
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_zero] at h
  rw [← Cube10Local.shift_apply]
  unfold g Cube10Local.Quint Cube10Local.Shape c1 c2 c3 c4
  have hx : Cube10Local.shift (algebraMap ℚ L) γ X = X+C γ := by
    rw [Cube10Local.shift_apply,Polynomial.map_X,X_comp]
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,hx]
  linear_combination h

private theorem bound_int (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    v.valuation K (algebraMap (𝓞 K) K x) ≤ 1 :=
  (v.valuation_of_algebraMap x).trans_le (v.intValuation_le_one x)

private theorem bound_lift (v : HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) {y:K}
    (h : algebraMap (𝓞 K) K x = y) : v.valuation K y ≤ 1 := h ▸ bound_int v x

set_option maxHeartbeats 1400000 in
private theorem good_shift (v : HeightOneSpectrum (𝓞 K)) (hv : v.under ℤ ∉ bad) :
    Cube10Local.Good (v.valuation K) c1 c2 c3 c4 1 := by
  let B : L := -221*γ^4-23175*γ^3+37350000*γ^2-6823912500*γ+358425000000
  have hB : v.valuation K B ≤ 1 := by
    apply bound_lift v (-221*γZ^4-23175*γZ^3+37350000*γZ^2-6823912500*γZ+358425000000)
    simp only [B,map_sub,map_add,map_mul,map_neg,map_ofNat,map_pow,γZ_spec]
  have hc : v.valuation K c1 ≤ 1 := by
    apply bound_lift v (5*γZ^4-540000*γZ^2+97200000*γZ-4860000000)
    simp only [c1,map_sub,map_add,map_mul,map_neg,map_ofNat,map_pow,γZ_spec]
  have he : B*c1 = 2^10*3^8*5^13 := by
    unfold B c1
    linear_combination -(1105*γ^3+115875*γ^2-107190000*γ+10240762500)*root_rel
  have hu (p:ℤ) (hp : p ∉ (v.under ℤ).asIdeal) : v.valuation K (p:K)=1 := by
    have e : v.valuation K (algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) p))=1 :=
      (v.valuation_of_algebraMap _).trans (v.intValuation_eq_one_iff.mpr hp)
    simpa using e
  have h2 : v.valuation K 2 = 1 := by simpa using hu 2 (fun h => hv (.inl h))
  have h3 : v.valuation K 3 = 1 := by simpa using hu 3 (fun h => hv (.inr (.inl h)))
  have h5 : v.valuation K 5 = 1 := by simpa using hu 5 (fun h => hv (.inr (.inr h)))
  refine ⟨le_antisymm hc ?_,?_,?_,?_,map_one _⟩
  · have e := congrArg (v.valuation K) he
    simp only [map_mul,map_pow,h2,h3,h5,one_pow,one_mul] at e
    exact (e.symm.le).trans (mul_le_of_le_one_left zero_le hB)
  · apply bound_lift v (10*γZ^3 - 540000*γZ + 48600000)
    simp only [c2,map_sub,map_add,map_mul,map_pow,map_ofNat,γZ_spec]
  · apply bound_lift v (10*γZ^2 - 180000)
    simp only [c3,map_sub,map_mul,map_pow,map_ofNat,γZ_spec]
  · apply bound_lift v (5*γZ)
    simp only [c4,map_mul,map_ofNat,γZ_spec]

theorem outside_point (v : HeightOneSpectrum (𝓞 K)) (hv : v.under ℤ ∉ bad) :
    Cube10Local.squareValue (v.valuation K) (300-γ) := by
  simpa only [map_ofNat] using Cube10Local.linear_shift (v.valuation K) (algebraMap ℚ L)
    γ (good_shift v hv) shift_g Local.pointP

theorem outside_quad {b c : ℚ} {B : ℚ[X]} (h : Cube10Local.Quad b c ∣ B^2 - g ℚ)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v.under ℤ ∉ bad) :
    Cube10Local.squareValue (v.valuation K) (aeval γ (Cube10Local.Quad b c)) := by
  simp only [Cube10Local.Quad,map_add,map_pow,map_mul,aeval_X,aeval_C]
  exact Cube10Local.quadratic_shift (v.valuation K) (algebraMap ℚ L) γ (good_shift v hv) shift_g h

end Pure
end
end FctCube10.PureCubic.Five.ZeroSeed.Model
