import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.FinalEstimate
open scoped Topology
open Real Set Filter
open GouInductionError GouExactCharacter GouConductorProjection GouNoncoprime
namespace GouConclusion
noncomputable section

theorem pointwise (hGRH:GouRatioBounds.GRH) {ω:ℝ} (hω:ω≤1/2) (hRC:GouRatiosInput.RC ω)
    {ε:ℝ} (hε:0<ε):∃C:ℝ,0<C ∧ ∀N:ℕ,32≤N → Even N →
      |convolution N-(N:ℝ)*SS N|≤C*(N:ℝ)^(1-ω+ε) := by
  obtain ⟨a,ha,ha1,hraw⟩:=GouRawAssembly.raw_bound hGRH hω hRC
  let η:ℝ:=min (a/2) (min (1/32) (ε/1070))
  have hη:0<η:=lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hηa:η<a:=(min_le_left _ _).trans_lt (by linarith)
  have hη1:η≤1/16:=(hηa.trans_le ha1).le
  have hηε:107*η≤ε/10:=by
    have hh:η≤ε/1070:=(min_le_right _ _).trans (min_le_right _ _)
    linarith
  let δ:ℝ:=ε/10
  have hδ:0<δ:=by dsimp [δ]; positivity
  obtain ⟨K,Cp,Cl,Cq,hK,hCp,hCl,hCq,hbound⟩:=hraw η hη hηa δ hδ
  obtain ⟨C,hC,hbasic⟩:=GouGrowth.basic_bounds hδ hK
  let J:ℝ:=5*Real.exp 20*C^2+Cp*C+Cl*C+Cq*C^2
  have hC0:0<C:=by linarith
  have hJ:0<J:=by dsimp [J]; positivity
  refine ⟨C+J,by positivity,?_⟩
  intro N hN he
  have hN0:0<N:=by omega
  obtain ⟨hD0,hD,hE0,hE,hbad,hR,hT⟩:=hbasic N hN
  have hcoprime:|coprimeConvolution N-(N:ℝ)*SS N|≤J*(N:ℝ)^(1-ω+ε):=
    (GouFinalEstimate.normalize hN0 (hbound N hN he)).trans
      (GouFinalEstimate.absorb hN hω hη hη1 hηε hδ rfl hCp hCl hCq hC hD0 hD hE0 hE hR hT)
  have hbad':|convolution N-coprimeConvolution N|≤C*(N:ℝ)^(1-ω+ε):=by
    obtain ⟨hnon,hb⟩:=convolution_difference N hN0
    rw [abs_of_nonneg hnon]
    exact (hb.trans hbad).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by dsimp [δ]; linarith)) hC0.le)
  calc
    _ ≤ |convolution N-coprimeConvolution N|+|coprimeConvolution N-(N:ℝ)*SS N|:=abs_sub_le _ _ _
    _ ≤ C*(N:ℝ)^(1-ω+ε)+J*(N:ℝ)^(1-ω+ε):=add_le_add hbad' hcoprime
    _ = _:=by ring

end
end GouConclusion
