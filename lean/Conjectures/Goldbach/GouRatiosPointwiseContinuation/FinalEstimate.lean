import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Growth
open scoped Topology
open Real Set Filter
open GouInductionError GouExactCharacter GouConductorProjection
namespace GouFinalEstimate
noncomputable section

theorem normalize {N:ℕ} (hN:0<N) {ω η δ K Cp Cl Cq:ℝ}
    (hraw:(N.totient:ℝ)*|coprimeConvolution N-(N:ℝ)*SS N|≤
      Real.exp 20*((N.totient:ℝ)*omission N*(2*envelope K N+omission N)+2*omission N*N)+
      Cp*(N:ℝ)^(3/2:ℝ)+Cl*(N:ℝ)^(1+2*η)+Cq*(N.divisors.card:ℝ)*(N:ℝ)^(2-ω+107*η+δ)):
    |coprimeConvolution N-(N:ℝ)*SS N|≤
      Real.exp 20*(omission N*(2*envelope K N+omission N)+2*omission N*((N:ℝ)/N.totient))+
      Cp*((N:ℝ)/N.totient)*(N:ℝ)^(1/2:ℝ)+Cl*((N:ℝ)/N.totient)*(N:ℝ)^(2*η)+
      Cq*(N.divisors.card:ℝ)*((N:ℝ)/N.totient)*(N:ℝ)^(1-ω+107*η+δ) := by
  have hx:0<(N:ℝ):=by exact_mod_cast hN
  have hφ:0<(N.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr hN
  apply (mul_le_mul_iff_right₀ hφ).mp
  refine hraw.trans_eq ?_
  rw [show (3/2:ℝ)=1+1/2 by ring,show 2-ω+107*η+δ=1+(1-ω+107*η+δ) by ring]
  rw [Real.rpow_add hx,Real.rpow_add hx,Real.rpow_add hx,Real.rpow_one]
  field_simp

theorem absorb {N:ℕ} (hN:32≤N) {ω η δ ε K Cp Cl Cq C:ℝ}
    (hω:ω≤1/2) (hη:0<η) (hη1:η≤1/16) (hηε:107*η≤ε/10)
    (hδ:0<δ) (hδε:δ=ε/10) (hCp:0<Cp) (hCl:0<Cl) (hCq:0<Cq) (hC:1≤C)
    (hD0:0≤omission N) (hD:omission N≤C*(N:ℝ)^δ)
    (hE0:0≤envelope K N) (hE:envelope K N≤C*(N:ℝ)^(1/2+δ))
    (hR:(N:ℝ)/N.totient≤C*(N:ℝ)^δ) (hT:(N.divisors.card:ℝ)≤C*(N:ℝ)^δ):
    Real.exp 20*(omission N*(2*envelope K N+omission N)+2*omission N*((N:ℝ)/N.totient))+
      Cp*((N:ℝ)/N.totient)*(N:ℝ)^(1/2:ℝ)+Cl*((N:ℝ)/N.totient)*(N:ℝ)^(2*η)+
      Cq*(N.divisors.card:ℝ)*((N:ℝ)/N.totient)*(N:ℝ)^(1-ω+107*η+δ)≤
      (5*Real.exp 20*C^2+Cp*C+Cl*C+Cq*C^2)*(N:ℝ)^(1-ω+ε) := by
  have hx:1≤(N:ℝ):=by exact_mod_cast (show 1≤N by omega)
  have hx0:0<(N:ℝ):=by linarith
  have hC0:0<C:=by linarith
  have heps:0<ε:=by linarith
  have hR0:0≤(N:ℝ)/(N.totient:ℝ):=by positivity
  have hexp (a:ℝ) (ha:a≤1-ω+ε):(N:ℝ)^a≤(N:ℝ)^(1-ω+ε):=Real.rpow_le_rpow_of_exponent_le hx ha
  have hp (a b:ℝ):(N:ℝ)^a*(N:ℝ)^b=(N:ℝ)^(a+b):=(Real.rpow_add hx0 a b).symm
  have hD':omission N≤C*(N:ℝ)^(1/2+δ):=hD.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hC0.le)
  have hDE:omission N*(2*envelope K N+omission N)≤3*C^2*(N:ℝ)^(1-ω+ε):=by
    calc
      _ ≤ (C*(N:ℝ)^δ)*(3*C*(N:ℝ)^(1/2+δ)):=mul_le_mul hD (by linarith) (by positivity) (by positivity)
      _ = 3*C^2*(N:ℝ)^(1/2+2*δ):=by rw [show (C*(N:ℝ)^δ)*(3*C*(N:ℝ)^(1/2+δ))=3*C^2*((N:ℝ)^δ*(N:ℝ)^(1/2+δ)) by ring,hp]; congr 2; ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (hexp _ (by linarith)) (by positivity)
  have hDR:2*omission N*((N:ℝ)/N.totient)≤2*C^2*(N:ℝ)^(1-ω+ε):=by
    calc
      _ ≤ 2*(C*(N:ℝ)^δ)*(C*(N:ℝ)^δ):=by gcongr
      _ = 2*C^2*(N:ℝ)^(2*δ):=by rw [show 2*(C*(N:ℝ)^δ)*(C*(N:ℝ)^δ)=2*C^2*((N:ℝ)^δ*(N:ℝ)^δ) by ring,hp]; congr 2; ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (hexp _ (by linarith)) (by positivity)
  have hprincipal:Cp*((N:ℝ)/N.totient)*(N:ℝ)^(1/2:ℝ)≤Cp*C*(N:ℝ)^(1-ω+ε):=by
    calc
      _ ≤ Cp*(C*(N:ℝ)^δ)*(N:ℝ)^(1/2:ℝ):=by gcongr
      _ = Cp*C*(N:ℝ)^(δ+1/2):=by rw [show Cp*(C*(N:ℝ)^δ)*(N:ℝ)^(1/2:ℝ)=Cp*C*((N:ℝ)^δ*(N:ℝ)^(1/2:ℝ)) by ring,hp]
      _ ≤ _:=mul_le_mul_of_nonneg_left (hexp _ (by linarith)) (by positivity)
  have hline:Cl*((N:ℝ)/N.totient)*(N:ℝ)^(2*η)≤Cl*C*(N:ℝ)^(1-ω+ε):=by
    calc
      _ ≤ Cl*(C*(N:ℝ)^δ)*(N:ℝ)^(2*η):=by gcongr
      _ = Cl*C*(N:ℝ)^(δ+2*η):=by rw [show Cl*(C*(N:ℝ)^δ)*(N:ℝ)^(2*η)=Cl*C*((N:ℝ)^δ*(N:ℝ)^(2*η)) by ring,hp]
      _ ≤ _:=mul_le_mul_of_nonneg_left (hexp _ (by linarith)) (by positivity)
  have hmain:Cq*(N.divisors.card:ℝ)*((N:ℝ)/N.totient)*(N:ℝ)^(1-ω+107*η+δ)≤Cq*C^2*(N:ℝ)^(1-ω+ε):=by
    calc
      _ ≤ Cq*(C*(N:ℝ)^δ)*(C*(N:ℝ)^δ)*(N:ℝ)^(1-ω+107*η+δ):=by gcongr
      _ = Cq*C^2*(N:ℝ)^(1-ω+107*η+3*δ):=by
        rw [show Cq*(C*(N:ℝ)^δ)*(C*(N:ℝ)^δ)*(N:ℝ)^(1-ω+107*η+δ)=Cq*C^2*(((N:ℝ)^δ*(N:ℝ)^δ)*(N:ℝ)^(1-ω+107*η+δ)) by ring,hp,hp]
        congr 2
        ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (hexp _ (by linarith)) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hDE hDR) (Real.exp_pos 20).le]

end
end GouFinalEstimate
