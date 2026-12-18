import Conjectures.Cuts.Refutece6c10cd5119a355866d983a.KSigns

/-
Adapted from helpscott/erdos-672-lean d0ccc2c54899f5123578501929eca24dfcf9ae2e
(Next672 and Step672; parts adapt openai/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0,
and herakles-dev/erdos672-four-squares-lean 68adec55180c6103ac5511a5c91c84b25a5044f9, Apache-2.0).
SPDX-License-Identifier: Apache-2.0
Changes for Goldbach: port to v4.36.0, merge modules, use the accepted Oai14Beal modules.
-/

section

noncomputable section
namespace Next672.K6
open NumberField Module
open scoped NumberField nonZeroDivisors

variable {x : M}
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regρ (P : Place) : P.Reg ρ := P.reg L
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regθ (P : Place) : P.Reg θ := P.reg G
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regζ (P : Place) : P.Reg ζ := P.reg Z
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regε (P : Place) : P.Reg ε := P.reg E
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regf (P : Place) : P.Reg f := P.reg F
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regp (P : Place) : P.Reg p₀ := P.reg p
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regq (P : Place) : P.Reg π₁ := P.reg q
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma regr (P : Place) : P.Reg π₂ := P.reg r
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma unitf (P : Place) : P.U f := P.u_of_unit f_unit
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma unitζ (P : Place) : P.U ζ := by
  rcases (regζ P).cases with a|a
  · have h:=a.pow 3
    rw [ζ3] at h
    exact (P.u1.not_g (h.mono (by decide))).elim
  · exact a
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma unitε (P : Place) : P.U ε := by
  rcases (regε P).cases with a|a
  · have h:= a.mul_reg (show P.Reg (bar ε) from P.reg (cO E))
    rw [norm_eps] at h
    exact (P.u1.not_g h).elim
  · exact a
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem ζne : ζ≠0 := (unitζ R3).ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem εne : ε≠0 := (unitε R3).ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem fne : f≠0 := (unitf R3).ne
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem p₀ne : p₀≠0 := inc_nz primep.ne_zero
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem π₁ne : π₁≠0 := inc_nz primeq.ne_zero
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem π₂ne : π₂≠0 := inc_nz primer.ne_zero
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem normζ : ζ*bar ζ=1 := by rw [barζ];linear_combination -ζ2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem barζsq : bar ζ=ζ^2 := by rw [barζ];linear_combination -ζ2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
theorem barF : F=cO F := by apply inc_inj;simp

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ζ3c : R3.Cong 3 ζ 1 := by
  have h : R3.G (w-3) 3 := (vr.g.pow' 3 (by decide)).sub (v3.g.mono (by decide))
  rw [Place.Cong,show ζ-1=(w-3)/2 by unfold ζ;ring]
  exact h.div_u u2
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma f3v : R3.V (f-1) 4 := by
  rw [show f-1=θ^2-3 by unfold f;ring]
  exact ((vθ.pow 2).congr (show ↑(2:ℕ)*(2:ℤ)=4 by decide)).sub v3.g (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma p3v : R3.V (-p₀-1) 2 := by
  rw [show -p₀-1= -θ by unfold p₀;ring];exact vθ.neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ε3c : R3.Cong 2 ε (1+ρ) := by
  rw [Place.Cong,show ε-(1+ρ)=ζ-1+θ by unfold ε;ring]
  exact (ζ3c.g.mono (by decide)).add vθ.g
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ε3v : R3.V (ε-1) 1 := by
  rw [show ε-1=ρ+(ε-(1+ρ)) by ring]
  exact vr.add ε3c.g (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma pu3 : R3.U p₀ := by
  have h : R3.Cong 2 p₀ (-1) := by rw [Place.Cong,p₀,sub_neg_eq_add,sub_add_cancel];exact vθ.g
  exact h.unit R3.u1.neg (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma π₁3c : R3.Cong 2 π₁ (-1+ρ) := by
  rw [Place.Cong,show π₁-(-1+ρ)=ζ-1+3 by unfold π₁;ring]
  exact (ζ3c.g.mono (by decide)).add (v3.g.mono (by decide))
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma π₂3c : R3.Cong 2 π₂ (-1-ρ) := by
  rw [Place.Cong,show π₂-(-1-ρ)= -(ζ-1) by unfold π₂;ring]
  exact ζ3c.g.neg.mono (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma qu3 : R3.U π₁ := π₁3c.unit (R3.u1.neg.addG vr.g (by decide)) (by decide)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma ru3 : R3.U π₂ := by rw [←barπ₁];exact qu3.bar st3

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
def H := -(π₁^2*π₂)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma barH : bar H= -(π₂^2*π₁) := by simp [H]
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma Hu3 : R3.U H := ((qu3.pow 2).mul ru3).neg
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma H3c : R3.Cong 2 H (1-ρ) := by
  have h := (π₁3c.pow (regq _) (R3.r1.neg.add (regρ _)) 2).mul π₂3c
    ((R3.r1.neg.add (regρ _)).pow _) (regr _)
  apply h.neg.trans
  rw [Place.Cong,show -((-1+ρ)^2*(-1-ρ))-(1-ρ) =ρ^2*(ρ-1) by ring]
  exact (vr.g.pow' 2 (by decide)).mul_reg ((regρ _).sub R3.r1)
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 100000 in
lemma εH : R3.Cong 2 (ε*H) 1 := by
  apply (ε3c.mul H3c (R3.r1.add (regρ _)) Hu3.reg).trans
  rw [Place.Cong,show (1+ρ)*(1-ρ)-1= -(ρ^2) by ring]
  exact (vr.g.pow' 2 (by decide)).neg

end Next672.K6
end

end
