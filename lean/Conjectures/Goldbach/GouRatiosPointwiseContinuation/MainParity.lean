import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.ParityError
open scoped Topology Classical
open Complex Set
open GouMainAnalytic GouParityRecovery
namespace GouMainParity
noncomputable section

theorem X_gamma (q e:ℕ) (hq:0<q) (a:ℂ) (ha:0<a.re) :
    X q e a=(q:ℂ)^(1/2-a)*gamma e (1-a)/gamma e a := by
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hG : Complex.Gamma ((a+(e:ℂ))/2)≠0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.div_ofNat_re,Complex.add_re,Complex.natCast_re]
    have he : (0:ℝ)≤e := Nat.cast_nonneg e
    linarith)
  have hp1 : (Real.pi:ℂ)^(1/2-a)≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hπ)
  have hp2 : (Real.pi:ℂ)^(-(a+(e:ℂ))/2)≠0 := Complex.cpow_ne_zero_iff.mpr (.inl hπ)
  unfold X gamma
  rw [Complex.Gammaℝ_def,Complex.Gammaℝ_def]
  rw [← Complex.ofReal_natCast,Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg q) Real.pi_pos.le]
  have hp : (Real.pi:ℂ)^(1/2-a)*(Real.pi:ℂ)^(-(1-a+(e:ℂ))/2)=
      (Real.pi:ℂ)^(-(a+(e:ℂ))/2) := by
    rw [← Complex.cpow_add _ _ hπ]
    congr 1
    ring
  field_simp
  ring_nf at hp ⊢
  rw [← hp]

theorem h_X_pair (q e:ℕ) [NeZero q] (a b:ℂ) (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    h q e a b*(X q e a*X q e b)=1 := by
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq0 : (q:ℂ)≠0 := by exact_mod_cast NeZero.ne q
  have hgam (z:ℂ) (hz:0<z.re) : gamma e z≠0 := Complex.Gammaℝ_ne_zero_of_re_pos (by
    change 0<(z+(e:ℂ)).re
    rw [Complex.add_re,Complex.natCast_re]
    have he:(0:ℝ)≤e:=Nat.cast_nonneg e
    linarith)
  have hga:=hgam a ha
  have hgb:=hgam b hb
  have hgar:=hgam (1-a) (by simp only [Complex.sub_re,Complex.one_re]; linarith)
  have hgbr:=hgam (1-b) (by simp only [Complex.sub_re,Complex.one_re]; linarith)
  rw [X_gamma q e hq a ha,X_gamma q e hq b hb]
  unfold h
  have hp : (q:ℂ)^(a+b-1)*(q:ℂ)^(1/2-a)*(q:ℂ)^(1/2-b)=1 := by
    rw [← Complex.cpow_add _ _ hq0,← Complex.cpow_add _ _ hq0]
    have he : (a+b-1+(1/2-a))+(1/2-b)=0 := by ring
    rw [he,Complex.cpow_zero]
  field_simp
  convert hp using 1 <;> ring_nf


theorem h_eq_reflected_X (q e:ℕ) [NeZero q] (a b:ℂ) (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    h q e a b=X q e (1-b)*X q e (1-a) := by
  have hx:=h_X_pair q e a b ha ha1 hb hb1
  have hq : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hxa:=X_reflect q e hq a ha ha1
  have hxb:=X_reflect q e hq b hb hb1
  have hn : X q e a*X q e b≠0 := by intro he; rw [he,mul_zero] at hx; exact zero_ne_one hx
  apply mul_right_cancel₀ hn
  rw [hx]
  calc
    (1:ℂ) = (X q e a*X q e (1-a))*(X q e b*X q e (1-b)) := by rw [hxa,hxb]; ring
    _ = _ := by ring

theorem parity_model_algebra (h0 h1 m0 m1 x0 x1 U V:ℂ)
    (hx0:h0*x0=1) (hx1:h1*x1=1) (hd:h0-h1≠0) :
    (2*((m0+m1)*V+(m0*h0+m1*h1)*U)-(h0+h1)*((m0+m1)*U+(m0*x0+m1*x1)*V))/(h0-h1)=
      (m0-m1)*U+(m0*x0-m1*x1)*V := by
  apply (div_eq_iff hd).mpr
  linear_combination -2*m0*V*hx0-2*m1*V*hx1

def signedH (q:ℕ) [NeZero q] (a b:ℂ) : ℂ :=
  (Me q 0:ℂ)*X q 0 a*X q 0 b-(Me q 1:ℂ)*X q 1 a*X q 1 b

def parityMain (q:ℕ) [NeZero q] (a b s t:ℂ) : ℂ :=
  ((Me q 0:ℂ)-(Me q 1:ℂ))*Z q (a+b)*B q a b s t+
    signedH q a b*Z q (2-a-b)*B q (1-b) (1-a) s t

theorem reflected_H (q:ℕ) [NeZero q] (a b:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1) :
    H q (1-b) (1-a)=(Me q 0:ℂ)*h q 0 a b+(Me q 1:ℂ)*h q 1 a b := by
  rw [h_eq_reflected_X q 0 a b ha ha1 hb hb1,h_eq_reflected_X q 1 a b ha ha1 hb hb1]
  unfold H
  ring

theorem recovered_main (q:ℕ) [NeZero q] (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    (2*rawRegularized q (1-b) (1-a) s t-(h q 0 a b+h q 1 a b)*rawRegularized q a b s t)/
      (h q 0 a b-h q 1 a b)=parityMain q a b s t := by
  have hh:=parity_model_algebra (h q 0 a b) (h q 1 a b) (Me q 0:ℂ) (Me q 1:ℂ)
    (X q 0 a*X q 0 b) (X q 1 a*X q 1 b)
    (Z q (a+b)*B q a b s t) (Z q (2-a-b)*B q (1-b) (1-a) s t)
    (h_X_pair q 0 a b ha ha1 hb hb1) (h_X_pair q 1 a b ha ha1 hb hb1)
    (parity_denominator_ne ha hb hlo hhi)
  unfold rawRegularized parityMain signedH
  rw [reflected_H q a b ha ha1 hb hb1]
  have hp : ((P q).card:ℂ)=(Me q 0:ℂ)+(Me q 1:ℂ) := by
    have hh := parity_count q (P q)
    have hm : Me q 0+Me q 1=(P q).card := by simpa only [Me,pow_zero,pow_one] using hh
    exact_mod_cast hm.symm
  rw [hp]
  rw [show (1-b)+(1-a)=2-a-b by ring,show 2-(1-b)-(1-a)=a+b by ring,
    show 1-(1-a)=a by ring,show 1-(1-b)=b by ring]
  unfold H
  convert hh using 1 <;> ring


theorem weighted_error_eq (q:ℕ) [NeZero q] (hq:1<q) (a b s t:ℂ)
    (ha:0<a.re) (ha1:a.re<1) (hb:0<b.re) (hb1:b.re<1)
    (hlo:1<a.re+b.re) (hhi:a.re+b.re<2) :
    GouParityError.weightedError q a b s t=
      GouDoubleMellin.doubleMellin s t*(parityRatio q a b s t-parityMain q a b s t) := by
  have hg : ∀ χ∈GouParityRecovery.prim q, χ.gammaFactor a≠0 ∧ χ.gammaFactor b≠0 := by
    intro χ hχ
    have hga (z:ℂ) (hz:0<z.re) : χ.gammaFactor z≠0 := by
      rw [gamma_parity χ z]
      unfold gamma
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re,Complex.natCast_re]
      have he : (0:ℝ)≤(if χ.Even then (0:ℕ) else 1) := Nat.cast_nonneg _
      linarith
    exact ⟨hga a ha,hga b hb⟩
  rw [parity_recovery (by omega) a b s t hg (parity_denominator_ne ha hb hlo hhi),
    ← recovered_main q a b s t ha ha1 hb hb1 hlo hhi]
  unfold GouParityError.weightedError GouParityError.error
  ring

end
end GouMainParity
