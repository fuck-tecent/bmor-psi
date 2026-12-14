import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticDyadicWindows
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticResidual
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum

section
namespace KawadaWooley.QuarticMonomial
noncomputable section

/-- Dirichlet approximation at the scale where the quartic derivative is small on a residue class. -/
theorem dirichlet_quartic {P θ : ℝ} (hP : 1 ≤ P) (hθ : 0 ≤ θ) :
    ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧ (q:ℝ) ≤ 66*P^3 ∧
      |θ-(a:ℝ)/q| ≤ 1/(q:ℝ)^2 ∧ |θ-(a:ℝ)/q| *P^3*q ≤ 1/64 := by
  let R := ⌈64*P^3⌉₊
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hP1 : 1 ≤ P^3 := one_le_pow₀ hP
  have hRlo : 64*P^3 ≤ (R:ℝ) := Nat.le_ceil _
  have hRhi : (R:ℝ) < 64*P^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hR : 0 < R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hRlo)
  obtain ⟨r,herr,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hR
  have hq : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have hqR : (r.den:ℝ) ≤ R := by exact_mod_cast hd
  have hval : |(r:ℝ)| = (r.num.natAbs:ℝ)/(r.den:ℝ) := by
    rw [Rat.cast_def,abs_div,abs_of_pos hq,Nat.cast_natAbs,Int.cast_abs]
  have hpos : 0 < ((R:ℝ)+1)*(r.den:ℝ) := by positivity
  have hgap : |θ-(r.num.natAbs:ℝ)/r.den| ≤ 1/(((R:ℝ)+1)*(r.den:ℝ)) := by
    rw [←hval]
    calc abs (θ - abs (r:ℝ)) = abs (abs θ - abs (r:ℝ)) := by rw [abs_of_nonneg hθ]
         _ ≤ |θ-(r:ℝ)| := abs_abs_sub_abs_le_abs_sub ..
         _ ≤ _ := herr
  refine ⟨r.num.natAbs,r.den,r.pos,r.reduced,by linarith only [hqR,hRhi,hP1],hgap.trans ?_,?_⟩
  · apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    gcongr
    linarith only [hqR]
  · have hh := (le_div_iff₀ hpos).mp hgap
    have hscale : 64*P^3 ≤ (R:ℝ)+1 := by linarith
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscale hq.le)
      (abs_nonneg (θ-(r.num.natAbs:ℝ)/r.den))
    linarith [show |θ-(r.num.natAbs:ℝ)/r.den| *P^3*r.den*64 =
      |θ-(r.num.natAbs:ℝ)/r.den| *((64*P^3)*r.den) by ring]

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticWeight
noncomputable section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
/-- A long integer quartic sum forces a small denominator with the sharp quartic arc weight. -/
theorem quartic_dichotomy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P θ : ℝ} {A L : ℕ},
      1 ≤ P → 0 ≤ θ → P ≤ (A:ℝ)+1 → ((A+L:ℕ):ℝ) ≤ 2*P →
      let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖
      S ≤ C*P^(7/8+ε) ∨ ∃ a q : ℕ, 0 < q ∧ a.Coprime q ∧
        (q:ℝ)*(1+|θ-(a:ℝ)/q| *P^4) < P^(1/2:ℝ) ∧
        S ≤ C*w4 q*P/(1+|θ-(a:ℝ)/q| *P^4) := by
  obtain ⟨D,hD,hlarge⟩ := large_denominator hε
  obtain ⟨E,hE,hmajor⟩ := major_estimate hε
  let C : ℝ := D+2*E+256*4^256
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P θ A L hP hθ hA hB
  let S := ‖∑ n ∈ Ioc A (A+L), e (θ*(n:ℝ)^4)‖
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hex : 0 ≤ (7/8:ℝ)+ε := by positivity
  have hp := Real.rpow_pos_of_pos hP0 (7/8+ε)
  have hDle : D ≤ C := by dsimp [C]; linarith only [hE,show (0:ℝ) ≤ 4^256 by positivity]
  obtain ⟨a,q,hq,hcop,hqhi,happ,hscale⟩ := dirichlet_quartic hP hθ
  haveI : NeZero q := ⟨hq.ne'⟩
  by_cases hqlo : P ≤ (q:ℝ)
  · left
    have hL : (L:ℝ) ≤ 2*P := by push_cast at hB; linarith only [hB,(Nat.cast_nonneg A : 0 ≤ (A:ℝ))]
    have h := hlarge (a:ℤ) hP hqlo hqhi hL (by simpa using hcop) (by simpa using happ) (A := A)
    exact h.trans (mul_le_mul_of_nonneg_right hDle hp.le)
  let β := θ-(a:ℝ)/q
  let t := |β| *P^4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let M := w4 q*P/(1+t)
  have hM : 0 ≤ M := div_nonneg (mul_nonneg (w4_nonneg q) hP0.le) (by linarith)
  have hfull := hmajor a A L P β hcop hP0 hA hB hscale
  rw [show (a:ℝ)/q + β = θ by dsimp [β]; ring] at hfull
  have hs : S ≤ 128*M + E*P^(7/8+ε) := by
    calc S ≤ 128*w4 q*P/(1+t) + E*(q:ℝ)^(7/8+ε) := hfull
         _ ≤ 128*w4 q*P/(1+t) + E*P^(7/8+ε) := by gcongr; exact le_of_not_ge hqlo
         _ = _ := by dsimp [M]; ring
  by_cases hfar : P^(1/2:ℝ) ≤ (q:ℝ)*(1+t)
  · left
    have hdecay : M ≤ 4^256*P^(7/8:ℝ) := minor_weight hP0 hq ht hfar
    have hpow : P^(7/8:ℝ) ≤ P^(7/8+ε) := Real.rpow_le_rpow_of_exponent_le hP (by linarith)
    apply hs.trans
    have hstep := hdecay.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hc : 128*(4:ℝ)^256+E ≤ C := by dsimp [C]; linarith [show (0:ℝ) ≤ 4^256 by positivity]
    nlinarith only [hstep,mul_le_mul_of_nonneg_right hc hp.le]
  by_cases hsmall : S ≤ C*P^(7/8+ε)
  · exact Or.inl hsmall
  right
  refine ⟨a,q,hq,hcop,lt_of_not_ge hfar,?_⟩
  have hc : 2*E ≤ C := by dsimp [C]; linarith only [hD,show (0:ℝ) ≤ 4^256 by positivity]
  have hrem := (mul_le_mul_of_nonneg_right hc hp.le).trans (le_of_lt (lt_of_not_ge hsmall))
  have hmain : S ≤ 256*M := by linarith only [hs,hrem]
  have hconst : 256 ≤ C := by dsimp [C]; nlinarith only [hD,hE,show (1:ℝ) ≤ 4^256 by norm_num]
  calc _ ≤ 256*M := hmain
       _ ≤ C*M := mul_le_mul_of_nonneg_right hconst hM
       _ = _ := by dsimp [M,t,β]; ring

end
end KawadaWooley.QuarticMonomial
end
