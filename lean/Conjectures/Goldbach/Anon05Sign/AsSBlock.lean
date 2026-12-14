import Conjectures.Goldbach.Anon05Sign.AsSTaylor
import Conjectures.Goldbach.Anon05Sign.AsSMoment
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogBilinear
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogShifts
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovDegreeBounds

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.ExponentialSums.VinogradovLogBlocks (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs; extended here for Taylor expansions in complex directions.
-/

open Real Finset
open LixiangAnalyticNumberTheory.ExponentialSums
namespace Conjectures.Goldbach.Anon05Sign_aux

theorem as_block_errors {a r l : ℕ} {t N : ℝ} (hN : 0<N) (hX : 100≤Real.log N)
    (ht : 0<t) (hl : 8≤l) (hT' : Real.log t≤(2*l+2)*Real.log N)
    (hr : r=16*(l+1)) (ha : 0<a) (hA : Real.log a≤3*Real.log N/8) :
    let F := Real.exp (-Real.log N/(10000000000000*(l:ℝ)^2))
    (a:ℝ)^2/N≤1/2 ∧ (a:ℝ)^2≤N*F ∧ t*((a:ℝ)^2/N)^(r+1)≤F := by
  intro F
  have ha0 : 0<(a:ℝ) := by positivity
  have hl' : (8:ℝ)≤l := by exact_mod_cast hl
  have hd : 1≤10000000000000*(l:ℝ)^2 := by nlinarith [sq_nonneg ((l:ℝ)-8)]
  have hX0 : 0≤Real.log N := by linarith
  have hQ : Real.log N/(10000000000000*(l:ℝ)^2)≤Real.log N/4 := by
    apply div_le_div_of_nonneg_left hX0 (by norm_num)
    nlinarith only [hd,hl',sq_nonneg ((l:ℝ)-8)]
  have hL := Real.log_div (pow_ne_zero 2 ha0.ne') hN.ne'
  rw [Real.log_pow,Nat.cast_ofNat] at hL
  have hL' : Real.log ((a:ℝ)^2/N)≤ -Real.log N/4 := by linarith only [hL,hA]
  have hR : (r:ℝ)=16*((l:ℝ)+1) := by exact_mod_cast hr
  have hratio := div_pos (sq_pos_of_pos ha0) hN
  have hF : 0<F := Real.exp_pos _
  have hFl : Real.log F= -Real.log N/(10000000000000*(l:ℝ)^2) := Real.log_exp _
  refine ⟨?_,?_,?_⟩
  · apply (Real.log_le_log_iff hratio (by norm_num)).mp
    rw [Real.log_div one_ne_zero (by norm_num),Real.log_one]
    linarith only [hL',hX,Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  · apply (Real.log_le_log_iff (sq_pos_of_pos ha0) (mul_pos hN hF)).mp
    rw [Real.log_pow,Nat.cast_ofNat,Real.log_mul hN.ne' hF.ne',hFl]
    rw [neg_div]
    linarith only [hA,hQ]
  · apply (Real.log_le_log_iff (mul_pos ht (pow_pos hratio _)) hF).mp
    rw [hFl,Real.log_mul ht.ne' (pow_ne_zero _ hratio.ne'),Real.log_pow,Nat.cast_add,Nat.cast_one]
    have H := mul_le_mul_of_nonneg_left hL' (show 0≤(r:ℝ)+1 by positivity)
    rw [hR] at H ⊢
    rw [neg_div]
    nlinarith only [H,hT',hQ,hX0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hX0]

private theorem as_sum_sub_approx {ι : Type*} (S : Finset ι) (f g : ι → ℂ) (E : ℝ)
    (h : ∀ i∈S, ‖f i-g i‖≤E) :
    ‖∑ i∈S,f i‖ ≤ ‖∑ i∈S,g i‖ + S.card*E := by
  have hd : ‖(∑ i∈S,f i)-(∑ i∈S,g i)‖ ≤ S.card*E := by
    rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans ((sum_le_sum h).trans_eq _)
    simp
  have H := norm_add_le ((∑ i∈S,f i)-(∑ i∈S,g i)) (∑ i∈S,g i)
  rw [sub_add_cancel] at H
  linarith


theorem as_complex_bilinear_reduction (r a : ℕ) (ξ w : ℂ) {N : ℝ}
    (hN : 0<N) (hn : N≤‖w‖) (hs : (a:ℝ)^2/N≤1/2) :
    ‖∑ p ∈ Icc 1 (a:ℤ) ×ˢ Icc 1 (a:ℤ),
      Complex.exp (Complex.I * ((ξ * Complex.log (1 + (p.1:ℂ)*p.2/w)).re:ℂ))‖ ≤
      ‖vinogradovBilinearSum (Icc 1 (a:ℤ)) (asCoeff r ξ w)‖ +
        (a:ℝ)^2 * (2 * ‖ξ‖ * ((a:ℝ)^2/N)^(r+1)) := by
  let B := Icc 1 (a:ℤ)
  let P := B ×ˢ B
  let E := 2 * ‖ξ‖ * ((a:ℝ)^2/N)^(r+1)
  let f (p : ℤ×ℤ) := Complex.exp (Complex.I * ((ξ * Complex.log (1 + (p.1:ℂ)*p.2/w)).re:ℂ))
  let g (p : ℤ×ℤ) :=
      diagonalBilinearChar (asCoeff r ξ w) (vinogradovCurve r p.2) (vinogradovCurve r p.1)
  have happrox (p : ℤ×ℤ) (hp : p∈P) : ‖f p-g p‖≤E := by
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have hx' := mem_Icc.mp hx
    have hy' := mem_Icc.mp hy
    have hx0 : (0:ℤ)≤p.1 := by omega
    have hy0 : (0:ℤ)≤p.2 := by omega
    apply as_character_error ξ w r _ hs
    rw [norm_div,norm_mul,Complex.norm_intCast,Complex.norm_intCast,
      abs_of_nonneg (by exact_mod_cast hx0 : (0:ℝ)≤p.1),
      abs_of_nonneg (by exact_mod_cast hy0 : (0:ℝ)≤p.2)]
    apply div_le_div₀ (sq_nonneg _) _ hN hn
    rw [sq]
    exact_mod_cast mul_le_mul hx'.2 hy'.2 hy0 (Int.natCast_nonneg _)
  have hc : (P.card:ℝ)=(a:ℝ)^2 := by simp [P,B,Int.card_Icc,sq]
  have hg : (∑ p∈P,g p) = vinogradovBilinearSum B (asCoeff r ξ w) := by
    simp only [P,g,sum_product,vinogradovBilinearSum,vinogradovTorusSum,
      torusCharSum,diagonalBilinearChar]
  simpa only [hg,hc] using as_sum_sub_approx P f g E happrox

theorem as_local_exp {l a : ℕ} {ξ w : ℂ} {N : ℝ}
    (hN : 0<N) (hX : 100≤Real.log N) (hn : N≤‖w‖) (hu : ‖w‖≤2*N)
    (hang : ‖w‖/2≤|w.im|) (ht : 0<‖ξ‖) (hl : 8≤l)
    (hT : 2*l*Real.log N≤Real.log ‖ξ‖) (hT' : Real.log ‖ξ‖≤(2*l+2)*Real.log N)
    (ha : 0<a) (haN : Real.log N/3≤Real.log a) (hA : Real.log a≤3*Real.log N/8) :
    ‖∑ p ∈ Icc 1 (a:ℤ) ×ˢ Icc 1 (a:ℤ),
      Complex.exp (Complex.I * ((ξ * Complex.log (1 + (p.1:ℂ)*p.2/w)).re:ℂ))‖ ≤
      (a:ℝ)^2 * ((Real.exp 4265200 + 2) *
        Real.exp (-Real.log N/(10000000000000*(l:ℝ)^2))) := by
  let t := ‖ξ‖
  let r := 16*(l+1)
  let s := 21*r^2
  let C := (2129600:ℝ)
  let δ := vinogradovWeight r*Real.exp (-20)
  let F := Real.exp (-Real.log N/(10000000000000*(l:ℝ)^2))
  have ha0 : (0:ℝ)<a := by positivity
  have hA' : Real.log (a:ℝ)≤Real.log N := by linarith
  have hr : 4*l≤r := by dsimp [r]; omega
  have hr' : r≤32*l := by dsimp [r]; omega
  have hr2 : 2≤r := by dsimp [r]; omega
  have hJ : vinogradovJ s r a ≤ Real.exp (C*(r:ℝ)^4+
      (2*(s:ℝ)-(r:ℝ)*(r+1)/2+δ)*Real.log a) := by
    apply (vinogradov_mean_value_degree_multiple hr2 ha 20).trans_eq
    rw [Real.rpow_def_of_pos ha0,←Real.exp_add]; congr 1
    dsimp only [C,s,δ,vinogradovMeanExponent,vinogradovWeight]; push_cast; ring
  obtain ⟨hsmall,_,htail⟩ := as_block_errors hN hX ht hl hT' (r:=r) rfl ha hA

  apply (as_complex_bilinear_reduction r a ξ w hN hn hsmall).trans
  have HL := as_bilinear_poly hN hX hn hu rfl hang ht hl hT hT' hr hr' (s:=s) rfl ha haN hA'
    (by norm_num [C] : 0≤C) (show δ≤(r:ℝ)*(r+1)/2*Real.exp (-20) from le_rfl) hJ
  have HL' : ‖vinogradovBilinearSum (Icc 1 (a:ℤ)) (asCoeff r ξ w)‖ ≤
      (a:ℝ)^2*(Real.exp 4265200 * F) := by
    apply HL.trans_eq
    rw [←Real.exp_add]
    dsimp [C,F]
    congr 2
    ring
  rw [add_mul,mul_add]
  apply add_le_add HL'
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left htail (by norm_num)

end Conjectures.Goldbach.Anon05Sign_aux
