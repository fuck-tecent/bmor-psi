import Conjectures.Erdos.Beal16PastenSimplexDeterminant.Boxes
import Conjectures.Erdos.Beal16PastenSimplexDeterminant.ClosedArc

/- SPDX-License-Identifier: Apache-2.0
Adapted from shuxuanxu, Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness
(RadicalFactors, SlabEstimates, 19f5d0f17), based on laoshucike 8300ef3e and
Miyamoto-Renya/ABC-RESEARCH 799aa19f. Adaptations for OurGoldbachProofs
Manuscript 16: variable boxes, dyadic selection, signed heights and sharp constants. -/

namespace Pasten16
open Mahler1933RadicalAux Nat Finset BigOperators Matrix


noncomputable def wave (angle : ℝ) := Complex.exp (2 * Real.pi * Complex.I * (angle : ℂ))

lemma wave_sub (angle shift : ℝ) : wave (angle - shift) = wave angle * star (wave shift) := by
  unfold wave
  rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_eq_mul_inv, Complex.inv_eq_conj]
  · rfl
  · rw [show 2 * (Real.pi : ℂ) * Complex.I * (shift : ℂ) = ((2 * Real.pi * shift : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

noncomputable def circular (d : ℕ) (P : Finset ℕ) (idx : Fin d) : ℂ :=
  (P.card : ℂ)⁻¹ * ∑ prime ∈ P, Complex.exp (2 * Real.pi * Complex.I * (prime : ℂ) * (idx.val : ℂ) / (d : ℂ))

noncomputable def amp (d : ℕ) (fiber : Finset ℕ) (prime : ℕ) (freq : ℤ) : ℂ :=
  ∑ point ∈ fiber, wave ((freq : ℝ) * ((prime : ℝ)*point/d))

set_option maxHeartbeats 800000 in
lemma energy {d width : ℕ} (hd : 1 ≤ d) (P fiber : Finset ℕ)
    (hP : 0 < P.card) (hsize : ∀ point ∈ fiber, 2*width*point ≤ d)
    (hmom : ∑ idx : Fin d, ‖circular d P idx‖^4 ≤ (10:ℝ)^28)
    (freq : ℤ) (hne : freq ≠ 0) (hw : freq.natAbs < width) :
    (∑ prime ∈ P, ‖amp d fiber prime freq‖)^8 ≤
      (P.card : ℝ)^8 * (fiber.card : ℝ)^7 * 10^28 := by
  classical
  let tag (left right : ℕ) : Fin d := ⟨((freq*((left : ℤ)-right)) % (d : ℤ)).toNat,
    by have := Int.emod_lt_of_pos (freq*((left : ℤ)-right)) (show (0:ℤ) < d by omega); omega⟩
  have hinj (left : ℕ) : Set.InjOn (tag left) (fiber : Set ℕ) := by
    intro first hf second hs he
    have hf' := hsize first hf
    have hs' := hsize second hs
    have hp : (0 : ℤ) < d := by omega
    have he' := congrArg Fin.val he
    dsimp only [tag] at he'
    have hdvd : (d : ℤ) ∣ freq*((left : ℤ)-first) - freq*((left : ℤ)-second) := by
      apply Int.ModEq.dvd
      unfold Int.ModEq
      have := Int.emod_nonneg (freq*((left : ℤ)-first)) hp.ne'
      have := Int.emod_nonneg (freq*((left : ℤ)-second)) hp.ne'
      omega
    rw [show freq*((left : ℤ)-first) - freq*((left : ℤ)-second) = freq*((second : ℤ)-first) by ring] at hdvd
    by_contra hdiff
    have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr (mul_ne_zero hne (show (second:ℤ)-first ≠ 0 by omega))) (Int.natAbs_dvd_natAbs.mpr hdvd)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hl
    have : ((second:ℤ)-first).natAbs ≤ first+second := by omega
    have hlt := Nat.mul_lt_mul_of_pos_right hw (show 0 < first+second by omega)
    have hle := Nat.mul_le_mul_left freq.natAbs this
    nlinarith only [hf',hs',hl,hlt,hle]
  have hphase (left right prime : ℕ) :
      wave ((freq : ℝ) * ((prime : ℝ)*left/d)) * star (wave ((freq : ℝ) * ((prime : ℝ)*right/d))) =
      Complex.exp (2 * Real.pi * Complex.I * (prime : ℂ) * ((tag left right).val : ℂ) / (d : ℂ)) := by
    rw [← wave_sub]
    let raw := freq*((left:ℤ)-right)
    have he : (raw : ℂ) = ((tag left right).val : ℂ) + (d : ℂ) * ((raw / d : ℤ) : ℂ) := by
      have he' : raw = ((tag left right).val : ℤ) + (d : ℤ)*(raw / d) := by
        change raw = ((raw % (d : ℤ)).toNat : ℤ) + _
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]; exact (Int.emod_add_mul_ediv _ _).symm
      exact_mod_cast he'
    unfold wave
    let factor := 2 * (Real.pi : ℂ) * Complex.I
    have hh : factor * (((freq : ℝ) * ((prime : ℝ)*left/d) - (freq : ℝ) * ((prime : ℝ)*right/d) : ℝ) : ℂ) =
        factor * prime * (raw : ℂ) / d := by unfold raw; push_cast; ring
    rw [hh, he, mul_add, add_div]
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [show factor * prime * ((d : ℂ) * ((raw / d : ℤ) : ℂ)) / d =
      (((prime : ℤ) * (raw / d) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        unfold factor; push_cast; field_simp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let mass := fun left right => ‖circular d P (tag left right)‖
  have hrow (left : ℕ) : (∑ right ∈ fiber, mass left right)^4 ≤ (fiber.card : ℝ)^3 * 10^28 := by
    have hb : ∑ right ∈ fiber, mass left right ^ 4 ≤ (10:ℝ)^28 := by
      unfold mass
      rw [← Finset.sum_image (f := fun idx => ‖circular d P idx‖ ^ 4) (hinj left)]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity) hmom
    have h1 := sq_sum_le_card_mul_sum_sq (s:=fiber) (f:=mass left)
    have h2 := sq_sum_le_card_mul_sum_sq (s:=fiber) (f:=fun right => mass left right ^ 2)
    simp_rw [← pow_mul] at h2
    calc _ = ((∑ right ∈ fiber, mass left right)^2)^2 := by ring
      _ ≤ _ := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans (by
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))) (sq_nonneg _)).trans_eq (by ring))
  have htot : (∑ left ∈ fiber, ∑ right ∈ fiber, mass left right)^4 ≤ (fiber.card : ℝ)^7 * 10^28 := by
    let row := fun left => ∑ right ∈ fiber, mass left right
    have h1 := sq_sum_le_card_mul_sum_sq (s:=fiber) (f:=row)
    have h2 := sq_sum_le_card_mul_sum_sq (s:=fiber) (f:=fun left => row left ^ 2)
    have h3 : ∑ left ∈ fiber, (row left ^ 2)^2 ≤ (fiber.card : ℝ) * ((fiber.card : ℝ)^3 * 10^28) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, ← pow_mul, row, show 2*2=4 by decide] using
        (Finset.sum_le_sum (s:=fiber) fun left _ => hrow left)
    change (∑ left ∈ fiber, row left)^4 ≤ _
    rw [show 4 = 2*2 by decide, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
    rw [mul_pow]; exact (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))) (sq_nonneg _)).trans_eq (by ring)
  have hsum : ∑ prime ∈ P, ‖amp d fiber prime freq‖^2 ≤
      (P.card : ℝ) * ∑ left ∈ fiber, ∑ right ∈ fiber, mass left right := by
    have he : ((∑ prime ∈ P, ‖amp d fiber prime freq‖^2 : ℝ) : ℂ) =
        (P.card : ℂ) * ∑ left ∈ fiber, ∑ right ∈ fiber, circular d P (tag left right) := by
      rw [Complex.ofReal_sum]
      have hterm (prime : ℕ) : ((‖amp d fiber prime freq‖^2 : ℝ) : ℂ) =
          ∑ left ∈ fiber, ∑ right ∈ fiber, Complex.exp (2 * Real.pi * Complex.I * (prime : ℂ) * ((tag left right).val : ℂ) / (d : ℂ)) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold amp
        rw [map_sum, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun left _ => Finset.sum_congr rfl fun right _ => hphase left right prime
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s:=P), circular, ← Finset.mul_sum]
      rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hP.ne')]
    have hn := congrArg (fun val : ℂ => ‖val‖) he
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_natCast] at hn
    rw [hn]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun left _ => norm_sum_le _ _)) (Nat.cast_nonneg _)
  have hcs := sq_sum_le_card_mul_sum_sq (s:=P) (f:=fun prime => ‖amp d fiber prime freq‖)
  conv_lhs => rw [show (8:ℕ) = 2*4 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (hcs.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))) 4).trans ?_
  rw [mul_pow, mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htot
    (show 0 ≤ (P.card : ℝ)^4 by positivity)) (show 0 ≤ (P.card : ℝ)^4 by positivity)) ?_
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
lemma primeHit {d m : ℕ} (hd : 1 ≤ d) (hm : 5 ≤ m) (P fiber : Finset ℕ)
    (hP : 0 < P.card) (hsize : ∀ point ∈ fiber, 2*(32*m)*point ≤ d)
    (hmom : ∑ idx : Fin d, ‖circular d P idx‖^4 ≤ (10:ℝ)^28)
    (hN : (10:ℝ)^51 * (m:ℝ)^8 < (fiber.card:ℝ)) :
    ∃ prime ∈ P, ∀ bucket : Fin (8*m), ∃ point ∈ fiber,
      (bucket.val : ℝ) / ((8*m:ℕ):ℝ) ≤ Int.fract ((prime:ℝ)*point/d) ∧
      Int.fract ((prime:ℝ)*point/d) < ((bucket.val:ℝ)+1) / ((8*m:ℕ):ℝ) := by
  classical
  let width := 32*m
  have hw : 2 < width := by unfold width; omega
  have hwpos : (0:ℝ)<width := by exact_mod_cast (show 0 < width by omega)
  have hNpos : 0 < (fiber.card:ℝ) := lt_trans (by positivity) hN
  have hPpos : 0 < (P.card:ℝ) := by exact_mod_cast hP
  let band := Finset.Icc (1-(width:ℤ)) ((width:ℤ)-1)
  let active := band.erase 0
  have hcard : (active.card:ℝ) ≤ 2*(width:ℝ) := by
    have : active.card ≤ 2*width := by
      refine (Finset.card_le_card (Finset.erase_subset 0 band)).trans ?_
      rw [show band = _ from rfl, Int.card_Icc]; omega
    exact_mod_cast this
  have hsmall (freq) (hf : freq ∈ active) : ∑ prime ∈ P, ‖amp d fiber prime freq‖ ≤
      (P.card:ℝ)*fiber.card / (16*(width:ℝ)) := by
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hf
    have hf' := Finset.mem_Icc.mp hmem
    have hb := energy hd P fiber hP hsize hmom freq hne (by omega)
    have hlarge : (10:ℝ)^28 * (16*(width:ℝ))^8 ≤ (fiber.card:ℝ) := by
      unfold width; push_cast
      exact le_trans (by linarith only [show 0 ≤ (m:ℝ)^8 by positivity]) hN.le
    by_contra! hgt
    have hpow := pow_lt_pow_left₀ ((div_lt_iff₀ (by positivity)).mp hgt) (by positivity) (by decide : (8:ℕ)≠0)
    rw [mul_pow,mul_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_right hb (show 0 ≤ (16*(width:ℝ))^8 by positivity)
    linarith only [hpow,hmul,mul_le_mul_of_nonneg_left hlarge
      (show 0 ≤ (P.card:ℝ)^8 * (fiber.card:ℝ)^7 by positivity)]
  let score := fun prime => ∑ freq ∈ active, ‖amp d fiber prime freq‖
  have htotal : ∑ prime ∈ P, score prime ≤ (P.card:ℝ) * ((fiber.card:ℝ)/8) := by
    unfold score
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hsmall).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    field_simp; norm_num
  obtain ⟨prime,hprime,hgood⟩ : ∃ prime ∈ P, score prime ≤ (fiber.card:ℝ)/8 := by
    by_contra! hf
    have hcontra := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hP) hf
    rw [Finset.sum_const,nsmul_eq_mul] at hcontra
    exact not_lt.mpr htotal hcontra
  refine ⟨prime,hprime,fun bucket => ?_⟩
  let start := (bucket.val:ℝ)/((8*m:ℕ):ℝ)
  obtain ⟨major,minor,hmaj,hmin,_,_,hcoeff,hbounds⟩ :=
    Pasten16ClosedArc.closedArcSandwich width 2 (by decide) hw start
  let coeff := fun freq => major freq - minor freq
  have he : coeff 0 = 1 / (width:ℂ) := by unfold coeff; rw [hmaj,hmin]; push_cast; ring
  have hc (freq : ℤ) (hf : freq ∈ active) : ‖coeff freq‖ ≤ 3/(width:ℝ) := by
    have hne := (Finset.mem_erase.mp hf).1
    have hi : (0:ℝ)<freq.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hne
    have hb := (hcoeff freq hne).1.trans (div_le_div_of_nonneg_right Real.abs_sin_le_abs
      (mul_pos Real.pi_pos hi).le)
    have heq : |Real.pi * (freq:ℝ) * ((2:ℕ):ℝ) / (width:ℝ)| / (Real.pi * freq.natAbs) = 2/(width:ℝ) := by
      rw [abs_div,abs_mul,abs_mul,abs_of_pos Real.pi_pos, ← natCast_natAbs_eq_abs_130,abs_of_pos hwpos,
        abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast; field_simp
    rw [← mul_div_assoc, heq] at hb
    exact (norm_sub_le _ _).trans ((add_le_add hb (hcoeff freq hne).2).trans_eq (by ring))
  let pos := fun point : ℕ => (prime:ℝ)*point/d
  by_contra! hmiss
  have hzero (point) (hp : point ∈ fiber) : ¬ Int.fract (pos point - start) ≤ ((2:ℕ):ℝ) / width := by
    intro hhit
    have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hb : start + ((2:ℕ):ℝ)/width < ((bucket.val:ℝ)+1)/((8*m:ℕ):ℝ) := by
      unfold start width; push_cast; field_simp; linarith
    have htop : ((bucket.val:ℝ)+1)/((8*m:ℕ):ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast bucket.isLt
    have hn := Int.fract_nonneg (pos point-start)
    have hs : 0 ≤ start := by unfold start; positivity
    have hfr : Int.fract (pos point) = Int.fract (pos point-start) + start := by
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⌊pos point-start⌋, by unfold Int.fract; ring⟩
    have hbad := hmiss point hp (by change start ≤ Int.fract (pos point); linarith)
    change _ ≤ Int.fract (pos point) at hbad
    linarith
  have hneg (point) (hp : point ∈ fiber) :
      (∑ freq ∈ band, coeff freq * wave ((freq:ℝ)*pos point)).re ≤ 0 := by
    have hh := (hbounds (pos point)).2.2
    dsimp only at hh
    rw [ite_eq_right (hzero point hp),zero_sub,abs_neg] at hh
    have hphase (freq : ℤ) : wave ((freq:ℝ)*pos point) =
        Complex.exp (2 * Real.pi * Complex.I * (freq:ℂ) * ((pos point):ℂ)) := by
      unfold wave; push_cast; congr 1; ring
    simp_rw [coeff,sub_mul,hphase,Finset.sum_sub_distrib,Complex.sub_re]
    exact sub_nonpos.mpr ((le_abs_self _).trans hh)
  have hall := Finset.sum_le_sum hneg
  rw [Finset.sum_const_zero, ← Complex.re_sum, Finset.sum_comm] at hall
  simp_rw [← Finset.mul_sum] at hall
  change (∑ freq ∈ band, coeff freq * amp d fiber prime freq).re ≤ 0 at hall
  have hz : (0:ℤ) ∈ band := Finset.mem_Icc.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hz,Complex.add_re,he,show amp d fiber prime 0 = (fiber.card:ℂ) by simp [amp,wave]] at hall
  have hbound : ‖∑ freq ∈ active, coeff freq * amp d fiber prime freq‖ ≤ 3/(width:ℝ)*score prime := by
    unfold score; rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun freq hf => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc freq hf) (norm_nonneg _)
  have hr := (Complex.abs_re_le_norm _).trans hbound
  have heq : (1 / (width:ℂ) * (fiber.card:ℂ)).re = 1/(width:ℝ)*fiber.card := by
    have hh := Complex.ofReal_re (1/(width:ℝ)*fiber.card)
    push_cast at hh
    exact hh
  rw [heq] at hall
  have hcontra := mul_le_mul_of_nonneg_left hgood (show 0 ≤ 3/(width:ℝ) by positivity)
  unfold active at hr
  have hlt : 3/(width:ℝ)*((fiber.card:ℝ)/8) < 1/(width:ℝ)*fiber.card := by field_simp; norm_num
  linarith only [hall, (neg_le_abs _).trans hr, hcontra, hlt]

end Pasten16
