import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.CapData18
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.CapData19
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.CapData20
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.ConvolutionCore
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.TruncateCore
import Conjectures.TriangleLogSaving.B01e.PrimeGap186Data.PackedProductCore

import Mathlib

section
namespace TriangleB
open Finset Real

theorem harmonic {δ a b x : ℝ} {M : ℕ}
    (hd : 0 < δ) (hd1 : δ ≤ 1) (ha : 1 ≤ a) (hb : 4*a ≤ b)
    (hx : a ≤ x) (hx' : x < a+δ) (hm : 0 < M)
    (hl : x+((M-1:ℕ):ℝ)*δ ≤ b) (hl' : b-δ < x+((M-1:ℕ):ℝ)*δ) :
    |(∑ k ∈ range M, δ / (x+(k:ℝ)*δ)) - log (b/a)| ≤ 1 := by
  let g (i : ℕ) := x+(i:ℝ)*δ
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hx0 : 0 < x := by linarith
  have hp (k : ℕ) : 0 < g k := by unfold g; positivity
  have hs (k : ℕ) : g (k+1) = g k + δ := by simp [g,add_mul,add_assoc]
  have h0 : g 0 = x := by simp [g]
  have hu (k : ℕ) : log (g (k+1)) - log (g k) ≤ δ / g k := by
    rw [← log_div (hp _).ne' (hp _).ne']
    apply (log_le_sub_one_of_pos (div_pos (hp _) (hp _))).trans_eq
    rw [hs]
    field_simp [(hp k).ne']
    ring
  have hdwn (k : ℕ) : δ / g (k+1) ≤ log (g (k+1)) - log (g k) := by
    have h := log_le_sub_one_of_pos (div_pos (hp k) (hp (k+1)))
    rw [log_div (hp k).ne' (hp _).ne'] at h
    have h' : g k / g (k+1) - 1 = -(δ / g (k+1)) := by
      rw [hs]
      field_simp [(add_pos (hp k) hd).ne']
      ring
    rw [h'] at h
    linarith
  have hm1 : M-1+1 = M := Nat.sub_add_cancel hm
  have hlast : b ≤ g M := by
    have h := hs (M-1)
    rw [hm1] at h
    change b-δ < g (M-1) at hl'
    linarith
  change |(∑ k ∈ range M, δ / g k) - log (b/a)| ≤ 1
  rw [log_div hb0.ne' ha0.ne']
  apply abs_le.mpr
  constructor
  · have h := sum_le_sum (s := range M) (fun k _ => hu k)
    rw [sum_range_sub (fun i => log (g i)), h0] at h
    have ht := log_le_sub_one_of_pos (div_pos hx0 ha0)
    rw [log_div hx0.ne' ha0.ne'] at ht
    have hv : x/a ≤ 2 := (div_le_iff₀ ha0).mpr (by linarith)
    linarith [log_le_log hb0 hlast]
  · have h := sum_le_sum (s := range (M-1)) (fun k _ => hdwn k)
    rw [sum_range_sub (fun i => log (g i)), h0] at h
    have he : (∑ k ∈ range M, δ / g k) =
        (∑ k ∈ range (M-1), δ/g (k+1)) + δ/x := by
      simpa only [hm1,h0] using sum_range_succ' (fun k => δ/g k) (M-1)
    have hz : δ/x ≤ 1 := (div_le_iff₀ hx0).mpr (by linarith)
    linarith [log_le_log ha0 hx,log_le_log (hp (M-1)) hl]

end TriangleB
end

section
namespace TriangleB

open Finset

theorem dyadic_band {δ a x : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (ha : 1 ≤ a)
    (S : Finset ℕ) (h : ∀ k ∈ S, a ≤ x + (k:ℝ)*δ ∧ x + (k:ℝ)*δ ≤ 2*a) :
    (∑ k ∈ S, δ / (x + (k:ℝ) * δ)) ≤ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  have hmin := (h _ (S.min'_mem hs)).1
  have hmax := (h _ (S.max'_mem hs)).2
  have hm : S.min' hs ≤ S.max' hs := S.min'_le _ (S.max'_mem hs)
  have hcard : S.card ≤ (Icc (S.min' hs) (S.max' hs)).card := by
    refine card_le_card (fun i hi => mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩)
  rw [Nat.card_Icc] at hcard
  have hcard' := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcard'
  have ha' : 0 < a := by linarith
  refine (sum_le_card_nsmul S _ (δ / a) (fun i hi =>
    div_le_div_of_nonneg_left hd.le ha' (h i hi).1)).trans ?_
  rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ ha']
  linarith [mul_le_mul_of_nonneg_right hcard' hd.le]

theorem side {δ a b x : ℝ} {M : ℕ} (hd : 0 < δ) (hd1 : δ ≤ 1) (ha : 1 ≤ a)
    (hb : 4*a ≤ b) (hx : a ≤ x) (hm : 0 < M)
    (hl : x + ((M-1:ℕ):ℝ)*δ ≤ b) :
    let g : ℕ → ℝ := fun k => x+(k:ℝ)*δ
    (∑ k ∈ Finset.range M, if g k < 2*a ∨ b/2 < g k then δ / g k else 0) ≤ 4 := by
  intro g
  have hdis : Disjoint ((range M).filter (fun k => g k < 2*a))
      ((range M).filter (fun k => b/2 < g k)) := by
    refine disjoint_left.mpr (fun i hi hj => ?_)
    linarith [(mem_filter.mp hi).2, (mem_filter.mp hj).2]
  rw [← sum_filter, filter_or, sum_union hdis]
  have h1 := dyadic_band (x := x) hd hd1 ha
    ((range M).filter (fun k => g k < 2*a)) (fun i hi =>
      ⟨hx.trans (le_add_of_nonneg_right (by positivity)), (mem_filter.mp hi).2.le⟩)
  have h2 := dyadic_band (x := x) hd hd1 (show 1 ≤ b / 2 by linarith)
    ((range M).filter (fun k => b/2 < g k)) (fun i hi => by
      refine ⟨(mem_filter.mp hi).2.le, ?_⟩
      have hlt := mem_range.mp (mem_filter.mp hi).1
      have hM : (i:ℝ) ≤ ((M-1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
      linarith [mul_le_mul_of_nonneg_right hM hd.le])
  exact ((add_le_add_left h1 _).trans (add_le_add_right h2 _)).trans_eq (by norm_num)

end TriangleB
end

section
namespace TriangleB

open Finset

private theorem decay_step {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (b - a) * b ^ (-11/10 : ℝ) ≤
      -10 * b ^ (-1/10 : ℝ) - -10 * a ^ (-1/10 : ℝ) := by
  let F (t : ℝ) := -10 * t ^ (-1/10 : ℝ)
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (t ^ (-11/10 : ℝ)) t := by
    have hexp : (-1/10 : ℝ) - 1 = -11/10 := by norm_num
    simpa only [F, hexp, ← mul_assoc, show (-10 : ℝ) * (-1/10) = 1 by norm_num, one_mul]
      using (Real.hasDerivAt_rpow_const (p := (-1/10 : ℝ)) (Or.inl ht.ne')).const_mul (-10)
  have hcont : ContinuousOn F (Set.Icc a b) :=
    fun t ht => (hderiv t (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope F
    (fun t : ℝ => t ^ (-11/10 : ℝ)) hab hcont
    (fun t ht => hderiv t (ha.trans ht.1))
  have hpow := Real.rpow_le_rpow_of_nonpos (ha.trans hc.1) hc.2.le
    (show (-11/10 : ℝ) ≤ 0 by norm_num)
  rw [he] at hpow
  have hdelta := sub_pos.mpr hab
  simpa [F, mul_comm] using (le_div_iff₀ hdelta).mp hpow

theorem decay {δ x : ℝ} (M : ℕ) (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : 1 ≤ x) :
    (∑ k ∈ Finset.range M, δ * Real.rpow (x + (k : ℝ) * δ) (-11/10 : ℝ)) ≤ 12 := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hp (p : ℝ) (h : p ≤ 0) : x ^ p ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one hx h
  cases M with
  | zero => simp
  | succ m =>
    let y (k : ℕ) := x + (k : ℝ) * δ
    let F (t : ℝ) := -10 * t ^ (-1/10 : ℝ)
    have hy (k : ℕ) : 0 < y k := by dsimp [y]; positivity
    have hshift (k : ℕ) : y (k + 1) = y k + δ := by
      dsimp [y]
      push_cast
      ring
    have hterm (k : ℕ) :
        δ * y (k + 1) ^ (-11/10 : ℝ) ≤ F (y (k + 1)) - F (y k) := by
      have hlt : y k < y (k + 1) := by rw [hshift]; linarith
      have hsub : y (k + 1) - y k = δ := by rw [hshift]; ring
      simpa only [F, hsub] using decay_step (hy k) hlt
    have hfirst : δ * y 0 ^ (-11/10 : ℝ) ≤ 1 := by
      simp only [y, Nat.cast_zero, zero_mul, add_zero]
      simpa only [one_mul] using mul_le_mul hd1 (hp _ (by norm_num))
        (Real.rpow_nonneg hxpos.le _) zero_le_one
    have htail :
        (∑ k ∈ range m, δ * y (k + 1) ^ (-11/10 : ℝ)) ≤ 10 := by
      calc
        _ ≤ ∑ k ∈ range m, (F (y (k + 1)) - F (y k)) :=
          sum_le_sum fun k _ => hterm k
        _ = F (y m) - F (y 0) := sum_range_sub (fun k => F (y k)) m
        _ ≤ 10 := by
          have hm : F (y m) ≤ 0 := by
            dsimp [F]
            have hn := Real.rpow_nonneg (hy m).le (-1/10 : ℝ)
            linarith
          have hzero : -10 ≤ F (y 0) := by
            simp only [F, y, Nat.cast_zero, zero_mul, add_zero]
            have hn := hp (-1/10 : ℝ) (by norm_num)
            linarith
          linarith
    change (∑ k ∈ range (m + 1), δ * y k ^ (-11/10 : ℝ)) ≤ 12
    rw [sum_range_succ']
    linarith

end TriangleB
end

theorem Conjectures.TriangleLogSaving.B01e : (∀ (δ Ta Tb γ0 C1 C2 : ℝ) (M : ℕ) (J : ℝ → ℂ),
  0 < δ → δ ≤ 1 → 1 ≤ Ta → 4 * Ta ≤ Tb → 0 ≤ C1 → 0 ≤ C2 →
  Ta ≤ γ0 → γ0 < Ta + δ →
  0 < M →
  γ0 + ((M - 1 : ℕ) : ℝ) * δ ≤ Tb →
  Tb - δ < γ0 + ((M - 1 : ℕ) : ℝ) * δ →
  let γ : ℕ → ℝ := fun k => γ0 + (k : ℝ) * δ
  let cPhase : ℂ := (Real.sqrt (Real.pi / 2) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))
  (∀ k : ℕ, k < M → 2 * Ta ≤ γ k → γ k ≤ Tb / 2 →
    ‖J (γ k) - cPhase / (γ k : ℂ)‖ ≤ C1 * Real.rpow (γ k) (-11 / 10 : ℝ)) →
  (∀ k : ℕ, k < M → (γ k < 2 * Ta ∨ Tb / 2 < γ k) →
    ‖J (γ k)‖ ≤ C2 / γ k) →
  ‖(1 / (δ : ℂ)) * (∑ k ∈ Finset.range M, J (γ k)) -
    (1 / ((δ : ℂ) ^ 2)) * cPhase * (Real.log (Tb / Ta) : ℂ)‖
    ≤ (1 / δ ^ 2) * (10 + 12 * C1 + 4 * C2)) := by
  intro d a b x C1 C2 M J hd hd1 ha hb hc1 hc2 hx hx' hm hl hl' g c hj ho
  have hx1 : 1 ≤ x := ha.trans hx
  have hg (k : ℕ) : 0 < g k := by
    have ht : 0 < x := by linarith
    unfold g
    positivity
  have hnorm : ‖c‖ ≤ 2 := by
    unfold c
    rw [norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.div_ofNat_im,
      Complex.ofReal_im, zero_div, one_mul, sub_zero, Real.exp_zero, mul_one]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  let e (k : ℕ) := if g k < 2*a ∨ b/2 < g k then d / g k else (0:ℝ)
  let H := ∑ k ∈ Finset.range M, d / g k
  let S := ∑ k ∈ Finset.range M, J (g k)
  have he : ∑ k ∈ Finset.range M, e k ≤ 4 := TriangleB.side hd hd1 ha hb hx hm hl
  have hh : |H - Real.log (b/a)| ≤ 1 := TriangleB.harmonic hd hd1 ha hb hx hx' hm hl hl'
  have hdcy : ∑ k ∈ Finset.range M, d * Real.rpow (g k) (-11/10 : ℝ) ≤ 12 :=
    TriangleB.decay M hd hd1 hx1
  have hp (k : ℕ) (hk : k ∈ Finset.range M) :
      ‖(d : ℂ) * J (g k) - c * ((d / g k : ℝ) : ℂ)‖ ≤
        C1 * (d * Real.rpow (g k) (-11/10 : ℝ)) + (C2+2) * e k := by
    have hgk := hg k
    rw [Complex.ofReal_div, show (d:ℂ)*J (g k) - c*((d:ℂ)/(g k:ℂ)) =
      (d:ℂ)*(J (g k)-c/(g k:ℂ)) by ring, norm_mul, Complex.norm_of_nonneg hd.le]
    by_cases h : g k < 2*a ∨ b/2 < g k
    · have hjk := ho k (Finset.mem_range.mp hk) h
      have hc : ‖c/(g k:ℂ)‖ ≤ 2 / g k := by
        rw [norm_div, Complex.norm_of_nonneg hgk.le]
        gcongr
      dsimp only [e]
      rw [ite_eq_left h]
      have hle : ‖J (g k)-c/(g k:ℂ)‖ ≤ C2/g k + 2/g k := by
        linarith [norm_sub_le (J (g k)) (c/(g k:ℂ))]
      apply (mul_le_mul_of_nonneg_left hle hd.le).trans
      rw [show d*(C2/g k + 2/g k) = (C2+2)*(d/g k) by ring]
      exact le_add_of_nonneg_left (mul_nonneg hc1 (mul_nonneg hd.le (Real.rpow_nonneg hgk.le _)))
    · dsimp only [e]
      rw [ite_eq_right h, mul_zero, add_zero, mul_left_comm C1]
      push Not at h
      exact mul_le_mul_of_nonneg_left (hj k (Finset.mem_range.mp hk) h.1 h.2) hd.le
  have hs : ‖(d:ℂ) * S - c * (H:ℂ)‖ ≤ C1 * 12 + (C2+2)*4 := by
    unfold S H
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hp).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum _ _ (C2+2)]
    gcongr <;> assumption
  have herr : ‖(d:ℂ)*S - c * (Real.log (b/a):ℂ)‖ ≤ 10 + 12*C1 + 4*C2 := by
    have ht : ‖c * ((H - Real.log (b/a) : ℝ) : ℂ)‖ ≤ 2*1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      gcongr
    rw [show (d:ℂ)*S - c * (Real.log (b/a):ℂ) = (d:ℂ)*S - c * (H:ℂ) +
        c * ((H - Real.log (b/a) : ℝ) : ℂ) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hd' : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  change ‖(1/(d:ℂ)) * S - 1/(d:ℂ)^2 * c * (Real.log (b/a):ℂ)‖ ≤ _
  rw [show (1/(d:ℂ)) * S - 1/(d:ℂ)^2 * c * (Real.log (b/a):ℂ) =
        (((1/d^2:ℝ):ℂ))*((d:ℂ)*S - c * (Real.log (b/a):ℂ)) by
          push_cast
          field_simp
          <;> ring,
      norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 1 / d^2)]
  exact mul_le_mul_of_nonneg_left herr (by positivity)
