import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperPeriod

/-!
The real breakpoints of the taper need not lie on the sampling lattice.
A second difference of a translated positive part meets at most two
lattice points. This gives uniform estimates even after a real dilation.
-/
noncomputable section
namespace Dwork.FKM.Taper
open Finset Dwork.Tau

private def corner (b : ℝ) (x : ℤ) : ℝ := max (b-x) 0

private def edge (b : ℝ) (x : ℤ) : ℝ :=
  corner b (x+1) + corner b (x-1) - 2*corner b x

private lemma edge_eq (b : ℝ) (x : ℤ) :
    edge b x = max (1 - |b-x|) 0 := by
  simp only [edge, corner, Int.cast_add, Int.cast_one, Int.cast_sub]
  rcases le_total 0 (b-x) with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left (by linarith : 0 ≤ b-((x:ℝ)-1)), max_eq_left ht]
    rcases le_total 1 (b-(x:ℝ)) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  rw [abs_of_nonpos ht, max_eq_right (by linarith : b-((x:ℝ)+1) ≤ 0), max_eq_right ht]
  simp only [show b-((x:ℝ)-1) = 1 - -(b-x) by ring]
  ring

private lemma edge_sum (s : Finset ℤ) (b : ℝ) : (∑ x ∈ s, |edge b x|) ≤ 2 := by
  let r := s.filter (fun x => edge b x ≠ 0)
  have hs : r ⊆ {⌊b⌋, ⌊b⌋+1} := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [edge_eq] at h
    have hx' := abs_lt.mp (show |b-x| < 1 from
      lt_of_not_ge fun h' => h (max_eq_right (by linarith)))
    have h₁ : x-1 ≤ ⌊b⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have h₂ : ⌊b⌋ < x+1 := Int.floor_lt.mpr (by push_cast; linarith)
    rw [mem_insert, mem_singleton]; omega
  have hc : r.card ≤ 2 :=
    (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  calc
    _ = ∑ x ∈ r, |edge b x| := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro x hx h
      exact abs_eq_zero.mpr (not_ne_iff.mp fun hn => h (mem_filter.mpr ⟨hx,hn⟩))
    _ ≤ ∑ _x ∈ r, (1:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [edge_eq, abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [abs_nonneg (b-x)]) zero_le_one
    _ ≤ 2 := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc

private lemma from_corner {T : ℝ} (hT : 0 < T) (x : ℤ) :
    T * chi T x = corner (2*T) x - corner T x + corner (2*T) (-x) - corner T (-x) - T := by
  simp only [chi, corner, Int.cast_neg, mul_div_cancel₀ _ hT.ne']
  rcases le_total 0 (x:ℝ) with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith : 0 ≤ 2*T - -(x:ℝ)),
      max_eq_left (by linarith : 0 ≤ T - -(x:ℝ))]
    ring
  rw [abs_of_nonpos h, max_eq_left (by linarith : 0 ≤ 2*T - (x:ℝ)),
    max_eq_left (by linarith : 0 ≤ T - (x:ℝ))]
  ring

def second (T : ℝ) (x : ℤ) : ℝ := 2 * chi T x - chi T (x + 1) - chi T (x - 1)

private lemma second_eq {T : ℝ} (hT : 0 < T) (x : ℤ) :
    T * second T x = edge T x + edge T (-x) - edge (2*T) x - edge (2*T) (-x) := by
  rw [second, mul_sub, mul_sub, mul_left_comm, from_corner hT, from_corner hT, from_corner hT]
  simp only [edge, show -(x+1) = -x-1 by omega, show -(x-1) = -x+1 by omega]
  ring

theorem second_le {T : ℝ} (hT : 0 < T) (s : Finset ℤ) :
    (∑ x ∈ s, |second T x|) ≤ 8 / T := by
  have hn (b : ℝ) : (∑ x ∈ s, |edge b (-x)|) ≤ 2 := by
    simpa using edge_sum (s.map (Equiv.neg ℤ).toEmbedding) b
  rw [le_div_iff₀ hT, mul_comm, mul_sum]
  calc
    _ ≤ ∑ x ∈ s, (|edge T x| + |edge T (-x)| + |edge (2*T) x| + |edge (2*T) (-x)|) := by
      refine sum_le_sum fun x _ => ?_
      rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT, second_eq hT]
      exact (abs_sub _ _).trans (add_le_add_left
        ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ 8 := by
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
      linarith [edge_sum s T, edge_sum s (2*T), hn T, hn (2*T)]

def ext (T : ℝ) : Finset ℤ :=
  Icc (-⌊2*T⌋₊ - 1:ℤ) (⌊2*T⌋₊ + 1)

lemma ext_bound {T : ℝ} (hT : 1/2 ≤ T) {x : ℤ} (hx : x ∈ ext T) :
    |(x:ℝ)| ≤ 4*T := by
  have h : |x| ≤ (⌊2*T⌋₊:ℤ)+1 := by
    rw [abs_le]
    obtain ⟨h1,h2⟩ := mem_Icc.mp hx
    omega
  have h' : |(x:ℝ)| ≤ (⌊2*T⌋₊:ℝ) + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (by linarith : 0 ≤ 2*T)]

private lemma transform_shift {T : ℝ} (hT : 0 < T) (ξ : ℝ) (s : ℤ) (hs : |s| ≤ 1) :
    ∑ x ∈ ext T, (chi T (x+s):ℂ) * expo (ξ*x) = expo (-ξ*s) * hat T ξ := by
  let F (x : ℤ) := (chi T x:ℂ) * expo (ξ*x)
  have hsub : band T ⊆ (ext T).map (Equiv.addRight s).toEmbedding := by
    intro x hx
    refine mem_map.mpr ⟨x-s,?_,by simp⟩
    rw [ext,mem_Icc]; rw [band,mem_Icc] at hx; rw [abs_le] at hs
    omega
  have heq : hat T ξ = ∑ x ∈ ext T, F (x+s) := by
    change (∑ x ∈ band T, F x) = _
    rw [sum_subset hsub, sum_map]
    · rfl
    · intro x _ hx
      have hz := chi_vanish (le_of_not_ge (mt (mem_band hT).mpr hx))
      simp [F,hz]
  rw [heq, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only [F]
  rw [mul_left_comm, ← expo_add, Int.cast_add]
  congr 2
  ring

def dist (ξ : ℝ) := ‖expo ξ - 1‖

lemma dist_sq (ξ : ℝ) :
    ((dist ξ:ℂ)^2) = 2 - expo ξ - expo (-ξ) := by
  have hconj : (starRingEnd ℂ) (expo ξ) = expo (-ξ) := by
    rw [expo, ← Complex.exp_conj, expo]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    congr 1
    ring
  have hprod : expo ξ * expo (-ξ) = 1 := by
    rw [← expo_add, add_neg_cancel, expo_zero]
  rw [dist, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj, map_sub,
    map_one, hconj]
  linear_combination hprod

theorem transform_second {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    ∑ x ∈ ext T, (second T x : ℂ) * expo (ξ*x) = (dist ξ:ℂ)^2 * hat T ξ := by
  simp only [second, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  have h0 := transform_shift hT ξ 0 (by norm_num)
  have h1 := transform_shift hT ξ 1 (by norm_num)
  have h2 := transform_shift hT ξ (-1) (by norm_num)
  simp only [add_zero,Int.cast_zero,mul_zero,expo_zero,one_mul] at h0
  simp only [Int.cast_one,mul_one] at h1
  simp only [← sub_eq_add_neg,Int.cast_neg,Int.cast_one,mul_neg_one,neg_neg] at h2
  rw [h0,h1,h2,dist_sq]
  ring

theorem dist_nonneg (ξ : ℝ) : 0 ≤ dist ξ := norm_nonneg _

private lemma as_exp (x : ℝ) :
    expo x = Complex.exp (Complex.I * ((↑(2*Real.pi*x):ℂ))) := by
  rw [expo]
  push_cast
  congr 1
  ring

theorem expo_diff (ξ ζ : ℝ) :
    ‖expo ξ - expo ζ‖ ≤ 8 * |ξ-ζ| := by
  have h : expo ξ - expo ζ = (expo (ξ-ζ) - 1) * expo ζ := by
    rw [sub_mul, ← expo_add, sub_add_cancel, one_mul]
  rw [h, norm_mul, norm_expo, mul_one, as_exp]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*Real.pi)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)

theorem dist_diff (ξ ζ : ℝ) :
    |dist ξ - dist ζ| ≤ 8 * |ξ-ζ| := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact expo_diff _ _

private lemma dist_lb {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2/3) :
    2*x ≤ dist x := by
  have hpi := Real.pi_pos
  have hs (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1/2) : 2*y ≤ Real.sin (Real.pi*y) := by
    refine le_trans (le_of_eq ?_) (Real.mul_le_sin
      (by positivity : 0 ≤ Real.pi*y) (by nlinarith : Real.pi*y ≤ Real.pi/2))
    field_simp
  rw [dist, as_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*Real.pi*x/2 = Real.pi*x by ring]
  refine le_trans ?_ (le_abs_self _)
  rcases le_total x (1/2:ℝ) with h|h
  · linarith [hs x hx h]
  have h' := hs (1-x) (by linarith) (by linarith)
  rw [mul_one_sub Real.pi, Real.sin_pi_sub] at h'
  linarith

theorem dist_lower {x : ℝ} (hx : |x| ≤ 2/3) : 2 * |x| ≤ dist x := by
  have h := dist_lb (abs_nonneg _) hx
  rcases le_total 0 x with h0|h0
  · simpa only [abs_of_nonneg h0] using h
  have he : dist (-x) = dist x := by
    have hp : (expo (-x)-1)*expo x = 1-expo x := by
      rw [sub_mul, ← expo_add, neg_add_cancel, expo_zero, one_mul]
    have hn := congrArg norm hp
    rw [norm_mul, norm_expo,mul_one,norm_sub_rev 1 (expo x)] at hn
    exact hn
  rwa [abs_of_nonpos h0, ← he, ← abs_of_nonpos h0]

theorem decay_quad {T : ℝ} (hT : 0 < T) (ξ : ℝ) :
    dist ξ ^ 2 * ‖hat T ξ‖ ≤ 8 / T := by
  have h := norm_sum_le (ext T) (fun x => (second T x : ℂ) * expo (ξ*x))
  rw [transform_second hT, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (dist_nonneg _)] at h
  refine h.trans ?_
  simpa only [norm_mul, norm_expo, mul_one, Complex.norm_real, Real.norm_eq_abs]
    using second_le hT (ext T)

theorem decay_lin {T : ℝ} (hT : 1/2 ≤ T) (ξ : ℝ) : dist ξ * ‖hat T ξ‖ ≤ 8 := by
  have ht : 0 < T := by linarith
  have hs : (dist ξ * ‖hat T ξ‖)^2 ≤ 48 := by
    rw [mul_pow, sq ‖hat T ξ‖, ← mul_assoc]
    refine (mul_le_mul (decay_quad ht _) (norm_hat_le hT _) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
    norm_num
  nlinarith

end Dwork.FKM.Taper

namespace Dwork.FKM
open Taper

theorem norm_twHat_mul_le {Q T : ℝ} (hQ : 0<Q) (hT : 1/2 ≤ T) (j : ℤ) :
    ‖twHat Q T 0 j‖ * |(j:ℝ)| ≤ 20*Q := by
  by_cases hj : 2*(Q/3) ≤ |(j:ℝ)|
  · rw [twHat,chi_vanish hj,Complex.ofReal_zero,zero_mul,norm_zero,zero_mul]
    positivity
  have hdist := dist_lower (x := (j:ℝ)/Q) (by
    rw [abs_div,abs_of_pos hQ,div_le_iff₀ hQ];linarith)
  have h := mul_le_mul_of_nonneg_right hdist (norm_nonneg (hat T ((j:ℝ)/Q)))
  have hh := h.trans (decay_lin hT _)
  rw [abs_div,abs_of_pos hQ,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hQ] at hh
  rw [twHat, norm_mul, Complex.norm_real, Real.norm_eq_abs, zero_add]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (norm_nonneg _) (chi_abs_le_one (by positivity) _))
    (abs_nonneg _)).trans ?_
  nlinarith

theorem norm_twHat_div_le {Q T : ℝ} (hQ : 0<Q) (hT : 1/2 ≤ T) {j : ℤ} (hj : j ≠ 0) :
    ‖twHat Q T 0 j‖ ≤ 20*Q / |(j:ℝ)| :=
  (le_div_iff₀ (by positivity)).mpr (norm_twHat_mul_le hQ hT j)

end Dwork.FKM
