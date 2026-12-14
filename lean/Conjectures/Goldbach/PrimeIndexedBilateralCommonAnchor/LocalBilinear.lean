import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.PolynomialArcs
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIVaughan

open Finset Filter
namespace BilateralAnchor

noncomputable def bilinearCut (N : ℕ) := ⌊arcScale N⌋₊

theorem long_rows : ∀ᶠ N : ℕ in atTop, 128 * H N ≤ N := by
  have ht := (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 128, eventually_ge_atTop 1] with N hN hn
  change (128 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) at hN
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hfloor : (H N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) (1 / 10 : ℝ))
  have hlarge : (128 : ℝ) * H N ≤ N := by
    calc
      _ ≤ (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
        mul_le_mul hN hfloor (by positivity) (by positivity)
      _ = N := by
        rw [← Real.rpow_add hp, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num, Real.rpow_one]
  exact_mod_cast hlarge

theorem local_region {N L t : ℕ} (hN : 128 * H N ≤ N)
    (ht : N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) :
    windows N L t ⊆ Icc (N/6) N := by
  intro n hn
  rw [add_mul,one_mul] at ht
  rcases mem_union.mp hn with h | h
  · obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨by omega,h₂.trans (min_le_left ..)⟩
  · obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem inner_neg (N : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) :
    innerFar N (-r) ↔ innerFar N r := by
  have h (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa only [map_sub, map_one] using Complex.norm_conj (1 - z)
  simp only [innerFar, mul_neg, AddChar.map_neg_eq_conj, h]

set_option maxRecDepth 8192 in
theorem local_sizes :
    ∀ᶠ N : ℕ in atTop,
      let U := bilinearCut N
      let T := arcScale N
      1 ≤ U ∧ U * U ≤ N ∧ U < N / 6 ∧ (U:ℝ) ≤ T ∧
        8 * (U:ℝ)^2 * Real.log N / (T^5 / (H N:ℝ)) ≤ peakSize N / 4 := by
  filter_upwards [long_rows, eventually_height, scale_bounds, log_power_le_arcBudget 208,
    scale_tendsto.eventually_ge_atTop 128] with N hN hn hs hp ht
  let T := arcScale N
  let U := bilinearCut N
  let X := Real.log N
  let h := (H N:ℝ)
  have ht' : 1 ≤ T := (by norm_num : (1:ℝ) ≤ 128).trans ht
  have ht0 : 0 < T := zero_lt_one.trans_le ht'
  obtain ⟨_,_,_,hx,_,_,hv,_,_,_,hh,_⟩ := hs
  have hX : X^208 ≤ T := hp.trans hv
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have hh' : 0 < h := Nat.cast_pos.mpr hn.2.2
  have hu : (U:ℝ) ≤ T := Nat.floor_le ht0.le
  have hu' : 1 ≤ U := Nat.le_floor (by simpa using ht')
  have hu2 : U * U ≤ H N := by
    have he : (U:ℝ)^2 ≤ (H N:ℝ) := (pow_le_pow_left₀ (Nat.cast_nonneg U) hu 2).trans
      ((pow_le_pow_right₀ ht' (by decide : 2 ≤ 99)).trans hh)
    rw [sq] at he
    exact_mod_cast he
  have hule : U ≤ U * U := Nat.le_mul_of_pos_left _ hu'
  refine ⟨hu',by change U * U ≤ N; omega,by change U < N / 6; omega, hu, ?_⟩
  change 8 * (U:ℝ)^2 * X / (T^5 / h) ≤ h / (4*X^207) / 4
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2)
      (by norm_num : (0:ℝ) ≤ 8)) hx'.le) (by positivity)).trans ?_
  have hsq : 128 ≤ T^2 := ht.trans (le_self_pow₀ ht' (by decide))
  have hpay := mul_le_mul hsq hX (by positivity) (sq_nonneg _)
  field_simp
  linarith only [hpay]

end BilateralAnchor

open Filter Finset
namespace BilateralAnchor

noncomputable def leftWindow (N L t : ℕ) :=
  (outerWindow N L t).filter fun n => n ≤ t * H N - 5 * H N

noncomputable def rightWindow (N L t : ℕ) :=
  (outerWindow N L t).filter fun n => t * H N + 6 * H N ≤ n ∧ n ≤ t * H N + 13 * H N

theorem peak_nonneg (N : ℕ) : 0 ≤ peakSize N :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg (Real.log_natCast_nonneg _) _))

set_option maxRecDepth 8192 in
theorem center_peak {N L t : ℕ} [NeZero L] (hl : 25 * H N < L) (hn : 36 * H N + 6 ≤ N)
    (r : ZMod L) (h₀ : w 0 = 0) (hN : w N = 0)
    (hc : peakSize N < ‖ZMod.dft (fun z => (center N L t w z : ℂ)) r‖) :
    ∃ a b, Icc a b ⊆ innerWindow N t ∧ peakSize N < ‖arcSum r w a b‖ := by
  by_contra! h
  exact hc.not_ge (center_sum_bound N L t r w (peakSize N) (peak_nonneg _) h₀ hN hl hn h)

set_option maxRecDepth 8192 in
theorem left_peak {N L t : ℕ} [NeZero L] (r : ZMod L) (h₀ : w 0 = 0) (hN : w N = 0)
    (hc : peakSize N < ‖ZMod.dft (fun z => (wing N L t (leftPart N t w) z : ℂ)) r‖) :
    ∃ a b, Icc a b ⊆ leftWindow N L t ∧ peakSize N < ‖arcSum (-r) w a b‖ := by
  by_contra! h
  apply hc.not_ge
  apply wing_sum_bound N L t r _ _ (peak_nonneg _) (by simp [leftPart, h₀]) (by simp [leftPart, hN])
  intro a b hs
  let m := t * H N - 5 * H N
  have he : (Icc a b).filter (fun n => n ≤ m) = Icc a (min b m) := by
    ext n
    simp only [mem_Icc, mem_filter, le_min_iff, and_assoc]
  have hh := h a (min b m) (by rw [← he]; exact filter_subset_filter _ hs)
  rw [arcSum, ← he, sum_filter] at hh
  simpa only [leftPart, m, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
    zero_mul] using hh

set_option maxRecDepth 8192 in
theorem right_peak {N L t : ℕ} [NeZero L] (r : ZMod L) (h₀ : w 0 = 0) (hN : w N = 0)
    (hc : peakSize N < ‖ZMod.dft (fun z => (wing N L t (rightPart N t w) z : ℂ)) r‖) :
    ∃ a b, Icc a b ⊆ rightWindow N L t ∧ peakSize N < ‖arcSum (-r) w a b‖ := by
  by_contra! h
  apply hc.not_ge
  apply wing_sum_bound N L t r _ _ (peak_nonneg _) (by simp [rightPart, h₀]) (by simp [rightPart, hN])
  intro a b hs
  let p := t * H N + 6 * H N
  let q := t * H N + 13 * H N
  have he : (Icc a b).filter (fun n => p ≤ n ∧ n ≤ q) = Icc (max a p) (min b q) := by
    ext n
    simp only [mem_Icc, mem_filter, le_min_iff, max_le_iff]
    exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩
  have hh := h (max a p) (min b q) (by rw [← he]; exact filter_subset_filter _ hs)
  rw [arcSum, ← he, sum_filter] at hh
  simpa only [rightPart, p, q, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
    zero_mul] using hh

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

theorem local_geom (a b d x y : ℕ) {L : ℕ} [NeZero L] (r : ZMod L)
    (hd : 0 < d) (δ : ℝ) (hδ : 0 < δ)
    (hf : δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) :
    ‖∑ k ∈ Icc x y, if d * k ∈ Icc a b then
      ZMod.stdAddChar (((d * k : ℕ) : ZMod L) * r) else 0‖ ≤ 2 / δ := by
  let A := max a (d * x)
  let B := min b (d * y)
  have he (k : ℕ) :
      k ∈ (Icc x y).filter (fun k => d * k ∈ Icc a b) ↔
        d * k ∈ Icc A B := by
    simp only [A, B, mem_filter, mem_Icc, max_le_iff, le_min_iff, mul_le_mul_iff_right₀ hd]
    tauto
  rw [← sum_filter]
  refine le_trans (le_of_eq (congrArg norm ?_)) (far_divisor r δ hδ d hd hf A B)
  apply sum_nbij' (fun k => d * k) (fun n => n / d)
  · exact fun k hk => mem_filter.mpr ⟨(he k).mp hk, dvd_mul_right d k⟩
  · intro n hn
    rw [he, Nat.mul_div_cancel' (mem_filter.mp hn).2]
    exact (mem_filter.mp hn).1
  · exact fun k _ => Nat.mul_div_cancel_left k hd
  · exact fun n hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => rfl

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

noncomputable def localII (N U a b : ℕ) {L : ℕ} [NeZero L] (r : ZMod L) : ℂ :=
  ∑ m ∈ Ioc U (N / U), (ArithmeticFunction.vonMangoldt m : ℂ) *
    ∑ k ∈ Ioc U (N / m), (MrtTt2018.vaughanTypeIICoeff U k : ℂ) *
      (if m*k ∈ Icc a b then ZMod.stdAddChar (((m*k : ℕ) : ZMod L) * r) else 0)

private theorem local_typeI_bound {U T : ℕ} (hT : T ≤ U * U)
    {B : ℝ} (hb : 0 ≤ B) (g : ℕ → ℂ) (hg : ∀ d ∈ Icc 1 T, ‖g d‖ ≤ B) :
    ‖∑ d ∈ Icc 1 T, g d‖ ≤ (U : ℝ)^2 * B := by
  refine (norm_sum_le_of_le _ hg).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hb

theorem vaughan_local (N U a b : ℕ) {L : ℕ} [NeZero L] (r : ZMod L)
    (hU : 1 ≤ U) (hUN : U * U ≤ N) (ha : Icc a b ⊆ Ioc U N)
    (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ d : ℕ, 0 < d → d ≤ U * U → δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * r)‖) :
    ‖arcSum r ArithmeticFunction.vonMangoldt a b - localII N U a b r‖ ≤
      8 * (U : ℝ)^2 * Real.log N / δ := by
  let F := fun n : ℕ => if n ∈ Icc a b then ZMod.stdAddChar ((n : ZMod L) * r) else 0
  have hsum : arcSum r ArithmeticFunction.vonMangoldt a b =
      ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * F n := by
    have he : (Icc 1 N).filter (fun n => n ∈ Icc a b) = Icc a b := by
      ext n
      rw [mem_filter, and_iff_right_iff_imp]
      intro hn
      exact mem_Icc.mpr ⟨hU.trans (mem_Ioc.mp (ha hn)).1.le, (mem_Ioc.mp (ha hn)).2⟩
    simp only [F, mul_ite, mul_zero, ← sum_filter, he, arcSum]
  have hsmall : (∑ n ∈ Icc 1 (min U N), (ArithmeticFunction.vonMangoldt n : ℂ) * F n) = 0 := by
    refine sum_eq_zero fun n hn => ?_
    have hl := (mem_Icc.mp hn).2.trans (min_le_left _ _)
    have hnot : n ∉ Icc a b := fun h => not_lt_of_ge hl (mem_Ioc.mp (ha h)).1
    simp only [F, ite_eq_right hnot, mul_zero]
  have hUU : U ≤ U * U := by simpa using Nat.mul_le_mul_left U hU
  have hN : 1 ≤ N := hU.trans (hUU.trans hUN)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hB : 0 ≤ 2 * Real.log N * (2 / δ) := by positivity
  have hgeom (d : ℕ) (hd : 0 < d) (hdu : d ≤ U * U) (x y : ℕ) :
      ‖∑ k ∈ Icc x y, F (d*k)‖ ≤ 2 / δ :=
    local_geom a b d x y r hd δ hδ (hf d hd hdu)
  rw [hsum, MrtTt2018.vaughan_sum_identity hU hU, hsmall, zero_add]
  have hII : localII N U a b r = ∑ m ∈ Ioc U (N / U),
      (ArithmeticFunction.vonMangoldt m : ℂ) * ∑ k ∈ Ioc U (N / m),
        (MrtTt2018.vaughanTypeIICoeff U k : ℂ) * F (m*k) := rfl
  rw [hII, add_sub_cancel_right]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (local_typeI_bound hUU hB _ ?_)
    (local_typeI_bound (le_refl (U * U)) hB _ ?_)).trans ?_
  · intro d hd
    obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
    have hm : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact MrtTt2018.abs_moebius_le_one d
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ?_
    by_cases hab : U / d + 1 ≤ N / d
    · refine (MrtTt2018.norm_sum_log_mul_le (Nat.succ_pos (U / d)) hab
        (fun k => F (d*k)) (by positivity : 0 ≤ 2 / δ)
        (fun t _ => hgeom d hd1 (hdU.trans hUU) _ t)).trans ?_
      have hpos : (0 : ℝ) < (N / d : ℕ) :=
        Nat.cast_pos.mpr ((Nat.succ_pos (U / d)).trans_le hab)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos (Nat.cast_le.mpr (Nat.div_le_self N d))) (by norm_num))
        (by positivity)
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab), sum_empty, norm_zero]
      exact hB
  · intro d hd
    obtain ⟨hd1, hdU⟩ := mem_Icc.mp hd
    have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hgeom d hd1 hdU _ _) (norm_nonneg _) (by positivity)
    exact (MrtTt2018.abs_vaughanConvCoeff_le_log U U d).trans
      ((Real.log_le_log hpos (Nat.cast_le.mpr (hdU.trans hUN))).trans (by linarith))
  · exact le_of_eq (by ring)

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

/-- The gap to the next power is at least the square root of the smaller
power, for each fixed exponent at least two. -/
private theorem trim_spacing {p q e : ℕ} (hp : 1 ≤ p) (hpq : p < q) (he : 2 ≤ e) :
    p^e ≤ (q^e - p^e)^2 := by
  cases e with
  | zero => omega
  | succ e =>
    have hgap : p^e ≤ q^(e+1) - p^(e+1) := by
      have h : p^e * (p+1) ≤ q^e * q := Nat.mul_le_mul (Nat.pow_le_pow_left hpq.le e) hpq
      rw [mul_add, mul_one] at h
      rw [pow_succ, pow_succ]
      omega
    refine le_trans ?_ (Nat.pow_le_pow_left hgap 2)
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp (by omega)

private theorem trim_short {N : ℕ} (hh : 10 ≤ H N) : (65 * H N)^2 < N / 6 := by
  have hsize : H N ^ 10 ≤ N := by
    have hf : (H N : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hf 10
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)] at h
    norm_num at h
    exact_mod_cast h
  have hlarge : 30000 * H N ^ 2 ≤ H N ^ 10 := by
    rw [show 10 = 8 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (le_trans (by norm_num : 30000 ≤ 10^8)
      (Nat.pow_le_pow_left hh 8))
  have hpos : 0 < H N ^ 2 := by positivity
  rw [mul_pow]
  omega

/-- Map each higher prime power in the interval to its exponent. The
spacing bound makes this an injection into a logarithmic range. -/
private theorem trim_card {N a b : ℕ} (hh : 10 ≤ H N) (hs : Icc a b ⊆ Icc (N/6) N)
    (hc : (Icc a b).card ≤ 65 * H N) :
    (((Icc a b).filter (fun n => IsPrimePow n ∧ ¬n.Prime)).card : ℝ) ≤ 2 * Real.log N := by
  let E := (Icc a b).filter (fun n => IsPrimePow n ∧ ¬n.Prime)
  let e := fun n : ℕ => n.factorization n.minFac
  have hpow (n : ℕ) (hn : n ∈ E) : n.minFac ^ e n = n :=
    (mem_filter.mp hn).2.1.minFac_pow_factorization_eq
  have hprime (n : ℕ) (hn : n ∈ E) : n.minFac.Prime :=
    Nat.minFac_prime (mem_filter.mp hn).2.1.one_lt.ne'
  have he (n : ℕ) (hn : n ∈ E) : 2 ≤ e n := by
    have h := hpow n hn
    by_contra hsmall
    rcases (show e n = 0 ∨ e n = 1 by omega) with h₀ | h₁
    · rw [h₀, pow_zero] at h
      exact (mem_filter.mp hn).2.1.one_lt.ne h
    · rw [h₁, pow_one] at h
      exact (mem_filter.mp hn).2.2 (h ▸ hprime n hn)
  have hupper (n : ℕ) (hn : n ∈ E) : (e n : ℝ) ≤ 2 * Real.log N := by
    have hn' := (mem_Icc.mp (hs (mem_filter.mp hn).1)).2
    have hle : 2 ^ e n ≤ N :=
      (Nat.pow_le_pow_left (hprime n hn).two_le _).trans ((hpow n hn).le.trans hn')
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ e n)
      (show (2 : ℝ)^e n ≤ N by exact_mod_cast hle)
    rw [Real.log_pow] at h
    have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith only [h, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (e n))]
  have hle (n m : ℕ) (hn : n ∈ E) (hm : m ∈ E) (heq : e n = e m) : m ≤ n := by
    by_contra h
    have hpq : n.minFac < m.minFac := by
      by_contra h'
      have hle := Nat.pow_le_pow_left (le_of_not_gt h') (e m)
      rw [hpow m hm, ← heq, hpow n hn] at hle
      exact h hle
    have hgap := trim_spacing (hprime n hn).one_le hpq (he n hn)
    rw [hpow n hn, heq, hpow m hm] at hgap
    have hna := (mem_Icc.mp (mem_filter.mp hn).1).1
    have hmb := (mem_Icc.mp (mem_filter.mp hm).1).2
    have hlow := (mem_Icc.mp (hs (mem_filter.mp hn).1)).1
    rw [Nat.card_Icc] at hc
    have hd : m - n ≤ 65 * H N := by omega
    exact (trim_short hh).not_ge (hlow.trans (hgap.trans (Nat.pow_le_pow_left hd 2)))
  have hcard : E.card ≤ (Ioc 0 ⌊2 * Real.log N⌋₊).card := by
    apply card_le_card_of_injOn e
    · intro n hn
      exact mem_Ioc.mpr ⟨lt_of_lt_of_le (by decide : 0 < 2) (he n hn),
        Nat.le_floor (hupper n hn)⟩
    · intro n hn m hm heq
      exact le_antisymm (hle m n hm hn heq.symm) (hle n m hn hm heq)
  rw [Nat.card_Ioc, Nat.sub_zero] at hcard
  exact (Nat.cast_le.mpr hcard).trans
    (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)))

theorem power_trim : ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [NeZero L], ∀ r : ZMod L,
    ∀ a b : ℕ, Icc a b ⊆ Icc (N/6) N → (Icc a b).card ≤ 65 * H N →
      ‖arcSum r w a b - arcSum r ArithmeticFunction.vonMangoldt a b‖ ≤ peakSize N / 4 := by
  filter_upwards [scale_bounds, log_power_le_arcBudget 209,
    scale_tendsto.eventually_ge_atTop 32] with N hs hp ht
  obtain ⟨_, _, _, hlog, _, _, hb, _, _, _, hH, _⟩ := hs
  have hT : 1 ≤ arcScale N := by linarith
  have hh : 10 ≤ H N := by
    have h := pow_le_pow_right₀ hT (by decide : 1 ≤ 99)
    rw [pow_one] at h
    exact_mod_cast (show (10 : ℝ) ≤ H N by linarith)
  have hpos : 0 < Real.log N := zero_lt_one.trans_le hlog
  intro L _ r a b hsub hc
  rw [← arcSum_sub, arcSum]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, AddChar.norm_apply, mul_one]
  calc
    _ ≤ ∑ n ∈ Icc a b, if IsPrimePow n ∧ ¬n.Prime then Real.log N else 0 := by
      refine sum_le_sum fun n hn => ?_
      by_cases hp : n.Prime
      · simp [w, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
      rw [w, ite_eq_right hp, zero_sub, abs_neg,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      by_cases hpp : IsPrimePow n
      · rw [ite_eq_left ⟨hpp, hp⟩]
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hpp.pos) (Nat.cast_le.mpr (mem_Icc.mp (hsub hn)).2))
      · simp [hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
    _ ≤ 2 * Real.log N * Real.log N := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (trim_card hh hsub hc) hpos.le
    _ ≤ _ := by
      rw [peakSize, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
      calc
        _ = 32 * (Real.log N)^209 := by ring
        _ ≤ arcScale N * arcScale N :=
          mul_le_mul ht (hp.trans hb) (by positivity) (by linarith)
        _ ≤ _ := by rw [← sq]; exact (pow_le_pow_right₀ hT (by decide : 2 ≤ 99)).trans hH

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

/-- A fixed interval and a fixed complex value work for the entire family
of bilinear sums as both lower cutoffs vary together. -/
def typeIIPeak (N : ℕ) (I : Finset ℕ) {L : ℕ} [NeZero L] (s : ZMod L) : Prop :=
  ∃ a b : ℕ, Icc a b ⊆ I ∧ ∃ z : ℂ, peakSize N < ‖z‖ ∧
    ∀ U ∈ Icc 1 (bilinearCut N),
      ‖z - localII N U a b s‖ ≤ peakSize N / 2 ∧ peakSize N / 2 < ‖localII N U a b s‖

def typeIITriple (N L t : ℕ) [Fact L.Prime] : Prop :=
  ∃ r k : ZMod L, stepArc N r ∧ polyFar N k ∧ innerFar N k ∧
    innerFar N (r / 6 - 2*k) ∧ innerFar N (k - r / 6) ∧
    typeIIPeak N (innerWindow N t) (r / 6 - 2*k) ∧
    typeIIPeak N (leftWindow N L t) (-k) ∧
    typeIIPeak N (rightWindow N L t) (-(k - r / 6))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem typeII_window :
    ∀ᶠ N : ℕ in atTop, ∀ (L : ℕ) [NeZero L], L ≤ 50 * H N →
      ∀ t : ℕ, (N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        ∀ I ⊆ windows N L t, ∀ s : ZMod L, innerFar N s →
          (∃ a b, Icc a b ⊆ I ∧ peakSize N < ‖arcSum s w a b‖) →
            typeIIPeak N I s := by
  filter_upwards [long_rows, eventually_height, local_sizes, power_trim, scale_tendsto.eventually_gt_atTop 0]
    with N hlong hh hs htrim ht
  rintro L _ hu t hrow I hI s hfar ⟨a,b,hab,hz⟩
  have hwin := hab.trans hI
  have hsub := hwin.trans (local_region hlong hrow)
  have hcard := (card_le_card hwin).trans (windows_card N L t hh.2.2 hu)
  obtain ⟨_, hU, hsmall, hcut, hpay⟩ := hs
  have hpow := htrim L s a b hsub hcard
  let δ := (arcScale N)^5 / (H N : ℝ)
  have hδ : 0 < δ := div_pos (pow_pos ht _) (Nat.cast_pos.mpr hh.2.2)
  refine ⟨a,b,hab,arcSum s w a b,hz,?_⟩
  intro U hu'
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hu'
  have hle := Nat.mul_le_mul h₂ h₂
  have hIcc : Icc a b ⊆ Ioc U N := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hsub hn)
    exact mem_Ioc.mpr ⟨h₂.trans_lt (hsmall.trans_le hlo),hhi⟩
  have hmul : ∀ d : ℕ, 0 < d → d ≤ U * U →
      δ ≤ ‖1 - ZMod.stdAddChar ((d : ZMod L) * s)‖ := by
    intro d hd hd'
    apply hfar d hd
    have hdc : (d:ℝ) ≤ (bilinearCut N : ℝ)^2 := by
      rw [sq]
      exact_mod_cast hd'.trans hle
    exact hdc.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcut 2)
  have htype : ‖arcSum s ArithmeticFunction.vonMangoldt a b - localII N U a b s‖ ≤
      peakSize N / 4 := by
    refine (vaughan_local N U a b s h₁ (hle.trans hU) hIcc δ hδ hmul).trans ?_
    refine le_trans ?_ hpay
    have hlog := Real.log_natCast_nonneg N
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₂) 2)
        (by norm_num : (0:ℝ) ≤ 8)) hlog) hδ.le
  have herr : ‖arcSum s w a b - localII N U a b s‖ ≤ peakSize N / 2 := by
    have htri := norm_add_le (arcSum s w a b - arcSum s ArithmeticFunction.vonMangoldt a b)
      (arcSum s ArithmeticFunction.vonMangoldt a b - localII N U a b s)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri,hpow,htype]
  refine ⟨herr, ?_⟩
  have htri := norm_add_le (arcSum s w a b - localII N U a b s) (localII N U a b s)
  rw [sub_add_cancel] at htri
  linarith only [hz,herr,htri]

set_option maxRecDepth 8192 in
theorem minor_to_typeII :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (L : ℕ) [Fact L.Prime], 25 * H N < L → L ≤ 50 * H N →
      ∀ t : ℕ, (N / 3 + 2 ≤ t * H N ∧ (t + 1) * H N + 2 ≤ 2 * N / 3) →
        minorTriple N L t → typeIITriple N L t := by
  filter_upwards [typeII_window, eventually_height] with N hwin hh
  rintro he L hprime hL hu t hrow ⟨r,k,hr,hk,hB,hA,hC,h₁,h₂,h₃⟩
  have hNp : ¬ N.Prime := by
    intro hp
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (even_iff_two_dvd.mp he)
    have := hh.1
    omega
  have h₀ : w 0 = 0 := by simp [w]
  have hN : w N = 0 := by simp [w,hNp]
  have h := hwin L hu t hrow
  exact ⟨r,k,hr,hk,hB,hA,hC,
    h _ subset_union_right _ hA (center_peak hL hh.1 _ h₀ hN h₁),
    h _ ((filter_subset _ _).trans subset_union_left) _ ((inner_neg ..).mpr hB)
      (left_peak k h₀ hN h₂),
    h _ ((filter_subset _ _).trans subset_union_left) _ ((inner_neg ..).mpr hC)
      (right_peak _ h₀ hN h₃)⟩

end BilateralAnchor
