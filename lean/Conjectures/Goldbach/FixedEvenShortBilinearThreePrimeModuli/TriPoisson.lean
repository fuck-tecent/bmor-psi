import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriData
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Lattice

/- TriPoissonExact -/
section

/-! Periodic completion for the common bump.  The conversion between additive
characters and exponential phases adapts Dyadic2kLitHighModulusGhClosure.Part013
(logtrusoul and Goldbach-Proofs contributors) and the unit sum conversion in
PortWangSieveSbbSameBandPairLowerPremise.FirstPoisson, here for all residues. -/
open Finset Goldbach.Dyadic2k.HighModulus

namespace Tri

private theorem poisson_phase (c : ℕ) [NeZero c] (n : ℤ) :
    ZMod.stdAddChar (n : ZMod c) = crossCuspExp ((n : ℝ) / c) := by
  rw [ZMod.stdAddChar_coe, crossCuspExp]
  push_cast
  congr 1
  ring

private theorem poisson_transform {c : ℕ} [NeZero c] (f : ZMod c → ℂ) (m : ℤ) :
    (∑ a ∈ range c, f a * crossCuspExp ((m:ℝ)*a/c)) =
      ∑ z : ZMod c, ZMod.stdAddChar ((m:ZMod c) * z) * f z := by
  symm
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro x _ y _ h
    exact ZMod.val_injective c h
  · intro a ha
    exact ⟨(a:ZMod c), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp ha)⟩
  · intro x _
    have hχ := poisson_phase c (m * (x.val:ℤ))
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      Int.cast_natCast] at hχ
    rw [ZMod.natCast_zmod_val, hχ, mul_comm]

private theorem poisson_zero {c : ℕ} {R : ℝ} (hR : 0 < R) (f : ZMod c → ℂ) :
    ∀ q : ℤ, q ∉ (Icc 1 ⌊4*R⌋₊).image (Nat.cast : ℕ → ℤ) →
      Wc ((q : ℝ) / R) * f (q : ZMod c) = 0 := by
  intro q hq
  by_contra hn
  obtain ⟨hl,hu⟩ := Wc_support (a := (q : ℝ)/R) (left_ne_zero_of_mul hn)
  have hp : (0 : ℝ) < q := (div_pos_iff_of_pos_right hR).mp (lt_of_lt_of_le (by norm_num) hl)
  have hp' : (0 : ℤ) < q := by exact_mod_cast hp
  have hqn : (q.toNat : ℝ) = q := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  apply hq
  refine mem_image.mpr ⟨q.toNat, mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, by omega⟩
  rw [hqn]
  exact (div_le_iff₀ hR).mp hu

theorem poisson_int {c : ℕ} [NeZero c] {R : ℝ} (hR : 0 < R) (f : ZMod c → ℂ) :
    (∑' q : ℤ, Wc ((q : ℝ) / R) * f (q : ZMod c)) =
    ((R / (c : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, Wh ((m : ℝ) * R / c) *
      ∑ z : ZMod c, ZMod.stdAddChar ((m : ZMod c) * z) * f z := by
  have hw : Function.Periodic (fun q : ℤ => f (q : ZMod c)) (c:ℤ) := by
    intro q
    simp
  have he := BB.Second.poisson_periodic Wsch (NeZero.pos c) hR _ hw
    (summable_of_ne_finset_zero (poisson_zero hR f))
  rw [Wsch_eq] at he
  rw [he, ← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [mul_assoc]
  simp only [Int.cast_natCast, poisson_transform]
  rfl

theorem poisson {c : ℕ} [NeZero c] {R : ℝ} (hR : 0 < R) (f : ZMod c → ℂ) :
    (∑ q ∈ Icc 1 ⌊4*R⌋₊, Wc ((q : ℝ) / R) * f (q : ZMod c)) =
    ((R / (c : ℝ) : ℝ) : ℂ) * ∑' m : ℤ, Wh ((m : ℝ) * R / c) *
      ∑ z : ZMod c, ZMod.stdAddChar ((m : ZMod c) * z) * f z := by
  rw [← poisson_int hR f, tsum_eq_sum (poisson_zero hR f),
    sum_image (Nat.cast_injective (R := ℤ)).injOn]
  simp only [Int.cast_natCast]

end Tri

end

/- TriPoisson -/
section

/-! Uniform truncation of the periodic bump transform.  Two powers of the
Fourier variable ensure summability on the integer lattice.  The remaining
powers give uniform decay even when the period varies with the scale. -/

open Finset Filter
namespace Tri

private theorem poisson_majorant {x R J : ℝ} {c : ℕ} [NeZero c]
    (hx : 0 < x) (hR : 1 ≤ R) (hu : R ≤ x^2) (hc : (c:ℝ) ≤ x^2)
    (hJ : x^(0.0000005:ℝ)*c/R ≤ J)
    {n : ℕ} (hn : (0.0000005:ℝ)*n = ((27:ℕ):ℝ))
    {C : ℝ} (hC : ∀ y : ℝ, (1 + |y|)^(n+2) * ‖Wh y‖ ≤ C)
    {m : ℤ} (hm : m ∉ Icc (-(⌊J⌋₊:ℤ)) (⌊J⌋₊:ℤ)) :
    R * ‖Wh ((m:ℝ) * R/c)‖ ≤ C / x^21 * (1 / (m:ℝ)^2) := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hcp : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hJ' : J < |(m : ℝ)| := by
    by_contra! hle
    have hm' : m.natAbs ≤ ⌊J⌋₊ := Nat.le_floor (by
      rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs])
    exact hm (mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmp : (0:ℝ) < (m:ℝ)^2 := sq_pos_of_ne_zero
    (abs_pos.mp (lt_of_le_of_lt ((by positivity : 0 ≤ x^(0.0000005:ℝ)*c/R).trans hJ) hJ'))
  let y := (m:ℝ) * R / c
  have hy : |y| = |(m:ℝ)| * R / c := by
    unfold y
    rw [abs_div, abs_mul, abs_of_pos hRp, abs_of_pos hcp]
  have hlow : x^(0.0000005:ℝ) ≤ 1 + |y| := by
    apply le_add_of_nonneg_of_le zero_le_one
    rw [hy, le_div_iff₀ hcp]
    exact (div_le_iff₀ hRp).mp (hJ.trans hJ'.le)
  have hpow : x^27 ≤ (1 + |y|)^n := by
    rw [← Real.rpow_natCast x 27, ← hn, Real.rpow_mul_natCast hx.le]
    exact pow_le_pow_left₀ (by positivity) hlow _
  have hsize : |(m:ℝ)| ≤ (1 + |y|) * x^2 := by
    calc
      _ ≤ |(m:ℝ)| * R := le_mul_of_one_le_right (abs_nonneg _) hR
      _ = |y| * c := by rw [hy, div_mul_cancel₀ _ hcp.ne']
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left zero_le_one) hc hcp.le (by positivity)
  have hsq : (m:ℝ)^2 ≤ (1 + |y|)^2 * x^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hsize 2
    rwa [sq_abs, mul_pow, ← pow_mul] at h
  have hfin : R * ‖Wh y‖ * (m:ℝ)^2 * x^27 ≤ C * x^6 := by
    calc
      _ ≤ (x^2 * ‖Wh y‖ * ((1 + |y|)^2 * x^4)) * (1 + |y|)^n := by gcongr
      _ = (1 + |y|)^(n+2) * ‖Wh y‖ * x^6 := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hC y) (by positivity)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hmp, le_div_iff₀ (by positivity : 0 < x^21)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < x^6)
  rw [mul_assoc _ (x^21), ← pow_add]
  exact hfin

private theorem poisson_tail (I : Finset ℤ) (g : ℤ → ℂ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ m ∉ I, ‖g m‖ ≤ a * (1 / (m:ℝ)^2)) :
    ‖(∑' m : ℤ, g m) - ∑ m ∈ I, g m‖ ≤ a * ∑' m : ℤ, 1 / (m:ℝ)^2 := by
  let body (m : ℤ) := if m ∈ I then g m else 0
  let tail (m : ℤ) := if m ∈ I then 0 else g m
  have hbody : ∀ m ∉ I, body m = 0 := fun m hm => by simp [body, hm]
  have heq (m : ℤ) : g m = body m + tail m := by
    by_cases hm : m ∈ I <;> simp [body, tail, hm]
  have htail (m : ℤ) : ‖tail m‖ ≤ a * (1 / (m:ℝ)^2) := by
    by_cases hm : m ∈ I
    · simp only [tail, ite_eq_left hm, norm_zero]
      positivity
    · simp only [tail, ite_eq_right hm]
      exact h m hm
  have hs := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).mul_left a
  have ht : Summable tail := Summable.of_norm_bounded hs htail
  have hb : (∑' m : ℤ, body m) = ∑ m ∈ I, g m := by
    rw [tsum_eq_sum hbody]
    exact sum_congr rfl fun m hm => ite_eq_left hm
  rw [tsum_congr heq, (summable_of_ne_finset_zero hbody).tsum_add ht, hb, add_sub_cancel_left, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ht.norm).trans (ht.norm.tsum_le_tsum htail hs)

private theorem poisson_norm {c : ℕ} [NeZero c] {R : ℝ} (hR : 0 < R)
    {f : ZMod c → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (m : ℤ) :
    ‖((R / (c:ℝ) : ℝ) : ℂ) * (Wh ((m:ℝ)*R/c) *
      ∑ z : ZMod c, ZMod.stdAddChar ((m:ZMod c)*z) * f z)‖ ≤ R * ‖Wh ((m:ℝ)*R/c)‖ := by
  have hcp : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hsum : ‖∑ z : ZMod c, ZMod.stdAddChar ((m:ZMod c)*z) * f z‖ ≤ (c:ℝ) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ZMod c, (1:ℝ) := by
        refine sum_le_sum fun z _ => ?_
        rw [norm_mul, AddChar.norm_apply, one_mul]
        exact hf _
      _ = _ := by simp [ZMod.card]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hR hcp)]
  calc
    _ ≤ R / c * (‖Wh ((m:ℝ)*R/c)‖ * (c:ℝ)) := by gcongr
    _ = _ := by rw [mul_comm _ (c:ℝ), ← mul_assoc, div_mul_cancel₀ _ hcp.ne']

/-- Poisson summation truncated at any real cutoff in the rapid-decay region. -/
theorem poisson_trunc :
    ∀ᶠ x : ℕ in atTop, ∀ (c : ℕ) [NeZero c] (R J : ℝ),
      1 ≤ R → R ≤ (x:ℝ)^2 → (c:ℝ) ≤ (x:ℝ)^2 → (x:ℝ)^(0.0000005:ℝ)*c/R ≤ J →
      ∀ f : ZMod c → ℂ, (∀ z, ‖f z‖ ≤ 1) →
      ‖(∑ q ∈ Icc 1 ⌊4*R⌋₊, Wc ((q : ℝ) / R) * f (q : ZMod c)) -
      ((R / (c : ℝ) : ℝ) : ℂ) * ∑ m ∈ Icc (-(⌊J⌋₊ : ℤ)) (⌊J⌋₊ : ℤ),
        Wh ((m : ℝ)*R/c) * ∑ z : ZMod c, ZMod.stdAddChar ((m:ZMod c)*z) * f z‖ ≤
          (x:ℝ)^(-20:ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (0.0000005:ℝ)*n = ((27:ℕ):ℝ) := ⟨54000000, by norm_num⟩
  obtain ⟨C, hp, hC⟩ := Wh_decay (n+2)
  let B := ∑' m : ℤ, 1 / (m:ℝ)^2
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (C*B))]
    with x hx hB
  intro c inst R J hR hu hc hJ f hf
  have hxp : (0:ℝ) < x := by exact_mod_cast hx
  have hRp : 0 < R := zero_lt_one.trans_le hR
  rw [poisson hRp f, ← tsum_mul_left, mul_sum]
  refine (poisson_tail _ _ (C / (x:ℝ)^21) (by positivity) ?_).trans ?_
  · intro m hm
    exact (poisson_norm hRp hf m).trans (poisson_majorant hxp hR hu hc hJ hn hC hm)
  · change C / (x:ℝ)^21 * B ≤ _
    rw [div_mul_eq_mul_div, Real.rpow_neg hxp.le,
      show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact (div_le_div_of_nonneg_right hB (by positivity : 0 ≤ (x:ℝ)^21)).trans_eq
      (by rw [show 21 = 20+1 from rfl, pow_succ]; field_simp)

end Tri

end
