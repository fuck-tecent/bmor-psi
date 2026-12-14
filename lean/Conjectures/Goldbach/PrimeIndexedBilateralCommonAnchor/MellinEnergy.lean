import Mathlib

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Mellin

variable {K : ℕ} [NeZero K]

/-- Unnormalized transform, with a positive exponential. -/
noncomputable def coeff (f : ZMod K → ℂ) (r : ZMod K) : ℂ :=
  ∑ x, f x * ZMod.stdAddChar (x*r)

theorem coeff_le (f : ZMod K → ℂ) (r : ZMod K) : ‖coeff f r‖ ≤ ∑ x, ‖f x‖ := by
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun x _ => ?_)
  rw [norm_mul, show ‖ZMod.stdAddChar (x*r)‖ = 1 from Circle.norm_coe _, mul_one]

theorem coeff_sub (f g : ZMod K → ℂ) (r : ZMod K) :
    coeff (fun x => f x - g x) r = coeff f r - coeff g r := by
  simp only [coeff, sub_mul, sum_sub_distrib]

theorem coeff_inverse (f : ZMod K → ℂ) (x : ZMod K) :
    (∑ k, coeff f k * ZMod.stdAddChar (-(x*k))) = (K : ℂ) * f x := by
  have he : coeff f = ZMod.dft (fun y => f (-y)) := by
    funext r
    rw [ZMod.dft_apply]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun y => ?_
    simp [smul_eq_mul, mul_comm]
  have ht := congrFun (ZMod.dft_dft (fun y => f (-y))) x
  rw [← he, ZMod.dft_apply] at ht
  simpa only [smul_eq_mul, mul_comm, neg_neg] using ht

theorem coeff_energy (f : ZMod K → ℂ) :
    ∑ r, ‖coeff f r‖ ^ 2 = (K : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  have hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [hn]
  have hs (r : ZMod K) : conj (coeff f r) =
      ∑ x, conj (f x) * ZMod.stdAddChar (-(x*r)) := by
    simp only [coeff, map_sum, map_mul, AddChar.map_neg_eq_conj]
  simp_rw [hs, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← coeff_inverse, sum_mul]
  exact sum_congr rfl fun r _ => by ring

/-- Cyclic convolution of two arrays of masses. -/
noncomputable def convolve (f g : ZMod K → ℂ) (z : ZMod K) : ℂ :=
  ∑ x, f x * g (z - x)

theorem coeff_convolve (f g : ZMod K → ℂ) (r : ZMod K) :
    coeff (convolve f g) r = coeff f r * coeff g r := by
  unfold coeff convolve
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
  have he : ZMod.stdAddChar (z*r) =
      ZMod.stdAddChar (x*r) * ZMod.stdAddChar ((z-x)*r) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he, Equiv.subRight_apply]
  ring

/-- Sum of the array at the offsets in a translated window. -/
noncomputable def slide (f w : ZMod K → ℂ) (z : ZMod K) : ℂ :=
  ∑ h, w h * f (z+h)

theorem coeff_slide (f w : ZMod K → ℂ) (r : ZMod K) :
    coeff (slide f w) r = coeff w (-r) * coeff f r := by
  unfold coeff slide
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun z => ?_
  have he : ZMod.stdAddChar (z*r) =
      ZMod.stdAddChar (h*(-r)) * ZMod.stdAddChar ((z+h)*r) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he, Equiv.coe_addRight]
  ring

noncomputable def meanPower (f : ZMod K → ℂ) : ℝ := (∑ x, ‖f x‖ ^ 2) / K

theorem slide_energy (f w : ZMod K → ℂ) :
    meanPower (slide f w) = ∑ r, (‖coeff w (-r)‖ / (K : ℝ))^2 * ‖coeff f r‖^2 := by
  have hn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have he := coeff_energy (slide f w)
  simp_rw [coeff_slide, norm_mul, mul_pow] at he
  simp only [meanPower, div_pow, div_mul_eq_mul_div, ← sum_div]
  rw [he]
  field_simp

theorem normalized_energy (w : ZMod K → ℂ) :
    ∑ r, (‖coeff w (-r)‖ / (K : ℝ))^2 = meanPower w := by
  have hn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  simp only [meanPower, div_pow, ← sum_div]
  rw [show (∑ r, ‖coeff w (-r)‖^2) = ∑ r, ‖coeff w r‖^2 from
    Equiv.sum_comp (Equiv.neg _) (fun r => ‖coeff w r‖^2), coeff_energy]
  field_simp

end BilateralAnchor.Mellin

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor.Mellin

variable {K w : ℕ} [NeZero K] {γ : ℝ}

noncomputable def segment (K w : ℕ) [NeZero K] (γ : ℝ) (x : ZMod K) : ℂ :=
  if x.val < w then (Real.exp (γ * x.val) : ℂ) else 0

private theorem sum_start {α : Type*} [AddCommMonoid α] (hw : w ≤ K)
    (f : ZMod K → α) :
    (∑ x : ZMod K with x.val < w, f x) = ∑ h ∈ range w, f h := by
  have h (n : ℕ) (hn : n ∈ range w) : n < K := lt_of_lt_of_le (mem_range.mp hn) hw
  refine sum_bij' (fun y _ => y.val) (fun n _ => (n : ZMod K)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ hy => mem_range.mpr (mem_filter.mp hy).2
  · intro n hn
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [ZMod.val_natCast_of_lt (h n hn)]
    exact mem_range.mp hn
  · exact fun _ _ => ZMod.natCast_zmod_val _
  · exact fun n hn => ZMod.val_natCast_of_lt (h n hn)
  · exact fun y _ => by rw [ZMod.natCast_zmod_val]

theorem segment_sum (hw : w ≤ K) (γ : ℝ) (f : ZMod K → ℂ) :
    (∑ x, segment K w γ x * f x) =
      ∑ h ∈ range w, (Real.exp (γ * h) : ℂ) * f h := by
  simp only [segment, ite_mul, zero_mul, ← sum_filter]
  rw [sum_start hw]
  exact sum_congr rfl fun h hh => by
    rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hh) hw)]

theorem slide_segment (hw : w ≤ K) (γ : ℝ) (f : ZMod K → ℂ) (z : ZMod K) :
    slide f (segment K w γ) z = ∑ h ∈ range w, (Real.exp (γ * h) : ℂ) * f (z+h) :=
  segment_sum hw γ (fun x => f (z+x))

theorem coeff_segment (hw : w ≤ K) (γ : ℝ) (r : ZMod K) :
    coeff (segment K w γ) r =
      ∑ h ∈ range w, ((Real.exp γ : ℂ) * ZMod.stdAddChar r)^h := by
  unfold coeff
  rw [segment_sum hw]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm γ,
    Real.exp_nat_mul, Complex.ofReal_pow]

theorem segment_bound (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (x : ZMod K) :
    ‖segment K w γ x‖ ≤ 2 := by
  rw [segment]
  split_ifs with hx
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx.le) hg)) hu
  · simp

theorem segment_mass (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2)
    (r : ZMod K) : ‖coeff (segment K w γ) r‖ / (K : ℝ) ≤ 2 * w / (K : ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
  refine (coeff_le _ _).trans ?_
  rw [← sum_filter_of_ne (p := fun x : ZMod K => x.val < w) (by
    intro x _ hn
    by_contra hx
    simp [segment, hx] at hn), sum_start hw]
  refine (sum_le_sum fun (i : ℕ) _ => segment_bound hg hu (i : ZMod K)).trans_eq ?_
  simp [mul_comm]

theorem segment_energy (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) :
    meanPower (segment K w γ) ≤ 4 * w / (K : ℝ) := by
  unfold meanPower
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg K)
  rw [← sum_filter_of_ne (p := fun x : ZMod K => x.val < w) (by
    intro x _ hn
    by_contra hx
    simp [segment, hx] at hn), sum_start hw]
  refine (sum_le_sum fun (i : ℕ) _ =>
    pow_le_pow_left₀ (norm_nonneg _) (segment_bound hg hu (i : ZMod K)) 2).trans_eq ?_
  simp
  ring

private theorem char_signed (M : ℕ) [NeZero M] (y : ℤ) :
    ‖1 - ZMod.stdAddChar (y : ZMod M)‖ =
      2 * |Real.sin (Real.pi * (y : ℝ) / M)| := by
  have he : 2 * (Real.pi : ℂ) * Complex.I * y / M =
      Complex.I * ((2 * (Real.pi * (y : ℝ) / M) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, ZMod.stdAddChar_coe, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem char_min (M : ℕ) [NeZero M] (r : ZMod M) :
    |(r.valMinAbs : ℝ)| ≤ (M : ℝ) * ‖1 - ZMod.stdAddChar r‖ := by
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hπ := Real.pi_pos
  have hx : |(r.valMinAbs : ℝ)| * 2 ≤ (M : ℝ) := by
    have he : |r.valMinAbs| * 2 ≤ (M : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨r.valMinAbs_mem_Ioc.1.le, r.valMinAbs_mem_Ioc.2⟩
    exact_mod_cast he
  have ha : |Real.pi * (r.valMinAbs : ℝ) / M| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hπ, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hx hπ.le]
  have he := char_signed M r.valMinAbs
  rw [ZMod.coe_valMinAbs] at he
  rw [he]
  calc
    _ ≤ 4 * |(r.valMinAbs : ℝ)| := by linarith [abs_nonneg (r.valMinAbs : ℝ)]
    _ = M * (2 * (2 / Real.pi * |Real.pi * (r.valMinAbs : ℝ) / M|)) := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hπ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ha) zero_le_two) hp.le

theorem segment_tail (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2)
    (r : ZMod K) (R : ℝ) (hr : 0 < R) (hk : R ≤ |(r.valMinAbs : ℝ)|) :
    ‖coeff (segment K w γ) (-r)‖ / (K : ℝ) ≤ 6 / R := by
  let y := ZMod.stdAddChar (-r)
  let z := (Real.exp γ : ℂ) * y
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hy : ‖y‖ = 1 := Circle.norm_coe _
  have hz : ‖z‖ = Real.exp γ := by
    unfold z
    rw [norm_mul, hy, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hd : ‖1 - ZMod.stdAddChar r‖ ≤ 2 * ‖z-1‖ := by
    have hzy : ‖z-y‖ = ‖z‖-1 := by
      change ‖(Real.exp γ : ℂ) * y - y‖ = ‖z‖ - 1
      rw [← sub_one_mul, norm_mul, hy, mul_one, hz,
        show (Real.exp γ : ℂ) - 1 = ((Real.exp γ - 1 : ℝ) : ℂ) by simp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
          (sub_nonneg.mpr (Real.one_le_exp hg))]
    have hχ : ‖1 - ZMod.stdAddChar r‖ = ‖1-y‖ := by
      rw [← Complex.norm_conj, map_sub, map_one, ← AddChar.map_neg_eq_conj]
    rw [hχ]
    have h := norm_sub_norm_le z 1
    rw [norm_one] at h
    calc
      _ ≤ ‖1-z‖ + ‖z-y‖ := by
        simpa only [dist_eq_norm] using dist_triangle (1 : ℂ) z y
      _ ≤ _ := by rw [hzy, norm_sub_rev 1]; linarith
  have hb : ‖coeff (segment K w γ) (-r)‖ * ‖z - 1‖ ≤ 3 := by
    rw [coeff_segment hw]
    change ‖∑ h ∈ range w, z ^ h‖ * ‖z - 1‖ ≤ 3
    rw [← norm_mul, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, norm_one, ← Real.exp_nat_mul, mul_comm (w : ℝ)]
    linarith
  rw [div_le_div_iff₀ hK hr]
  have ht := hk.trans ((char_min K r).trans (mul_le_mul_of_nonneg_left hd hK.le))
  refine (mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hb hK.le]

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

private theorem nat_square_sum (m : ℕ) :
    (∑ n ∈ range m, (1 / (1 + (n : ℝ))) ^ 2) ≤ 2 - 2 / (1 + (m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem int_square_sum (s : Finset ℤ) :
    (∑ n ∈ s, (1 / (1 + |(n : ℝ)|)) ^ 2) ≤ 4 := by
  have h (t : Finset ℤ) (hi : Set.InjOn Int.natAbs (↑t : Set ℤ)) :
      (∑ n ∈ t, (1 / (1 + |(n : ℝ)|)) ^ 2) ≤ 2 := by
    let m := t.sup Int.natAbs
    have ht : t.image Int.natAbs ⊆ range (m+1) := by
      intro n hn
      obtain ⟨i, hi', rfl⟩ := mem_image.mp hn
      exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi'))
    have h' := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 / (1 + (n : ℝ))) ^ 2)
      ht (fun _ _ _ => sq_nonneg _)
    rw [sum_image hi] at h'
    simp only [Nat.cast_natAbs, Int.cast_abs] at h'
    exact h'.trans ((nat_square_sum _).trans (sub_le_self _ (by positivity)))
  rw [← sum_filter_add_sum_filter_not s (fun n => 0 ≤ n)]
  have h₁ : Set.InjOn Int.natAbs (↑(s.filter fun n => 0 ≤ n) : Set ℤ) := by
    intro x hx y hy hxy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have h₂ : Set.InjOn Int.natAbs (↑(s.filter fun n => ¬ 0 ≤ n) : Set ℤ) := by
    intro x hx y hy hxy
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  linarith [h _ h₁, h _ h₂]

variable {K : ℕ} [NeZero K]

noncomputable def envelope (τ ω : ℝ) (k : ZMod K) : ℝ :=
  1 / (1 + |τ + ω * (k.valMinAbs : ℝ)|)

theorem envelope_energy (τ ω : ℝ) (hl : 0 < ω) :
    ∑ k : ZMod K, envelope τ ω k ^ 2 ≤ 4 * (2 + ω⁻¹)^2 := by
  let n := ⌊-τ / ω⌋
  let f (k : ZMod K) := k.valMinAbs - n
  have hf : Function.Injective f :=
    fun _ _ e => ZMod.injective_valMinAbs (sub_left_inj.mp e)
  have hb (k : ZMod K) : envelope τ ω k ≤
      (2 + ω⁻¹) * (1 / (1 + |(f k : ℝ)|)) := by
    have hn : |-τ / ω - (n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (-τ / ω)]
    have ha : |(f k : ℝ)| ≤ |τ + ω * (k.valMinAbs : ℝ)| / ω + 1 := by
      have he : (f k : ℝ) =
          (τ + ω * (k.valMinAbs : ℝ)) / ω + (-τ / ω - (n : ℝ)) := by
        unfold f
        push_cast
        field_simp
        ring
      rw [he]
      refine (abs_add_le _ _).trans (add_le_add ?_ hn)
      rw [abs_div, abs_of_pos hl]
    unfold envelope
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_eq_mul_inv] at ha
    linarith [abs_nonneg (τ + ω * (k.valMinAbs : ℝ)), inv_nonneg.mpr hl.le]
  refine (sum_le_sum fun k _ =>
    pow_le_pow_left₀ (by unfold envelope; positivity) (hb k) 2).trans ?_
  simp_rw [mul_pow]
  rw [← mul_sum, mul_comm 4]
  have he := int_square_sum (univ.image f)
  rw [sum_image hf.injOn] at he
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end BilateralAnchor.Mellin

open Finset

namespace BilateralAnchor.Mellin

variable {K w : ℕ} [NeZero K] {γ R B C T D : ℝ}

/-- A low-frequency uniform part and a square-summable part can be treated
at different scales. The high frequencies use only the total mass bound. -/
theorem variance (f : ZMod K → ℂ) (A : ZMod K → ℝ)
    (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (hr : 0 < R)
    (hlo : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R → ‖coeff f k‖ ≤ B + C * A k)
    (hhi : ∀ k, ‖coeff f k‖ ≤ T)
    (ha : ∑ k, A k ^ 2 ≤ D) :
    meanPower (slide f (segment K w γ)) ≤
      8 * B^2 * (w / (K : ℝ)) + 8 * C^2 * (w / (K : ℝ))^2 * D +
        36 * K * T^2 / R^2 := by
  let W (k : ZMod K) := ‖coeff (segment K w γ) (-k)‖ / (K : ℝ)
  have h (k : ZMod K) :
      W k ^ 2 * ‖coeff f k‖ ^ 2 ≤
      2 * B^2 * W k ^ 2 + (2 * C^2 * (2 * w / (K : ℝ))^2) * A k ^ 2 + (6/R)^2*T^2 := by
    have hn : 0 ≤ W k := by unfold W; positivity
    rcases le_or_gt |(k.valMinAbs : ℝ)| R with hk | hk
    · have hB : ‖coeff f k‖ ^ 2 ≤ 2 * B^2 + 2 * C^2 * A k ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hlo k hk) 2).trans
          (by nlinarith [sq_nonneg (B - C * A k)])
      have hW : W k ^ 2 ≤ (2 * w / (K : ℝ))^2 :=
        pow_le_pow_left₀ hn (segment_mass hw hg hu (-k)) 2
      refine (mul_le_mul_of_nonneg_left hB (sq_nonneg _)).trans ?_
      nlinarith [mul_le_mul_of_nonneg_right hW (show 0 ≤ 2 * C^2 * A k ^ 2 by positivity),
        show 0 ≤ (6/R)^2*T^2 by positivity]
    · have hW : W k ^ 2 ≤ (6/R)^2 :=
        pow_le_pow_left₀ hn (segment_tail hw hg hu k R hr hk.le) 2
      exact (mul_le_mul hW (pow_le_pow_left₀ (norm_nonneg _) (hhi k) 2)
        (sq_nonneg _) (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
  rw [slide_energy]
  refine (sum_le_sum fun k _ => h k).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
    ZMod.card, nsmul_eq_mul]
  have hw' : ∑ k, W k ^ 2 ≤ 4 * w / (K : ℝ) :=
    (normalized_energy _).trans_le (segment_energy hw hg hu)
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ 2 * B^2))
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2 * C^2 * (2 * w / (K : ℝ))^2)))
    le_rfl).trans_eq ?_
  ring

theorem variance_uniform (f : ZMod K → ℂ)
    (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (hr : 0 < R)
    (hlo : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R → ‖coeff f k‖ ≤ B)
    (hhi : ∀ k, ‖coeff f k‖ ≤ T) :
    meanPower (slide f (segment K w γ)) ≤ 8 * B^2 * (w / (K : ℝ)) +
        36 * K * T^2 / R^2 := by
  simpa using variance (B := B) (C := 0) (D := 0) f (fun _ => 0) hw hg hu hr
    (by simpa using hlo) hhi (by simp)

theorem variance_mixed (f : ZMod K → ℂ) (τ ω : ℝ) (hl : 0 < ω)
    (hw : w ≤ K) (hg : 0 ≤ γ) (hu : Real.exp (γ * w) ≤ 2) (hr : 0 < R)
    (hlo : ∀ k : ZMod K, |(k.valMinAbs : ℝ)| ≤ R →
      ‖coeff f k‖ ≤ B + C * envelope τ ω k)
    (hhi : ∀ k, ‖coeff f k‖ ≤ T) :
    meanPower (slide f (segment K w γ)) ≤
      8 * B^2 * (w / (K : ℝ)) + 32 * C^2 * (w / (K : ℝ))^2 * (2 + ω⁻¹)^2 +
        36 * K * T^2 / R^2 := by
  exact (variance f _ hw hg hu hr hlo hhi (envelope_energy τ ω hl)).trans_eq (by ring)

end BilateralAnchor.Mellin
