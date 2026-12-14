import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff

/- TwoPoleCRTFourier -/
section

/-! Positive-sign finite Fourier transform on the wheel, with normalization
1/H. Orthogonality and synthesis follow the #2753 team's FiberFourier in
BlueLinnikSubpowerTripleVariance.CutToGrid, with the signs exchanged. -/

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance
open scoped ComplexConjugate
noncomputable section

variable {H : ℕ} [NeZero H]

theorem sum_range_to_zmod {α : Type*} [AddCommMonoid α] (H : ℕ) [NeZero H] (f : ℕ → α) :
    (∑ i ∈ range H, f i) = ∑ i : ZMod H, f i.val := by
  symm
  refine sum_nbij' ZMod.val (fun i => (i : ZMod H))
    (fun i _ => mem_range.mpr i.val_lt) (fun _ _ => mem_univ _)
    (fun i _ => ZMod.natCast_zmod_val i) (fun i hi => ZMod.val_natCast_of_lt (mem_range.mp hi))
    (fun _ _ => rfl)

def wheelFT (f : ZMod H → ℂ) (l : ℕ) : ℂ :=
  (H:ℂ)⁻¹ * ∑ x : ZMod H, f x * ZMod.stdAddChar ((l : ZMod H)*x)

private theorem wheel_orth (x y : ZMod H) :
    (∑ l ∈ range H, ZMod.stdAddChar ((l : ZMod H)*x) *
        conj (ZMod.stdAddChar ((l : ZMod H)*y))) = if x = y then (H:ℂ) else 0 := by
  rw [sum_range_to_zmod]
  simp only [ZMod.natCast_zmod_val, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← sub_eq_add_neg, ← mul_sub]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar H), ZMod.card]
  simp [sub_eq_zero]

private theorem wheel_synth (f : ZMod H → ℂ) (x : ZMod H) :
    (∑ l ∈ range H, wheelFT f l * conj (ZMod.stdAddChar ((l : ZMod H)*x))) = f x := by
  have h0 : (H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne H)
  simp only [wheelFT, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp only [← mul_sum, wheel_orth, mul_ite, mul_zero, sum_ite_eq', mem_univ,
    ite_true, mul_comm (f x), inv_mul_cancel_left₀ h0]

theorem wheel_parseval (f : ZMod H → ℂ) :
    (∑ l ∈ range H, ‖wheelFT f l‖^2) = (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖f x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_pow, ← Complex.mul_conj']
  calc
    _ = (H:ℂ)⁻¹ * ∑ x : ZMod H, f x *
        conj (∑ l ∈ range H, wheelFT f l * conj (ZMod.stdAddChar ((l : ZMod H)*x))) := by
      simp only [map_sum, map_mul, starRingEnd_self_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      conv_lhs => lhs; rw [wheelFT]
      simp only [sum_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ = _ := by simp_rw [wheel_synth]

theorem wheelFT_model (H : ℕ) [NeZero H] (l : ℕ) :
    wheelFT (fun x : ZMod H => (model H x.val : ℂ)) l = coeff H ((l:ℝ)/H) := by
  rw [coeff, sum_range_to_zmod, wheelFT]
  simp only [phase_rat, ZMod.natCast_zmod_val]

theorem wheelFT_shift (L d a : ℕ) (f : ZMod H → ℂ) (l : ℕ) :
    wheelFT (shift L d a f) l = z L ((a:ℝ)/d + (l:ℝ)/H) * wheelFT f l := by
  have htr (i : ℕ) : (∑ x : ZMod H, f (x - jump i) * ZMod.stdAddChar ((l : ZMod H)*x)) =
      phase ((jump i:ℝ)*((l:ℝ)/H)) * ∑ x : ZMod H, f x * ZMod.stdAddChar ((l : ZMod H)*x) := by
    rw [← Equiv.sum_comp (Equiv.addRight (jump i : ZMod H))
      (fun x => f (x - jump i) * ZMod.stdAddChar ((l : ZMod H)*x)), phase_rat, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
    ring
  simp only [wheelFT, shift, z, mul_add, phase_add]
  simp only [mul_assoc, sum_mul, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum, htr]
  rw [mul_sum, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem wheel_weights (W : ℕ → ℝ) (x : ZMod H) :
    (W x.val : ℂ) =
      ∑ j ∈ range H, wCoeff H W j * ZMod.stdAddChar ((j : ZMod H)*x) := by
  let U (n : ℕ) := W (n % H)
  have hp : Function.Periodic U H := by
    intro n
    simp only [U, Nat.add_mod_right]
  have hw (j : ℕ) : wCoeff H U j = wCoeff H W j := by
    unfold wCoeff
    congr 1
    refine sum_congr rfl fun n hn => ?_
    rw [show U n = W n by exact congrArg W (Nat.mod_eq_of_lt (mem_range.mp hn))]
  have hu := w_inversion (NeZero.pos H) hp x.val
  rw [show U x.val = W x.val by exact congrArg W (Nat.mod_eq_of_lt x.val_lt)] at hu
  simpa only [hw, mul_div_assoc, phase_rat, ZMod.natCast_zmod_val] using hu

theorem wheelFT_weight (W : ℕ → ℝ) (f : ZMod H → ℂ) (l : ℕ) :
    wheelFT (fun x : ZMod H => (W x.val:ℂ) * f x) l =
      ∑ j ∈ range H, wCoeff H W j * wheelFT f (l+j) := by
  simp only [wheelFT, wheel_weights, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
  rw [Nat.cast_add, add_mul, AddChar.map_add_eq_mul]
  ring

theorem wheelFT_gamma (H : ℕ) [NeZero H] (L : ℕ) (W : ℕ → ℝ) (d a l : ℕ) :
    wheelFT (H := H) (gamma L W d a) l = ∑ j ∈ range H, wCoeff H W j *
      (z L ((a:ℝ)/d + (l:ℝ)/H + (j:ℝ)/H) * coeff H (((l+j : ℕ) : ℝ)/H)) := by
  unfold gamma
  rw [wheelFT_weight]
  refine sum_congr rfl fun j _ => ?_
  rw [wheelFT_shift, wheelFT_model, Nat.cast_add, add_div, add_assoc]

theorem wheelFT_out (H : ℕ) [NeZero H] (L : ℕ) (W : ℕ → ℝ) (b : Bool) (d a l : ℕ) :
    wheelFT (H := H) (out L W b d a) l =
      mult b L ((a:ℝ)/d + (l:ℝ)/H) * wheelFT (H := H) (gamma L W d a) l := by
  unfold out
  cases b
  · simp only [mult, Bool.false_eq_true, ↓reduceIte, one_mul]
  · have ht (f g : ZMod H → ℂ) (s t : ℂ) :
        wheelFT (fun x => s * f x - t * g x) l = s * wheelFT f l - t * wheelFT g l := by
      simp only [wheelFT, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      ring
    simp only [mult, ↓reduceIte, ht, wheelFT_shift, tilt]
    push_cast
    ring

end
end Lin2.Pole

end

/- TwoPoleCRT -/
section

/-! Reindex the nonzero poles by primitive fractions of denominator d and
all translates l/H. The tilt is optional, and the Parseval factor is 1/H
in both cases. No periodicity hypothesis on W is needed for this identity. -/

namespace Lin2.Pole
open Finset LinnikK3Outside.SteppedVariance
noncomputable section

private def pairNum {H d : ℕ} (x : ZMod d × ZMod H) : ZMod (H*d) :=
  ((x.1.val*H + x.2.val*d : ℕ) : ZMod (H*d))

private theorem pairNum_bij {H d : ℕ} [NeZero H] [NeZero d] (hc : d.Coprime H) :
    Function.Bijective (pairNum (H := H) (d := d)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.mul_comm]⟩
  intro x y hxy
  unfold pairNum at hxy
  apply Prod.ext
  · have h := congrArg (ZMod.castHom (dvd_mul_left d H) (ZMod d)) hxy
    rw [map_natCast, map_natCast] at h
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      ZMod.natCast_zmod_val] at h
    exact ((ZMod.isUnit_iff_coprime H d).mpr hc.symm).mul_right_cancel h
  · have h := congrArg (ZMod.castHom (dvd_mul_right H d) (ZMod H)) hxy
    rw [map_natCast, map_natCast] at h
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
      ZMod.natCast_zmod_val] at h
    exact ((ZMod.isUnit_iff_coprime d H).mpr hc).mul_right_cancel h

private theorem pairNum_coprime {H d : ℕ} (hc : d.Coprime H) (a l : ℕ) :
    ((a*H + l*d) % (H*d)).Coprime d ↔ a.Coprime d := by
  have h (n : ℕ) : (n % (H*d)).Coprime d ↔ n.Coprime d := by
    rw [← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime,
      (ZMod.natCast_eq_natCast_iff _ n d).mpr (Nat.mod_mod_of_dvd n (dvd_mul_left d H))]
  rw [h, Nat.coprime_add_mul_right_left, Nat.coprime_mul_iff_left, and_iff_left hc.symm]

theorem sum_nums_crt {H d : ℕ} [NeZero H] [NeZero d] (hc : d.Coprime H)
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    (∑ n ∈ nums H d, f n) =
      ∑ a ∈ (range d).filter (fun a => a.Coprime d), ∑ l ∈ range H,
        f ((a*H + l*d) % (H*d)) := by
  rw [nums, sum_filter, sum_range_to_zmod,
    ← Equiv.sum_comp (Equiv.ofBijective _ (pairNum_bij hc))
      (fun x : ZMod (H*d) => if x.val.Coprime d then f x.val else 0),
    Fintype.sum_prod_type, sum_filter, sum_range_to_zmod]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_range_to_zmod]
  simp only [Equiv.ofBijective_apply, pairNum, ZMod.val_natCast, pairNum_coprime hc]
  split <;> simp

theorem coeff_crt {H d a : ℕ} (hH : 0 < H) (hd : 0 < d)
    (hc : d.Coprime H) (ha : a.Coprime d) (l : ℕ) :
    coeff (H*d) ((a:ℝ)/d + (l:ℝ)/H) = (tau d : ℂ) * coeff H ((l:ℝ)/H) := by
  have he : (a:ℝ)/d + (l:ℝ)/H = center H d (a*H + l*d) := by
    rw [← center_add hH hd, center]
    push_cast
    field_simp
  have hq : (a*H + l*d).Coprime d :=
    (Nat.coprime_add_mul_right_left _ _ _).mpr (ha.mul_left hc.symm)
  have hl : coeff H ((l:ℝ)/H) = poleTau (H / l.gcd H) := by
    simpa only [center, Nat.mul_one] using coeff_center hH Nat.one_pos (Nat.coprime_one_right l)
  have hcop : (H / l.gcd H).Coprime d :=
    hc.symm.coprime_dvd_left ⟨l.gcd H, (Nat.div_mul_cancel (Nat.gcd_dvd_right l H)).symm⟩
  rw [he, coeff_center hH hd hq, Nat.gcd_mul_right_add_left, hc.gcd_mul_right_cancel, hl,
    poleTau, poleTau, tau, Nat.totient_mul hcop,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  push_cast
  ring

theorem ampli_mod {H d : ℕ} [NeZero H] [NeZero d] (L : ℕ) (W : ℕ → ℝ) (b : Bool) (n : ℕ) :
    ampli H L W b d (center H d (n % (H*d))) = ampli H L W b d (center H d n) := by
  have hp (k : ℕ) (y : ℝ) :
      phase ((k:ℝ) * (center H d (n % (H*d)) + y)) = phase ((k:ℝ) * (center H d n + y)) := by
    rw [mul_add, mul_add, phase_add, phase_add, center, center, phase_rat, phase_rat,
      ZMod.natCast_mod]
  have hp' (k : ℕ) :
      phase ((k:ℝ) * center H d (n % (H*d))) = phase ((k:ℝ) * center H d n) := by
    simpa only [add_zero] using hp k 0
  simp only [ampli, mult, tilt, z, coeff, hp, hp']

theorem ampli_crt {H d a : ℕ} [NeZero H] [NeZero d] (hc : d.Coprime H)
    (ha : a.Coprime d) (L : ℕ) (W : ℕ → ℝ) (b : Bool) (l : ℕ) :
    ampli H L W b d (center H d ((a*H + l*d) % (H*d))) =
      (tau d : ℂ) * wheelFT (H := H) (out L W b d a) l := by
  have hH := NeZero.pos H
  have hd := NeZero.pos d
  have he : center H d (a*H + l*d) = (a:ℝ)/d + (l:ℝ)/H := by
    rw [← center_add hH hd, center]
    push_cast
    field_simp
  have he' (j : ℕ) : coeff (H*d) ((a:ℝ)/d + (l:ℝ)/H + (j:ℝ)/H) =
      (tau d : ℂ) * coeff H (((l+j : ℕ) : ℝ)/H) := by
    rw [add_assoc, ← add_div, ← Nat.cast_add, coeff_crt hH hd hc ha]
  rw [ampli_mod, he, ampli, wheelFT_out, wheelFT_gamma, mul_left_comm (tau d : ℂ)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [he']
  ring

theorem ampli_zero_coprime_fail {H d a : ℕ} (hH : 0 < H) (hd : 0 < d)
    (hn : ¬d.Coprime H) (ha : a.Coprime d) (L : ℕ) (W : ℕ → ℝ) (b : Bool) :
    ampli H L W b d (center H d a) = 0 := by
  have h (j : ℕ) : coeff (H*d) (center H d a + (j:ℝ)/H) = 0 := by
    rw [center_add hH hd, coeff_zero hH hd ((Nat.coprime_add_mul_right_left _ _ _).mpr ha) hn]
  simp only [ampli, h, mul_zero, sum_const_zero]

theorem ampli_parseval {H d : ℕ} [NeZero H] [NeZero d] (hc : d.Coprime H)
    (L : ℕ) (W : ℕ → ℝ) (b : Bool) :
    (∑ n ∈ nums H d, ‖ampli H L W b d (center H d n)‖^2) =
      tau d ^ 2 * ∑ a ∈ (range d).filter (fun a => a.Coprime d),
        (H:ℝ)⁻¹ * ∑ x : ZMod H, ‖out L W b d a x‖^2 := by
  rw [sum_nums_crt hc, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← wheel_parseval (H := H) (out L W b d a), mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [ampli_crt hc (mem_filter.mp ha).2, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

theorem score_eq_wheel_all {H : ℕ} [NeZero H] (N : ℕ) (W : ℕ → ℝ) (b : Bool) :
    score H N W b = wheel H N W b := by
  rw [score, wheel, sum_filter]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  have hd' : 0 < d := (mem_Icc.mp hd).1
  let : NeZero d := ⟨hd'.ne'⟩
  split_ifs with hc
  · exact ampli_parseval hc (len N) W b
  · refine sum_eq_zero fun n hn => ?_
    rw [ampli_zero_coprime_fail (NeZero.pos H) hd' hc (mem_filter.mp hn).2,
      norm_zero, zero_pow (by decide : 2 ≠ 0)]

theorem score_eq_wheel {H : ℕ} [NeZero H] (hH : Squarefree H) (N : ℕ)
    (W : ℕ → ℝ) (b : Bool) : score H N W b = wheel H N W b :=
  @score_eq_wheel_all H ⟨hH.ne_zero⟩ N W b

end
end Lin2.Pole

end
