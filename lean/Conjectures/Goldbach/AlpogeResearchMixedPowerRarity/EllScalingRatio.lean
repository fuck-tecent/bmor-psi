import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- EllIndependentDefs -/
section

/-! Primitive representations as rational points on the associated Mordell curve. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine
noncomputable section

variable {n : ℕ} {a b : Slot → ℕ}

theorem RP_ns (h : Rep n a b) (i : Slot) :
    (mordell (n:ℚ)).Nonsingular (-(b i : ℚ)) (a i) := by
  rw [nonsingular_iff', equation_iff]
  constructor
  · have he : (a i : ℚ)^2 + (b i : ℚ)^3 = n := by exact_mod_cast h.eqn i
    simp only [zero_mul, add_zero]
    linarith
  · right
    have ha : (0:ℚ) < a i := by exact_mod_cast h.ha i
    simp only [zero_mul, add_zero]
    positivity

def RP (h : Rep n a b) (i : Slot) : EP (n:ℚ) :=
  Point.some _ _ (RP_ns h i)

end
end MixPow.Ell

end

/- EllScalingDefs -/
section

/-! Normalize each rational Mordell point by a chosen sixth root of n. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine
noncomputable section

variable {n : ℕ} {a b : Slot → ℕ}

theorem root_ne_zero (h : Rep n a b) {t : ℂ} (ht : t^6 = (n:ℂ)) : t ≠ 0 := by
  have hn : 0 < n := by
    rw [← h.eqn 0]
    have ha := h.ha 0
    positivity
  intro he
  rw [he, zero_pow (by decide : 6 ≠ 0)] at ht
  exact (Nat.cast_ne_zero.mpr hn.ne' : (n:ℂ) ≠ 0) ht.symm

private theorem ns_of_eqn {x y : ℂ} (he : y^2 = x^3 + 1) :
    (mordell (1:ℂ)).Nonsingular x y := by
  rw [nonsingular_iff', equation_iff]
  simp only [zero_mul, mul_zero, add_zero, he, zero_sub, true_and]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro h
      rw [hy,h] at he
      norm_num at he
    left
    exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
  · right
    exact mul_ne_zero (by norm_num) hy

theorem scale_ns {x y : ℚ} (t : ℂ) (ht : t^6 = (n:ℂ)) (ht0 : t ≠ 0)
    (h : (mordell (n:ℚ)).Nonsingular x y) :
    (mordell (1:ℂ)).Nonsingular ((x:ℂ)/t^2) ((y:ℂ)/t^3) := by
  have he := (equation_iff _ _).mp h.1
  simp only [zero_mul, add_zero] at he
  have hc : (y:ℂ)^2 = (x:ℂ)^3 + n := by exact_mod_cast he
  apply ns_of_eqn
  rw [← ht] at hc
  field_simp
  exact hc

theorem NP_ns (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ)) (i : Slot) :
    (mordell (1:ℂ)).Nonsingular (-(b i:ℂ)/t^2) ((a i:ℂ)/t^3) := by
  simpa only [Rat.cast_neg, Rat.cast_natCast] using
    scale_ns t ht (root_ne_zero h ht) (RP_ns h i)

def NP (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ)) (i : Slot) : EP (1:ℂ) :=
  Point.some _ _ (NP_ns h t ht i)

end
end MixPow.Ell

end

/- EllScalingChord -/
section

/-! The slope of a chord or tangent scales by the inverse first power
of the sixth root. The two resulting coordinates scale with powers 2 and 3. -/

namespace MixPow.Ell.Scaling
open WeierstrassCurve.Affine
noncomputable section

variable {n : ℕ} {t : ℂ}

theorem div_eq (ht : t ≠ 0) (m : ℕ) (x y : ℚ) :
    (x:ℂ)/t^m = (y:ℂ)/t^m ↔ x = y :=
  (div_left_inj₀ (pow_ne_zero m ht)).trans Rat.cast_inj

theorem opposite (n : ℕ) (ht : t ≠ 0) (x y z : ℚ) :
    (y:ℂ)/t^3 = (mordell (1:ℂ)).negY ((x:ℂ)/t^2) ((z:ℂ)/t^3) ↔
      y = (mordell (n:ℚ)).negY x z := by
  simp only [negY, zero_mul, sub_zero, ← neg_div, ← Rat.cast_neg, div_eq ht]

theorem chord (n : ℕ) (ht : t ≠ 0) (x x' y y' : ℚ) :
    (mordell (1:ℂ)).slope ((x:ℂ)/t^2) ((x':ℂ)/t^2) ((y:ℂ)/t^3) ((y':ℂ)/t^3) =
      (((mordell (n:ℚ)).slope x x' y y':ℚ):ℂ)/t := by
  by_cases hx : x = x'
  · have hcx := (div_eq ht 2 x x').mpr hx
    by_cases hy : y = (mordell (n:ℚ)).negY x' y'
    · rw [slope_of_Y_eq hcx ((opposite n ht x' y y').mpr hy), slope_of_Y_eq hx hy,
        Rat.cast_zero, zero_div]
    · rw [slope_of_Y_ne hcx (mt (opposite n ht x' y y').mp hy), slope_of_Y_ne hx hy]
      simp only [negY, zero_mul, mul_zero, add_zero, sub_zero, Rat.cast_div,
        Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_sub, Rat.cast_neg]
      rw [← neg_div, ← sub_div, div_pow, ← mul_div_assoc, div_div_div_comm]
      rw [show (t^2)^2/t^3 = t by field_simp]
  · rw [slope_of_X_ne (mt (div_eq ht 2 x x').mp hx), slope_of_X_ne hx]
    rw [← sub_div, ← sub_div, div_div_div_comm, Rat.cast_div, Rat.cast_sub, Rat.cast_sub]
    rw [show t^3/t^2 = t by field_simp]

theorem abscissa (n : ℕ) (t : ℂ) (x x' l : ℚ) :
    (mordell (1:ℂ)).addX ((x:ℂ)/t^2) ((x':ℂ)/t^2) ((l:ℂ)/t) =
      (((mordell (n:ℚ)).addX x x' l:ℚ):ℂ)/t^2 := by
  simp only [addX, zero_mul, add_zero, sub_zero, Rat.cast_pow, Rat.cast_sub,
    div_pow, sub_div]

theorem ordinate (n : ℕ) (t : ℂ) (x x' y l : ℚ) :
    (mordell (1:ℂ)).addY ((x:ℂ)/t^2) ((x':ℂ)/t^2) ((y:ℂ)/t^3) ((l:ℂ)/t) =
      (((mordell (n:ℚ)).addY x x' y l:ℚ):ℂ)/t^3 := by
  simp only [addY, negY, negAddY, zero_mul, sub_zero, abscissa n, Rat.cast_neg,
    Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  rw [← sub_div, div_mul_div_comm, show t * t^2 = t^3 by ring, ← add_div, neg_div]

end
end MixPow.Ell.Scaling

end

/- EllScalingMap -/
section

/-! Rational base change followed by scaling, on the affine group with its point at infinity. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine
noncomputable section

variable {n : ℕ} {a b : Slot → ℕ}

private def scaleFun (t : ℂ) (ht : t^6 = (n:ℂ)) (ht0 : t ≠ 0) : EP (n:ℚ) → EP (1:ℂ)
  | .zero => 0
  | .some x y h => .some ((x:ℂ)/t^2) ((y:ℂ)/t^3) (scale_ns t ht ht0 h)

private theorem scale_add (t : ℂ) (ht : t^6 = (n:ℂ)) (ht0 : t ≠ 0)
    (P Q : EP (n:ℚ)) :
    scaleFun t ht ht0 (P+Q) = scaleFun t ht ht0 P + scaleFun t ht ht0 Q := by
  cases P with
  | zero => rw [← Point.zero_def, zero_add, show scaleFun t ht ht0 0 = 0 from rfl, zero_add]
  | some x y h =>
    cases Q with
    | zero => rw [← Point.zero_def, add_zero, show scaleFun t ht ht0 0 = 0 from rfl, add_zero]
    | some x' y' h' =>
      have hh := and_congr (Scaling.div_eq ht0 2 x x') (Scaling.opposite n ht0 x' y y')
      by_cases hv : x = x' ∧ y = (mordell (n:ℚ)).negY x' y'
      · obtain ⟨hx,hy⟩ := hh.mpr hv
        rw [Point.add_of_Y_eq hv.1 hv.2, scaleFun, scaleFun, Point.add_of_Y_eq hx hy]
        rfl
      · rw [Point.add_some hv]
        simp only [scaleFun]
        rw [Point.add_some (mt hh.mp hv), Point.some.injEq]
        rw [Scaling.chord n ht0, Scaling.abscissa n, Scaling.ordinate n]
        exact ⟨rfl,rfl⟩

def scaleHom (t : ℂ) (ht : t^6 = (n:ℂ)) (ht0 : t ≠ 0) :
    EP (n:ℚ) →+ EP (1:ℂ) where
  toFun := scaleFun t ht ht0
  map_zero' := rfl
  map_add' := scale_add t ht ht0

theorem scaleHom_some (t : ℂ) (ht : t^6 = (n:ℂ)) (ht0 : t ≠ 0)
    {x y : ℚ} (h : (mordell (n:ℚ)).Nonsingular x y) :
    scaleHom t ht ht0 (.some _ _ h) = .some _ _ (scale_ns t ht ht0 h) := rfl

theorem scaleHom_RP (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ)) (i : Slot) :
    scaleHom t ht (root_ne_zero h ht) (RP h i) = NP h t ht i := by
  rw [RP, scaleHom_some, NP, Point.some.injEq]
  simp only [Rat.cast_neg, Rat.cast_natCast, and_self]

theorem scaleHom_sum (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ)) (u : Slot → ℤ) :
    scaleHom t ht (root_ne_zero h ht) (∑ i, u i • RP h i) = ∑ i, u i • NP h t ht i := by
  simp only [map_sum, map_zsmul, scaleHom_RP]

end
end MixPow.Ell

end

/- EllScalingRatio -/
section

/-! Comparing a nonzero pair of rational coordinates at two choices of
scale recovers the ratio of the scales as a rational number. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine
noncomputable section

variable {n n' : ℕ} {a b : Slot → ℕ}

def Scaled (t : ℂ) (P : EP (1:ℂ)) : Prop :=
  ∃ x y : ℚ, x ≠ 0 ∧ y ≠ 0 ∧
    ∃ hn : (mordell (1:ℂ)).Nonsingular ((x:ℂ)/t^2) ((y:ℂ)/t^3),
      P = Point.some _ _ hn

theorem norm_sum_finite_of (h : Rep n a b) (t : ℂ) (ht : t^6 = (n:ℂ)) (u : Slot → ℤ)
    (hf : ∃ (x y : ℚ) (hn : (mordell (n:ℚ)).Nonsingular x y),
      x ≠ 0 ∧ y ≠ 0 ∧ (∑ i, u i • RP h i) = Point.some x y hn) :
    Scaled t (∑ i, u i • NP h t ht i) := by
  obtain ⟨x,y,hn,hx,hy,hxy⟩ := hf
  refine ⟨x,y,hx,hy,scale_ns t ht (root_ne_zero h ht) hn,?_⟩
  rw [← scaleHom_sum, hxy, scaleHom_some]

private theorem ratio_power {t t' : ℂ} (ht0 : t ≠ 0) (ht'0 : t' ≠ 0)
    {x x' : ℚ} (hx : x ≠ 0) (m : ℕ)
    (he : (x:ℂ)/t^m = (x':ℂ)/t'^m) :
    ((x'/x:ℚ):ℂ) = (t'/t)^m := by
  have hh := (div_eq_div_iff (pow_ne_zero m ht0) (pow_ne_zero m ht'0)).mp he
  rw [Rat.cast_div, div_pow,
    div_eq_div_iff (show (x:ℂ) ≠ 0 by exact_mod_cast hx) (pow_ne_zero m ht0), ← hh,
    mul_comm]

theorem rational_ratio {t t' : ℂ} {P Q : EP (1:ℂ)} (ht0 : t ≠ 0) (ht'0 : t' ≠ 0)
    (hP : Scaled t P) (hQ : Scaled t' Q) (he : P = Q) :
    ∃ q : ℚ, (q:ℂ) = t'/t := by
  obtain ⟨x,y,hx,hy,hn,rfl⟩ := hP
  obtain ⟨x',y',_,_,hn',rfl⟩ := hQ
  obtain ⟨hex,hey⟩ := Point.some.inj he
  refine ⟨(y'/y)/(x'/x),?_⟩
  rw [Rat.cast_div, ratio_power ht0 ht'0 hy _ hey, ratio_power ht0 ht'0 hx _ hex]
  have hr : t'/t ≠ 0 := div_ne_zero ht'0 ht0
  rw [div_eq_iff (pow_ne_zero 2 hr)]
  ring

theorem norm_sum_eq_of {t t' : ℂ} {P Q : EP (1:ℂ)}
    (ht : t^6 = (n:ℂ)) (ht' : t'^6 = (n':ℂ)) (ht0 : t ≠ 0) (ht'0 : t' ≠ 0)
    (hP : Scaled t P) (hQ : Scaled t' Q) (he : P = Q) :
    ∃ q : ℚ, q^6 * n = n' := by
  obtain ⟨q,hq⟩ := rational_ratio ht0 ht'0 hP hQ he
  refine ⟨q,Rat.cast_injective (α:=ℂ) ?_⟩
  push_cast
  rw [hq, div_pow, ← ht, ← ht', div_mul_cancel₀ _ (pow_ne_zero 6 ht0)]

end
end MixPow.Ell

end
