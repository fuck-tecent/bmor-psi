import Conjectures.Goldbach.Ogp14SecondUnion14.Joint

open WeierstrassCurve Affine FiniteLevel
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def localRing (prime : ℕ) [hp : Fact prime.Prime] : Subring ℚ :=
  { add_mem' := fun {lhs rhs} hl hr h =>
      (hp.out.dvd_mul.mp (h.trans (Rat.add_den_dvd lhs rhs))).elim hl hr
    carrier := {arg | ¬ prime ∣ arg.den}
    one_mem' := by simp [hp.out.not_dvd_one]
    zero_mem' := by simp [hp.out.not_dvd_one]
    neg_mem' := by simp
    mul_mem' := fun {lhs rhs} hl hr h =>
      (hp.out.dvd_mul.mp (h.trans (Rat.mul_den_dvd lhs rhs))).elim hl hr }

variable {prime : ℕ} [Fact prime.Prime]

def residue (prime : ℕ) [Fact prime.Prime] : localRing prime →+* ZMod prime where
  toFun arg := ((arg : ℚ) : ZMod prime)
  map_zero' := Rat.cast_zero
  map_one' := Rat.cast_one
  map_add' lhs rhs := Rat.cast_add_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp lhs.property)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp rhs.property)
  map_mul' lhs rhs := Rat.cast_mul_of_ne_zero
    (mt (ZMod.natCast_eq_zero_iff _ _).mp lhs.property)
    (mt (ZMod.natCast_eq_zero_iff _ _).mp rhs.property)

lemma curve_eq {xx yy : ℚ} (hn : curve.Nonsingular xx yy) :
    yy^2 + yy = xx^3 - 1387 * xx + 68046 := by
  have eq := hn.left
  rw [equation_iff] at eq
  simpa [curve, model, toAffine, WeierstrassCurve.map, sub_eq_add_neg] using eq

lemma integral_y {xx yy : ℚ} (hn : curve.Nonsingular xx yy)
    (hx : ¬ prime ∣ xx.den) : ¬ prime ∣ yy.den := by
  let coord : localRing prime := ⟨xx,hx⟩
  have rhs : ¬ prime ∣ (xx^3 - 1387 * xx + 68046).den :=
    show xx^3 - 1387 * xx + 68046 ∈ localRing prime by
      exact (coord^3 - 1387 * coord + 68046 : localRing prime).property
  have div := Rat.sub_den_dvd (xx^3 - 1387 * xx + 68046) yy
  rw [← curve_eq hn, add_sub_cancel_right, Rat.den_pow, sq, curve_eq hn] at div
  exact fun hd => rhs (hd.trans (Nat.dvd_of_mul_dvd_mul_right yy.den_pos div))

lemma reduced_good (disc : (red model prime).Δ ≠ 0) {xx yy : ℚ}
    (hn : curve.Nonsingular xx yy) (hx : ¬ prime ∣ xx.den) :
    (red model prime).Nonsingular (xx : ZMod prime) (yy : ZMod prime) := by
  let xloc : localRing prime := ⟨xx,hx⟩
  let yloc : localRing prime := ⟨yy,integral_y hn hx⟩
  have eq : yloc ^ 2 + yloc = xloc ^ 3 - 1387 * xloc + 68046 := by
    apply Subtype.ext
    exact curve_eq hn
  have modEq := congrArg (residue prime) eq
  simp only [map_add, map_pow, map_mul, map_sub, map_ofNat] at modEq
  rw [← equation_iff_nonsingular_of_Δ_ne_zero disc, equation_iff]
  simp [red, model, toAffine, WeierstrassCurve.map, sub_eq_add_neg] at modEq ⊢
  exact modEq

abbrev reduceAt (prime : ℕ) [Fact prime.Prime] := canonical (W := model) prime

def clear (prime : ℕ) (pt : curve.Point) := ¬ prime ∣ (px pt).den

lemma reduce_some (disc : (red model prime).Δ ≠ 0) {xx yy : ℚ}
    (hn : curve.Nonsingular xx yy) (hx : ¬ prime ∣ xx.den) :
    reduceAt prime (Point.some xx yy hn) = Point.some _ _ (reduced_good disc hn hx) := by
  simp only [reduceAt, canonical, ite_eq_right hx, mkPt, dite_eq_left (reduced_good disc hn hx)]

lemma reduce_nonzero (disc : (red model prime).Δ ≠ 0) {pt : curve.Point}
    (hn : pt ≠ 0) (hc : clear prime pt) : reduceAt prime pt ≠ 0 := by
  cases pt with
  | zero => exact (hn rfl).elim
  | some xx yy good => rw [reduce_some disc good hc]; exact Point.some_ne_zero _

lemma slope_system {xx yy x' y' : ℚ} (hn : curve.Nonsingular xx yy)
    (hn' : curve.Nonsingular x' y') (hv : ¬ (xx = x' ∧ yy = curve.negY x' y')) :
    let grad := curve.slope xx x' yy y'
    grad * (xx - x') = yy - y' ∧
    grad * (yy + y' + 1) = xx ^ 2 + xx * x' + x' ^ 2 - 1387 := by
  dsimp only
  by_cases hx : xx = x'
  · have hy := fun eq => hv ⟨hx,eq⟩
    have he : yy = y' := Y_eq_of_Y_ne hn.left hn'.left hx hy
    rw [slope_of_Y_ne hx hy]
    subst x' y'
    have nz : yy + yy + 1 ≠ 0 := by
      norm_num [curve, model, toAffine, WeierstrassCurve.map, negY] at hy
      intro eq; apply hy; linarith
    norm_num [curve, model, toAffine, WeierstrassCurve.map, negY]
    rw [show yy - (-yy - 1) = yy + yy + 1 by ring, div_mul_cancel₀ _ nz]
    ring
  · rw [slope_of_X_ne hx]
    refine ⟨div_mul_cancel₀ _ (sub_ne_zero.mpr hx), ?_⟩
    field_simp
    linear_combination curve_eq hn - curve_eq hn'

lemma slope_unique {xx yy x' y' grad : ZMod prime}
    (hn : (red model prime).Nonsingular xx yy)
    (hn' : (red model prime).Nonsingular x' y')
    (line : grad * (xx - x') = yy - y')
    (line' : grad * (yy + y' + 1) = xx ^ 2 + xx * x' + x' ^ 2 - 1387) :
    ¬ (xx = x' ∧ yy = (red model prime).negY x' y') ∧
    (red model prime).slope xx x' yy y' = grad := by
  by_cases hx : xx = x'
  · have he : yy = y' := sub_eq_zero.mp (by rw [← line, hx, sub_self, mul_zero])
    subst x' y'
    have ny : yy ≠ (red model prime).negY xx yy := by
      intro eq
      rw [nonsingular_iff] at hn
      norm_num [red, model, toAffine, WeierstrassCurve.map, negY] at eq hn
      have hz : yy + yy + 1 = 0 := by linear_combination eq
      rw [hz, mul_zero] at line'
      exact (hn.2.resolve_right (not_not.mpr eq)) (by linear_combination line')
    refine ⟨fun hh => ny hh.2, ?_⟩
    rw [slope_of_Y_ne rfl ny, div_eq_iff (sub_ne_zero.mpr ny)]
    norm_num [red, model, toAffine, WeierstrassCurve.map, negY]
    linear_combination -line'
  · exact ⟨fun hh => hx hh.1, by rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx), line]⟩

lemma reduce_add (disc : (red model prime).Δ ≠ 0) {left right : curve.Point}
    (hl : clear prime left) (hr : clear prime right) (hs : clear prime (left + right)) :
    reduceAt prime (left + right) = reduceAt prime left + reduceAt prime right := by
  cases left with
  | zero => change reduceAt prime (0 + right) = 0 + _; rw [zero_add,zero_add]
  | some xx yy hn =>
    cases right with
    | zero => change reduceAt prime (_ + 0) = _ + 0; rw [add_zero, add_zero]
    | some x' y' hn' =>
      change ¬ prime ∣ xx.den at hl
      change ¬ prime ∣ x'.den at hr
      rw [reduce_some disc hn hl, reduce_some disc hn' hr]
      by_cases hv : xx = x' ∧ yy = curve.negY x' y'
      · rw [Point.add_of_Y_eq hv.1 hv.2, Point.add_of_Y_eq (congrArg (fun val : ℚ => (val : ZMod prime)) hv.1)]
        · rfl
        · rw [hv.2]
          simp [negY, red, curve, model, toAffine, WeierstrassCurve.map]
          rw [Rat.cast_sub_of_ne_zero, Rat.cast_neg, Rat.cast_one]
          · simpa [ZMod.natCast_eq_zero_iff] using integral_y hn' hr
          · simp
      rw [Point.add_some hv] at hs ⊢
      rw [reduce_some disc (nonsingular_add hn hn' hv) hs]
      let slope := curve.slope xx x' yy y'
      let result := curve.addX xx x' slope
      let xloc : localRing prime := ⟨xx,hl⟩
      let yloc : localRing prime := ⟨yy,integral_y hn hl⟩
      let xloc' : localRing prime := ⟨x',hr⟩
      let yloc' : localRing prime := ⟨y',integral_y hn' hr⟩
      let out : localRing prime := ⟨result,hs⟩
      have hgrad : ¬ prime ∣ slope.den := by
        have hsq : slope^2 ∈ localRing prime := by
          have eq : slope ^ 2 = result + xx + x' := by
            simp [result, addX, curve, model, toAffine, WeierstrassCurve.map]
            ring
          rw [eq]
          exact (out + xloc + xloc').property
        change ¬ prime ∣ (slope^2).den at hsq
        rw [Rat.den_pow] at hsq
        exact fun hd => hsq (dvd_pow hd (by decide))
      let grad : localRing prime := ⟨slope,hgrad⟩
      have line : grad * (xloc - xloc') = yloc - yloc' := by
        apply Subtype.ext
        exact (slope_system hn hn' hv).1
      have line' : grad * (yloc + yloc' + 1) = xloc ^ 2 + xloc * xloc' + xloc' ^ 2 - 1387 := by
        apply Subtype.ext
        exact (slope_system hn hn' hv).2
      have modLine := congrArg (residue prime) line
      have modLine' := congrArg (residue prime) line'
      simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at modLine modLine'
      obtain ⟨nv,eq⟩ := slope_unique (reduced_good disc hn hl) (reduced_good disc hn' hr) modLine modLine'
      rw [Point.add_some nv, Point.some.injEq]
      have hx : out = grad^2 - xloc - xloc' := by
        apply Subtype.ext
        simp [out, result, grad, xloc, xloc', addX, curve, model, toAffine, WeierstrassCurve.map]
      have hy : (⟨_,integral_y (nonsingular_add hn hn' hv) hs⟩ : localRing prime) =
          -(grad * (out - xloc) + yloc) - 1 := by
        apply Subtype.ext
        simp [out,result,grad,xloc,yloc,slope,addY,negAddY,negY,curve,model,toAffine,WeierstrassCurve.map]
      have modX := congrArg (residue prime) hx
      have modY := congrArg (residue prime) hy
      simp only [map_add,map_sub,map_pow,map_neg,map_mul,map_one] at modX modY
      rw [modX] at modY
      rw [eq]
      constructor
      · refine modX.trans ?_
        simp [addX,red,model,toAffine,WeierstrassCurve.map]
        rfl
      · refine modY.trans ?_
        simp [addY,negAddY,negY,addX,red,model,toAffine,WeierstrassCurve.map]
        rfl

lemma clear_zero (prime : ℕ) [hp : Fact prime.Prime] : clear prime 0 := by
  simp [clear, px, hp.out.not_dvd_one]

lemma reduce_scale (disc : (red model prime).Δ ≠ 0) (pt : curve.Point) (coeff : ℤ)
    (hc : ∀ val : ℤ, val.natAbs ≤ coeff.natAbs → clear prime (val • pt)) :
    reduceAt prime (coeff • pt) = coeff • reduceAt prime pt := by
  have pos (amount : ℕ) (ha : amount ≤ coeff.natAbs) :
      reduceAt prime (amount • pt) = amount • reduceAt prime pt := by
    induction amount with
    | zero => rw [zero_nsmul,zero_nsmul]; rfl
    | succ amount ih =>
      have h (val : ℕ) (le : val ≤ coeff.natAbs) : clear prime (val • pt) := by
        simpa only [natCast_zsmul] using hc val (by simpa)
      have unit : clear prime pt := by simpa using h 1 (by omega)
      rw [succ_nsmul, reduce_add disc (h amount (by omega)) unit (by rw [← succ_nsmul]; exact h _ ha),
        ih (by omega), succ_nsmul]
  rcases le_total 0 coeff with nonneg | nonpos
  · simpa [← natCast_zsmul, Int.natCast_natAbs, abs_of_nonneg nonneg] using pos coeff.natAbs le_rfl
  · have hneg : (coeff.natAbs : ℤ) = -coeff := by omega
    have complement : clear prime (coeff.natAbs • pt) := by
      simpa only [natCast_zsmul] using hc coeff.natAbs (by omega)
    have cancel : coeff • pt + coeff.natAbs • pt = 0 := by
      rw [← natCast_zsmul, hneg, neg_smul, add_neg_cancel]
    have hh := reduce_add disc (hc coeff le_rfl) complement (by rw [cancel]; exact clear_zero _)
    rw [cancel, pos _ le_rfl, ← natCast_zsmul, hneg, neg_smul, ← sub_eq_add_neg] at hh
    exact sub_eq_zero.mp hh.symm

variable {dim : ℕ}

def inBox (size : ℕ) (vec : Fin dim → ℤ) := ∀ idx, (vec idx).natAbs ≤ size

def clearBox (prime size : ℕ) (family : Fin dim → curve.Point) :=
  ∀ vec : Fin dim → ℤ, inBox size vec → clear prime (Fintype.linearCombination ℤ family vec)

lemma reduce_combination (disc : (red model prime).Δ ≠ 0) {family : Fin dim → curve.Point}
    {size : ℕ} (box : clearBox prime size family) {vec : Fin dim → ℤ} (small : inBox size vec) :
    reduceAt prime (Fintype.linearCombination ℤ family vec) =
      Fintype.linearCombination ℤ (reduceAt prime ∘ family) vec := by
  have piece (indices : Finset (Fin dim)) : clear prime (∑ idx ∈ indices, vec idx • family idx) := by
    let sub := fun idx => if idx ∈ indices then vec idx else 0
    have bound : inBox size sub := by
      intro idx
      unfold sub
      split
      · exact small idx
      · simp
    simpa [Fintype.linearCombination_apply, sub, ite_smul, ← Finset.sum_filter] using box sub bound
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  generalize (Finset.univ : Finset (Fin dim)) = indices
  induction indices using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | @insert idx rest hn ih =>
    have hval (mult : ℤ) (hm : mult.natAbs ≤ (vec idx).natAbs) :
        clear prime (mult • family idx) := by
      have hb : inBox size (fun pos => if pos = idx then mult else 0) := by
        intro pos
        dsimp only
        split
        · exact hm.trans (small idx)
        · simp
      simpa [Fintype.linearCombination_apply, ite_smul] using box _ hb
    rw [Finset.sum_insert hn, Finset.sum_insert hn, reduce_add disc (hval _ le_rfl) (piece rest)
      (by simpa only [Finset.sum_insert hn] using piece (insert idx rest)), ih, reduce_scale disc _ _ hval]
    rfl

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
