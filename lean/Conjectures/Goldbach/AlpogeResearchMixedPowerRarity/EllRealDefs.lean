import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.EllScalingRatio
import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- EllIndependentChord -/
section

/-! No pair or signed triple of the chosen points sums to the origin.
For the triple, a chord through two distinct negative abscissae has a
third intersection with strictly positive abscissa. -/

namespace MixPow.Ell
open WeierstrassCurve.Affine
noncomputable section

variable {n : ℕ} {a b : Slot → ℕ}

private theorem x_ne (h : Rep n a b) {i j : Slot} (hne : i ≠ j) :
    -(b i : ℚ) ≠ -(b j : ℚ) := by
  intro he
  have hb : b i = b j := by exact_mod_cast neg_inj.mp he
  have ha := (h.eqn i).trans (h.eqn j).symm
  rw [hb] at ha
  exact hne (h.inj (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0)
    (Nat.add_right_cancel ha)))

theorem RP_pair (h : Rep n a b) (i j : Slot) (hne : i ≠ j) :
    RP h i + RP h j ≠ 0 ∧ RP h i - RP h j ≠ 0 := by
  have hx := x_ne h hne
  unfold RP
  constructor
  · rw [Point.add_of_X_ne hx]
    exact Point.some_ne_zero _
  · intro he
    exact hx (Point.X_eq_iff.mpr (Or.inl (sub_eq_zero.mp he)))

private theorem signed (h : Rep n a b) (i : Slot) (X : EP (n:ℚ))
    (hX : X = RP h i ∨ X = -RP h i) :
    ∃ y : ℚ, ∃ h' : (mordell (n:ℚ)).Nonsingular (-(b i : ℚ)) y,
      X = Point.some _ _ h' := by
  rcases hX with rfl | rfl
  · exact ⟨_,RP_ns h i,rfl⟩
  · exact ⟨_,(nonsingular_neg ..).mpr (RP_ns h i),rfl⟩

theorem RP_tri (h : Rep n a b) (X Y Z : EP (n:ℚ))
    (hX : X = RP h 0 ∨ X = -RP h 0)
    (hY : Y = RP h 1 ∨ Y = -RP h 1)
    (hZ : Z = RP h 2 ∨ Z = -RP h 2) : X + Y + Z ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := signed h 0 X hX
  obtain ⟨v,hv,rfl⟩ := signed h 1 Y hY
  obtain ⟨w,hw,rfl⟩ := signed h 2 Z hZ
  rw [Point.add_of_X_ne (x_ne h (by decide : (0:Slot) ≠ 1))]
  have hpos (i : Slot) : 0 < (b i:ℚ) := by exact_mod_cast h.hb i
  intro he
  have hx := (Point.X_eq_iff.mpr (Or.inr (eq_neg_of_add_eq_zero_left he)))
  rw [addX] at hx
  simp only [zero_mul, add_zero, sub_zero] at hx
  linarith only [hx, hpos 0, hpos 1, hpos 2,
    sq_nonneg ((mordell (n:ℚ)).slope (-(b 0:ℚ)) (-(b 1:ℚ)) u v)]


/- A point with y = 0 has order two, and a point with x = 0 and
nonzero ordinate has order three by the horizontal tangent. -/
private theorem coords {P : EP (n:ℚ)} (hP : P ≠ 0) (h₂ : P + P ≠ 0)
    (h₃ : P + P + P ≠ 0) :
    ∃ (x y : ℚ) (hn : (mordell (n:ℚ)).Nonsingular x y),
      x ≠ 0 ∧ y ≠ 0 ∧ P = Point.some x y hn := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hn =>
    have hy : y ≠ (mordell (n:ℚ)).negY x y := fun hy =>
      h₂ (Point.add_self_of_Y_eq hy)
    refine ⟨x,y,hn,?_,?_,rfl⟩
    · intro hx
      subst x
      apply h₃
      rw [Point.add_self_of_Y_ne' hy, neg_add_eq_zero]
      rw [Point.some.injEq]
      simp only [negAddY, addX, slope_of_Y_ne rfl hy, zero_pow (by decide : 2 ≠ 0),
        zero_mul, mul_zero, sub_zero, add_zero, zero_div, zero_add, and_self]
    · rintro rfl
      exact hy (by simp)

theorem sum_finite_of {P : Slot → EP (n:ℚ)}
    (hi : ∀ u : Slot → ℤ, u ≠ 0 → (∑ i, u i • P i) ≠ 0)
    (u : Slot → ℤ) (hu : u ≠ 0) :
    ∃ (x y : ℚ) (hn : (mordell (n:ℚ)).Nonsingular x y),
      x ≠ 0 ∧ y ≠ 0 ∧ (∑ i, u i • P i) = Point.some x y hn := by
  have hm (k : ℤ) (hk : k ≠ 0) : k • (∑ i, u i • P i) ≠ 0 := by
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    apply hi (fun i => k*u i)
    intro he
    apply hu
    funext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left hk
  apply coords (hi u hu)
  · simpa only [two_zsmul] using hm 2 (by decide)
  · simpa only [show (3:ℤ) = 2+1 by decide, add_zsmul, two_zsmul, one_zsmul] using
      hm 3 (by decide)

end
end MixPow.Ell

end

/- EllCanonical -/
section

/-! Repulsion by descent modulo doubling. In an integral relation, any signed
sum over the odd coefficients is a double. A suitable choice of signs has
height at most 3L+C, but every nonzero double has height at least 4L-C.
Thus the coefficients are all even, and dividing by two gives a new relation. -/

namespace MixPow.Ell

variable {G : Type*} [AddCommGroup G]

private def mark (n : ℤ) (X : G) : G := if Even n then 0 else X

private theorem even_mark (n : ℤ) (X : G) : Even (n • X - mark n X) := by
  by_cases hn : Even n
  · rw [mark, ite_eq_left hn, sub_zero]
    obtain ⟨k,hk⟩ := hn
    exact ⟨k • X, by rw [hk, add_smul]⟩
  · rw [mark, ite_eq_right hn]
    obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp hn
    exact ⟨k • X, by rw [hk, two_mul, add_smul, add_smul, one_smul, add_sub_cancel_right]⟩

private theorem even_residue {a b c : ℤ} {X Y Z : G}
    (hr : a • X + b • Y + c • Z = 0) :
    Even (mark a X + mark b Y + mark c Z) := by
  have he := ((even_mark a X).add (even_mark b Y)).add (even_mark c Z)
  rw [show a • X - mark a X + (b • Y - mark b Y) + (c • Z - mark c Z) =
    (a • X + b • Y + c • Z) - (mark a X + mark b Y + mark c Z) by abel,
    hr, zero_sub] at he
  simpa only [neg_neg] using he.neg

private theorem flip_even {X X' : G} (h : X' = X ∨ X' = -X) : Even (X'-X) := by
  rcases h with rfl | rfl
  · rw [sub_self]
    exact ⟨0, (zero_add _).symm⟩
  · exact ⟨-X, sub_eq_add_neg _ _⟩

private theorem choose_sign {h : G → ℝ} {C : ℝ}
    (hpar : ∀ X Y, |h (X+Y) + h (X-Y) - 2*h X - 2*h Y| ≤ C)
    (X Y : G) :
    ∃ Y', (Y' = Y ∨ Y' = -Y) ∧ h (X+Y') ≤ h X + h Y + C/2 := by
  by_cases he : h (X+Y) ≤ h X + h Y + C/2
  · exact ⟨Y, Or.inl rfl, he⟩
  · refine ⟨-Y, Or.inr rfl, ?_⟩
    rw [← sub_eq_add_neg]
    linarith only [he, (abs_le.mp (hpar X Y)).2]

private theorem short_double {h : G → ℝ} {C L : ℝ}
    (hL : 2*C < L) (h0 : h 0 = 0)
    (hpar : ∀ X Y, |h (X+Y) + h (X-Y) - 2*h X - 2*h Y| ≤ C)
    (hmin : ∀ X, X ≠ 0 → L ≤ h X) (X : G) (he : Even X)
    (hs : h X ≤ 3*L+C) : X = 0 := by
  obtain ⟨Y,rfl⟩ := he
  by_cases hy : Y = 0
  · simp [hy]
  have he' := (abs_le.mp (hpar Y Y)).1
  rw [sub_self,h0] at he'
  linarith only [hmin Y hy, hL, hs, he']

private theorem short_sum {h : G → ℝ} {C L : ℝ}
    (hL : 2*C < L) (h0 : h 0 = 0)
    (hpar : ∀ X Y, |h (X+Y) + h (X-Y) - 2*h X - 2*h Y| ≤ C)
    (hmin : ∀ X, X ≠ 0 → L ≤ h X)
    {X Y Z : G} (he : Even (X+Y+Z))
    (hx : h X ≤ L) (hy : h Y ≤ L) (hz : h Z ≤ L) :
    ∃ Y' Z', (Y' = Y ∨ Y' = -Y) ∧ (Z' = Z ∨ Z' = -Z) ∧ X+Y'+Z' = 0 := by
  obtain ⟨Y', hy', hxy⟩ := choose_sign hpar X Y
  obtain ⟨Z', hz', hxyz⟩ := choose_sign hpar (X+Y') Z
  refine ⟨Y',Z',hy',hz',short_double hL h0 hpar hmin _ ?_ ?_⟩
  · rw [show X+Y'+Z' = X+Y+Z + (Y'-Y) + (Z'-Z) by abel]
    exact (he.add (flip_even hy')).add (flip_even hz')
  · linarith only [hx, hy, hz, hxy, hxyz]

private theorem signed_pair {X Y X' Y' : G} (h : X + Y ≠ 0 ∧ X - Y ≠ 0)
    (hx : X' = X ∨ X' = -X) (hy : Y' = Y ∨ Y' = -Y) : X'+Y' ≠ 0 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact h.1
  · rw [← sub_eq_add_neg]
    exact h.2
  · exact fun e => h.2 (sub_eq_zero.mpr (neg_add_eq_zero.mp e))
  · rw [← neg_add, neg_ne_zero]
    exact h.1

private theorem signed_one {X X' : G} (hx : X ≠ 0) (hs : X' = X ∨ X' = -X) : X' ≠ 0 := by
  rcases hs with rfl|rfl
  · exact hx
  · exact neg_ne_zero.mpr hx

private theorem all_even (P : Slot → G)
    (hn : ∀ i, P i ≠ 0)
    (hpair : ∀ i j, i ≠ j → P i + P j ≠ 0 ∧ P i - P j ≠ 0)
    (htri : ∀ X Y Z, (X = P 0 ∨ X = -P 0) → (Y = P 1 ∨ Y = -P 1) →
      (Z = P 2 ∨ Z = -P 2) → X+Y+Z ≠ 0)
    {a b c : ℤ} {Y Z : G}
    (hy : Y = mark b (P 1) ∨ Y = -mark b (P 1))
    (hz : Z = mark c (P 2) ∨ Z = -mark c (P 2))
    (he : mark a (P 0) + Y + Z = 0) : Even a ∧ Even b ∧ Even c := by
  by_cases hb : Even b
  · simp only [mark, ite_eq_left hb, neg_zero, or_self] at hy
    subst Y
    rw [add_zero] at he
    by_cases hc : Even c
    · simp only [mark, ite_eq_left hc, neg_zero, or_self] at hz
      subst Z
      rw [add_zero] at he
      by_cases ha : Even a
      · exact ⟨ha,hb,hc⟩
      · rw [mark, ite_eq_right ha] at he
        exact (hn 0 he).elim
    · rw [mark, ite_eq_right hc] at hz
      by_cases ha : Even a
      · rw [mark, ite_eq_left ha, zero_add] at he
        exact (signed_one (hn 2) hz he).elim
      · rw [mark, ite_eq_right ha] at he
        exact (signed_pair (hpair 0 2 (by decide)) (Or.inl rfl) hz he).elim
  · rw [mark, ite_eq_right hb] at hy
    by_cases hc : Even c
    · simp only [mark, ite_eq_left hc, neg_zero, or_self] at hz
      subst Z
      rw [add_zero] at he
      by_cases ha : Even a
      · rw [mark, ite_eq_left ha, zero_add] at he
        exact (signed_one (hn 1) hy he).elim
      · rw [mark, ite_eq_right ha] at he
        exact (signed_pair (hpair 0 1 (by decide)) (Or.inl rfl) hy he).elim
    · rw [mark, ite_eq_right hc] at hz
      by_cases ha : Even a
      · rw [mark, ite_eq_left ha, zero_add] at he
        exact (signed_pair (hpair 1 2 (by decide)) hy hz he).elim
      · rw [mark, ite_eq_right ha] at he
        exact (htri _ _ _ (Or.inl rfl) hy hz he).elim

private theorem descent {X Y Z : G} (h2 : ∀ W : G, W+W = 0 → W = 0)
    (he : ∀ a b c : ℤ, a • X + b • Y + c • Z = 0 → Even a ∧ Even b ∧ Even c)
    (a b c : ℤ) (hr : a • X + b • Y + c • Z = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  induction hm : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
  | ind n ih =>
    by_cases hzero : n = 0
    · omega
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := he a b c hr
    have hs : i • X + j • Y + k • Z = 0 := by
      apply h2
      rw [add_smul, add_smul, add_smul] at hr
      convert hr using 1
      abel
    have hi := ih (i.natAbs+j.natAbs+k.natAbs) (by omega) i j k hs rfl
    omega

theorem repulsion_of_two (h : G → ℝ) (P : Slot → G) {L C : ℝ}
    (hC : 0 ≤ C) (hl : 2*C < L) (h0 : h 0 = 0)
    (hpar : ∀ X Y, |h (X+Y) + h (X-Y) - 2*h X - 2*h Y| ≤ C)
    (hmin : ∀ X, X ≠ 0 → L ≤ h X) (heq : ∀ i, h (P i) = L)
    (hpair : ∀ i j, i ≠ j → P i + P j ≠ 0 ∧ P i - P j ≠ 0)
    (htri : ∀ X Y Z, (X = P 0 ∨ X = -P 0) → (Y = P 1 ∨ Y = -P 1) →
      (Z = P 2 ∨ Z = -P 2) → X+Y+Z ≠ 0)
    (u : Slot → ℤ) (hu : u ≠ 0) : ∑ i, u i • P i ≠ 0 := by
  have hn (i : Slot) : P i ≠ 0 := by
    intro he
    have hi := heq i
    rw [he, h0] at hi
    linarith only [hC,hl,hi]
  have h2 (W : G) (hw : W+W = 0) : W = 0 := by
    by_contra hne
    have hp := (abs_le.mp (hpar W W)).1
    rw [hw, sub_self, h0] at hp
    linarith only [hp, hmin W hne, hl, hC]
  have hm (n : ℤ) (i : Slot) : h (mark n (P i)) ≤ L := by
    rw [mark]
    split
    · rw [h0]
      linarith only [hl,hC]
    · exact (heq i).le
  have he (a b c : ℤ) (hr : a • P 0 + b • P 1 + c • P 2 = 0) :
      Even a ∧ Even b ∧ Even c := by
    obtain ⟨Y,Z,hy,hz,hs⟩ := short_sum hl h0 hpar hmin (even_residue hr)
      (hm a 0) (hm b 1) (hm c 2)
    exact all_even P hn hpair htri hy hz hs
  intro hr
  rw [Fin.sum_univ_three] at hr
  obtain ⟨h₀,h₁,h₂⟩ := descent h2 he (u 0) (u 1) (u 2) hr
  apply hu
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

theorem repulsion (h : G → ℝ) (P : Slot → G) {L C : ℝ}
    (hC : 0 ≤ C) (hL : 1000*C + 1 < L) (h0 : h 0 = 0)
    (hpar : ∀ X Y, |h (X+Y) + h (X-Y) - 2*h X - 2*h Y| ≤ C)
    (hmin : ∀ X, X ≠ 0 → L ≤ h X) (heq : ∀ i, h (P i) = L)
    (hpair : ∀ i j, i ≠ j → P i + P j ≠ 0 ∧ P i - P j ≠ 0)
    (htri : ∀ X Y Z, (X = P 0 ∨ X = -P 0) → (Y = P 1 ∨ Y = -P 1) →
      (Z = P 2 ∨ Z = -P 2) → X+Y+Z ≠ 0)
    (u : Slot → ℤ) (hu : u ≠ 0) : ∑ i, u i • P i ≠ 0 :=
  repulsion_of_two h P hC (L := L) (by linarith only [hL,hC]) h0 hpar hmin heq hpair htri u hu

end MixPow.Ell

end

/- EllHeightPair -/
section

/-! Primitive integral coordinates for the symmetric square of the abscissae.
The projective addition identity is Michael Stoll's theorem from Mathlib,
AlgebraicGeometry.EllipticCurve.Affine.AddSubMap (Apache 2.0). -/

noncomputable section
namespace MixPow.Ell
open WeierstrassCurve

variable {n : ℕ}

def ax (P : EP (n:ℚ)) : ℤ := (P.xRep 0).num
def bx (P : EP (n:ℚ)) : ℤ := (P.xRep 1).num * ((P.xRep 0).den:ℤ)

theorem ab_primitive (P : EP (n:ℚ)) : IsCoprime (ax P) (bx P) := by
  cases P with
  | zero => simp [ax,bx,Affine.Point.xRep]; exact isCoprime_one_left
  | some x y h => simpa [ax,bx] using x.isCoprime_num_den

private def fac (P : EP (n:ℚ)) : ℚ := (P.xRep 0).den

private theorem fac_ne (P : EP (n:ℚ)) : fac P ≠ 0 :=
  Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'

private theorem ax_cast (P : EP (n:ℚ)) : (ax P:ℚ) = fac P * P.xRep 0 :=
  (Rat.den_mul_eq_num _).symm

private theorem bx_cast (P : EP (n:ℚ)) : (bx P:ℚ) = fac P * P.xRep 1 := by
  cases P <;> simp [bx,fac,Affine.Point.xRep]

private theorem primitive_prod {A B C D : ℤ} (h : IsCoprime A B) (h' : IsCoprime C D) :
    ∃ r s u : ℤ, r*(B*D) + s*(A*D+B*C) + u*(A*C) = 1 := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,h'⟩ := h'
  let L := a*c*(A*C) + b*d*(B*D)
  let W := a*d*(A*D) + b*c*(B*C)
  refine ⟨b*d*(L+2*W), (a*d)^2*(A*D) + (b*c)^2*(B*C),
    a*c*(L+2*W) - (a*d-b*c)^2*(B*D), ?_⟩
  calc
    _ = ((a*A+b*B)*(c*C+d*D))^2 := by unfold L W; ring
    _ = 1 := by rw [h,h']; norm_num

private theorem integral_mult {A B C D u v w : ℤ} (h : IsCoprime A B) (h' : IsCoprime C D)
    (t : ℚ) (ht : t ≠ 0)
    (hu : (u:ℚ) = t * (B*D)) (hv : (v:ℚ) = t * (A*D+B*C))
    (hw : (w:ℚ) = t * (A*C)) :
    ∃ k : ℤ, k ≠ 0 ∧ u = k*(B*D) ∧ v = k*(A*D+B*C) ∧ w = k*(A*C) := by
  obtain ⟨r,s,z,he⟩ := primitive_prod h h'
  let k := r*u+s*v+z*w
  have hk : (k:ℚ) = t := by
    have hm : (r:ℚ)*(B*D) + s*(A*D+B*C) + z*(A*C) = 1 := by exact_mod_cast he
    unfold k
    push_cast
    rw [hu,hv,hw]
    linear_combination t * hm
  rw [← hk] at hu hv hw ht
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast ht
  · exact_mod_cast hu
  · exact_mod_cast hv
  · exact_mod_cast hw

private theorem raw_add_sub (P Q : EP (n:ℚ)) :
    ∃ t : ℚ, t ≠ 0 ∧
    f0 (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1) =
      t*((P+Q).xRep 1*(P-Q).xRep 1) ∧
    f1 (n:ℚ) (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1) =
      t*((P+Q).xRep 0*(P-Q).xRep 1+(P+Q).xRep 1*(P-Q).xRep 0) ∧
    f2 (n:ℚ) (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1) =
      t*((P+Q).xRep 0*(P-Q).xRep 0) := by
  obtain ⟨t,ht,he⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  refine ⟨t,ht,?_,?_,?_⟩
  · have h := congrFun he 2
    simp [Affine.Point.sym2x,addSubMap] at h
    rw [h]
    unfold f0
    ring
  · have h := congrFun he 1
    simp [Affine.Point.sym2x,addSubMap,b₂,b₄,b₆,mordell] at h
    rw [h]
    unfold f1
    ring
  · have h := congrFun he 0
    simp [Affine.Point.sym2x,addSubMap,b₄,b₆,b₈,mordell] at h
    rw [h]
    unfold f2
    ring

theorem primitive_pair (P Q : EP (n:ℚ)) :
    ∃ k : ℤ, k ≠ 0 ∧
    f0 (ax P) (bx P) (ax Q) (bx Q) = k * (bx (P+Q)*bx (P-Q)) ∧
    f1 (n:ℤ) (ax P) (bx P) (ax Q) (bx Q) =
      k * (ax (P+Q)*bx (P-Q)+bx (P+Q)*ax (P-Q)) ∧
    f2 (n:ℤ) (ax P) (bx P) (ax Q) (bx Q) = k * (ax (P+Q)*ax (P-Q)) := by
  obtain ⟨t,ht,h0,h1,h2⟩ := raw_add_sub P Q
  have hd := mul_ne_zero (fac_ne (P+Q)) (fac_ne (P-Q))
  have hu := pow_ne_zero 2 (mul_ne_zero (fac_ne P) (fac_ne Q))
  refine integral_mult (ab_primitive (P+Q)) (ab_primitive (P-Q)) _
    (div_ne_zero (mul_ne_zero hu ht) hd) ?_ ?_ ?_
  · unfold f0 at h0 ⊢
    push_cast
    simp only [ax_cast,bx_cast]
    rw [div_mul_eq_mul_div,eq_div_iff hd]
    linear_combination ((fac P*fac Q)^2 * (fac (P+Q)*fac (P-Q))) * h0
  · unfold f1 at h1 ⊢
    push_cast
    simp only [ax_cast,bx_cast]
    rw [div_mul_eq_mul_div,eq_div_iff hd]
    linear_combination ((fac P*fac Q)^2 * (fac (P+Q)*fac (P-Q))) * h1
  · unfold f2 at h2 ⊢
    push_cast
    simp only [ax_cast,bx_cast]
    rw [div_mul_eq_mul_div,eq_div_iff hd]
    linear_combination ((fac P*fac Q)^2 * (fac (P+Q)*fac (P-Q))) * h2

end MixPow.Ell
end

end

/- EllContent -/
section

/-! Content of the three biquadratic forms. We clear the denominators
in the common-root elimination of the round 40 norm argument, section 2.
Squaring the resulting identity handles the determinant squared directly. -/

namespace MixPow.Ell

section Ring

variable {R : Type*} [CommRing R] {n A B C D k : R}

theorem f2_coprime_ring (hA : IsCoprime A n) (hC : IsCoprime C n) :
    IsCoprime (f2 n A B C D) n := by
  rw [show f2 n A B C D = (A*C)^2 + n*(-4*B*D*(A*D+B*C)) by unfold f2; ring]
  exact (hA.mul_left hC).pow_left.add_mul_left_left _

private theorem coprime_denom (hab : IsCoprime A B) (hcd : IsCoprime C D)
    (h0 : k ∣ f0 A B C D) (h2 : k ∣ f2 n A B C D) : IsCoprime k B := by
  obtain ⟨u,v,hu⟩ := hcd.pow (m:=2) (n:=2)
  have ha : u*f2 n A B C D + v*f0 A B C D =
      A^2 + B*(-4*u*n*D*(A*D+B*C) + v*C*(B*C-2*A*D)) := by
    unfold f2 f0
    linear_combination A^2 * hu
  have hk := dvd_add (dvd_mul_of_dvd_right h2 u) (dvd_mul_of_dvd_right h0 v)
  rw [ha] at hk
  exact (hab.pow_left.add_mul_left_left _).of_isCoprime_of_dvd_left hk

private theorem square_sum {a b : R} (ha : k ∣ a) (hb : k ∣ b^2) : k ∣ (a+b)^2 := by
  rw [show (a+b)^2 = a*(a+2*b) + b^2 by ring]
  exact dvd_add (dvd_mul_of_dvd_left ha _) hb

private theorem eliminate (n A B C D : R) :
    36*((n*B^3)^2*D^2) =
      ((9*n*B^3-A^3)*B*f1 n A B C D + (4*A^2*B^2)*f2 n A B C D) +
      (A*D-B*C)*((9*n*B^3-A^3)*2*A*(2*A*D+B*C) +
        4*A^2*(A^2*(A*D+B*C)-4*n*B^3*D)) := by
  unfold f1 f2
  ring

theorem content_dvd_ring (hab : IsCoprime A B) (hcd : IsCoprime C D)
    (han : IsCoprime A n) (hcn : IsCoprime C n) (k : R)
    (h0 : k ∣ f0 A B C D) (h1 : k ∣ f1 n A B C D) (h2 : k ∣ f2 n A B C D) :
    k ∣ (36:R)^2 := by
  have hn := (f2_coprime_ring han hcn).of_isCoprime_of_dvd_left h2
  have hb := coprime_denom hab hcd h0 h2
  have hd : IsCoprime k D := by
    apply coprime_denom (n:=n) hcd hab
    · rwa [show f0 C D A B = f0 A B C D by unfold f0; ring]
    · rwa [show f2 n C D A B = f2 n A B C D by unfold f2; ring]
  have hu : IsCoprime k (((n*B^3)^2*D^2)^2) :=
    ((hn.mul_right hb.pow_right).pow_right.mul_right hd.pow_right).pow_right
  apply hu.dvd_of_dvd_mul_right
  rw [← mul_pow, eliminate]
  apply square_sum
  · exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left h0 _

end Ring

theorem f2_coprime {n A B C D : ℤ} (hA : IsCoprime A n) (hC : IsCoprime C n) :
    IsCoprime (f2 n A B C D) n := f2_coprime_ring hA hC

theorem content_dvd {n A B C D : ℤ} (hab : IsCoprime A B) (hcd : IsCoprime C D)
    (han : IsCoprime A n) (hcn : IsCoprime C n) (k : ℤ)
    (h0 : k ∣ f0 A B C D) (h1 : k ∣ f1 n A B C D) (h2 : k ∣ f2 n A B C D) :
    k ∣ (36:ℤ)^2 :=
  content_dvd_ring hab hcd han hcn k h0 h1 h2

end MixPow.Ell

end

/- EllRealDefs -/
section

/-! Weighted sup norms for a linear form and a quadratic form. -/
namespace MixPow.Ell
noncomputable section

def size (R A B : ℝ) : ℝ := max |A| (R * |B|)

def qsize (R u v w : ℝ) : ℝ := max (R^2 * |u|) (max (R * |v|) |w|)

theorem qsize_mul (R t u v w : ℝ) :
    qsize R (t*u) (t*v) (t*w) = |t| * qsize R u v w := by
  simp only [qsize, abs_mul, mul_max_of_nonneg _ _ (abs_nonneg t),
    mul_left_comm (R^2) |t|, mul_left_comm R |t|]

end
end MixPow.Ell

end
