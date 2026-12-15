import Conjectures.Goldbach.Anon16Fermat7p5.Part2Reduction

namespace Fermat75

private def test71 (u r : ZMod 71) : Prop :=
  1+(r-1)*u = 0 ∨ (1+(r-1)*u)^14 = ((1-r)*7)^14

private instance (u r : ZMod 71) : Decidable (test71 u r) := by
  unfold test71
  infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem impossible71 :
    ∀ u : ZMod 71, test71 u 20 → test71 u 30 → test71 u 32 → False := by
  decide +kernel

local instance mapPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩

theorem sum71 {x y a : ℤ} (h : Expansion x y 7 0 0) (ha : 7*(x+y) = a^5) :
    (71:ℤ) ∣ x+y := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 71).mp
  rw [Int.cast_add]
  by_contra hn
  let u : ZMod 71 := (y:ZMod 71)/((x:ZMod 71)+y)
  have he : (7:ZMod 71)*((x:ZMod 71)+y) = (a:ZMod 71)^5 := by
    simpa using congrArg (Int.castRingHom (ZMod 71)) ha
  have ha0 : (a:ZMod 71) ≠ 0 := by
    intro e
    exact mul_ne_zero (by decide : (7:ZMod 71) ≠ 0) hn (he.trans (by rw [e]; norm_num))
  have check (r : ZMod 71) (hr : Phi r = 0) : test71 u r := by
    obtain ⟨w,hw⟩ := h (ZMod 71) r hr
    simp only [ite_true,Fin.val_zero,pow_zero,mul_one] at hw
    have eq : 1+(r-1)*u = (1-r)*7*(w/(a:ZMod 71))^5 := by
      rw [div_pow,← he]
      have h7 : (7:ZMod 71) ≠ 0 := by decide
      dsimp only [u]
      field_simp
      linear_combination hw
    unfold test71
    rw [eq]
    by_cases hh : w = 0
    · left; simp [hh]
    right
    have hp : ((w/(a:ZMod 71))^5)^14 = 1 := by
      rw [← pow_mul]
      exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hh ha0)
    rw [mul_pow,hp,mul_one]
  exact impossible71 u (check 20 (by decide)) (check 30 (by decide)) (check 32 (by decide))

private theorem different {x y : ℤ} (hs : x+y ≠ 0) {Y : K}
    (he : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y)) :
    Y^2 ≠ (-(6*t^2+4*t-13))^2 := by
  rw [neg_sq]
  intro h
  unfold Q t₃ numD4 at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · rw [e] at he
    have hz : ((10*(x+y)^2:ℤ):K) + ((-2*(x+y)^2:ℤ):K)*t +
        ((-4*(x+y)^2:ℤ):K)*t^2 = 0 := by
      push_cast
      linear_combination -he - (6*t+4)*(x:K)*y*cubic
    exact mul_ne_zero (by decide : (10:ℤ) ≠ 0) (pow_ne_zero _ hs) (linInd _ _ _ hz).1
  · rw [e] at he
    have hz : ((-16*(x^2+y^2)-14*x*y:ℤ):K) + ((6*(x^2+y^2)+2*x*y:ℤ):K)*t +
        ((8*(x^2+y^2)+6*x*y:ℤ):K)*t^2 = 0 := by
      push_cast
      linear_combination -he + (6*t+4)*(x:K)*y*cubic
    obtain ⟨_,h1,h2⟩ := linInd _ _ _ hz
    apply pow_ne_zero 2 hs
    nlinarith only [h1,h2]

/- The three conjugate norm equations still give a point on D4.
The factors 2-tᵢ cancel the unit in the quadratic identity. -/
theorem ramifiedD4 {x y : ℤ} (hs : x+y ≠ 0) (hn : H x y ≠ 0)
    (hex : Expansion x y 7 0 0) :
    ∃ X Y : K, OnD4 X Y ∧ Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) ∧
      Y^2 ≠ (-(6*t^2+4*t-13))^2 := by
  obtain ⟨g,hg⟩ := hex.norm t cubic
  obtain ⟨h,hh⟩ := hex.norm t₂ cubic₂
  obtain ⟨k,hk⟩ := hex.norm t₃ cubic₃
  simp [U] at hg hh hk
  have hq : Q t₃ x y ≠ 0 := by
    intro e
    have he := prodQ x y
    rw [e,mul_zero] at he
    exact hn (by exact_mod_cast he.symm)
  have hk0 : k ≠ 0 := by intro e; apply hq; simp [hk,e]
  let X := g*h/k^2
  let Y := numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) / Q t₃ x y
  have he : Y * Q t₃ x y = numD4 ((x:K)^2+(y:K)^2) ((x:K)*y) :=
    div_mul_cancel₀ _ hq
  have hunit : (2*t^2+3*t+1)*(2-t)*(2-t₂) = (2-t₃)^2 := by
    unfold t₂ t₃
    linear_combination (2*t^2-4*t-7)*cubic
  have hX : X^5 * (Q t₃ x y)^2 = (2*t^2+3*t+1)*Q t x y*Q t₂ x y := by
    dsimp only [X]
    rw [hg,hh,hk,div_pow,mul_pow,mul_pow (2-t₃),pow_right_comm k 2 5,
      mul_left_comm,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hk0))]
    linear_combination -g^5*h^5*hunit
  refine ⟨X,Y,?_,he,different hs he⟩
  unfold OnD4
  apply mul_right_cancel₀ (pow_ne_zero 2 hq)
  rw [← mul_pow Y, he, sub_mul, one_mul, mul_assoc (4 * _), hX, identityD4]
  unfold Q
  ring

end Fermat75
