import Mathlib

open Finset

private theorem twistGraphCard {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (f : F → F) :
    (((univ : Finset (F × F)).filter (fun z => z.2^2 = f z.1)).card : ℤ) =
      ∑ x, (quadraticChar F (f x) + 1) := by
  classical
  calc
    _ = ∑ z : F × F, (if z.2^2 = f z.1 then (1:ℤ) else 0) := by
      rw [← sum_filter]
      simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      change (∑ y : F, if y^2 = f x then (1:ℤ) else 0) = _
      rw [← sum_filter, ← quadraticChar_card_sqrts hF]
      have he : (univ.filter fun y => y^2 = f x) = {y : F | y^2 = f x}.toFinset := by
        ext y
        simp
      rw [he]
      simp

set_option maxHeartbeats 900000 in
theorem Conjectures.PrimeCertificates.TwistPairHalfOrders : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card


    ∀ a ∈ S, ∀ d : ZMod p, (¬ ∃ x : ZMod p, x^2=d) →
      let b := (d^2*a.1, d^3*a.2)
      b ∈ S ∧ order a + order b = 2*(p+1) ∧
      (order a % 4 = 2 ↔ order b % 4 = 2) ∧
      ∀ q r : ℕ, Nat.Prime q → Odd q → Nat.Prime r → Odd r →
        order a = 2*q → order b = 2*r →
        q+r=p+1 ∧ (q=r ↔ order a=p+1)) := by
  classical
  intro p hp h3 S order a ha d hd b
  have hd0 : d ≠ 0 := fun he => hd ⟨0, by simp [he]⟩
  have hχ : quadraticChar (ZMod p) d = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rintro ⟨x, hx⟩
    exact hd ⟨x, by rw [sq]; exact hx.symm⟩
  have hch : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hb : b ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change 4*(d^2*a.1)^3 + 27*(d^3*a.2)^2 ≠ 0
    rw [show 4*(d^2*a.1)^3 + 27*(d^3*a.2)^2 =
      d^6*(4*a.1^3+27*a.2^2) by ring]
    exact mul_ne_zero (pow_ne_zero _ hd0) (mem_filter.mp ha).2
  let f (v : ZMod p × ZMod p) (x : ZMod p) := x^3+v.1*x+v.2
  have hcount (v) : (order v : ℤ) = 1 + ∑ x, (quadraticChar (ZMod p) (f v x)+1) := by
    dsimp only [order]
    rw [Nat.cast_add, Nat.cast_one]
    exact congrArg ((1:ℤ) + ·) (twistGraphCard hch (f v))
  have hpair (x : ZMod p) : (quadraticChar (ZMod p) (f a x)+1) +
      (quadraticChar (ZMod p) (f b (d*x))+1) = 2 := by
    have he : f b (d*x) = d^3 * f a x := by dsimp [f, b]; ring
    rw [he, map_mul, map_pow, hχ]
    ring
  have hsum : order a + order b = 2*(p+1) := by
    have he : ((order a : ℤ) + order b) = 2*((p:ℤ)+1) := by
      rw [hcount, hcount, ← Equiv.sum_comp (Equiv.mulLeft₀ d hd0)
        (fun x => quadraticChar (ZMod p) (f b x)+1)]
      have hh : (∑ x : ZMod p, ((quadraticChar (ZMod p) (f a x)+1) +
          (quadraticChar (ZMod p) (f b (d*x))+1))) = ∑ _x : ZMod p, (2:ℤ) :=
        sum_congr rfl (fun x _ => hpair x)
      rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hh
      change 1 + (∑ x, (quadraticChar (ZMod p) (f a x)+1)) +
        (1 + ∑ x, (quadraticChar (ZMod p) (f b (d*x))+1)) = _
      linarith only [hh]
    exact_mod_cast he
  refine ⟨hb, hsum, ?_, ?_⟩
  · have hodd : Odd p := hp.out.odd_of_ne_two (by omega)
    obtain ⟨k, hk⟩ := hodd
    omega
  · intro q r _ _ _ _ hq hr
    omega
