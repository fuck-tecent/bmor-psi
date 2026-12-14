import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.EdgeCarryBase
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.LineSites

/-! Lifting a wheel equation to one cyclic translate.
The representatives and exponent shifts come from
BlueLinnikSubpowerTripleVariance.CycleCellsPrelim and ShiftMoment. -/

noncomputable section
open GBLin GBLin.Fiber
namespace Five.Line

private theorem wheel_edge {Q d n : ℕ} [NeZero Q] (ho : Odd Q) (he : Even n)
    {x y : ZMod Q} {a b c : Fin d}
    (hxy : x + y + 2^a.val + 2^b.val + 2^c.val = ((n/2:ℕ) : ZMod Q)) :
    Fiber.rep x + Fiber.rep y + 2^(a.val+1) + 2^(b.val+1) + 2^(c.val+1) ≡ n [MOD 2*Q] := by
  refine (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr ho)).mp ⟨?_, ?_⟩
  · have hp (m : ℕ) : Even (2^(m+1):ℕ) :=
      Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (Nat.succ_ne_zero m)
    have h0 := (rep_odd ho x).add_odd (rep_odd ho y)
    exact (Nat.even_iff.mp (((h0.add (hp a.val)).add (hp b.val)).add (hp c.val))).trans
      (Nat.even_iff.mp he).symm
  · rw [← ZMod.natCast_eq_natCast_iff]
    have hn := congrArg (fun z : ℕ => (z : ZMod Q)) (Nat.two_mul_div_two_of_even he)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hn
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, rep_cast, pow_succ]
    rw [← hn, ← hxy]
    ring

theorem carry {Q T d m n : ℕ} [NeZero Q] [NeZero T] (ho : Odd Q) (he : Even n)
    (hperiod : 2^d ≡ 1 [MOD Q]) {x y : ZMod Q} {a b c : Fin d}
    (hxy : x + y + 2^a.val + 2^b.val + 2^c.val = ((n/2:ℕ) : ZMod Q)) :
    ∃ z : ZMod T, ∀ (i k l : Fin m) (e e' : ℕ) (t : ZMod T),
      let V := shifts T (2*Q) d m
      (arg Q T x e t : ZMod (2*Q*T)) + arg Q T y e' (z - V a i - V b k - V c l - t) +
        ((2^(a.val+1+d*i.val) + 2^(b.val+1+d*k.val) + 2^(c.val+1+d*l.val) +
          2^(e+1) + 2^(e'+1) : ℕ) : ZMod (2*Q*T)) = (n : ZMod (2*Q*T)) := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp (wheel_edge ho he hxy)
  refine ⟨(z : ZMod T), ?_⟩
  intro i k l e e' t V
  let u := (z : ZMod T) - V a i - V b k - V c l - t
  have ht : (((t.val:ℤ) + u.val + tupleH (2*Q) d a i +
      tupleH (2*Q) d b k + tupleH (2*Q) d c l : ℤ) : ZMod T) = z := by
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    unfold u V shifts
    abel
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht
  have hm : Fiber.rep x + 2*Q*t.val + (Fiber.rep y + 2*Q*u.val) +
      (2^(a.val+1+d*i.val) + 2^(b.val+1+d*k.val) + 2^(c.val+1+d*l.val)) ≡ n
      [MOD 2*Q*T] := by
    have hdiv := wheel_shift hperiod m
    rw [← TuplePeriodic.H_eq a i (hdiv a i), ← TuplePeriodic.H_eq b k (hdiv b k),
      ← TuplePeriodic.H_eq c l (hdiv c l)]
    refine Nat.modEq_iff_dvd.mpr ⟨j, ?_⟩
    push_cast at hz ⊢
    linear_combination hz + (2*(Q:ℤ))*hj
  have hb := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at hb
  simp only [arg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [translate ho x e t, translate ho y e' u, ← hb]
  abel

end Five.Line
