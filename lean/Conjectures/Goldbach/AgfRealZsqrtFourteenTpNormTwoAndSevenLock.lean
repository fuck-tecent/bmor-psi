import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AgfRealZsqrtFourteenTpNormTwoAndSevenLock : (by
  classical
  exact (Prime (⟨4, 1⟩ : Zsqrtd 14) ∧ 0 < (⟨4, 1⟩ : Zsqrtd 14).re ∧
    (⟨4, 1⟩ : Zsqrtd 14).norm = 2) ∧
    (¬ ∃ z : Zsqrtd 14, z.norm = -1) ∧
    (¬ ∃ z : Zsqrtd 14, z.norm = 7)) := by
  let p : Zsqrtd 14 := ⟨4, 1⟩
  have hNorm : p.norm = 2 := by norm_num [p, Zsqrtd.norm_def]
  have hdiv (z : Zsqrtd 14) : p ∣ z ↔ Even z.re := by
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨2*q.re+7*q.im, ?_⟩
      rw [Zsqrtd.re_mul]
      dsimp [p]
      ring
    · rintro ⟨m, hm⟩
      refine ⟨⟨2*z.re-7*z.im, 2*z.im-m⟩, ?_⟩
      ext
      · rw [Zsqrtd.re_mul]
        dsimp [p]
        rw [hm]
        ring
      · rw [Zsqrtd.im_mul]
        dsimp [p]
        rw [hm]
        ring
  have hprime : Prime p := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h' : (4:ℤ) = 0 := congrArg Zsqrtd.re h
      omega
    · intro h
      have h' := (Zsqrtd.isUnit_iff_norm_isUnit p).mp h
      rw [hNorm] at h'
      norm_num [Int.isUnit_iff] at h'
    · intro x y h
      have he := (hdiv (x*y)).mp h
      rw [Zsqrtd.re_mul] at he
      have h14 : ¬ Odd (14:ℤ) := by decide
      have hp : Even x.re ∨ Even y.re := by
        have hy : Odd x.re → Even y.re := by
          simpa [Int.even_add', Int.odd_mul, h14, not_and_or] using he
        rcases Int.even_or_odd x.re with hx | hx
        · exact Or.inl hx
        · exact Or.inr (hy hx)
      exact hp.imp (hdiv x).mpr (hdiv y).mpr
  have hz14 : (14:ZMod 7) = 0 := by decide
  have hz7 : (7:ZMod 7) = 0 := by decide
  have hmod (z : Zsqrtd 14) : (z.re:ZMod 7)^2 = (z.norm:ZMod 7) := by
    rw [Zsqrtd.norm_def]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hz14, zero_mul, sub_zero, pow_two]
  refine ⟨⟨hprime, by decide, hNorm⟩, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hh := hmod z
    rw [hz, Int.cast_neg, Int.cast_one] at hh
    exact (show ∀ t : ZMod 7, t^2 ≠ -1 from by decide) _ hh
  · rintro ⟨z, hz⟩
    have hh := hmod z
    rw [hz, Int.cast_ofNat, hz7] at hh
    have hz0 : (z.re:ZMod 7) = 0 :=
      (show ∀ t : ZMod 7, t^2 = 0 → t = 0 from by decide) _ hh
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 7).mp hz0
    have hmul : 7*(7*m^2-2*z.im^2) = 7 := by
      calc
        _ = z.norm := by rw [Zsqrtd.norm_def, hm]; ring
        _ = 7 := hz
    have hEq : 7*m^2-2*z.im^2 = 1 := by omega
    have hCast := congrArg (fun n : ℤ => (n:ZMod 7)) hEq
    have hfinal : -(2:ZMod 7)*(z.im:ZMod 7)^2 = 1 := by
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hz7,
        zero_mul, zero_sub, neg_mul, Int.cast_one] using hCast
    exact (show ∀ t : ZMod 7, -(2:ZMod 7)*t^2 ≠ 1 from by decide) _ hfinal
