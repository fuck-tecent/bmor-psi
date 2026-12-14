import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace FiveWalk

abbrev R := Zsqrtd (-5)

theorem small (z : R) (h : 4 ≤ z.norm ∧ z.norm ≤ 6) : Irreducible z := by
  have bound (x : R) (hx : ¬ IsUnit x) (hn : x.norm ≠ 0) : 4 ≤ x.norm := by
    rw [← Zsqrtd.norm_eq_one_iff' (by decide)] at hx
    rw [Zsqrtd.norm_def] at hx hn ⊢
    by_cases hi : x.im = 0
    · rw [hi] at hx hn ⊢
      by_cases ha : -1 ≤ x.re ∧ x.re ≤ 1
      · obtain h1 | h1 | h1 : x.re = -1 ∨ x.re = 0 ∨ x.re = 1 := by omega
        all_goals simp [h1] at hx hn
      · rcases (show x.re ≤ -2 ∨ 2 ≤ x.re by omega) with ht | ht <;> nlinarith
    · have : 1 ≤ x.im * x.im := by
        rcases (show x.im ≤ -1 ∨ 1 ≤ x.im by omega) with ht | ht <;> nlinarith
      nlinarith [sq_nonneg x.re]
  refine ⟨fun u => ?_, ?_⟩
  · have := (Zsqrtd.norm_eq_one_iff' (by decide) z).mpr u
    omega
  · intro x y e
    rw [e, Zsqrtd.norm_mul] at h
    by_contra! hnu
    have hx := bound x hnu.1 (by intro he; simp [he] at h)
    have hy := bound y hnu.2 (by intro he; simp [he] at h)
    nlinarith [h.2]

theorem oddStep (p : R) (hp : Prime p) : (p.re + p.im) % 2 = 1 := by
  let w : R := ⟨1,1⟩
  let two : R := ((2 : ℤ) : R)
  have nw : ¬ two ∣ w := by
    rw [show two = ((2 : ℤ) : R) from rfl, Zsqrtd.intCast_dvd]
    decide
  have hpt : ¬ p ∣ two := by
    intro h
    have ha := ((small two (by decide)).dvd_iff.mp h).resolve_left hp.not_isUnit
    have hw : two ∣ w*w := ⟨⟨-2,1⟩, rfl⟩
    have hd := hp.dvd_or_dvd (h.trans hw)
    exact nw (ha.dvd.trans (hd.elim id id))
  by_contra he
  have hw : two ∣ p*w := by
    apply (Zsqrtd.intCast_dvd 2 _).mpr
    simp only [w, Zsqrtd.re_mul, Zsqrtd.im_mul]
    constructor <;> omega
  obtain ⟨q,hq⟩ := hw
  have hd : p ∣ two*q := by rw [← hq]; exact dvd_mul_right _ _
  obtain ⟨r,hr⟩ := (hp.dvd_or_dvd hd).resolve_left hpt
  apply nw
  refine ⟨r, sub_eq_zero.mp ?_⟩
  have hz : p * (w - two*r) = 0 := by
    rw [mul_sub, hq, hr, mul_left_comm two p, sub_self]
  have hn := congrArg Zsqrtd.norm hz
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero] at hn
  exact (Zsqrtd.norm_eq_zero_iff (by decide) _).mp
    ((mul_eq_zero.mp hn).resolve_left (mt (Zsqrtd.norm_eq_zero_iff (by decide) p).mp hp.ne_zero))

theorem inert (n : ℕ) [Fact n.Prime] (hn : 2 ≤ (n : ℤ))
    (ns : ∀ t : ZMod n, t*t ≠ -5) : Prime (((n : ℤ)) : R) := by
  have liftN (z : R) (h : (z.norm : ZMod n) = 0) : ((n : ℤ) : R) ∣ z := by
    rw [Zsqrtd.norm_def] at h
    push_cast at h
    have hi : (z.im : ZMod n) = 0 := by
      by_contra he
      apply ns (z.re / (z.im : ZMod n))
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero he he), ← mul_assoc]
      exact sub_eq_zero.mp h
    rw [hi, mul_zero, sub_zero] at h
    rw [Zsqrtd.intCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨(mul_eq_zero.mp h).elim id id, hi⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg Zsqrtd.re h
    rw [Zsqrtd.re_intCast, Zsqrtd.re_zero] at he
    omega
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide), Zsqrtd.norm_intCast]
    nlinarith
  · intro x y h
    obtain ⟨z,hz⟩ := h
    have he := congrArg Zsqrtd.norm hz
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at he
    have hm : (x.norm : ZMod n) * y.norm = 0 := by
      rw [← Int.cast_mul, he]
      simp
    exact (mul_eq_zero.mp hm).imp (liftN x) (liftN y)

theorem negP {z : R} (hp : Prime z) : Prime (-z) := by
  simpa only [Prime, neg_ne_zero, ← Zsqrtd.norm_eq_one_iff' (d := -5) (by decide), Zsqrtd.norm_neg, neg_dvd] using hp

end FiveWalk

open FiveWalk in
theorem Conjectures.Goldbach.AgfCayleyZnegFiveBipartitePrimeVsTriangleIrreducible : (by
  classical
  exact
    (∀ (k : ℕ) (walk : Fin (2 * k + 2) → Zsqrtd (-5)),
      walk 0 = walk (Fin.last (2 * k + 1)) →
      ¬ (∀ i : Fin (2 * k + 1), Prime (walk i.succ - walk i.castSucc))) ∧
    (¬ Prime (1 : Zsqrtd (-5)) ∧
      ¬ ∃ p₁ p₂ : Zsqrtd (-5), Prime p₁ ∧ Prime p₂ ∧ p₁ + p₂ = 1) ∧
    (∃ p₁ p₂ p₃ : Zsqrtd (-5), Prime p₁ ∧ Prime p₂ ∧ Prime p₃ ∧ p₁ + p₂ + p₃ = 1) ∧
    (∃ u₁ u₂ u₃ : Zsqrtd (-5),
      Irreducible u₁ ∧ Irreducible u₂ ∧ Irreducible u₃ ∧ u₁ + u₂ + u₃ = 0)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k w hw h
    have step (i : Fin (2*k+2)) :
        ((w i).re + (w i).im - (w 0).re - (w 0).im - (i.val : ℤ)) % 2 = 0 := by
      induction i using Fin.induction with
      | zero => simp
      | succ i ih =>
        have ho := oddStep _ (h i)
        rw [Zsqrtd.re_sub, Zsqrtd.im_sub] at ho
        simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
        omega
    have e := step (Fin.last (2*k+1))
    rw [← hw, Fin.val_last] at e
    omega
  · exact fun h => h.not_isUnit isUnit_one
  · rintro ⟨p,q,hp,hq,e⟩
    have h1 := oddStep p hp
    have h2 := oddStep q hq
    have hr := congrArg Zsqrtd.re e
    have hi := congrArg Zsqrtd.im e
    rw [Zsqrtd.re_add, Zsqrtd.re_one] at hr
    rw [Zsqrtd.im_add, Zsqrtd.im_one] at hi
    omega
  · let : Fact (Nat.Prime 11) := ⟨by decide⟩
    let : Fact (Nat.Prime 19) := ⟨by decide⟩
    let : Fact (Nat.Prime 31) := ⟨by decide⟩
    exact ⟨_, _, _, negP (inert 11 (by decide) (by decide)),
      negP (inert 19 (by decide) (by decide)), inert 31 (by decide) (by decide), rfl⟩
  · exact ⟨⟨2,0⟩, ⟨-1,1⟩, ⟨-1,-1⟩, small _ (by decide), small _ (by decide),
      small _ (by decide), rfl⟩
