import Mathlib

open Polynomial

namespace TwinPairing

abbrev R := Polynomial (ZMod 2)
noncomputable def T : R := X ^ 2 + X
noncomputable def S : R := X + 1

lemma two_zero : (2 : R) = 0 := by
  simpa using CharP.cast_eq_zero R 2

lemma invol (p : R) : (p.comp S).comp S = p := by
  have e : S.comp S = X := by
    unfold S
    rw [add_comp, X_comp, one_comp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [comp_assoc, e, comp_X]

lemma fixed (p : R) : (p.comp T).comp S = p.comp T := by
  have e : T.comp S = T := by
    unfold T S
    rw [add_comp, pow_comp, X_comp, CharTwo.add_sq, one_pow]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [comp_assoc, e]

lemma inj {p q : R} (h : p.comp T = q.comp T) : p = q := by
  have hz : (p-q).comp T = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.mp hz with hz | ⟨_,he⟩
  · exact sub_eq_zero.mp hz
  · have hd : T.natDegree = 2 := by
      unfold T
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    rw [he, natDegree_C] at hd
    contradiction

lemma unit_one {p : R} (hu : IsUnit p) : p = 1 := by
  obtain ⟨r,hr,rfl⟩ := Polynomial.isUnit_iff.mp hu
  have h : r = 1 := by
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) r hr.ne_zero
  rw [h, C_1]

lemma split (p : R) : ∃ a b : R, p = a.comp T + X * b.comp T := by
  induction p using Polynomial.induction_on with
  | C r => exact ⟨C r,0,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,b,rfl⟩ := hp
    obtain ⟨c,d,rfl⟩ := hq
    exact ⟨a+c,b+d,by rw [add_comp,add_comp]; ring⟩
  | monomial n r ih =>
    obtain ⟨a,b,h⟩ := ih
    refine ⟨X*b,a-b,?_⟩
    rw [pow_succ, ← mul_assoc, h, mul_comp, X_comp, sub_comp]
    unfold T
    ring

lemma norm_exists (p : R) : ∃ a : R, p * p.comp S = a.comp T := by
  obtain ⟨a,b,rfl⟩ := split p
  refine ⟨a^2 + a*b + X*b^2,?_⟩
  rw [add_comp, fixed, mul_comp, X_comp, fixed]
  simp only [add_comp, mul_comp, pow_comp, X_comp]
  unfold S T
  linear_combination X * a.comp (X^2 + X) * b.comp (X^2 + X) * two_zero

lemma back (p f : R) (hn : p * p.comp S = f.comp T)
    (hd : p.comp S ≠ p) (hf : Irreducible f) : Irreducible p := by
  constructor
  · intro hu
    apply hd
    rw [unit_one hu, one_comp]
  intro a b hab
  obtain ⟨c,hc⟩ := norm_exists a
  obtain ⟨d,hd'⟩ := norm_exists b
  have he : f = c*d := by
    apply inj
    rw [← hn, hab, mul_comp, mul_comp, ← hc, ← hd']
    ring
  rcases hf.isUnit_or_isUnit he with hu | hu
  · left
    apply isUnit_of_mul_isUnit_left (y := a.comp S)
    rw [hc, unit_one hu, one_comp]
    exact isUnit_one
  · right
    apply isUnit_of_mul_isUnit_left (y := b.comp S)
    rw [hd', unit_one hu, one_comp]
    exact isUnit_one

lemma cancel_factor {p a b : R} (hp : Irreducible p) (hd : p.comp S ≠ p)
    (he : p * p.comp S = a.comp T * b.comp T) (ha : p ∣ a.comp T) : IsUnit b := by
  obtain ⟨q,hq⟩ := ha
  rw [hq,mul_assoc] at he
  have h := mul_left_cancel₀ hp.ne_zero he
  have hs := congrArg (fun g : R => g.comp S) h
  change (p.comp S).comp S = (q * b.comp T).comp S at hs
  rw [invol, mul_comp, fixed] at hs
  rcases hp.isUnit_or_isUnit hs with hu | hu
  · have hq1 : q = 1 := by
      rw [← invol q, unit_one hu, one_comp]
    rw [hq1,mul_one] at hq
    exact (hd (by rw [← hq, fixed])).elim
  · have hb : b = 1 := inj (by rw [one_comp, unit_one hu])
    rw [hb]
    exact isUnit_one

lemma forward (p f : R) (hn : p * p.comp S = f.comp T)
    (hd : p.comp S ≠ p) (hp : Irreducible p) : Irreducible f := by
  constructor
  · intro hu
    apply hp.not_isUnit
    rw [unit_one hu, one_comp] at hn
    exact isUnit_of_mul_isUnit_left (show IsUnit (p * p.comp S) by rw [hn]; exact isUnit_one)
  intro a b hab
  rw [hab,mul_comp] at hn
  rcases hp.prime.dvd_or_dvd (show p ∣ a.comp T * b.comp T from ⟨_,hn.symm⟩) with ha | hb
  · exact Or.inr (cancel_factor hp hd hn ha)
  · rw [mul_comm (a.comp T)] at hn
    exact Or.inl (cancel_factor hp hd hn hb)

end TwinPairing

open TwinPairing

theorem Conjectures.Goldbach.F2tChar2TwinAutoPairingReduction : (by
  classical
  exact
    ∀ K : Polynomial (ZMod 2),
      let P : Polynomial (ZMod 2) :=
        Polynomial.X ^ 3 + Polynomial.X + K.comp (Polynomial.X ^ 2 + Polynomial.X)
      let F : Polynomial (ZMod 2) := K ^ 2 + Polynomial.X * K + Polynomial.X ^ 3
      P.comp (Polynomial.X + 1) = P + (Polynomial.X ^ 2 + Polynomial.X) ∧
      P * P.comp (Polynomial.X + 1) = F.comp (Polynomial.X ^ 2 + Polynomial.X) ∧
      (Irreducible P ↔ Irreducible F)) := by
  intro K
  let p : R := X^3 + X + K.comp T
  let f : R := K^2 + X*K + X^3
  have hshift : p.comp S = p + T := by
    unfold p
    rw [add_comp, fixed, add_comp, pow_comp, X_comp]
    unfold S T
    linear_combination (X^2 + X + 1) * two_zero
  have hnorm : p * p.comp S = f.comp T := by
    rw [hshift]
    unfold p f
    simp only [add_comp, mul_comp, pow_comp, X_comp]
    unfold T
    linear_combination ((X^3+X)*K.comp (X^2+X) - X^5 + X^2) * two_zero
  have hd : p.comp S ≠ p := by
    intro he
    have ht : T = 0 := add_left_cancel (show p + T = p + 0 by rw [← hshift, he, add_zero])
    have hdeg : T.natDegree = 2 := by
      unfold T
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
    rw [ht, natDegree_zero] at hdeg
    contradiction
  exact ⟨hshift, hnorm, forward p f hnorm hd, back p f hnorm hd⟩
