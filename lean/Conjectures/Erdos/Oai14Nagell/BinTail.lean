import Conjectures.Erdos.Oai14Nagell.Auxiliary
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace NagellFive

lemma cubic_tail {R : Type*} [CommRing R] (x d : R) (e : ℕ) :
    d^3 ∣ (x+d)^e - (x^e + (e:R)*x^(e-1)*d + (e.choose 2:R)*x^(e-2)*d^2) := by
  induction e with
  | zero => norm_num [Nat.choose]
  | succ e ih =>
    by_cases he : 2 ≤ e
    · obtain ⟨w,hw⟩ := ih
      refine ⟨w*(x+d)+(e.choose 2:R)*x^(e-2),?_⟩
      rw [pow_succ (x+d) e, pow_succ x e, Nat.choose_succ_succ' e 1,
        Nat.choose_one_right, show e+1-1=e by omega, show e+1-2=e-1 by omega]
      push_cast
      have ex : x^e=x^(e-1)*x := by rw [←pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
      have ex' : x^(e-1)=x^(e-2)*x := by rw [←pow_succ,show e-2+1=e-1 by omega]
      rw [ex,ex'] at hw ⊢
      linear_combination (x+d)*hw
    · rcases (show e=0 ∨ e=1 by omega) with rfl|rfl
      · norm_num [Nat.choose]
      · refine ⟨0,?_⟩
        norm_num [Nat.choose]
        ring

lemma choose_unit {l e q : ℕ} (lp : l.Prime) (lo : 7 ≤ l) (nd : ¬l ∣ (q-1))
    (me : Nat.ModEq l (q*e) 1) : ¬l ∣ e.choose 2 := by
  have cop : ¬l ∣ q*e := by
    intro h
    have d : l ∣ 1 := (me.dvd_iff (dvd_refl l)).mp h
    have := Nat.le_of_dvd (by decide : 0 < 1) d
    omega
  have ep : 1 ≤ e := by
    by_contra! he
    exact cop (by simp [show e=0 by omega])
  have qp : 1 ≤ q := by
    by_contra! hq
    exact cop (by simp [show q=0 by omega])
  intro d
  have rel : e.choose 2 * 2 = e * (e-1) := by
    simpa only [show 2-1=1 by decide,Nat.choose_one_right] using Nat.choose_mul (n:=e) (by decide : 1 ≤ 2)
  have dv : l ∣ e*(e-1) := by rw [←rel];exact dvd_mul_of_dvd_left d _
  rcases lp.dvd_mul.mp dv with h|h
  · exact cop (dvd_mul_of_dvd_right h _)
  · have eh : Nat.ModEq l 1 e := (Nat.modEq_iff_dvd' ep).mpr h
    have qe : Nat.ModEq l 1 q := by simpa using me.symm.trans (eh.symm.mul_left q)
    exact nd ((Nat.modEq_iff_dvd' qp).mp qe)

end NagellFive
