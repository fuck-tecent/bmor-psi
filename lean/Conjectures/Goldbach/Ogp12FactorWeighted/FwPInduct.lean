import Conjectures.Goldbach.Ogp12FactorWeighted.FwPMask
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

lemma T_mul {a b : ℕ} (h : a.Coprime b) : T (a*b) = T a * T b := by
  rw [T, T, T, h.card_divisors_mul, Nat.cast_mul]

lemma T_prime {p : ℕ} (hp : p.Prime) : T p = 2 := by
  have he : p.divisors = {1,p} := by
    ext i
    simp only [Nat.mem_divisors,hp.ne_zero,ne_eq,not_false_eq_true,and_true,
      Nat.dvd_prime hp,mem_insert,mem_singleton]
  simp [T,he, Ne.symm hp.ne_one]

lemma sf_induction {P : ∀ n : ℕ, Squarefree n → Prop} (h1 : P 1 squarefree_one)
    (step : ∀ (p d : ℕ) (hp : p.Prime) (hd : Squarefree d) (hpd : p.Coprime d),
      P d hd → ∀ hpd' : Squarefree (p*d), P (p*d) hpd')
    (n : ℕ) (hn : Squarefree n) : P n hn := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n=1
    · subst n; exact h1
    obtain ⟨p,hp,d,rfl⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨hc,_,hd⟩ := Nat.squarefree_mul_iff.mp hn
    exact step p d hp hd hc (ih d (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hd.ne_zero) hp.one_lt) hd) hn

def Rough (U : ℝ) (s : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ s → 2 < p ∧ U ≤ (p:ℝ)

lemma Rough.of_dvd {U : ℝ} {d s : ℕ} (h : Rough U s) (hd : d ∣ s) : Rough U d :=
  fun p hp hpd => h p hp (hpd.trans hd)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
