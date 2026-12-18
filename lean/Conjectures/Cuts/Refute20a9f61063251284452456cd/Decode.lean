import Conjectures.Cuts.Refute20a9f61063251284452456cd.DecodeSpec

namespace Shift20.Dir
open Finset

private theorem ones_eval {X K : ℕ} (h : X ≤ K) (t : ℝ) :
    eval K (ones X) t = Shift18.F X t := by
  have hsup : Supported (ones X) X := by
    intro i hi
    by_contra hn
    exact hi (ite_eq_right (fun hmem => hn (mem_Icc.mp hmem).2))
  rw [← eval_extend hsup h]
  unfold eval poly Shift18.F
  refine sum_congr rfl fun n hn => ?_
  ·
    rw [show ones X n = 1 from ite_eq_left hn,one_mul]

theorem decode {m K X R z H : ℕ} {A B : Finset ℕ} (hs : Sizes m K X R z H)
    (hA : A ⊆ primes z) (hB : B ⊆ primes z) : Decode m K X H R A B := by
  have pA := piece_supported hs.hz m H hA
  have pB := piece_supported hs.hz m H hB
  have pR := rest_supported R (A∪B)
  have pAB := (pA.pow m).mul (pB.pow m)
  have hp : Supported (approx m H R A B) X :=
    fun n hn => ((pAB.mul pR) n hn).trans hs.hshort
  have hz := hs.hz
  have hr := hs.hr
  have hz' : 0 < z^H := by positivity
  have hzm : 0 < (z^H)^m := by positivity
  have hprod : 0 < (z^H)^m * (z^H)^m := by positivity
  have hshort := hs.hshort.trans hs.hx
  have hAB : (z^H)^m * (z^H)^m ≤ K := (Nat.le_mul_of_pos_right _ hr).trans hshort
  have hX : 0 < X := lt_of_lt_of_le (Nat.mul_pos hprod hr) hs.hshort
  have hm : (z^H)^m ≤ K := (Nat.le_mul_of_pos_right _ hzm).trans hAB
  have hval (t : ℝ) :
      eval K (piece m H A ^ m * piece m H B ^ m) t =
        (eval K (piece m H A) t)^m * (eval K (piece m H B) t)^m := by
    rw [eval_mul (pA.pow m) (pB.pow m) hzm hzm hAB,
      eval_pow pA hz' m hm,eval_pow pB hz' m hm]
  refine ⟨hp,?_,?_,eval_mul hp pR hX hr hs.hrfull,eval_mul hp pA hX hz' hs.hl,?_⟩
  · intro t
    rw [approx,eval_mul pAB pR hprod hr hshort,hval,Energy.model]
  · intro t
    rw [←ones_eval hs.hx t]
    simp only [eval,poly,diff_apply,sub_mul,sum_sub_distrib]
  · intro t s
    have hT : Supported (twist s (piece m H B ^ m)) ((z^H)^m) := by
      intro n hn
      apply pB.pow m n
      intro he
      exact hn (by rw [twist_apply,he,mul_zero])
    rw [pair,eval_mul pAB hT hprod hzm hs.hpair,hval,eval_twist,
      eval_pow pB hz' m hm]

end Shift20.Dir
