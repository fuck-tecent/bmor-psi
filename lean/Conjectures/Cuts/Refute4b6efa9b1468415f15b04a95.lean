import Mathlib.Algebra.Quaternion
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Push

private def blocked (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59].any
    (fun d => decide (1 < d ∧ d < n ∧ n % d = 0))

private theorem blocked_not_prime {n : ℕ} (h : blocked n = true) (hp : n.Prime) : False := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true hd
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h₃)
  omega

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem grid :
    ((List.range 3).all fun i => (List.range 4).all fun j =>
      (List.range 5).all fun k => (List.range 26).all fun l =>
        blocked ((i+1)^2 + (j+1)^2 + 5*(k+1)^2 + 5*(l+1)^2) ||
        blocked ((3-i)^2 + (4-j)^2 + 5*(5-k)^2 + 5*(26-l)^2)) = true := by
  decide +kernel

private theorem noPrimePair :
    ∀ i : Fin 3, ∀ j : Fin 4, ∀ k : Fin 5, ∀ l : Fin 26,
    ¬ (((i.val+1)^2 + (j.val+1)^2 + 5*(k.val+1)^2 + 5*(l.val+1)^2).Prime ∧
       ((3-i.val)^2 + (4-j.val)^2 + 5*(5-k.val)^2 + 5*(26-l.val)^2).Prime) := by
  intro i j k l h
  have h₁ := List.all_eq_true.mp grid i.val (List.mem_range.mpr i.isLt)
  have h₂ := List.all_eq_true.mp h₁ j.val (List.mem_range.mpr j.isLt)
  have h₃ := List.all_eq_true.mp h₂ k.val (List.mem_range.mpr k.isLt)
  have h₄ := List.all_eq_true.mp h₃ l.val (List.mem_range.mpr l.isLt)
  rcases Bool.or_eq_true_iff.mp h₄ with h' | h'
  · exact blocked_not_prime h' h.1
  · exact blocked_not_prime h' h.2

theorem Conjectures.Cuts.Refute4b6efa9b1468415f15b04a95 : ¬ (by
  classical
  exact
    let isPosPrime15 : QuaternionAlgebra ℤ (-1) 0 (-5) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.re ^ 2 + q.imI ^ 2 + 5 * q.imJ ^ 2 + 5 * q.imK ^ 2).natAbs.Prime
    ∀ w : QuaternionAlgebra ℤ (-1) 0 (-5),
      4 ≤ w.re → 4 ≤ w.imI → 4 ≤ w.imJ → 4 ≤ w.imK →
      Even (w.re + w.imI + w.imJ + w.imK) →
      ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-5), isPosPrime15 p ∧ isPosPrime15 q ∧ p + q = w) := by
  intro h
  obtain ⟨p, q, ⟨ha, hb, hc, hd, hp⟩, ⟨he, hf, hg, hh, hq⟩, hs⟩ :=
    h ⟨4,5,6,27⟩ (by decide) (by decide) (by decide) (by decide) ⟨21, by decide⟩
  have e₁ : p.re + q.re = 4 := congrArg (fun x => x.re) hs
  have e₂ : p.imI + q.imI = 5 := congrArg (fun x => x.imI) hs
  have e₃ : p.imJ + q.imJ = 6 := congrArg (fun x => x.imJ) hs
  have e₄ : p.imK + q.imK = 27 := congrArg (fun x => x.imK) hs
  apply noPrimePair ⟨(p.re-1).toNat, by omega⟩ ⟨(p.imI-1).toNat, by omega⟩
    ⟨(p.imJ-1).toNat, by omega⟩ ⟨(p.imK-1).toNat, by omega⟩
  constructor
  · convert hp using 1
    dsimp only
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_natAbs, abs_of_nonneg (by positivity)]
    push_cast
    rw [show (↑(p.re-1).toNat : ℤ) + 1 = p.re by omega]
    rw [show (↑(p.imI-1).toNat : ℤ) + 1 = p.imI by omega]
    rw [show (↑(p.imJ-1).toNat : ℤ) + 1 = p.imJ by omega]
    rw [show (↑(p.imK-1).toNat : ℤ) + 1 = p.imK by omega]
  · convert hq using 1
    dsimp only
    apply Nat.cast_injective (R := ℤ)
    rw [Int.natCast_natAbs, abs_of_nonneg (by positivity)]
    push_cast
    rw [show (↑(3 - (p.re-1).toNat : ℕ) : ℤ) = q.re by omega]
    rw [show (↑(4 - (p.imI-1).toNat : ℕ) : ℤ) = q.imI by omega]
    rw [show (↑(5 - (p.imJ-1).toNat : ℕ) : ℤ) = q.imJ by omega]
    rw [show (↑(26 - (p.imK-1).toNat : ℕ) : ℤ) = q.imK by omega]
