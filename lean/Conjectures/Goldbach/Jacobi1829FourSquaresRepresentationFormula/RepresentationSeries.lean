import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.Normed.Ring.InfiniteSum

namespace GoldbachJacobiFourSquares

open Complex Filter UpperHalfPlane
open scoped BigOperators Topology

def squareTotal {k : ℕ} (v : Fin k → ℤ) : ℕ := ∑ i, (v i).natAbs ^ 2

theorem squareTotal_cast {k : ℕ} (v : Fin k → ℤ) :
    (squareTotal v : ℤ) = ∑ i, (v i) ^ 2 := by
  simp [squareTotal]

noncomputable def representations (n : ℕ) : ℕ :=
  Nat.card {v : Fin 4 → ℤ // squareTotal v = n}

theorem representations_eq (n : ℕ) :
    representations n = Nat.card {v : Fin 4 → ℤ // (∑ i, (v i) ^ 2) = (n : ℤ)} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
  rw [← squareTotal_cast, Int.natCast_inj]

private instance finite_squareTotal_fiber (n : ℕ) : Finite {v : Fin 4 → ℤ // squareTotal v = n} := by
  let f (v : {v : Fin 4 → ℤ // squareTotal v = n}) (i : Fin 4) :
      (Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) := by
    have hsq : ((v.1 i).natAbs) ^ 2 ≤ n := by
      have h : ((v.1 i).natAbs) ^ 2 ≤ squareTotal v.1 :=
        Finset.single_le_sum (f := fun k : Fin 4 => (v.1 k).natAbs ^ 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans_eq v.2
    have ha : (v.1 i).natAbs ≤ n := (Nat.le_self_pow (by decide) _).trans hsq
    exact ⟨v.1 i, by
      rw [Finset.mem_Icc]
      have h1 := (Int.le_natAbs : v.1 i ≤ ((v.1 i).natAbs : ℤ))
      have h2 := (show -v.1 i ≤ ((v.1 i).natAbs : ℤ) by simpa using (Int.le_natAbs (a := -v.1 i)))
      have hh : ((v.1 i).natAbs : ℤ) ≤ n := by exact_mod_cast ha
      omega⟩
  refine Finite.of_injective f ?_
  intro v w hvw
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hvw i))

private theorem hasSum_squareTotal_of_hasSum (q a : ℂ)
    (ha : HasSum (fun t : ℤ => q ^ (t.natAbs ^ 2)) a) :
    ∀ k : ℕ, HasSum (fun v : Fin k → ℤ => q ^ squareTotal v) (a ^ k) := by
  intro k
  induction k with
  | zero =>
    convert hasSum_fintype (fun v : Fin 0 → ℤ => q ^ squareTotal v) using 1
    simp [squareTotal]
  | succ k ih =>
    have hb := summable_mul_of_summable_norm
      ((summable_norm_iff).mpr ha.summable) ((summable_norm_iff).mpr ih.summable)
    have hh := ha.mul ih hb
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) := (Fin.consEquiv (fun _ => ℤ)).symm
    rw [← e.hasSum_iff] at hh
    convert hh using 1
    · funext v
      rw [squareTotal, Fin.sum_univ_succ, pow_add]
      rfl
    · rw [pow_succ']

theorem hasSum_representations (z : ℍ) :
    HasSum (fun n => (representations n : ℂ) * Function.Periodic.qParam 2 z ^ n)
      (jacobiTheta z ^ 4) := by
  let q := Function.Periodic.qParam 2 z
  have ha : HasSum (fun t : ℤ => q ^ (t.natAbs ^ 2)) (jacobiTheta z) := by
    have h := hasSum_jacobiTheta₂_term 0 z.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    refine h.congr_fun fun n => ?_
    rw [jacobiTheta₂_term, mul_zero, zero_add]
    dsimp [q, Function.Periodic.qParam]
    rw [← Complex.exp_nat_mul]
    push_cast
    have hs := congrArg (fun x : ℤ => (x : ℂ)) (Int.natAbs_sq n)
    simp only [Int.cast_pow, Int.cast_natCast] at hs
    rw [hs]
    congr 1
    ring
  have hh := hasSum_squareTotal_of_hasSum q (jacobiTheta z) ha 4
  refine (hh.tsum_fiberwise squareTotal).congr_fun fun n => ?_
  change (representations n : ℂ) * q ^ n = ∑' v : {v : Fin 4 → ℤ // squareTotal v = n}, q ^ squareTotal v.1
  let := Fintype.ofFinite {v : Fin 4 → ℤ // squareTotal v = n}
  simp only [show ∀ v : {v : Fin 4 → ℤ // squareTotal v = n}, squareTotal v.1 = n from
    fun v => v.2, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    representations, Nat.card_eq_fintype_card]

end GoldbachJacobiFourSquares
