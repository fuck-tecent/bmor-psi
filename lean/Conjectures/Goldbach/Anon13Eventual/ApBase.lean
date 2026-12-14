import Conjectures.Goldbach.Anon13Eventual.ApModel
import Conjectures.Goldbach.Anon13Eventual.ApPeriod

namespace AP
open Polynomial Finset

theorem roots_alg {c : List ℤ} {Z : Fin c.length → ℂ} (h : Roots c Z)
    (i : Fin c.length) : IsAlgebraic ℚ (Z i) :=
  ⟨charP c, ne_zero_of_natDegree_gt (i.isLt.trans_eq (char_degree c).symm), h.2 i⟩

theorem base_exists (c v : List ℤ) (hc : 0 < c.length) (hs : Squarefree (charP c)) :
    ∃ A Z : Fin c.length → ℂ, Base c v A Z := by
  have hp : charP c ≠ 0 := ne_zero_of_natDegree_gt (hc.trans_eq (char_degree c).symm)
  have hcard : Fintype.card ((charP c).rootSet ℂ) = c.length :=
    (card_rootSet_eq_natDegree (PerfectField.separable_iff_squarefree.mpr hs)
      (IsAlgClosed.splits _)).trans (char_degree c)
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let Z : Fin c.length → ℂ := fun i => (e i).val
  have hinj : Function.Injective Z := Subtype.val_injective.comp e.injective
  have hu : IsUnit (Matrix.vandermonde Z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hinj))
  obtain ⟨A, hA⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr hu
    (fun i => (v.getD i.val 0 : ℂ))
  refine ⟨A, Z, ⟨hinj, fun i => (mem_rootSet_of_ne hp).mp (e i).property⟩, ?_⟩
  intro n hn
  exact congrFun hA ⟨n, hn⟩

private theorem powerSum_rec {c : List ℤ} {A Z : Fin c.length → ℂ}
    (h : Roots c Z) (n : ℕ) :
    powerSum A Z (n + c.length) =
      ∑ j ∈ range c.length, (c.getD j 0 : ℂ) * powerSum A Z (n + j) := by
  have hz (i : Fin c.length) :
      Z i ^ c.length = ∑ j ∈ range c.length, (c.getD j 0 : ℂ) * Z i ^ j := by
    simpa only [charP, map_sub, map_pow, aeval_X, map_sum, map_mul, aeval_C, map_intCast,
      sub_eq_zero] using h.2 i
  unfold powerSum
  simp_rw [pow_add, hz, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem base_eq {c v : List ℤ} {u : ℕ → ℤ} {A Z : Fin c.length → ℂ}
    (h : Base c v A Z) (hu : Rec c v u) (n : ℕ) : powerSum A Z n = (u n : ℂ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < c.length
    · rw [h.2 n hn, hu.1 n hn]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
    rw [powerSum_rec h.1, hu.2, Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [Int.cast_mul, ih _ (Nat.add_lt_add_left (mem_range.mp hj) m)]

end AP
