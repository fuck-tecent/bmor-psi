import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.MomentDefs

/-! Specialize the mixed moment estimate to vertices and midpoint edges. -/

noncomputable section
namespace ShortAP
open Finset
open scoped BigOperators

theorem traceSix_of_flat {ι : Type} {Ω : Finset ι} {q : ℕ} [NeZero q]
    {w : ι → ZMod q → ℝ} {ε : ℝ} (h : Flat Ω w formsSix ε) :
    (𝔼 i ∈ Ω, traceSix (w i)) ≤ ε := by
  let u : Fin 6 → Fin 12 := Fin.natAdd 6
  let v : Fin 6 → Fin 12 := Fin.castAdd 6
  let s := univ.image u
  let t := univ.image v
  have hd : Disjoint s t := by decide
  have hn : s ≠ ∅ := by decide
  have hh := h s t hd
  rw [ite_eq_right hn, sub_zero] at hh
  apply le_trans _ (le_of_abs_le hh)
  refine le_of_eq (expect_congr rfl fun i _ => expect_congr rfl fun x _ => ?_)
  have hu : Function.Injective u := by decide
  have hv : Function.Injective v := by decide
  unfold s t
  rw [prod_image hu.injOn, prod_image hv.injOn, mul_comm, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have hvj : formsSix x (v j) = x j := by
    unfold formsSix
    dsimp only [v, Fin.val_castAdd]
    rw [ite_eq_left j.isLt]
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have huj : formsSix x (u j) = mid (x j) (x (j+1)) := by
    unfold formsSix
    dsimp only [u, Fin.val_natAdd]
    rw [ite_eq_right (by omega : ¬ 6+j.val < 6)]
    have hj : (⟨(6 + j.val) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = j := by
      exact Fin.ext (show (6 + j.val) % 6 = j.val by omega)
    rw [hj]
  rw [hvj,huj]

end ShortAP
