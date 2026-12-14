import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.Laurent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
Elimination in the positive coordinates x,y,z,u,v,w. The three equations
force all coordinates to be nonzero, including at rank six where v is fixed.
-/

noncomputable section
namespace Dwork.FKM.Tr
open scoped Classical

variable {K F : Type*} [Field K] [Field F]

def live (large : Bool) (a b l : K) (x : Fin 6 → K) : Prop :=
  x 0 * x 3 = a ∧
  (if large then x 1 * x 4 else x 4) = b ∧
  (if large then x 2 * x 5 else x 1 * x 2 * x 5) =
    (if large then l * (x 3 * x 4) else l * x 3)

def pot (large : Bool) (x : Fin 6 → K) : K :=
  x 0 + x 1 + x 2 + x 3 + (if large then x 4 else 0) + x 5

variable {large : Bool} {a b l : K} {x : Fin 6 → K}

private theorem live.last (hx : live large a b l x) (hd : large = false → b = 1) :
    x 0 * x 1 * x 2 * x 5 = l * (a * b) := by
  obtain ⟨hu, hv, hw⟩ := hx
  cases large
  · change x 1 * x 2 * x 5 = l * x 3 at hw
    calc
      _ = x 0 * (x 1 * x 2 * x 5) := by ring
      _ = _ := by rw [hw, hd rfl, ← hu]; ring
  · change x 2 * x 5 = l * (x 3 * x 4) at hw
    change x 1 * x 4 = b at hv
    calc
      _ = x 0 * x 1 * (x 2 * x 5) := by ring
      _ = _ := by rw [hw, ← hu, ← hv]; ring

theorem live.nonzero (hx : live large a b l x) (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (hd : large = false → b = 1) : ∀ i, x i ≠ 0 := by
  have h : x 0 * x 1 * x 2 * x 5 ≠ 0 := by
    rw [hx.last hd]
    exact mul_ne_zero hl (mul_ne_zero ha hb)
  obtain ⟨hxyz, hw⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hxy, hz⟩ := mul_ne_zero_iff.mp hxyz
  obtain ⟨hs, ht⟩ := mul_ne_zero_iff.mp hxy
  have hu : x 3 ≠ 0 := (mul_ne_zero_iff.mp (hx.1.symm ▸ ha : x 0 * x 3 ≠ 0)).2
  have hv : x 4 ≠ 0 := by
    have hv' := hx.2.1
    intro h0
    apply hb
    rw [← hv', h0]
    simp
  intro i
  fin_cases i
  · exact hs
  · exact ht
  · exact hz
  · exact hu
  · exact hv
  · exact hw

private def lift3 (large : Bool) (a b l : K) (t : Kˣ × Kˣ × Kˣ) : Fin 6 → K :=
  let x : K := t.1
  let y : K := t.2.1
  let z : K := t.2.2
  ![x, y, z, a / x, if large then b / y else b, (l * (a * b)) / (x*y*z)]

private theorem lift3_inj (large : Bool) (a b l : K) :
    Function.Injective (lift3 large a b l) := by
  intro v w h
  exact Prod.ext (Units.ext (congrFun h 0))
    (Prod.ext (Units.ext (congrFun h 1)) (Units.ext (congrFun h 2)))

private theorem lift3_live (hd : large = false → b = 1) (t : Kˣ × Kˣ × Kˣ) :
    live large a b l (lift3 large a b l t) := by
  obtain ⟨x,y,z⟩ := t
  cases large
  · change (x : K) * (a / x) = a ∧ b = b ∧
      (y : K) * z * (l * (a * b) / (x * y * z)) = l * (a / x)
    rw [hd rfl]
    refine ⟨?_, rfl, ?_⟩ <;> field_simp
  · change (x : K) * (a / x) = a ∧ (y : K) * (b / y) = b ∧
      (z : K) * (l * (a * b) / (x * y * z)) = l * (a / x * (b / y))
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

private theorem live.in_range (hx : live large a b l x) (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0)
    (hd : large = false → b = 1) : x ∈ Set.range (lift3 large a b l) := by
  have hn := hx.nonzero ha hb hl hd
  have hu : a / x 0 = x 3 := (div_eq_iff (hn 0)).mpr (by rw [mul_comm, hx.1])
  have hv : (if large then b / x 1 else b) = x 4 := by
    have hv' := hx.2.1
    cases large
    · exact hv'.symm
    · exact (div_eq_iff (hn 1)).mpr (by rw [mul_comm]; exact hv'.symm)
  have hw : l * (a * b) / (x 0 * x 1 * x 2) = x 5 :=
    (div_eq_iff (mul_ne_zero (mul_ne_zero (hn 0) (hn 1)) (hn 2))).mpr
      (by rw [mul_comm (x 5), hx.last hd])
  refine ⟨(Units.mk0 _ (hn 0), Units.mk0 _ (hn 1), Units.mk0 _ (hn 2)), ?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact hu
  · exact hv
  · exact hw

theorem sum_live [Fintype K] [Fintype Kˣ]
    (ha : a ≠ 0) (hb : b ≠ 0) (hl : l ≠ 0) (hd : large = false → b = 1)
    (ψ : AddChar K F) (w : F) :
    (∑ x : Fin 6 → K, if live large a b l x then w * ψ (pot large x) else 0) =
      w * S ψ a (if large then b else 0) (l * (a * b)) := by
  let f (t : Kˣ × Kˣ × Kˣ) := w * ψ (pot large (lift3 large a b l t))
  have he : (∑ t, f t) =
      ∑ x : Fin 6 → K, if live large a b l x then w * ψ (pot large x) else 0 := by
    apply Fintype.sum_of_injective _ (lift3_inj large a b l)
    · intro x hx
      exact ite_eq_right (fun h => hx (h.in_range ha hb hl hd))
    · intro t
      rw [ite_eq_left (lift3_live hd t)]
  rw [← he, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, S, Finset.mul_sum]
  cases large
  · simp [f, pot, lift3]
  · rfl

end Dwork.FKM.Tr
