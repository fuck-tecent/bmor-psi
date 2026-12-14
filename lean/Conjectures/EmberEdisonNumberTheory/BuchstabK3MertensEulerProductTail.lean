import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPiAssembly
import Conjectures.Cuts.Task2677fc7831c997f6b9ec9485
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail.External.EulerProductV.SchoenfeldLargeBridge

open BuchstabSwitching.External

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK3MertensEulerProductTail :
    (let R := fun x : ℝ =>
  (Real.log x / Real.exp (-Real.eulerMascheroniConstant)) *
    ∏ p ∈ (Finset.range (Nat.ceil x)).filter Nat.Prime, (1 - 1 / (p : ℝ))
let Bound := fun x : ℝ =>
  1 - 1 / (2 * (Real.log x) ^ 2) ≤ R x ∧ R x ≤ 1 + 1 / (2 * (Real.log x) ^ 2)
(∀ x : ℝ, 27000 ≤ x → x ≤ (10 : ℝ) ^ 12 → Bound x) ∧
((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ x : ℝ, 27000 ≤ x → Bound x)) := by
  dsimp only
  have hmid : ∀ t : ℝ, 27000 ≤ t → t ≤ (10 : ℝ) ^ 12 →
      (Real.log (Real.log t) + meisselMertensConst - jsMertensLoErr t ≤
       ∑ p ∈ (Finset.range (Nat.ceil t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      ((∑ p ∈ (Finset.range (Nat.ceil t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log t) + meisselMertensConst + jsMertensHiErr t) := by
    intro t ht hhi
    exact Conjectures.Cuts.Task2677fc7831c997f6b9ec9485 t (by linarith) hhi
  have htail : ∀ t : ℝ, (10 : ℝ) ^ 15 < t →
      (Real.log (Real.log t) + meisselMertensConst - jsMertensLoErr t ≤
       ∑ p ∈ (Finset.range (Nat.ceil t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ∧
      ((∑ p ∈ (Finset.range (Nat.ceil t)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
        Real.log (Real.log t) + meisselMertensConst + jsMertensHiErr t) := by
    intro t ht
    have htwelve : (10 : ℝ) ^ 12 < t := (by norm_num : (10 : ℝ) ^ 12 ≤ 10 ^ 15).trans_lt ht
    rw [jsMertensHiErr_eq_tail htwelve]
    exact Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b t ht
  refine ⟨fun x hx hxLarge => eulerR3_mem_Icc_mid_of_local_mertens hmid hx hxLarge, ?_⟩
  intro hGRH x hx
  rcases le_total x ((10 : ℝ) ^ 12) with hMid | hLarge
  · exact eulerR3_mem_Icc_mid_of_local_mertens hmid hx hMid
  · have hS : SchoenfeldRHBound canonicalLi2 :=
      Conjectures.Goldbach.RhSchoenfeldPiAssembly hGRH
    exact eulerR3_mem_Icc_large_of_local_mertens hS htail hLarge
