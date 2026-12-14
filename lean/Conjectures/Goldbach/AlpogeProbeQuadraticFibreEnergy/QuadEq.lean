import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreDefs

/-! Factoring differences in the quadratic coordinate and recovering the
four prime constraints from the two absolute factors. -/

open Finset
namespace ProbeSieve

theorem edges_eq {N x y : ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (edges N x y).1 * (edges N x y).2 = ((U N x : ℤ) - U N y).natAbs := by
  have hx' := mem_Icc.mp (mem_filter.mp hx).1
  have hy' := mem_Icc.mp (mem_filter.mp hy).1
  have h₁ : x ≤ N := by omega
  have h₂ : y ≤ N := by omega
  simp only [edges, ← Int.natAbs_mul, U, Nat.cast_mul, Nat.cast_sub h₁, Nat.cast_sub h₂]
  congr 1
  ring

theorem quad_eq {N : ℕ} {t : Quad} (ht : t ∈ quad N) :
    (frame N t).1.1 * (frame N t).1.2 = (frame N t).2.1 * (frame N t).2.2 := by
  obtain ⟨hm, he⟩ := mem_filter.mp ht
  simp only [mem_product] at hm
  simp only [frame, edges_eq hm.1.1 hm.2.1, edges_eq hm.1.2 hm.2.2]
  rw [show (U N t.1.1 : ℤ) - U N t.2.1 = -((U N t.1.2 : ℤ) - U N t.2.2) by omega,
    Int.natAbs_neg]

private theorem signed_edge {s : ℤ} (hs : |s| = 1) (x : ℤ) :
    s * (x.natAbs : ℤ) = x ∨ s * (x.natAbs : ℤ) = -x := by
  apply abs_eq_abs.mp
  rw [abs_mul, hs, one_mul, Int.natCast_natAbs, abs_abs]

private theorem edges_gate {N x y : ℕ} (hx : x ∈ pairs N) (hy : y ∈ pairs N) :
    (edges N x y).1 < N ∧ (edges N x y).2 < N ∧
      Gate N (edges N x y).1 (edges N x y).2 := by
  obtain ⟨hx', hpx, hqx⟩ := mem_filter.mp hx
  obtain ⟨hy', hpy, hqy⟩ := mem_filter.mp hy
  rw [mem_Icc] at hx' hy'
  simp only [edges]
  refine ⟨by omega, by omega, ?_⟩
  intro s t hs ht
  rcases signed_edge hs ((x : ℤ) - y) with h₁ | h₁ <;>
    rcases signed_edge ht ((N : ℤ) - x - y) with h₂ | h₂
  · exact ⟨N - y, hqy, by omega⟩
  · exact ⟨x, hpx, by omega⟩
  · exact ⟨N - x, hqx, by omega⟩
  · exact ⟨y, hpy, by omega⟩

theorem quad_gate {N : ℕ} {t : Quad} (ht : t ∈ quad N) :
    ∀ q ∈ ({(frame N t).1, (frame N t).2} : Finset (ℕ × ℕ)),
      q.1 < N ∧ q.2 < N ∧ Gate N q.1 q.2 := by
  have hm := (mem_filter.mp ht).1
  simp only [mem_product] at hm
  intro q hq
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact edges_gate hm.1.1 hm.2.1
  · exact edges_gate hm.1.2 hm.2.2

end ProbeSieve
