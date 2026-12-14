import Conjectures.Goldbach.Chen1973MovingResiduePrimeBilinearDispersion.ChenBlockControlAssembly
open Finset Filter
open scoped Classical
namespace ChenMoving

theorem chen_block_control : BlockControl := by
  apply block_control_from_clip
  intro X j _ _
  let P := 2^j
  let a := ⌈(X:ℝ)^(1/10:ℝ)⌉₊
  let b := ⌈(X:ℝ)^(1/3:ℝ)⌉₊
  have pos : 0<P := by dsimp [P]; positivity
  refine ⟨max (P-1) (a-1), min (2*P-1) (b-1), ?_, ?_, ?_⟩
  · ext q
    simp only [finalBlock,finalBand,mem_filter,mem_Ico,mem_Ioc,max_lt_iff,le_min_iff]
    change ((a≤q ∧ q<b) ∧ q.Prime ∧ q.Coprime X) ∧ Nat.log 2 q = j ↔
      ((P-1<q ∧ a-1<q) ∧ q≤2*P-1 ∧ q≤b-1) ∧ q.Prime ∧ q.Coprime X
    constructor
    · rintro ⟨⟨⟨low,high⟩,pr,co⟩,lg⟩
      have dlow : P ≤ q := by
        dsimp [P]; rw [←lg]; exact Nat.pow_log_le_self _ pr.ne_zero
      have dhi : q < 2*P := by
        dsimp [P]; rw [←lg]; simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) q
      exact ⟨by have := pr.pos; omega,pr,co⟩
    · rintro ⟨⟨⟨l₁,l₂⟩,u₁,u₂⟩,pr,co⟩
      have qp := pr.pos
      refine ⟨⟨⟨by omega,by omega⟩,pr,co⟩, Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_⟩
      · change P ≤ q; omega
      · rw [pow_succ]; change q < P*2; omega
  · change min _ _ ≤ 2*P; omega
  · intro q hq
    rw [mem_Ioc,max_lt_iff,le_min_iff] at hq
    apply mem_Ioc.mpr; change P-1<q ∧ q≤ P-1+P
    omega

end ChenMoving
