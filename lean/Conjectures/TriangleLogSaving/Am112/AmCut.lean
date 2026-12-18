import Conjectures.TriangleLogSaving.Am112.AmGeometry
namespace PairBudget
open Finset
noncomputable section

theorem cut_bound {x T C B : ℝ} (_hx : 0 < x) (hT : 3 ≤ T) (hC : 0 < C) (hB : 0 ≤ B)
    (hc : ∀ N H : ℕ, 1 ≤ H → H ≤ N →
      (∑ h ∈ Icc 1 H, ∑ n ∈ Icc 1 N,
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h)) ≤
       C * (N:ℝ) * H)
    (N : ℕ) (S : Finset (ℕ × ℕ)) (hSN : ∀ p ∈ S, p.1 ≤ N)
    (hSB : ∀ p ∈ S, closePair T p → amp x p.1 * amp x p.2 ≤ B) :
    (∑ p ∈ S, bWeight x T p) ≤ B*(90000*C*(N:ℝ)^2/T) := by
  classical
  let F := S.filter (closePair T)
  let sh : ℕ × ℕ → ℕ × ℕ := fun p => (p.2-p.1,p.1)
  let v : ℕ × ℕ → ℝ := fun q =>
    ArithmeticFunction.vonMangoldt q.2 * ArithmeticFunction.vonMangoldt (q.2+q.1)
  let H := ⌊300*(N:ℝ)/T⌋₊
  have ht0 : 0 < T := by linarith
  have hf0 : 0 ≤ 300*(N:ℝ)/T := by positivity
  have hsumF : (∑ p ∈ S, bWeight x T p) = ∑ p ∈ F, bWeight x T p := by
    unfold F
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : closePair T p <;> simp [bWeight,hp]
  have hmem : ∀ p ∈ F, 1 ≤ p.2-p.1 ∧ p.2-p.1 ≤ H ∧ 1 ≤ p.1 ∧ p.1 ≤ N := by
    intro p hp
    have hS := (mem_filter.mp hp).1
    have hp' := (mem_filter.mp hp).2
    obtain ⟨hmp,hnp,hpf⟩ := hp'
    refine ⟨by omega,?_,hmp,hSN p hS⟩
    apply (Nat.le_floor_iff hf0).mpr
    exact (close_gap (m:=p.1) (n:=p.2) hT ⟨hmp,hnp,hpf⟩).trans
      (by gcongr; exact_mod_cast hSN p hS)
  have hhinc : F.image sh ⊆ Icc 1 H ×ˢ Icc 1 (300*N) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨h1,h2,h3,h4⟩ := hmem p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,
      mem_Icc.mpr ⟨h3,by change p.1 ≤ 300*N; omega⟩⟩
  have hIJ : Set.InjOn sh (↑F : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    rw [Finset.mem_coe] at hp hq
    have h1 := (mem_filter.mp hp).2.2.1
    have h2 := (mem_filter.mp hq).2.2.1
    have h3 : p.1 = q.1 := congrArg Prod.snd he
    have h4 : p.2-p.1 = q.2-q.1 := congrArg Prod.fst he
    exact Prod.ext h3 (by omega)
  have h0 : ∀ p, 0 ≤ v p := fun _ => mul_nonneg
    ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have Hle : (H:ℝ) ≤ 300 * (N:ℝ)/T := Nat.floor_le hf0
  have Hle' : H ≤ 300*N := by
    have ht1 : 1 ≤ T := by linarith
    have hh : (H:ℝ) ≤ 300*(N:ℝ) := Hle.trans (div_le_self (by positivity) ht1)
    exact_mod_cast hh
  have hBd : ∑ q ∈ F.image sh, v q ≤ 90000*C*(N:ℝ)^2/T := by
    by_cases hH : 1 ≤ H
    · calc
        _ ≤ ∑ q ∈ Icc 1 H ×ˢ Icc 1 (300*N), v q :=
          sum_le_sum_of_subset_of_nonneg hhinc (fun q _ _ => h0 q)
        _ = ∑ h ∈ Icc 1 H, ∑ n ∈ Icc 1 (300*N),
              ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n+h) := by
                rw [sum_product]
        _ ≤ C * ((300*N:ℕ):ℝ) * H := hc _ _ hH Hle'
        _ ≤ _ := by
          push_cast
          have mu := mul_le_mul_of_nonneg_left Hle (show 0 ≤ C * (300*(N:ℝ)) by positivity)
          convert mu using 1; ring
    · have hEmpty : F = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hh := hmem p hp
        omega
      rw [hEmpty,image_empty,sum_empty]
      positivity
  apply hsumF.le.trans
  calc
    _ ≤ ∑ p ∈ F, B*v (sh p) := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_filter.mp hp).2
      have hv := hSB p (mem_filter.mp hp).1 hp'
      simp only [bWeight,ite_eq_left hp',aWeight,v,sh]
      have he : p.1+(p.2-p.1) = p.2 := by
        have hh := hp'.2.1
        omega
      rw [he]
      have hb := mul_le_mul_of_nonneg_right hv (show 0 ≤ ArithmeticFunction.vonMangoldt p.1 *
        ArithmeticFunction.vonMangoldt p.2 by positivity)
      convert hb using 1; ring
    _ = B*(∑ q ∈ F.image sh,v q) := by rw [mul_sum,sum_image hIJ]
    _ ≤ _ := mul_le_mul_of_nonneg_left hBd hB

end
end PairBudget
