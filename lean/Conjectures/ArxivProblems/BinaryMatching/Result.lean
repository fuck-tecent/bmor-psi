import Conjectures.ArxivProblems.BinaryMatching.Parity

/-
来源：GuillaumeBAUD-coder/open-math-agents，完整 BGS 证明；Apache-2.0。
变更：拆分模块、展开二元空间缩写、删除不符合平台静态规则的注释；数学内容保留。
-/
open scoped BigOperators

namespace OMA.BGS

theorem zz1r (s : ℕ) (hs : 2 ≤ s)
    (v : Fin (2 ^ (s - 1)) → BinarySpace s)
    (hv_nonzero : ∀ i, v i ≠ 0)
    (hv_sum : ∑ i, v i = 0) :
    ∃ e : Fin (2 ^ (s - 1)) × Fin 2 ≃ BinarySpace s,
      ∀ i, e (i, 0) + e (i, 1) = v i := by
  obtain ⟨φ, heven⟩ := exists_even_basis hs v hv_nonzero
  let d : Fin (2 ^ (s - 1)) → BinarySpace s := fun i => φ (v i)
  have hd : ∀ i, d i ≠ 0 := fun i => by simp [d, hv_nonzero i]
  have hd_sum : ∑ i, d i = 0 := by simp [d, ← map_sum, hv_sum]
  have hodd := odd_card_goodTreesOn hs d hd heven
  have hprop := fun S hne hnu => Lcoeff_proper_val2Ge hs d hd S hne hnu
  have huniv := Lcoeff_univ_val2Eq hs d hd hd_sum heven hodd
  obtain ⟨e', he'⟩ := zz10 hs d hd hprop huniv
  refine ⟨e'.trans φ.symm.toEquiv, fun i => ?_⟩
  simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv]
  rw [← map_add, he' i]
  simp [d]

end OMA.BGS
