import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.PowerResult

/-
来源：社区模块 Conjectures.Cuts.Refute19ec7793ee6330d5495ced5c。
原数学证明：Jordan 的 fixed-budget Green39 证明，以及 @alecsphys 的整数预算桥接。
原源：https://github.com/GuillaumeBAUD-coder/open-math-agents
Apache-2.0；本文件将100预算的趋零结果桥接至冻结逐点覆盖命题。
-/

theorem Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2 : ¬ (by
  classical
  exact
    Filter.Tendsto (fun q : {p : ℕ // p.Prime} => let p := q.val
    letI : NeZero p := ⟨q.property.ne_zero⟩
    let (k,c) := (Nat.sqrt p, 100 * Nat.sqrt p)
    let U := (Finset.univ : Finset (ZMod p)).powersetCard k
    ((U.filter (fun A => ∃ T : Finset (ZMod p), T.card ≤ c ∧ ∀ x : ZMod p, ∃ y ∈ A, ∃ t ∈ T, y+t=x)).card : ℝ) / U.card) Filter.atTop (nhds 1)) := by
  classical
  intro h
  let : Nonempty {q : ℕ // q.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  have h0 := GI.zc GC.Fx 100 (by norm_num)
  apply zero_ne_one (tendsto_nhds_unique h0 ?_)
  convert h using 1
  funext q
  letI : NeZero q.val := ⟨q.property.ne_zero⟩
  exact Green39.proportion_eq_frozen q.val _ _
