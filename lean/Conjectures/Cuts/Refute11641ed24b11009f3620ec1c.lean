import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Leaves
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.FrozenBridge

/- 数学反例及顶点数据归功于 Jasper Luo，固定公开版本：
https://github.com/JasperLuo-creator/wowii-180-counterexample/tree/4289f38761b2014180c594642775b376e8c67788
以下形式化模块由当前代理独立编写：部分二着色换点、路径与图内点、
以及单位传播证书的可靠性证明。图边表来自上述数学数据。 -/

theorem Conjectures.Cuts.Refute11641ed24b11009f3620ec1c : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let L := sSup {m : ℕ | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
        (Finset.univ.filter (fun v : V => T.degree v = 1)).card = m}
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let E := fun v : V => (Finset.univ.filter (fun w : V => Even (G.dist v w))).card
      ∀ v : V, 1 + G.indepNum + E v ≤ L + b) := by
  exact Independent180.refute_of_domination_bound Independent180.connected_domination_lower
