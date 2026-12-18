import Conjectures.WrittenOnTheWall.EvenShellTraceability.Defs

/- 本文件补充冻结表达与公开证明之间的定义转换。 -/

namespace ConventionBridge189

theorem sigma_le_second {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    sInf {m : ℕ | ∃ u v : V, u ≠ v ∧ max (G.degree u) (G.degree v) = m} ≤
      G.secondSmallestDegree := by
  classical
  let d := G.degreeSequence
  have hlen : 2 ≤ d.length := by
    simpa [d, SimpleGraph.degreeSequence] using
      Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a, b, tail, hd⟩ : ∃ a b tail, d = a :: b :: tail := by
    cases hd : d with
    | nil => simp [hd] at hlen
    | cons a rest =>
      cases hr : rest with
      | nil => simp [hd, hr] at hlen
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hsorted : d.Pairwise (· ≤ ·) := by
    simp [d, SimpleGraph.degreeSequence]
  have hab : a ≤ b := by
    rw [hd] at hsorted
    exact (List.pairwise_cons.mp hsorted).1 b (by simp)
  have hb : G.secondSmallestDegree = b := by
    change d.getD 1 0 = b
    rw [hd]
    rfl
  have two : 2 ≤ (d.filter (fun e => decide (e ≤ b))).length := by
    rw [hd]
    simp only [List.filter_cons, decide_eq_true hab, ite_true]
    simp
  have hm : (d : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) := by
    simp [d, SimpleGraph.degreeSequence]
  have hcount : (d.filter (fun e => decide (e ≤ b))).length =
      (Finset.univ.filter (fun v : V => G.degree v ≤ b)).card := by
    have hc := congrArg (fun xs : Multiset ℕ => (xs.filter (fun e => e ≤ b)).card) hm
    simp only [Multiset.filter_map, Multiset.card_map] at hc
    rw [Finset.card_def, Finset.filter_val]
    have ht : (Multiset.filter (fun e => e ≤ b) (d : Multiset ℕ)).card =
        (d.filter (fun e => decide (e ≤ b))).length := by
      simp [Multiset.filter_coe]
    rw [← ht]
    simpa [Function.comp_def] using hc
  have hcard : 1 < (Finset.univ.filter (fun v : V => G.degree v ≤ b)).card := by
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have hu' : G.degree u ≤ b := (Finset.mem_filter.mp hu).2
  have hv' : G.degree v ≤ b := (Finset.mem_filter.mp hv).2
  have hi : sInf {m : ℕ | ∃ u v : V, u ≠ v ∧ max (G.degree u) (G.degree v) = m} ≤
      max (G.degree u) (G.degree v) := csInf_le' ⟨u, v, huv, rfl⟩
  exact hi.trans (by rw [hb]; exact max_le hu' hv')

end ConventionBridge189
