import Conjectures.Erdos.P82.Part036

/-
改编自公开接受的证明 d1dfe82e-e8ad-4fa3-bee6-52bcfd23b73e。
来源：https://conjectures.io/results/d1dfe82e-e8ad-4fa3-bee6-52bcfd23b73e
公开信用名：JenW1N。
原数学作者：Will Howe、Grant Huffman、Jensen Kohlmeyer、Liam Kruer。
PFR 代码贡献者与完整 Apache 2.0 许可声明随来源记录保存。
-/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.P82_of_limit (h : Filter.Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log n) Filter.atTop Filter.atTop) : ((
letI := Classical.propDecidable;
open scoped Classical in
∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
 ∃ (S : Finset (Fin n)) (d : ℕ), C * Real.log n ≤ (S.card : ℝ) ∧
 ∀ i ∈ S, (S.filter (fun j => G.Adj i j)).card = d
)) := by
  classical
  intro C hC
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      C ≤ (Erdos82.F n : ℝ) / Real.log n ∧ 2 ≤ n :=
    (h.eventually (Filter.eventually_ge_atTop C)).and (Filter.eventually_ge_atTop 2)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hbound
  refine ⟨N, fun n hn G => ?_⟩
  have hb := hN n hn
  have hlog : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hCF : C * Real.log n ≤ (Erdos82.F n : ℝ) := (le_div_iff₀ hlog).mp hb.1
  obtain ⟨S,⟨d,hd⟩,hs⟩ := Bounty.Regular82.attains G
  refine ⟨S.toFinset,d,?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card'] at hs
    exact hCF.trans (by exact_mod_cast hs)
  · intro i hi
    have hiS : i ∈ S := by simpa using hi
    have he : (S.toFinset.filter (fun j => G.Adj i j)).card =
        Bounty.Regular82.degIn G S i := by
      unfold Bounty.Regular82.degIn
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext j
      simp
    exact he.trans (hd i hiS)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.P82 : ((
letI := Classical.propDecidable;
open scoped Classical in
∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
 ∃ (S : Finset (Fin n)) (d : ℕ), C * Real.log n ≤ (S.card : ℝ) ∧
 ∀ i ∈ S, (S.filter (fun j => G.Adj i j)).card = d
)) := by
  exact Conjectures.Erdos.P82_of_limit Bounty.target
