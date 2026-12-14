import Mathlib

theorem Conjectures.Erdos.E66UniformPrefixMesh : (by
  classical
  exact ∀ (C : ℕ → Finset (Finset ℕ)) (B : ℕ → ℕ)
      (err : ℕ → ℕ → Finset ℕ → Finset ℕ → ℝ),
    (∀ j, (C j).Nonempty) →
    Filter.Tendsto B Filter.atTop Filter.atTop →
    (∀ m : ℕ, 0 < m → ∀ P : ℕ → Finset ℕ, (∀ j, P j ∈ C j) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ j : ℕ in Filter.atTop, ∃ S : Finset ℕ, err j m (P j) S ≤ ε) →
    ∃ (M : ℕ → ℕ) (chooseMask : ℕ → Finset ℕ → Finset ℕ),
      Monotone M ∧ Filter.Tendsto M Filter.atTop Filter.atTop ∧
      ∀ᶠ j : ℕ in Filter.atTop, 0 < M j ∧ (M j) ^ 4 ≤ B j ∧
        ∀ P ∈ C j, err j (M j) P (chooseMask j P) ≤ 1 / ((M j : ℝ) + 1)) := by
  classical
  intro C B err hC hB hseq
  let ok (j m : ℕ) (P S : Finset ℕ) : Prop :=
    err j m P S ≤ 1 / ((m : ℝ) + 1)
  let good (j m : ℕ) : Prop :=
    m ^ 4 ≤ B j ∧ ∀ P ∈ C j, ∃ S, ok j m P S
  have hunif (m : ℕ) (hm : 0 < m) : ∀ᶠ j in Filter.atTop, good j m := by
    have hpick (j : ℕ) : ∃ A ∈ C j, (∃ S, ok j m A S) →
        ∀ P ∈ C j, ∃ S, ok j m P S := by
      by_cases h : ∃ P ∈ C j, ¬ ∃ S, ok j m P S
      · obtain ⟨P, hP, hbad⟩ := h
        exact ⟨P, hP, fun hs => (hbad hs).elim⟩
      · obtain ⟨P, hP⟩ := hC j
        refine ⟨P, hP, fun _ Q hQ => ?_⟩
        by_contra hn
        exact h ⟨Q, hQ, hn⟩
    choose A hA hall using hpick
    have hε := hseq m hm A hA (1 / ((m : ℝ) + 1)) (by positivity)
    filter_upwards [hB.eventually_ge_atTop (m ^ 4), hε] with j hj hs
    exact ⟨hj, hall j hs⟩
  let tail (j m : ℕ) : Prop := ∀ k ≥ j, good k m
  let M (j : ℕ) := Nat.findGreatest (tail j) j
  have hmono : Monotone M := by
    intro i j hij
    exact Nat.findGreatest_mono (P := tail i) (Q := tail j)
      (fun _ h k hk => h k (hij.trans hk)) hij
  have hlim : Filter.Tendsto M Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hunif (b + 1) (Nat.succ_pos b))
    filter_upwards [Filter.eventually_ge_atTop N,
      Filter.eventually_ge_atTop (b + 1)] with j hj hb
    exact (Nat.le_succ b).trans (Nat.le_findGreatest (P := tail j) hb
      (fun k hk => hN k (hj.trans hk)))
  let mask (j : ℕ) (P : Finset ℕ) := Classical.epsilon (ok j (M j) P)
  refine ⟨M, mask, hmono, hlim, ?_⟩
  filter_upwards [hlim.eventually_gt_atTop 0] with j hj
  have ht : tail j (M j) :=
    Nat.findGreatest_of_ne_zero (P := tail j) (n := j) rfl (ne_of_gt hj)
  obtain ⟨hbound, herr⟩ := ht j le_rfl
  exact ⟨hj, hbound, fun P hP => Classical.epsilon_spec (herr P hP)⟩
