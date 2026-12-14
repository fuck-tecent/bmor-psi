import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

private theorem extractSurvivors : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)) (q : Fin n → ℝ), (∀ j, 0 ≤ q j) →
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    (∑ j ∈ B.filter (fun j => ∃ v : V, v.val j ≠ 0), q j) ≤ ∑ i ∈ Finset.range D, μ i) := by
  classical
  intro n V B q hq h R μ D
  let weight (s : Finset (Fin n)) : ℝ := ∑ j ∈ s, q j
  have hweight_mono {s t : Finset (Fin n)} (hst : s ⊆ t) : weight s ≤ weight t := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hst (fun j _ _ => hq j)
  let A := Set.range h
  have hA : A.Finite := (Set.finite_range weight).subset (by
    rintro y ⟨v, rfl⟩
    exact ⟨B.filter (fun j => v.val j ≠ 0), rfl⟩)
  let M := weight B
  have hle (v : V) : h v ≤ M := hweight_mono (Finset.filter_subset _ _)
  have hM : R M = D := by
    have he : {v : V | h v ≤ M} = Set.univ := Set.eq_univ_of_forall hle
    change Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ M}) = Module.finrank ℝ V
    rw [he, Submodule.span_univ, finrank_top]
  have hstep (i : ℕ) (hi : i < D) : i < R (μ i) := by
    let S := {t : ℝ | i < R t}
    have hall (t : ℝ) (ht : t ∈ S) : ∃ a ∈ A ∩ S, a ≤ t := by
      let C := A ∩ Set.Iic t
      have hC : C.Finite := hA.subset Set.inter_subset_left
      have hCne : hC.toFinset.Nonempty := by
        by_contra! hz
        have hzero : {v : V | h v ≤ t} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro v hv
          have hh : h v ∈ hC.toFinset := hC.mem_toFinset.mpr ⟨⟨v, rfl⟩, hv⟩
          rw [hz] at hh
          exact Finset.notMem_empty _ hh
        change i < Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t}) at ht
        rw [hzero, Submodule.span_empty, finrank_bot] at ht
        exact Nat.not_lt_zero i ht
      let c := hC.toFinset.max' hCne
      have hc : c ∈ C := hC.mem_toFinset.mp (Finset.max'_mem _ _)
      have hspan : Submodule.span ℝ {v : V | h v ≤ t} ≤
          Submodule.span ℝ {v : V | h v ≤ c} := by
        apply Submodule.span_mono
        intro v hv
        exact Finset.le_max' _ _ (hC.mem_toFinset.mpr ⟨⟨v, rfl⟩, hv⟩)
      exact ⟨c, ⟨hc.1, Nat.lt_of_lt_of_le ht (Submodule.finrank_mono hspan)⟩, hc.2⟩
    have hF : (A ∩ S).Finite := hA.subset Set.inter_subset_left
    obtain ⟨a, ha, _⟩ := hall M (by change i < R M; rw [hM]; exact hi)
    have hne : hF.toFinset.Nonempty := ⟨a, hF.mem_toFinset.mpr ha⟩
    let m := hF.toFinset.min' hne
    have hm : m ∈ A ∩ S := hF.mem_toFinset.mp (Finset.min'_mem _ _)
    have hleast : IsLeast S m := by
      refine ⟨hm.2, ?_⟩
      intro t ht
      obtain ⟨b, hb, hbt⟩ := hall t ht
      exact (Finset.min'_le _ _ (hF.mem_toFinset.mpr hb)).trans hbt
    have he : μ i = m := hleast.csInf_eq
    rw [he]
    exact hm.2
  let supp (P : Submodule ℝ V) : Finset (Fin n) :=
    B.filter (fun j => ∃ v : V, v ∈ P ∧ v.val j ≠ 0)
  have hsup (P : Submodule ℝ V) (v : V) :
      weight (supp (P ⊔ Submodule.span ℝ {v})) ≤ weight (supp P) + h v := by
    let Q : Finset (Fin n) := B.filter (fun j => v.val j ≠ 0)
    have hincl : supp (P ⊔ Submodule.span ℝ {v}) ⊆ supp P ∪ Q := by
      intro j hj
      obtain ⟨hjB, w, hw, hwj⟩ := Finset.mem_filter.mp hj
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      apply Finset.mem_union.mpr
      by_cases hxj : x.val j = 0
      · right
        refine Finset.mem_filter.mpr ⟨hjB, ?_⟩
        intro hvj
        apply hwj
        simp [Submodule.coe_add, Pi.add_apply, Pi.smul_apply, hxj, hvj]
      · exact Or.inl (Finset.mem_filter.mpr ⟨hjB, x, hx, hxj⟩)
    refine (hweight_mono hincl).trans ?_
    have hnon : 0 ≤ weight (supp P ∩ Q) := Finset.sum_nonneg (fun j _ => hq j)
    calc
      weight (supp P ∪ Q) ≤ weight (supp P ∪ Q) + weight (supp P ∩ Q) :=
        le_add_of_nonneg_right hnon
      _ = weight (supp P) + h v := Finset.sum_union_inter
  have build (i : ℕ) (hi : i ≤ D) :
      ∃ P : Submodule ℝ V, Module.finrank ℝ P = i ∧
        weight (supp P) ≤ ∑ k ∈ Finset.range i, μ k := by
    induction i with
    | zero =>
      refine ⟨⊥, finrank_bot ℝ V, ?_⟩
      have hzero : supp (⊥ : Submodule ℝ V) = ∅ := by
        ext j
        simp [supp]
      simp [hzero, weight]
    | succ i ih =>
      obtain ⟨P, hdim, hsum⟩ := ih (Nat.le_of_succ_le hi)
      have hR := hstep i (Nat.lt_of_succ_le hi)
      have hex : ∃ v : V, h v ≤ μ i ∧ v ∉ P := by
        by_contra! hcon
        have hsub : Submodule.span ℝ {v : V | h v ≤ μ i} ≤ P :=
          Submodule.span_le.mpr hcon
        exact (not_le.mpr hR) ((Submodule.finrank_mono hsub).trans hdim.le)
      obtain ⟨v, hv, hvP⟩ := hex
      refine ⟨P ⊔ Submodule.span ℝ {v}, ?_, ?_⟩
      · rw [Submodule.finrank_sup_span_singleton hvP, hdim]
      · rw [Finset.sum_range_succ]
        exact (hsup P v).trans (add_le_add hsum hv)
  obtain ⟨P, hdim, hsum⟩ := build D le_rfl
  have htop : P = ⊤ := Submodule.eq_top_of_finrank_eq hdim
  subst P
  simpa [weight, supp] using hsum


theorem Conjectures.LogRank.SzExtract : (by
  classical
  exact
    ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∀ (A : Finset (Fin m)) (B : Finset (Fin n)), (∃ x ∈ A,
    let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    2*(∑ i ∈ Finset.range D, μ i) ≤ ∑ j ∈ B, q j) → ∃ T : Finset (Fin n), T ⊆ B ∧ (∑ j ∈ B, q j) ≤ 4*(∑ j ∈ T, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ T, M i j = a) := by
  classical
  intro m n M _hm _hn hM _hr p q _hp hq _hpm _hqm A B hA
  obtain ⟨x, hx, hbudget⟩ := hA
  let V := Submodule.span ℝ ((fun i : Fin m => fun j : Fin n => M i j - M x j) '' (A : Set (Fin m)))
  let bad := fun j : Fin n => ∃ v : V, v.val j ≠ 0
  let S := B.filter (fun j => ¬ bad j)
  have hcancel := extractSurvivors n V B q hq
  have htotal := Finset.sum_filter_add_sum_filter_not B bad q
  have hmass : (∑ j ∈ B, q j) ≤ 2 * ∑ j ∈ S, q j := by
    have hdrop : 2 * (∑ j ∈ B.filter bad, q j) ≤ ∑ j ∈ B, q j :=
      le_trans (mul_le_mul_of_nonneg_left hcancel (by norm_num : (0:ℝ) ≤ 2)) hbudget
    dsimp only [S]
    linarith only [htotal, hdrop]
  have hagree (i : Fin m) (hi : i ∈ A) (j : Fin n) (hj : j ∈ S) : M i j = M x j := by
    let v : V := ⟨fun k => M i k - M x k, Submodule.subset_span ⟨i, hi, rfl⟩⟩
    by_contra hne
    exact (Finset.mem_filter.mp hj).2 ⟨v, sub_ne_zero.mpr hne⟩
  let P := fun j : Fin n => M x j = 0
  have hsplit := Finset.sum_filter_add_sum_filter_not S P q
  by_cases h : (∑ j ∈ B, q j) ≤ 4 * ∑ j ∈ S.filter P, q j
  · refine ⟨S.filter P, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), h, 0, ?_⟩
    intro i hi j hj
    exact (hagree i hi j (Finset.mem_filter.mp hj).1).trans (Finset.mem_filter.mp hj).2
  · refine ⟨S.filter (fun j => ¬ P j), (Finset.filter_subset _ _).trans (Finset.filter_subset _ _),
      by linarith only [hsplit, hmass, h], 1, ?_⟩
    intro i hi j hj
    exact (hagree i hi j (Finset.mem_filter.mp hj).1).trans
      ((hM x j).resolve_left (Finset.mem_filter.mp hj).2)
