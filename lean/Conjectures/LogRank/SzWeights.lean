import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

open Module
open scoped BigOperators

-- Greedy successive-minima basis, adapted from the Goldbach project's
-- Conjectures/Goldbach/OaiDec12C15ExistsBasis.lean, fff120753dbfdfda126516d7e6fd11fd1be08691.
private theorem szWeights_existsBasis : (by
  classical
  exact
    ∀ {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {S : Set V} {h : V → ℝ},
    let spanAt := fun (f : V → ℝ) (t : ℝ) => Submodule.span K {x ∈ S | f x ≤ t}
    let minima := fun (f : V → ℝ) (j : ℕ) => sInf {t | j < Module.finrank K (spanAt f t)}
    let disc := fun f : V → ℝ => Submodule.span K S = ⊤ ∧ ∀ t : ℝ, (f '' {x ∈ S | f x ≤ t}).Finite
    disc h →
    ∀ {n : ℕ} (_hn : Module.finrank K V = n), ∃ b : Module.Basis (Fin n) K V,
          (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minima h i) := by
  classical
  intro K V _ _ _ _ S h spanAt minima disc hd n hn
  have rank_threshold (i : ℕ) (t : ℝ) : (i < Module.finrank K V ∧ minima h i ≤ t) ↔
      i < Module.finrank K (spanAt h t) := by
    constructor
    · rintro ⟨hi,hmin⟩
      by_contra! hr
      let M := insert (t+1) ((h '' {x ∈ S | h x ≤ t+1}) ∩ Set.Ioi t)
      have hfin : M.Finite := ((hd.2 (t+1)).inter_of_left _).insert _
      obtain ⟨u, hu, hleast⟩ := hfin.isCompact.exists_isLeast ⟨t+1, Set.mem_insert _ _⟩
      have htu : t < u := by
        rcases Set.mem_insert_iff.mp hu with rfl | hh
        · linarith
        · exact hh.2
      have hu1 : u ≤ t+1 := hleast (Set.mem_insert _ _)
      apply (not_lt_of_ge hmin) (lt_of_lt_of_le htu ?_)
      obtain ⟨b, hb, _, hsp, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K S
      obtain ⟨T, ht⟩ := (b.finite_toSet.image h).bddAbove
      have heq : spanAt h T = ⊤ := by
        apply top_unique
        rw [← hd.1, ← hsp]
        exact Submodule.span_mono (fun x hx => ⟨hb hx, ht ⟨x, hx, rfl⟩⟩)
      apply le_csInf
      · refine ⟨T, ?_⟩
        change i < Module.finrank K (spanAt h T)
        rw [heq, finrank_top]
        exact hi
      intro y hy
      change i < Module.finrank K (spanAt h y) at hy
      by_contra! hyu
      have hs : spanAt h y ≤ spanAt h t := by
        apply Submodule.span_mono
        rintro x ⟨hx, hxy⟩
        refine ⟨hx, ?_⟩
        by_contra! htx
        have hmem : h x ∈ M := Set.mem_insert_of_mem _ ⟨⟨x, ⟨hx, hxy.trans (hyu.le.trans hu1)⟩, rfl⟩, htx⟩
        exact (not_le.mpr hyu) ((hleast hmem).trans hxy)
      exact (not_lt_of_ge hr) (hy.trans_le (Submodule.finrank_mono hs))
    · intro hi
      refine ⟨hi.trans_le (Submodule.finrank_le _), ?_⟩
      apply csInf_le
      · obtain ⟨m, hm⟩ := (hd.2 t).bddBelow
        refine ⟨min m t, ?_⟩
        intro u hu
        change i < Module.finrank K (spanAt h u) at hu
        by_contra! hlt
        have hem : {x ∈ S | h x ≤ u} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro x ⟨hx,hu'⟩
          have mt := lt_min_iff.mp hlt
          exact (not_le.mpr mt.1) ((hm (show h x ∈ h '' {x ∈ S | h x ≤ t} from
            ⟨x, ⟨hx, hu'.trans mt.2.le⟩, rfl⟩)).trans hu')
        have hz : spanAt h u = ⊥ := by
          change Submodule.span K {x ∈ S | h x ≤ u} = ⊥
          rw [hem, Submodule.span_empty]
        rw [hz] at hu
        simp at hu
      · exact hi
  have build (k : ℕ) (hk : k ≤ Module.finrank K V) :
      ∃ b : Fin k → V, LinearIndependent K b ∧ (∀ i, b i ∈ S) ∧
        (∀ i, h (b i) = minima h i) ∧
        (∀ y ∈ S, y ∉ Submodule.span K (Set.range b) → ∀ i, h (b i) ≤ h y) := by
    induction k with
    | zero =>
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ _ _ i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨b, hli, hb, he, hlow⟩ := ih (by omega)
      let P := Submodule.span K (Set.range b)
      have hp : Module.finrank K P = k := by
        simp [P, finrank_span_eq_card hli]
      let t := minima h k
      have hrt := (rank_threshold k t).mp ⟨hk, le_rfl⟩
      have hw : ∃ x ∈ S, h x ≤ t ∧ x ∉ P := by
        by_contra! bad
        have hs : spanAt h t ≤ P := by
          apply Submodule.span_le.mpr
          exact fun x hx => bad x hx.1 hx.2
        exact (lt_irrefl k) (hrt.trans_le ((Submodule.finrank_mono hs).trans hp.le))
      obtain ⟨z, hz, hzt, hzP⟩ := hw
      let T := {x ∈ S | h x ≤ t ∧ x ∉ P}
      have hfin : (h '' T).Finite := (hd.2 t).subset (Set.image_mono (fun _ hx => ⟨hx.1, hx.2.1⟩))
      obtain ⟨_, ⟨x, ⟨hx,hxt,hxP⟩,rfl⟩, hmin⟩ :=
        hfin.isCompact.exists_isLeast ⟨h z, z, ⟨hz,hzt,hzP⟩, rfl⟩
      let c : Fin (k+1) → V := Fin.snoc b x
      have hcl : LinearIndependent K c := hli.finSnoc hxP
      have hcs (i : Fin (k+1)) : c i ∈ S := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [c] using hx
        · simpa [c] using hb j
      have hcb (i : Fin (k+1)) : h (c i) ≤ h x := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [c]
        · simpa [c] using hlow x hx hxP j
      have hxe : h x = minima h k := by
        apply hxt.antisymm
        apply ((rank_threshold k (h x)).mpr ?_).2
        have hin : Submodule.span K (Set.range c) ≤ spanAt h (h x) := by
          apply Submodule.span_mono
          rintro _ ⟨j, rfl⟩
          exact ⟨hcs j, hcb j⟩
        exact lt_of_lt_of_le (by simp [finrank_span_eq_card hcl]) (Submodule.finrank_mono hin)
      refine ⟨c,hcl,hcs,?_,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [c] using hxe
        · simpa [c] using he j
      · intro y hy hyc j
        apply (hcb j).trans
        by_cases hyt : h y ≤ t
        · have hsub : P ≤ Submodule.span K (Set.range c) := by
            apply Submodule.span_mono
            rintro _ ⟨i, rfl⟩
            exact ⟨i.castSucc, by simp [c]⟩
          exact hmin ⟨y, ⟨hy,hyt,fun hmem => hyc (hsub hmem)⟩,rfl⟩
        · exact hxt.trans (le_of_not_ge hyt)
  obtain ⟨b,hli,hb,he,_⟩ := build n hn.ge
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' b hli (by simp [hn]), ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using And.intro hb he

theorem Conjectures.LogRank.SzWeights : (by
  classical
  exact
    ∀ (n : ℕ) (V : Submodule ℝ (Fin n → ℝ)) (B : Finset (Fin n)) (q : Fin n → ℝ), (∀ j, 0 ≤ q j) →
    let h := fun v : V => ∑ j ∈ B.filter (fun j => v.val j ≠ 0), q j
    let R := fun t : ℝ => Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})
    let μ := fun i : ℕ => sInf {t : ℝ | i < R t}
    let D := Module.finrank ℝ V
    ∃ f : Module.Basis (Fin D) ℝ V, ∀ i, h (f i) = μ i.val) := by
  classical
  intro n V B q hq h R μ D
  have hfr : (Set.range h).Finite := by
    apply (((B.powerset.image fun s : Finset (Fin n) => ∑ j ∈ s, q j) : Finset ℝ).finite_toSet).subset
    rintro _ ⟨v, rfl⟩
    change h v ∈ B.powerset.image (fun s : Finset (Fin n) => ∑ j ∈ s, q j)
    exact Finset.mem_image.mpr ⟨B.filter (fun j => v.val j ≠ 0), Finset.mem_powerset.mpr (Finset.filter_subset _ _), rfl⟩
  have hd : Submodule.span ℝ (Set.univ : Set V) = ⊤ ∧ ∀ t : ℝ, (h '' {x ∈ (Set.univ : Set V) | h x ≤ t}).Finite := by
    refine ⟨Submodule.span_univ, fun t => hfr.subset ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  have hk := szWeights_existsBasis (K := ℝ) (V := V) (S := Set.univ) (h := h) hd (n := D) rfl
  have hset (t : ℝ) : {x ∈ (Set.univ : Set V) | h x ≤ t} = {v : V | h v ≤ t} := by
    ext v
    exact and_iff_right (Set.mem_univ v)
  dsimp only at hk
  obtain ⟨b, _, hb⟩ := hk
  refine ⟨b, fun i => ?_⟩
  change h (b i) = sInf {t : ℝ | i.val < Module.finrank ℝ (Submodule.span ℝ {v : V | h v ≤ t})}
  rw [hb i]
  congr 1
  ext t
  change (i.val < Module.finrank ℝ (Submodule.span ℝ {x ∈ (Set.univ : Set V) | h x ≤ t})) ↔ _
  rw [hset t]
  rfl
