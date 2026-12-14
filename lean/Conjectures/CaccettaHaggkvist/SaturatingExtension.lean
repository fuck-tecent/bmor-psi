import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Data.Rat.Defs

theorem Conjectures.CaccettaHaggkvist.SaturatingExtension : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Strict : Rel → Vec → Prop := fun A z => (∀ i, 0 < z i) ∧ ∀ i, 0 < Act A z i
    let Bad : Rel → Prop := fun A => Avoid A ∧ ∃ z, Strict A z
    (∀ A, Bad A → ∃ B, Bad B ∧ Sat B ∧ ∀ i j, A i j → B i j)) := by
  classical
  dsimp only
  intro k V _ _ A ⟨hAvoidA, z, hz_pos, hz_act⟩
  let relOf : Finset (V × V) → V → V → Prop := fun S x y => (x, y) ∈ S
  let S0 : Finset (V × V) := Finset.univ.filter (fun p => A p.1 p.2)
  let Cands : Finset (Finset (V × V)) := (Finset.univ : Finset (V × V)).powerset.filter (fun S => S0 ⊆ S ∧ ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ i < m, relOf S (f i) (f (i + 1)))
  have hS0_mem : S0 ∈ Cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.Subset.rfl, ?_⟩
    intro v m hm0 hmk ⟨f, h0, hm, hf⟩
    exact hAvoidA v m hm0 hmk ⟨f, h0, hm, fun i hi => (Finset.mem_filter.mp (hf i hi)).2⟩
  obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := Finset.exists_max_image Cands Finset.card ⟨S0, hS0_mem⟩
  have hSmax_sub : S0 ⊆ Smax := (Finset.mem_filter.mp hSmax_mem).2.1
  have hB_avoid : ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ i < m, relOf Smax (f i) (f (i + 1)) := (Finset.mem_filter.mp hSmax_mem).2.2
  have hAB : ∀ i j : V, A i j → relOf Smax i j := fun i j hij => hSmax_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  have hB_act : ∀ i : V, 0 < (k : ℚ) * (∑ t ∈ Finset.univ.filter (relOf Smax i), z t) - ∑ t : V, z t := by
    intro i
    have hsub : Finset.univ.filter (A i) ⊆ Finset.univ.filter (relOf Smax i) := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB i t (Finset.mem_filter.mp ht).2⟩
    have hle : ∑ t ∈ Finset.univ.filter (A i), z t ≤ ∑ t ∈ Finset.univ.filter (relOf Smax i), z t := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => (hz_pos t).le)
    have hle_k : (k : ℚ) * ∑ t ∈ Finset.univ.filter (A i), z t ≤ (k : ℚ) * ∑ t ∈ Finset.univ.filter (relOf Smax i), z t := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg k)
    exact lt_of_lt_of_le (hz_act i) (sub_le_sub_right hle_k _)
  have hB_sat : ∀ i j : V, ¬ relOf Smax i j → ¬ ∀ v m, 0 < m → m ≤ k → ¬ ∃ f : ℕ → V, f 0 = v ∧ f m = v ∧ ∀ r < m, relOf Smax (f r) (f (r + 1)) ∨ (f r = i ∧ f (r + 1) = j) := by
    intro i j hnij hAvoidNew
    let Snew := insert (i, j) Smax
    have hSnew_mem : Snew ∈ Cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.Subset.trans hSmax_sub (Finset.subset_insert _ _), ?_⟩
      intro v m hm0 hmk ⟨f, h0, hm, hf⟩
      refine hAvoidNew v m hm0 hmk ⟨f, h0, hm, fun r hr => ?_⟩
      rcases Finset.mem_insert.mp (hf r hr) with heq | hmem
      · exact Or.inr ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      · exact Or.inl hmem
    have hcard_lt : Smax.card < Snew.card := by
      rw [Finset.card_insert_of_notMem hnij]; exact Nat.lt_succ_self _
    exact not_lt_of_ge (hSmax_max Snew hSnew_mem) hcard_lt
  refine ⟨relOf Smax, ⟨hB_avoid, z, hz_pos, fun i => ?_⟩, hB_sat, hAB⟩
  convert hB_act i
