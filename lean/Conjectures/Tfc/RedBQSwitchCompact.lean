import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

theorem Conjectures.Tfc.RedBQSwitchCompact : (by
    classical
    exact ∀ {X : Type*} [MetricSpace X] [CompactSpace X] (a b : ℝ) (F : ℝ → X → ℝ)
      (W U V : Set X),
      a ≤ b →
      ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Set.Icc a b ×ˢ (Set.univ : Set X)) →
      IsClosed W → IsOpen U → IsOpen V → Disjoint U V → Wᶜ = U ∪ V →
      (∀ t ∈ Set.Icc a b, ∀ x ∈ W, ¬ IsMinOn (F t) Set.univ x) →
      (∃ x ∈ U, IsMinOn (F a) Set.univ x) →
      (∃ x ∈ V, IsMinOn (F b) Set.univ x) →
      ∃ t ∈ Set.Icc a b, (∃ x ∈ U, IsMinOn (F t) Set.univ x) ∧
        (∃ x ∈ V, IsMinOn (F t) Set.univ x)) := by
  intro X _ _ a b F W U V hab hF hW hU hV hdisj hcompl hnoW haU hbV
  let I : Set ℝ := Set.Icc a b
  let A : Set ℝ := {t ∈ I | ∃ x ∈ U, IsMinOn (F t) Set.univ x}
  let B : Set ℝ := {t ∈ I | ∃ x ∈ V, IsMinOn (F t) Set.univ x}
  have hXne : (Set.univ : Set X).Nonempty := by
    obtain ⟨x, _, _⟩ := haU
    exact ⟨x, Set.mem_univ x⟩
  have hcover : I ⊆ A ∪ B := by
    intro t ht
    have hFt_cont : ContinuousOn (fun x : X => F t x) Set.univ :=
      hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, Set.mem_univ x⟩)
    obtain ⟨x, _, hxmin⟩ := isCompact_univ.exists_isMinOn hXne hFt_cont
    have hxnotW : x ∉ W := fun hxW => hnoW t ht x hxW hxmin
    have hxUV : x ∈ U ∪ V := by
      rw [← hcompl]
      exact hxnotW
    rcases hxUV with hxU | hxV
    · exact Or.inl ⟨ht, x, hxU, hxmin⟩
    · exact Or.inr ⟨ht, x, hxV, hxmin⟩
  have hclosed_side : ∀ (O₁ O₂ : Set X), IsOpen O₂ → Disjoint O₁ O₂ → Wᶜ = O₁ ∪ O₂ →
      IsClosed {t ∈ I | ∃ x ∈ O₁, IsMinOn (F t) Set.univ x} := by
    intro O₁ O₂ hO₂ hdis hcomp
    rw [← isSeqClosed_iff_isClosed]
    intro tn t htn ht_lim
    have htI : t ∈ I := isClosed_Icc.isSeqClosed (fun n => (htn n).1) ht_lim
    choose xn hxnO hxnMin using fun n => (htn n).2
    obtain ⟨x, _, φ, hφ_mono, hx_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (xn n))
    have htφ_lim : Filter.Tendsto (tn ∘ φ) Filter.atTop (nhds t) :=
      ht_lim.comp hφ_mono.tendsto_atTop
    have hpair_lim : Filter.Tendsto (fun n => (tn (φ n), xn (φ n))) Filter.atTop (nhds (t, x)) :=
      htφ_lim.prodMk_nhds hx_lim
    have hF_lim : Filter.Tendsto (fun n => F (tn (φ n)) (xn (φ n))) Filter.atTop (nhds (F t x)) :=
      (hF.continuousWithinAt ⟨htI, Set.mem_univ x⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
          (Filter.Eventually.of_forall fun n => ⟨(htn (φ n)).1, Set.mem_univ _⟩))
    have hxmin : IsMinOn (F t) Set.univ x := by
      intro y _
      have hFy_lim : Filter.Tendsto (fun n => F (tn (φ n)) y) Filter.atTop (nhds (F t y)) :=
        (hF.continuousWithinAt ⟨htI, Set.mem_univ y⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (htφ_lim.prodMk_nhds tendsto_const_nhds)
            (Filter.Eventually.of_forall fun n => ⟨(htn (φ n)).1, Set.mem_univ _⟩))
      exact le_of_tendsto_of_tendsto hF_lim hFy_lim
        (Filter.Eventually.of_forall fun n => hxnMin (φ n) (Set.mem_univ y))
    have hxnotO₂ : x ∉ O₂ := by
      have hmem : ∀ n, xn (φ n) ∈ O₂ᶜ := fun n => Set.disjoint_left.mp hdis (hxnO (φ n))
      exact hO₂.isClosed_compl.isSeqClosed hmem hx_lim
    have hxnotW : x ∉ W := fun hxW => hnoW t htI x hxW hxmin
    have hxO₁ : x ∈ O₁ := by
      have hx12 : x ∈ O₁ ∪ O₂ := by
        rw [← hcomp]
        exact hxnotW
      exact hx12.resolve_right hxnotO₂
    exact ⟨htI, x, hxO₁, hxmin⟩
  have hA_closed : IsClosed A := hclosed_side U V hV hdisj hcompl
  have hB_closed : IsClosed B :=
    hclosed_side V U hU hdisj.symm (by rw [hcompl, Set.union_comm])
  have hA_ne : (I ∩ A).Nonempty := ⟨a, ⟨le_rfl, hab⟩, ⟨le_rfl, hab⟩, haU⟩
  have hB_ne : (I ∩ B).Nonempty := ⟨b, ⟨hab, le_rfl⟩, ⟨hab, le_rfl⟩, hbV⟩
  have hnot_disj : ¬ Disjoint A B := by
    intro hAB
    have hsub_compl : I ⊆ Bᶜ ∪ Aᶜ := by
      intro t _
      by_cases htB : t ∈ B
      · exact Or.inr (Set.disjoint_right.mp hAB htB)
      · exact Or.inl htB
    have hIa : (I ∩ Bᶜ).Nonempty :=
      ⟨a, ⟨le_rfl, hab⟩, Set.disjoint_left.mp hAB ⟨⟨le_rfl, hab⟩, haU⟩⟩
    have hIb : (I ∩ Aᶜ).Nonempty :=
      ⟨b, ⟨hab, le_rfl⟩, Set.disjoint_right.mp hAB ⟨⟨hab, le_rfl⟩, hbV⟩⟩
    obtain ⟨t, htI, htnotB, htnotA⟩ :=
      isPreconnected_Icc Bᶜ Aᶜ hB_closed.isOpen_compl hA_closed.isOpen_compl hsub_compl hIa hIb
    rcases hcover htI with htA | htB
    · exact htnotA htA
    · exact htnotB htB
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨t, ⟨htI, htU⟩, ⟨_, htV⟩⟩ := hnot_disj
  exact ⟨t, htI, htU, htV⟩
