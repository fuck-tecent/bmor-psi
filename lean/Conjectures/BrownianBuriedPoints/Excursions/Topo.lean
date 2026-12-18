import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Rat.Defs

namespace Conjectures.BrownianBuriedPoints.ExcursionsTopo

noncomputable section

open Set Topology

def Sw (X : ℝ → ℂ) (J : Set ℝ) (S C : Set ℂ) : Prop :=
  ∃ p ∈ C, p ∉ S ∧ ∃ s ∈ J, ∃ t ∈ J, s < t ∧ X s = p ∧ X t = p ∧
    let U := connectedComponentIn Sᶜ p
    let A := J ∩ (X ⁻¹' U)
    t ∉ connectedComponentIn A s ∧ ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < s ∧ s < b ∧
      X a ∈ frontier U ∧ X b ∈ frontier U ∧ Set.MapsTo X (Set.Ioo a b) U

/-- Any nonempty open interval inside `Icc a b` disjoint from a closed set `F` (not containing `a, b`)
has explicit endpoints in `F` (or equals `[a, v_a)` or `(u_b, b]`). -/
lemma component_of_Icc_sdiff_closed {a b : ℝ} (_hab : a < b) {F : Set ℝ} (hF : IsClosed F)
    (haF : a ∉ F) (hbF : b ∉ F) (hF_inter : (Set.Icc a b ∩ F).Nonempty)
    {s : ℝ} (hsJ : s ∈ Set.Icc a b) (hsF : s ∉ F) :
    let K := connectedComponentIn (Set.Icc a b \ F) s
    let v_a := sInf (Set.Icc a b ∩ F)
    let u_b := sSup (Set.Icc a b ∩ F)
    (K = Set.Ico a v_a ∧ a < v_a ∧ v_a < b ∧ v_a ∈ F) ∨
    (K = Set.Ioc u_b b ∧ a < u_b ∧ u_b < b ∧ u_b ∈ F) ∨
    (∃ u v : ℝ, K = Set.Ioo u v ∧ a < u ∧ u < s ∧ s < v ∧ v < b ∧ u ∈ F ∧ v ∈ F) := by
  set J := Set.Icc a b
  set K := connectedComponentIn (J \ F) s
  set JF := J ∩ F
  have hJF_closed : IsClosed JF := isClosed_Icc.inter hF
  have hJF_bddBelow : BddBelow JF := ⟨a, fun t ht => ht.1.1⟩
  have hJF_bddAbove : BddAbove JF := ⟨b, fun t ht => ht.1.2⟩
  set v_a := sInf JF
  set u_b := sSup JF
  have hva_mem : v_a ∈ JF := hJF_closed.csInf_mem hF_inter hJF_bddBelow
  have hub_mem : u_b ∈ JF := hJF_closed.csSup_mem hF_inter hJF_bddAbove
  have hva_gt : a < v_a := lt_of_le_of_ne hva_mem.1.1 (fun h => haF (h ▸ hva_mem.2))
  have hva_lt : v_a < b := lt_of_le_of_ne hva_mem.1.2 (fun h => hbF (h ▸ hva_mem.2))
  have hub_gt : a < u_b := lt_of_le_of_ne hub_mem.1.1 (fun h => haF (h ▸ hub_mem.2))
  have hub_lt : u_b < b := lt_of_le_of_ne hub_mem.1.2 (fun h => hbF (h ▸ hub_mem.2))
  -- Check cases on s relative to v_a and u_b
  by_cases hs1 : s < v_a
  · left
    refine ⟨?_, hva_gt, hva_lt, hva_mem.2⟩
    have hsub : Set.Ico a v_a ⊆ J \ F := by
      intro t ⟨ht1, ht2⟩
      refine ⟨⟨ht1, ht2.le.trans hva_mem.1.2⟩, fun htF => ?_⟩
      have hle : v_a ≤ t := csInf_le hJF_bddBelow ⟨⟨ht1, ht2.le.trans hva_mem.1.2⟩, htF⟩
      linarith
    apply Set.Subset.antisymm
    · intro t ht
      have htJ : t ∈ J := (connectedComponentIn_subset _ _ ht).1
      refine ⟨htJ.1, ?_⟩
      by_contra hge
      push Not at hge
      have hconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr ⟨hsJ, hsF⟩
      have hva_in : v_a ∈ K := hconn.isPreconnected.Icc_subset
        (mem_connectedComponentIn ⟨hsJ, hsF⟩) ht ⟨hs1.le, hge⟩
      exact (connectedComponentIn_subset _ _ hva_in).2 hva_mem.2
    · exact (isConnected_Ico hva_gt).isPreconnected.subset_connectedComponentIn ⟨hsJ.1, hs1⟩ hsub
  · push Not at hs1
    by_cases hs2 : u_b < s
    · right; left
      refine ⟨?_, hub_gt, hub_lt, hub_mem.2⟩
      have hsub : Set.Ioc u_b b ⊆ J \ F := by
        intro t ⟨ht1, ht2⟩
        refine ⟨⟨hub_mem.1.1.trans ht1.le, ht2⟩, fun htF => ?_⟩
        have hle : t ≤ u_b := le_csSup hJF_bddAbove ⟨⟨hub_mem.1.1.trans ht1.le, ht2⟩, htF⟩
        linarith
      apply Set.Subset.antisymm
      · intro t ht
        have htJ : t ∈ J := (connectedComponentIn_subset _ _ ht).1
        refine ⟨?_, htJ.2⟩
        by_contra hle
        push Not at hle
        have hconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr ⟨hsJ, hsF⟩
        have hub_in : u_b ∈ K := hconn.isPreconnected.Icc_subset
          ht (mem_connectedComponentIn ⟨hsJ, hsF⟩) ⟨hle, hs2.le⟩
        exact (connectedComponentIn_subset _ _ hub_in).2 hub_mem.2
      · exact (isConnected_Ioc hub_lt).isPreconnected.subset_connectedComponentIn ⟨hs2, hsJ.2⟩ hsub
    · push Not at hs2
      right; right
      have hsva : v_a < s := lt_of_le_of_ne hs1 (fun h => hsF (h ▸ hva_mem.2))
      have hsub : s < u_b := lt_of_le_of_ne hs2 (fun h => hsF (h ▸ hub_mem.2))
      set Lset := Set.Icc a s ∩ F
      set Rset := Set.Icc s b ∩ F
      have hL_ne : Lset.Nonempty := ⟨v_a, ⟨hva_mem.1.1, hsva.le⟩, hva_mem.2⟩
      have hR_ne : Rset.Nonempty := ⟨u_b, ⟨hsub.le, hub_mem.1.2⟩, hub_mem.2⟩
      set u := sSup Lset
      set v := sInf Rset
      have hu_mem : u ∈ Lset := (isClosed_Icc.inter hF).csSup_mem hL_ne ⟨s, fun t ht => ht.1.2⟩
      have hv_mem : v ∈ Rset := (isClosed_Icc.inter hF).csInf_mem hR_ne ⟨s, fun t ht => ht.1.1⟩
      have hu_gt : a < u := lt_of_le_of_ne hu_mem.1.1 (fun h => haF (h ▸ hu_mem.2))
      have hu_lt : u < s := lt_of_le_of_ne hu_mem.1.2 (fun h => hsF (h ▸ hu_mem.2))
      have hv_gt : s < v := lt_of_le_of_ne hv_mem.1.1 (fun h => hsF (h ▸ hv_mem.2))
      have hv_lt : v < b := lt_of_le_of_ne hv_mem.1.2 (fun h => hbF (h ▸ hv_mem.2))
      have hIoo_sub : Set.Ioo u v ⊆ J \ F := by
        intro t ⟨ht1, ht2⟩
        refine ⟨⟨hu_mem.1.1.trans ht1.le, ht2.le.trans hv_mem.1.2⟩, fun htF => ?_⟩
        by_cases hts : t ≤ s
        · have hle : t ≤ u := le_csSup ⟨s, fun y hy => hy.1.2⟩ ⟨⟨hu_mem.1.1.trans ht1.le, hts⟩, htF⟩
          linarith
        · have hge : v ≤ t := csInf_le ⟨s, fun y hy => hy.1.1⟩ ⟨⟨le_of_not_ge hts, ht2.le.trans hv_mem.1.2⟩, htF⟩
          linarith
      refine ⟨u, v, ?_, hu_gt, hu_lt, hv_gt, hv_lt, hu_mem.2, hv_mem.2⟩
      apply Set.Subset.antisymm
      · intro t ht
        have hconn : IsConnected K := isConnected_connectedComponentIn_iff.mpr ⟨hsJ, hsF⟩
        constructor
        · by_contra hle
          push Not at hle
          have hu_in : u ∈ K := hconn.isPreconnected.Icc_subset
            ht (mem_connectedComponentIn ⟨hsJ, hsF⟩) ⟨hle, hu_lt.le⟩
          exact (connectedComponentIn_subset _ _ hu_in).2 hu_mem.2
        · by_contra hge
          push Not at hge
          have hv_in : v ∈ K := hconn.isPreconnected.Icc_subset
            (mem_connectedComponentIn ⟨hsJ, hsF⟩) ht ⟨hv_gt.le, hge⟩
          exact (connectedComponentIn_subset _ _ hv_in).2 hv_mem.2
      · exact (isConnected_Ioo (hu_lt.trans hv_gt)).isPreconnected.subset_connectedComponentIn
          ⟨hu_lt, hv_gt⟩ hIoo_sub

/-- Key Step 1 lemma: if `¬ Sw X J B C` and `X a ∉ B ∧ X b ∉ B`, then the isolated joint point
`x ∈ C ∩ (A ∩ B)` MUST be an endpoint of some connected component of `J \ X⁻¹' B`, hence equal to
either the first hitting point after some rational `q ∈ (a, b)` or the last hitting point before
some rational `q ∈ (a, b)`. -/
lemma excursion_endpoint_of_not_sw {X : ℝ → ℂ} (hX : Continuous X) {a b : ℝ} (hab : a < b)
    {B C : Set ℂ} (hB_closed : IsClosed B)
    (haB : X a ∉ B) (hbB : X b ∉ B)
    (hC_conn : IsConnected C) (hC_sub : C ⊆ X '' Set.Icc a b ∪ B)
    {x : ℂ} (hxC : x ∈ C) (hxA : x ∈ X '' Set.Icc a b) (hxB : x ∈ B)
    (hx_clB : x ∈ closure (C \ B))
    {r : ℝ} (hr : 0 < r)
    (hiso : (C ∩ (X '' Set.Icc a b ∩ B) ∩ Metric.ball x r).Subsingleton)
    (hnot_sw : ¬ Sw X (Set.Icc a b) B C) :
    (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ X q ∉ B ∧
      (∃ t ∈ Set.Icc (q : ℝ) b, X t ∈ B) ∧
      X (sInf {t ∈ Set.Icc (q : ℝ) b | X t ∈ B}) = x) ∨
    (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ X q ∉ B ∧
      (∃ t ∈ Set.Icc a (q : ℝ), X t ∈ B) ∧
      X (sSup {t ∈ Set.Icc a (q : ℝ) | X t ∈ B}) = x) := by
  classical
  set J := Set.Icc a b
  set F := X ⁻¹' B
  have hF_closed : IsClosed F := hB_closed.preimage hX
  have hF_inter : (J ∩ F).Nonempty := by
    rcases hxA with ⟨t, htJ, htx⟩
    exact ⟨t, htJ, show X t ∈ B from htx.symm ▸ hxB⟩
  set v_a := sInf (J ∩ F)
  set u_b := sSup (J ∩ F)
  have hJF_closed : IsClosed (J ∩ F) := isClosed_Icc.inter hF_closed
  have hva_mem : v_a ∈ J ∩ F := hJF_closed.csInf_mem hF_inter ⟨a, fun t ht => ht.1.1⟩
  have hub_mem : u_b ∈ J ∩ F := hJF_closed.csSup_mem hF_inter ⟨b, fun t ht => ht.1.2⟩
  have hva_gt : a < v_a := lt_of_le_of_ne hva_mem.1.1 (fun h => haB (h ▸ hva_mem.2))
  have hva_lt : v_a < b := lt_of_le_of_ne hva_mem.1.2 (fun h => hbB (h ▸ hva_mem.2))
  have hub_gt : a < u_b := lt_of_le_of_ne hub_mem.1.1 (fun h => haB (h ▸ hub_mem.2))
  have hub_lt : u_b < b := lt_of_le_of_ne hub_mem.1.2 (fun h => hbB (h ▸ hub_mem.2))
  -- Helper: if u < v is a component (u, v) of J \ F with X u = x or X v = x, we are DONE!
  have hdone_of_Ioo : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      Set.Ioo u v ⊆ J \ F → u ∈ F → v ∈ F → (X u = x ∨ X v = x) →
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ X q ∉ B ∧
        (∃ t ∈ Set.Icc (q : ℝ) b, X t ∈ B) ∧
        X (sInf {t ∈ Set.Icc (q : ℝ) b | X t ∈ B}) = x) ∨
      (∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ X q ∉ B ∧
        (∃ t ∈ Set.Icc a (q : ℝ), X t ∈ B) ∧
        X (sSup {t ∈ Set.Icc a (q : ℝ) | X t ∈ B}) = x) := by
    intro u v hau huv hvb hsub huF hvF hhit
    obtain ⟨q, hqu, hqv⟩ := exists_rat_btwn huv
    have hq_notB : X q ∉ B := (hsub ⟨hqu, hqv⟩).2
    rcases hhit with rfl | rfl
    · right
      refine ⟨q, hau.trans_lt hqu, hqv.trans_le hvb, hq_notB, ⟨u, ⟨hau, hqu.le⟩, huF⟩, ?_⟩
      have hsup : sSup {t ∈ Set.Icc a (q : ℝ) | X t ∈ B} = u := by
        apply le_antisymm
        · refine csSup_le ⟨u, ⟨hau, hqu.le⟩, huF⟩ ?_
          rintro t ⟨⟨hta, htq⟩, htB⟩
          by_contra hgt; push Not at hgt
          exact (hsub ⟨hgt, htq.trans_lt hqv⟩).2 htB
        · exact le_csSup ⟨(q : ℝ), fun t ht => ht.1.2⟩ ⟨⟨hau, hqu.le⟩, huF⟩
      rw [hsup]
    · left
      refine ⟨q, hau.trans_lt hqu, hqv.trans_le hvb, hq_notB, ⟨v, ⟨hqv.le, hvb⟩, hvF⟩, ?_⟩
      have hinf : sInf {t ∈ Set.Icc (q : ℝ) b | X t ∈ B} = v := by
        apply le_antisymm
        · exact csInf_le ⟨(q : ℝ), fun t ht => ht.1.1⟩ ⟨⟨hqv.le, hvb⟩, hvF⟩
        · refine le_csInf ⟨v, ⟨hqv.le, hvb⟩, hvF⟩ ?_
          rintro t ⟨⟨hqt, htb⟩, htB⟩
          by_contra hlt; push Not at hlt
          exact (hsub ⟨hqu.trans_le hqt, hlt⟩).2 htB
      rw [hinf]
  -- Check first whether x = X v_a or x = X u_b!
  by_cases hxva : X v_a = x
  · obtain ⟨q, hqa, hqv⟩ := exists_rat_btwn hva_gt
    have hq_notB : X q ∉ B := fun hqB => by
      have hle : v_a ≤ (q : ℝ) := csInf_le ⟨a, fun t ht => ht.1.1⟩ ⟨⟨hqa.le, hqv.le.trans hva_lt.le⟩, hqB⟩
      linarith
    left
    refine ⟨q, hqa, hqv.trans hva_lt, hq_notB, ⟨v_a, ⟨hqv.le, hva_lt.le⟩, hva_mem.2⟩, ?_⟩
    have hinf : sInf {t ∈ Set.Icc (q : ℝ) b | X t ∈ B} = v_a := by
      apply le_antisymm
      · exact csInf_le ⟨(q : ℝ), fun t ht => ht.1.1⟩ ⟨⟨hqv.le, hva_lt.le⟩, hva_mem.2⟩
      · refine le_csInf ⟨v_a, ⟨hqv.le, hva_lt.le⟩, hva_mem.2⟩ ?_
        rintro t ⟨⟨hqt, htb⟩, htB⟩
        exact csInf_le ⟨a, fun y hy => hy.1.1⟩ ⟨⟨hqa.le.trans hqt, htb⟩, htB⟩
    rw [hinf, hxva]
  by_cases hxub : X u_b = x
  · obtain ⟨q, hqu, hqb⟩ := exists_rat_btwn hub_lt
    have hq_notB : X q ∉ B := fun hqB => by
      have hle : (q : ℝ) ≤ u_b := le_csSup ⟨b, fun t ht => ht.1.2⟩ ⟨⟨hub_gt.le.trans hqu.le, hqb.le⟩, hqB⟩
      linarith
    right
    refine ⟨q, hub_gt.trans hqu, hqb, hq_notB, ⟨u_b, ⟨hub_gt.le, hqu.le⟩, hub_mem.2⟩, ?_⟩
    have hsup : sSup {t ∈ Set.Icc a (q : ℝ) | X t ∈ B} = u_b := by
      apply le_antisymm
      · refine csSup_le ⟨u_b, ⟨hub_gt.le, hqu.le⟩, hub_mem.2⟩ ?_
        rintro t ⟨⟨hta, htq⟩, htB⟩
        exact le_csSup ⟨b, fun y hy => hy.1.2⟩ ⟨⟨hta, htq.trans hqb.le⟩, htB⟩
      · exact le_csSup ⟨(q : ℝ), fun t ht => ht.1.2⟩ ⟨⟨hub_gt.le, hqu.le⟩, hub_mem.2⟩
    rw [hsup, hxub]
  -- Neither X v_a = x nor X u_b = x! Hence x ∉ X '' [a, v_a] ∪ X '' [u_b, b]!
  have hx_not_ends : x ∉ X '' Set.Icc a v_a ∪ X '' Set.Icc u_b b := by
    rintro (⟨t, ⟨hta, htv⟩, rfl⟩ | ⟨t, ⟨htu, htb⟩, rfl⟩)
    · by_cases hteq : t = v_a
      · exact hxva (hteq ▸ rfl)
      · have htlt : t < v_a := lt_of_le_of_ne htv hteq
        have hle : v_a ≤ t := csInf_le ⟨a, fun y hy => hy.1.1⟩ ⟨⟨hta, htv.trans hva_lt.le⟩, hxB⟩
        linarith
    · by_cases hteq : t = u_b
      · exact hxub (hteq ▸ rfl)
      · have htgt : u_b < t := lt_of_le_of_ne htu (Ne.symm hteq)
        have hle : t ≤ u_b := le_csSup ⟨b, fun y hy => hy.1.2⟩ ⟨⟨hub_gt.le.trans htu, htb⟩, hxB⟩
        linarith
  have hends_closed : IsClosed (X '' Set.Icc a v_a ∪ X '' Set.Icc u_b b) :=
    (isCompact_Icc.image hX).isClosed.union (isCompact_Icc.image hX).isClosed
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hends_closed.isOpen_compl x hx_not_ends
  set r' := min r r₁
  have hr' : 0 < r' := lt_min hr hr₁
  -- By contradiction: assume NO complete excursion component (u, v) of J \ F has X u = x or X v = x!
  by_contra hno_end
  have hno_Ioo : ∀ u v : ℝ, a ≤ u → u < v → v ≤ b → Set.Ioo u v ⊆ J \ F → u ∈ F → v ∈ F →
      X u ≠ x ∧ X v ≠ x := by
    intro u v hau huv hvb hsub huF hvF
    constructor <;> intro heq
    · exact hno_end (hdone_of_Ioo u v hau huv hvb hsub huF hvF (Or.inl heq))
    · exact hno_end (hdone_of_Ioo u v hau huv hvb hsub huF hvF (Or.inr heq))
  -- Extract a sequence p_n ∈ C \ B with dist (p_n) x < min r' (1 / (n + 1))
  have hp_ex : ∀ n : ℕ, ∃ s ∈ J \ F, X s ∈ C ∧ dist (X s) x < min r' (1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : 0 < min r' (1 / ((n : ℝ) + 1)) := lt_min hr' (by positivity)
    obtain ⟨p, ⟨hpC, hpnotB⟩, hpd⟩ := Metric.mem_closure_iff.mp hx_clB _ hpos
    have hpA : p ∈ X '' J := (hC_sub hpC).resolve_right hpnotB
    rcases hpA with ⟨s, hsJ, rfl⟩
    exact ⟨s, ⟨hsJ, hpnotB⟩, hpC, by rwa [dist_comm] at hpd⟩
  choose s hsJF hsC hsdist using hp_ex
  -- By compactness of J, extract a convergent subsequence s (φ n) → s₀ ∈ J!
  obtain ⟨s₀, hs₀J, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq (fun n => (hsJF n).1)
  have hXφ_lim : Filter.Tendsto (fun n => X (s (φ n))) Filter.atTop (nhds x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (X (s (φ n))) x < 1 / ((φ n : ℝ) + 1) :=
      (hsdist (φ n)).trans_le (min_le_right _ _)
    have h2 : (N : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast (hn.trans (hφ_mono.id_le n))
    have h3 : 1 / ((φ n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact h1.trans h3
  have hXs₀ : X s₀ = x := tendsto_nhds_unique ((hX.tendsto s₀).comp hφ_lim) hXφ_lim
  have hs₀F : s₀ ∈ F := show X s₀ ∈ B from hXs₀.symm ▸ hxB
  -- Each K_n = connectedComponentIn (J \ F) (s (φ n)) is a complete excursion (u n, v n)!
  have hK_Ioo : ∀ n : ℕ, ∃ u v : ℝ,
      connectedComponentIn (J \ F) (s (φ n)) = Set.Ioo u v ∧
      a < u ∧ u < s (φ n) ∧ s (φ n) < v ∧ v < b ∧ u ∈ F ∧ v ∈ F := by
    intro n
    have hball_n : X (s (φ n)) ∈ Metric.ball x r₁ :=
      (hsdist (φ n)).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hnot_ends_n : X (s (φ n)) ∉ X '' Set.Icc a v_a ∪ X '' Set.Icc u_b b := hball₁ hball_n
    rcases component_of_Icc_sdiff_closed hab hF_closed haB hbB hF_inter
      (hsJF (φ n)).1 (hsJF (φ n)).2 with ⟨hK, _, _, _⟩ | ⟨hK, _, _, _⟩ | hIoo
    · exfalso
      have hsK : s (φ n) ∈ Set.Ico a v_a := hK ▸ mem_connectedComponentIn (hsJF (φ n))
      exact hnot_ends_n (Or.inl ⟨s (φ n), ⟨hsK.1, hsK.2.le⟩, rfl⟩)
    · exfalso
      have hsK : s (φ n) ∈ Set.Ioc u_b b := hK ▸ mem_connectedComponentIn (hsJF (φ n))
      exact hnot_ends_n (Or.inr ⟨s (φ n), ⟨hsK.1.le, hsK.2⟩, rfl⟩)
    · exact hIoo
  choose u v hKeq hu_gt hu_lt hv_gt hv_lt huF hvF using hK_Ioo
  -- Find a δ > 0 such that |t - s₀| < δ → dist (X t) x < r'
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hX.continuousAt (x := s₀)) r' hr'
  -- Show there exists n with [u n, v n] ⊆ Metric.ball s₀ δ!
  have hex_small : ∃ n : ℕ, u n ∈ Metric.ball s₀ δ ∧ v n ∈ Metric.ball s₀ δ := by
    by_contra hall
    push Not at hall
    -- For every n, either |u n - s₀| ≥ δ or |v n - s₀| ≥ δ; for large n, |s (φ n) - s₀| < δ/2,
    -- hence v n - u n > δ / 2!
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hφ_lim (δ / 2) (half_pos hδ_pos)
    have hbig : ∀ n ≥ N₀, δ / 2 < v n - u n := by
      intro n hn
      have hs_close : dist (s (φ n)) s₀ < δ / 2 := hN₀ n hn
      rw [Real.dist_eq, abs_lt] at hs_close
      by_cases hu_b : u n ∈ Metric.ball s₀ δ
      · have hv_out : δ ≤ dist (v n) s₀ := by
          have := hall n hu_b; rw [Metric.mem_ball] at this; linarith
        rw [Real.dist_eq] at hv_out
        have h1 : s (φ n) < v n := hv_gt n
        have h2 : s₀ - δ / 2 < v n := by linarith
        have h3 : v n - s₀ ≥ δ := by
          rcases le_abs.mp hv_out with h | h <;> linarith
        have h4 : u n < s (φ n) := hu_lt n
        linarith
      · have hu_out : δ ≤ dist (u n) s₀ := by
          rw [Metric.mem_ball] at hu_b; linarith
        rw [Real.dist_eq] at hu_out
        have h1 : u n < s (φ n) := hu_lt n
        have h2 : s₀ - u n ≥ δ := by
          rcases le_abs.mp hu_out with h | h <;> linarith
        have h3 : s (φ n) < v n := hv_gt n
        linarith
    -- Every component Set.Ioo (u n) (v n) appears only finitely many times (since s₀ ∉ [u n, v n]!)
    have hfin_same : ∀ m : ℕ, {n : ℕ | Set.Ioo (u n) (v n) = Set.Ioo (u m) (v m)}.Finite := by
      intro m
      have hsub_m : Set.Ioo (u m) (v m) ⊆ J \ F := hKeq m ▸ connectedComponentIn_subset _ _
      have hs₀_not : s₀ ∉ Set.Icc (u m) (v m) := by
        rintro ⟨h1, h2⟩
        by_cases heq1 : s₀ = u m
        · exact (hno_Ioo (u m) (v m) (hu_gt m).le ((hu_lt m).trans (hv_gt m)) (hv_lt m).le
            hsub_m (huF m) (hvF m)).1 (heq1 ▸ hXs₀)
        · by_cases heq2 : s₀ = v m
          · exact (hno_Ioo (u m) (v m) (hu_gt m).le ((hu_lt m).trans (hv_gt m)) (hv_lt m).le
              hsub_m (huF m) (hvF m)).2 (heq2 ▸ hXs₀)
          · exact (hsub_m ⟨lt_of_le_of_ne h1 (Ne.symm heq1), lt_of_le_of_ne h2 heq2⟩).2 hs₀F
      obtain ⟨ρ, hρ, hball_ρ⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl s₀ hs₀_not
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_lim ρ hρ
      refine (Set.finite_lt_nat N₁).subset fun n hn => ?_
      by_contra hge
      have hge' : N₁ ≤ n := Nat.le_of_not_lt hge
      have hmem : s (φ n) ∈ Set.Ioo (u m) (v m) := by
        rw [← hn, ← hKeq n]; exact mem_connectedComponentIn (hsJF (φ n))
      exact hball_ρ (hN₁ n hge') ⟨hmem.1.le, hmem.2.le⟩
    -- Build arbitrarily many (M = ⌈2 * (b - a) / δ⌉ + 1) pairwise disjoint intervals of length > δ/2!
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (b - a) / δ)
    have hex_seq : ∀ k : ℕ, ∃ idx : Fin k → ℕ,
        (∀ i, N₀ ≤ idx i) ∧
        Pairwise fun i j => Disjoint (Set.Ioo (u (idx i)) (v (idx i)))
          (Set.Ioo (u (idx j)) (v (idx j))) := by
      intro k
      induction k with
      | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
      | succ k ih =>
        obtain ⟨idx, hidx_ge, hidx_disj⟩ := ih
        have hfin_u : (⋃ i : Fin k, {n : ℕ | Set.Ioo (u n) (v n) = Set.Ioo (u (idx i)) (v (idx i))}).Finite :=
          Set.finite_iUnion fun i => hfin_same (idx i)
        obtain ⟨N₂, hN₂⟩ := hfin_u.bddAbove
        set n_new := max N₀ (N₂ + 1)
        refine ⟨Fin.snoc idx n_new, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => by simpa using hidx_ge j) i
          simp [n_new]
        · intro i j hij
          have hdisj_of_ne : ∀ m₁ m₂, Set.Ioo (u m₁) (v m₁) ≠ Set.Ioo (u m₂) (v m₂) →
              Disjoint (Set.Ioo (u m₁) (v m₁)) (Set.Ioo (u m₂) (v m₂)) := by
            intro m₁ m₂ hne
            rw [Set.disjoint_left]
            intro t ht1 ht2
            apply hne
            rw [← hKeq m₁] at ht1
            rw [← hKeq m₂] at ht2
            rw [← hKeq m₁, ← hKeq m₂]
            exact (connectedComponentIn_eq ht1).trans (connectedComponentIn_eq ht2).symm
          have hnew_ne : ∀ i₀ : Fin k, Set.Ioo (u n_new) (v n_new) ≠ Set.Ioo (u (idx i₀)) (v (idx i₀)) := by
            intro i₀ heq
            have hmem : n_new ∈ ⋃ i : Fin k, {n : ℕ | Set.Ioo (u n) (v n) = Set.Ioo (u (idx i)) (v (idx i))} :=
              Set.mem_iUnion.mpr ⟨i₀, heq⟩
            have hle : n_new ≤ N₂ := hN₂ hmem
            have : N₂ + 1 ≤ n_new := le_max_right N₀ (N₂ + 1)
            omega
          by_cases hi : i = Fin.last k
          · subst hi
            by_cases hj : j = Fin.last k
            · exact absurd hj.symm hij
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using hdisj_of_ne n_new (idx j') (hnew_ne j')
          · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hi
            by_cases hj : j = Fin.last k
            · subst hj
              simpa [Fin.snoc_last, Fin.snoc_castSucc] using
                (hdisj_of_ne n_new (idx i') (hnew_ne i')).symm
            · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.mpr hj
              have hne' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
              simpa [Fin.snoc_castSucc] using hidx_disj hne'
    obtain ⟨idx, hidx_ge, hidx_disj⟩ := hex_seq M
    -- Sum of lengths of M pairwise disjoint subintervals of (a, b) ≤ b - a!
    -- Sort the M left endpoints by induction or simply bound cardinality via Finset sum!
    -- Even simpler: by induction on k, any k pairwise disjoint open intervals in [a, b] have
    -- sum of lengths ≤ b - a!
    have hsum_le : ∀ (m : ℕ) (lo hi : ℝ) (U' V' : Fin m → ℝ), lo ≤ hi →
        (∀ i, lo ≤ U' i ∧ U' i < V' i ∧ V' i ≤ hi) →
        (Pairwise fun i j => Disjoint (Set.Ioo (U' i) (V' i)) (Set.Ioo (U' j) (V' j))) →
        ∑ i : Fin m, (V' i - U' i) ≤ hi - lo := by
      intro m
      induction m with
      | zero => intro lo hi _ _ hlo _ _; simp; linarith
      | succ m ihm =>
        intro lo hi U' V' hlo hUV' hdisj'
        obtain ⟨j₀, _, hj₀_min⟩ := Finset.univ.exists_min_image U' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hrt : ∀ j : Fin (m + 1), j ≠ j₀ → V' j₀ ≤ U' j := by
          intro j hj
          have hUle : U' j₀ ≤ U' j := hj₀_min j (Finset.mem_univ j)
          by_contra hlt; push Not at hlt
          have hmin : U' j < min (V' j₀) (V' j) := lt_min hlt (hUV' j).2.1
          set mid := (U' j + min (V' j₀) (V' j)) / 2
          have h1 : mid ∈ Set.Ioo (U' j₀) (V' j₀) :=
            ⟨by dsimp only [mid]; linarith,
             by dsimp only [mid]; have := min_le_left (V' j₀) (V' j); linarith⟩
          have h2 : mid ∈ Set.Ioo (U' j) (V' j) :=
            ⟨by dsimp only [mid]; linarith,
             by dsimp only [mid]; have := min_le_right (V' j₀) (V' j); linarith⟩
          exact Set.disjoint_left.mp (hdisj' hj.symm) h1 h2
        let e := j₀.succAbove
        have hrest := ihm (V' j₀) hi (U' ∘ e) (V' ∘ e) (hUV' j₀).2.2
          (fun j => ⟨hrt (e j) (Fin.succAbove_ne j₀ j), (hUV' (e j)).2.1, (hUV' (e j)).2.2⟩)
          (fun i j hij => hdisj' (fun h => hij (Fin.succAbove_right_injective h)))
        have hsplit : ∑ i : Fin (m + 1), (V' i - U' i) =
            (V' j₀ - U' j₀) + ∑ j : Fin m, (V' (e j) - U' (e j)) :=
          Fin.sum_univ_succAbove (fun i => V' i - U' i) j₀
        rw [hsplit]
        have hlo' : lo ≤ U' j₀ := (hUV' j₀).1
        dsimp [Function.comp_apply] at hrest
        linarith
    have hsum_gt : (M : ℝ) * (δ / 2) < ∑ i : Fin M, (v (idx i) - u (idx i)) := by
      have hM_pos : 0 < M := by
        by_contra h0; have hM0 : M = 0 := by omega
        rw [hM0] at hM; simp at hM
        have : 0 < 2 * (b - a) / δ := div_pos (by linarith) hδ_pos; linarith
      have hsum : ∑ _i : Fin M, (δ / 2) < ∑ i : Fin M, (v (idx i) - u (idx i)) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, hM_pos⟩, Finset.mem_univ _⟩
          fun i _ => hbig (idx i) (hidx_ge i)
      simpa [Finset.sum_const, nsmul_eq_mul] using hsum
    have hle := hsum_le M a b (fun i => u (idx i)) (fun i => v (idx i)) hab.le
      (fun i => ⟨(hu_gt (idx i)).le, (hu_lt (idx i)).trans (hv_gt (idx i)), (hv_lt (idx i)).le⟩)
      hidx_disj
    have hM' : 2 * (b - a) < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM
    linarith
  obtain ⟨n, hun_ball, hvn_ball⟩ := hex_small
  -- On [u n, v n], every point t lies in Metric.ball s₀ δ, so X t ∈ Metric.ball x r'!
  have hIm_ball : X '' Set.Icc (u n) (v n) ⊆ Metric.ball x r' := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have ht_ball : dist t s₀ < δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hun_ball hvn_ball
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    rw [Metric.mem_ball, ← hXs₀]
    exact hδ ht_ball
  -- Now construct the closed separation of C into E = C ∩ X '' [u n, v n] and C ∩ F_other!
  set K_n := Set.Ioo (u n) (v n)
  set F₁ := X '' Set.Icc (u n) (v n)
  set F₂ := B ∪ X '' Set.Icc a (u n) ∪ X '' Set.Icc (v n) b
  have hF₁_closed : IsClosed F₁ := (isCompact_Icc.image hX).isClosed
  have hF₂_closed : IsClosed F₂ :=
    (hB_closed.union (isCompact_Icc.image hX).isClosed).union (isCompact_Icc.image hX).isClosed
  have hC_cov : C ⊆ F₁ ∪ F₂ := by
    intro p hpC
    rcases hC_sub hpC with ⟨t, ⟨hta, htb⟩, rfl⟩ | hpB
    · by_cases h1 : t ≤ u n
      · exact Or.inr (Or.inl (Or.inr ⟨t, ⟨hta, h1⟩, rfl⟩))
      · by_cases h2 : v n ≤ t
        · exact Or.inr (Or.inr ⟨t, ⟨h2, htb⟩, rfl⟩)
        · exact Or.inl ⟨t, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩
    · exact Or.inr (Or.inl (Or.inl hpB))
  have hC_disj : C ∩ (F₁ ∩ F₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p ⟨hpC, hpF₁, hpF₂⟩
    have hp_ball_r : p ∈ Metric.ball x r :=
      Metric.ball_subset_ball (min_le_left _ _) (hIm_ball hpF₁)
    have hp_ball_r1 : p ∈ Metric.ball x r₁ :=
      Metric.ball_subset_ball (min_le_right _ _) (hIm_ball hpF₁)
    rcases hpF₁ with ⟨t₁, ⟨ht1u, ht1v⟩, rfl⟩
    have hKn_sub : K_n ⊆ J \ F := by
      dsimp only [K_n]; rw [← hKeq n]; exact connectedComponentIn_subset _ _
    have ht1_ne_u : t₁ ≠ u n := fun h => by
      subst h
      have hmem : X (u n) ∈ C ∩ (X '' J ∩ B) ∩ Metric.ball x r :=
        ⟨⟨hpC, ⟨u n, ⟨(hu_gt n).le, ((hu_lt n).trans (hv_gt n)).le.trans (hv_lt n).le⟩, rfl⟩, huF n⟩,
          hp_ball_r⟩
      have hx_mem : x ∈ C ∩ (X '' J ∩ B) ∩ Metric.ball x r :=
        ⟨⟨hxC, hxA, hxB⟩, Metric.mem_ball_self hr⟩
      have heq : X (u n) = x := hiso hmem hx_mem
      exact (hno_Ioo (u n) (v n) (hu_gt n).le ((hu_lt n).trans (hv_gt n)) (hv_lt n).le
        hKn_sub (huF n) (hvF n)).1 heq
    have ht1_ne_v : t₁ ≠ v n := fun h => by
      subst h
      have hmem : X (v n) ∈ C ∩ (X '' J ∩ B) ∩ Metric.ball x r :=
        ⟨⟨hpC, ⟨v n, ⟨(hu_gt n).le.trans ((hu_lt n).trans (hv_gt n)).le, (hv_lt n).le⟩, rfl⟩, hvF n⟩,
          hp_ball_r⟩
      have hx_mem : x ∈ C ∩ (X '' J ∩ B) ∩ Metric.ball x r :=
        ⟨⟨hxC, hxA, hxB⟩, Metric.mem_ball_self hr⟩
      have heq : X (v n) = x := hiso hmem hx_mem
      exact (hno_Ioo (u n) (v n) (hu_gt n).le ((hu_lt n).trans (hv_gt n)) (hv_lt n).le
        hKn_sub (huF n) (hvF n)).2 heq
    have ht1_in : t₁ ∈ K_n := ⟨lt_of_le_of_ne ht1u (Ne.symm ht1_ne_u), lt_of_le_of_ne ht1v ht1_ne_v⟩
    have hp_notB : X t₁ ∉ B := (hKn_sub ht1_in).2
    -- Since X t₁ ∉ B, hpF₂ gives t₂ ∈ [a, u n] ∪ [v n, b] with X t₂ = X t₁!
    have ht₂_ex : ∃ t₂ ∈ J \ F, t₂ ∉ K_n ∧ X t₂ = X t₁ := by
      rcases hpF₂ with (hpB | ⟨t₂, ⟨ht2a, ht2u⟩, ht2eq⟩) | ⟨t₂, ⟨ht2v, ht2b⟩, ht2eq⟩
      · exact absurd hpB hp_notB
      · exact ⟨t₂, ⟨⟨ht2a, ht2u.trans (((hu_lt n).trans (hv_gt n)).le.trans (hv_lt n).le)⟩,
          show X t₂ ∉ B from ht2eq.symm ▸ hp_notB⟩, fun h => by linarith [h.1], ht2eq⟩
      · exact ⟨t₂, ⟨⟨(hu_gt n).le.trans (((hu_lt n).trans (hv_gt n)).le.trans ht2v), ht2b⟩,
          show X t₂ ∉ B from ht2eq.symm ▸ hp_notB⟩, fun h => by linarith [h.2], ht2eq⟩
    obtain ⟨t₂, ht₂JF, ht₂_notKn, ht₂_eq⟩ := ht₂_ex
    -- Trigger Sw X J B C using (t₁, t₂)!
    apply hnot_sw
    set U := connectedComponentIn Bᶜ (X t₁)
    have hKn_maps : Set.MapsTo X K_n U := by
      have hconn_im : IsConnected (X '' K_n) :=
        (isConnected_Ioo ((hu_lt n).trans (hv_gt n))).image X hX.continuousOn
      have hsub_compl : X '' K_n ⊆ Bᶜ := by rintro _ ⟨t, ht, rfl⟩; exact (hKn_sub ht).2
      have hsub_U : X '' K_n ⊆ U :=
        hconn_im.isPreconnected.subset_connectedComponentIn ⟨t₁, ht1_in, rfl⟩ hsub_compl
      intro t ht; exact hsub_U ⟨t, ht, rfl⟩
    have hfr_u : X (u n) ∈ frontier U := by
      refine ⟨?_, fun h => connectedComponentIn_subset Bᶜ _ (interior_subset h) (huF n)⟩
      have hcl : X (u n) ∈ closure (X '' K_n) := by
        have hu_cl : u n ∈ closure K_n := by
          rw [closure_Ioo ((hu_lt n).trans (hv_gt n)).ne]; exact ⟨le_rfl, ((hu_lt n).trans (hv_gt n)).le⟩
        exact image_closure_subset_closure_image hX ⟨u n, hu_cl, rfl⟩
      exact closure_mono (Set.image_subset_iff.mpr hKn_maps) hcl
    have hfr_v : X (v n) ∈ frontier U := by
      refine ⟨?_, fun h => connectedComponentIn_subset Bᶜ _ (interior_subset h) (hvF n)⟩
      have hcl : X (v n) ∈ closure (X '' K_n) := by
        have hv_cl : v n ∈ closure K_n := by
          rw [closure_Ioo ((hu_lt n).trans (hv_gt n)).ne]; exact ⟨((hu_lt n).trans (hv_gt n)).le, le_rfl⟩
        exact image_closure_subset_closure_image hX ⟨v n, hv_cl, rfl⟩
      exact closure_mono (Set.image_subset_iff.mpr hKn_maps) hcl
    have hcomp_t1 : connectedComponentIn (J ∩ X ⁻¹' U) t₁ ⊆ K_n := by
      dsimp only [K_n]
      rw [← hKeq n, connectedComponentIn_eq (show t₁ ∈ connectedComponentIn (J \ F) (s (φ n)) from
        hKeq n ▸ ht1_in)]
      exact connectedComponentIn_mono t₁ fun t ⟨htJ, htU⟩ =>
        ⟨htJ, connectedComponentIn_subset Bᶜ _ htU⟩
    by_cases hlt12 : t₁ < t₂
    · refine ⟨X t₁, hpC, hp_notB, t₁, (hKn_sub ht1_in).1, t₂, ht₂JF.1, hlt12, rfl, ht₂_eq,
        fun h => ht₂_notKn (hcomp_t1 h), u n, v n,
        ⟨(hu_gt n).le, ((hu_lt n).trans (hv_gt n)).le.trans (hv_lt n).le⟩,
        ⟨(hu_gt n).le.trans ((hu_lt n).trans (hv_gt n)).le, (hv_lt n).le⟩,
        ht1_in.1, ht1_in.2, hfr_u, hfr_v, hKn_maps⟩
    · have hlt21 : t₂ < t₁ := lt_of_le_of_ne (le_of_not_gt hlt12) (fun h => ht₂_notKn (h ▸ ht1_in))
      -- Since X t₂ = X t₁ ∈ Metric.ball x r₁, the component K₂ of t₂ is ALSO a complete excursion!
      have hnot_ends_t2 : X t₂ ∉ X '' Set.Icc a v_a ∪ X '' Set.Icc u_b b :=
        ht₂_eq.symm ▸ hball₁ hp_ball_r1
      rcases component_of_Icc_sdiff_closed hab hF_closed haB hbB hF_inter ht₂JF.1 ht₂JF.2 with
        ⟨hK2, _, _, _⟩ | ⟨hK2, _, _, _⟩ | ⟨u₂, v₂, hK2, hu2_gt, hu2_lt, hv2_gt, hv2_lt, hu2F, hv2F⟩
      · exfalso
        have ht2K : t₂ ∈ Set.Ico a v_a := hK2 ▸ mem_connectedComponentIn ht₂JF
        exact hnot_ends_t2 (Or.inl ⟨t₂, ⟨ht2K.1, ht2K.2.le⟩, rfl⟩)
      · exfalso
        have ht2K : t₂ ∈ Set.Ioc u_b b := hK2 ▸ mem_connectedComponentIn ht₂JF
        exact hnot_ends_t2 (Or.inr ⟨t₂, ⟨ht2K.1.le, ht2K.2⟩, rfl⟩)
      · have hK2_sub : Set.Ioo u₂ v₂ ⊆ J \ F := hK2 ▸ connectedComponentIn_subset _ _
        have hK2_maps : Set.MapsTo X (Set.Ioo u₂ v₂) U := by
          have hconn_im : IsConnected (X '' Set.Ioo u₂ v₂) :=
            (isConnected_Ioo (hu2_lt.trans hv2_gt)).image X hX.continuousOn
          have hsub_compl : X '' Set.Ioo u₂ v₂ ⊆ Bᶜ := by rintro _ ⟨t, ht, rfl⟩; exact (hK2_sub ht).2
          have hsub_U : X '' Set.Ioo u₂ v₂ ⊆ U :=
            hconn_im.isPreconnected.subset_connectedComponentIn ⟨t₂, ⟨hu2_lt, hv2_gt⟩, ht₂_eq⟩ hsub_compl
          intro t ht; exact hsub_U ⟨t, ht, rfl⟩
        have hfr_u2 : X u₂ ∈ frontier U := by
          refine ⟨?_, fun h => connectedComponentIn_subset Bᶜ _ (interior_subset h) hu2F⟩
          have hcl : X u₂ ∈ closure (X '' Set.Ioo u₂ v₂) := by
            have hu_cl : u₂ ∈ closure (Set.Ioo u₂ v₂) := by
              rw [closure_Ioo (hu2_lt.trans hv2_gt).ne]; exact ⟨le_rfl, (hu2_lt.trans hv2_gt).le⟩
            exact image_closure_subset_closure_image hX ⟨u₂, hu_cl, rfl⟩
          exact closure_mono (Set.image_subset_iff.mpr hK2_maps) hcl
        have hfr_v2 : X v₂ ∈ frontier U := by
          refine ⟨?_, fun h => connectedComponentIn_subset Bᶜ _ (interior_subset h) hv2F⟩
          have hcl : X v₂ ∈ closure (X '' Set.Ioo u₂ v₂) := by
            have hv_cl : v₂ ∈ closure (Set.Ioo u₂ v₂) := by
              rw [closure_Ioo (hu2_lt.trans hv2_gt).ne]; exact ⟨(hu2_lt.trans hv2_gt).le, le_rfl⟩
            exact image_closure_subset_closure_image hX ⟨v₂, hv_cl, rfl⟩
          exact closure_mono (Set.image_subset_iff.mpr hK2_maps) hcl
        have hcomp_t2 : connectedComponentIn (J ∩ X ⁻¹' U) t₂ ⊆ Set.Ioo u₂ v₂ := by
          rw [← hK2]
          exact connectedComponentIn_mono t₂ fun t ⟨htJ, htU⟩ =>
            ⟨htJ, connectedComponentIn_subset Bᶜ _ htU⟩
        have ht1_notK2 : t₁ ∉ Set.Ioo u₂ v₂ := fun ht1K2 => by
          have heq : connectedComponentIn (J \ F) t₂ = connectedComponentIn (J \ F) t₁ :=
            connectedComponentIn_eq (hK2.symm ▸ ht1K2)
          have h1 : connectedComponentIn (J \ F) (s (φ n)) = connectedComponentIn (J \ F) t₁ :=
            connectedComponentIn_eq (hKeq n ▸ ht1_in)
          have ht2_in_Kn : t₂ ∈ K_n := by
            dsimp only [K_n]; rw [← hKeq n, h1, ← heq]; exact mem_connectedComponentIn ht₂JF
          exact ht₂_notKn ht2_in_Kn
        refine ⟨X t₁, hpC, hp_notB, t₂, ht₂JF.1, t₁, (hKn_sub ht1_in).1, hlt21, ht₂_eq, rfl,
          fun h => ht1_notK2 (hcomp_t2 h), u₂, v₂,
          ⟨hu2_gt.le, (hu2_lt.trans hv2_gt).le.trans hv2_lt.le⟩,
          ⟨hu2_gt.le.trans (hu2_lt.trans hv2_gt).le, hv2_lt.le⟩,
          hu2_lt, hv2_gt, hfr_u2, hfr_v2, hK2_maps⟩
  -- Contradict connectedness of C!
  have hpre := isPreconnected_iff_subset_of_disjoint_closed.mp hC_conn.isPreconnected
    F₁ F₂ hF₁_closed hF₂_closed hC_cov hC_disj
  rcases hpre with hC_F1 | hC_F2
  · have hxF1 : x ∈ F₁ := hC_F1 hxC
    have hxF2 : x ∈ F₂ := Or.inl (Or.inl hxB)
    have : x ∈ (∅ : Set ℂ) := hC_disj ▸ ⟨hxC, hxF1, hxF2⟩
    exact this
  · have hsF1 : X (s (φ n)) ∈ F₁ := ⟨s (φ n), ⟨(hu_lt n).le, (hv_gt n).le⟩, rfl⟩
    have hsF2 : X (s (φ n)) ∈ F₂ := hC_F2 (hsC (φ n))
    have : X (s (φ n)) ∈ (∅ : Set ℂ) := hC_disj ▸ ⟨hsC (φ n), hsF1, hsF2⟩
    exact this

/-- Step 2 helper: given a rational excursion endpoint of `Q \ X⁻¹' A` at `x ∈ A`, produce a
connected arc `Γ ⊆ B` joining `x` to some `y ≠ x` with `Γ \ {x} ⊆ Aᶜ`. -/
lemma excursion_arc_of_endpoint {X : ℝ → ℂ} (hX : Continuous X) {c d : ℝ}
    {A : Set ℂ} {x : ℂ} (hxA : x ∈ A)
    (hend :
      (∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < d ∧ X q ∉ A ∧
        (∃ t ∈ Set.Icc (q : ℝ) d, X t ∈ A) ∧
        X (sInf {t ∈ Set.Icc (q : ℝ) d | X t ∈ A}) = x) ∨
      (∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < d ∧ X q ∉ A ∧
        (∃ t ∈ Set.Icc c (q : ℝ), X t ∈ A) ∧
        X (sSup {t ∈ Set.Icc c (q : ℝ) | X t ∈ A}) = x)) :
    ∃ (Γ : Set ℂ) (y : ℂ), IsConnected Γ ∧ x ∈ Γ ∧ y ∈ Γ ∧ y ≠ x ∧
      ∀ z ∈ Γ, z ≠ x → z ∉ A := by
  rcases hend with ⟨q, hqc, hqd, hqA, hne, hXinf⟩ | ⟨q, hqc, hqd, hqA, hne, hXsup⟩
  · set S := {t ∈ Set.Icc (q : ℝ) d | X t ∈ A}
    set t₀ := sInf S
    have hq_le : (q : ℝ) ≤ t₀ := le_csInf hne fun t ht => ht.1.1
    refine ⟨X '' Set.Icc (q : ℝ) t₀, X q, (isConnected_Icc hq_le).image X hX.continuousOn,
      ⟨t₀, ⟨hq_le, le_rfl⟩, hXinf⟩, ⟨q, ⟨le_rfl, hq_le⟩, rfl⟩,
      fun h => hqA (h ▸ hxA), ?_⟩
    rintro _ ⟨t, ⟨htq, htt₀⟩, rfl⟩ hne_x htA
    have htt₀_lt : t < t₀ := lt_of_le_of_ne htt₀ (fun h => hne_x (h ▸ hXinf))
    have ht_le_d : t ≤ d := by
      rcases hne with ⟨t₁, ⟨_, ht1d⟩, ht1A⟩
      have ht₀_le : t₀ ≤ t₁ := csInf_le ⟨(q : ℝ), fun u hu => hu.1.1⟩ ⟨⟨by linarith [ht1d], ht1d⟩, ht1A⟩
      linarith
    have hle : t₀ ≤ t := csInf_le ⟨(q : ℝ), fun u hu => hu.1.1⟩ ⟨⟨htq, ht_le_d⟩, htA⟩
    linarith
  · set S := {t ∈ Set.Icc c (q : ℝ) | X t ∈ A}
    set t₀ := sSup S
    have ht₀_le : t₀ ≤ (q : ℝ) := csSup_le hne fun t ht => ht.1.2
    refine ⟨X '' Set.Icc t₀ (q : ℝ), X q, (isConnected_Icc ht₀_le).image X hX.continuousOn,
      ⟨t₀, ⟨le_rfl, ht₀_le⟩, hXsup⟩, ⟨q, ⟨ht₀_le, le_rfl⟩, rfl⟩,
      fun h => hqA (h ▸ hxA), ?_⟩
    rintro _ ⟨t, ⟨htt₀, htq⟩, rfl⟩ hne_x htA
    have ht₀_lt : t₀ < t := lt_of_le_of_ne htt₀ (fun h => hne_x (h ▸ hXsup))
    have hc_le_t : c ≤ t := by
      rcases hne with ⟨t₁, ⟨ht1c, _⟩, ht1A⟩
      have ht1_le : t₁ ≤ t₀ := le_csSup ⟨(q : ℝ), fun u hu => hu.1.2⟩ ⟨⟨ht1c, by linarith⟩, ht1A⟩
      linarith
    have hle : t ≤ t₀ := le_csSup ⟨(q : ℝ), fun u hu => hu.1.2⟩ ⟨⟨hc_le_t, htq⟩, htA⟩
    linarith

end

end Conjectures.BrownianBuriedPoints.ExcursionsTopo
