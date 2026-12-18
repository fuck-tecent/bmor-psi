import Conjectures.BrownianBuriedPoints.ThinSeam.PlanarMaps

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Connectedness of `C_plan` via `clopen_X_core_eq_top_bot` and `clopen_bhU_bhL_invariant` -/

private def Φ_X (p : X_strip) : ℂ :=
  if p.1 ∈ U_strip ∪ P01_strip then ΦA p.1 else ΦB p.1

private lemma Φ_X_eq_ΦB_of_VP (p : X_strip) (hp : p.1 ∈ V_strip ∪ P01_strip) : Φ_X p = ΦB p.1 := by
  unfold Φ_X
  split_ifs with hUP
  · have hpP : p.1 ∈ P01_strip := by
      rcases hUP with hU | hP
      · rcases hp with hV | hP
        · exact (Set.disjoint_left.mp U_strip_disj_V_strip hU hV).elim
        · exact hP
      · exact hP
    have hpS : p.1 ∈ S01_strip := by
      rcases hpP with h0 | h1
      · left; by_contra h; exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, h⟩)
      · right; by_contra h; exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, h⟩)
    have hpJ : p.1 ∈ J01_strip := by rcases hpS with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)
    exact (ΦA_eq_ΦB_iff hUP hp).mpr ⟨rfl, hpJ⟩
  · rfl

private lemma continuous_Φ_X : Continuous Φ_X := by
  rw [continuous_iff_isClosed]
  intro F hF
  let FA : Set X_strip := Subtype.val ⁻¹' (U_strip ∪ P01_strip)
  let FB : Set X_strip := Subtype.val ⁻¹' (V_strip ∪ P01_strip)
  have heq : Φ_X ⁻¹' F = (FA ∩ Φ_X ⁻¹' F) ∪ (FB ∩ Φ_X ⁻¹' F) := by
    ext p; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, FA, FB]
    have hcov : p.1 ∈ (U_strip ∪ P01_strip) ∪ (V_strip ∪ P01_strip) := by
      by_cases h : p.1 ∈ P01_strip
      · exact Or.inl (Or.inr h)
      · have h1 := (Set.ext_iff.mp U_union_V_strip p.1).mpr h
        rcases h1 with hU | hV; exact Or.inl (Or.inl hU); exact Or.inr (Or.inl hV)
    rcases hcov with h1 | h2
    · exact ⟨fun h => Or.inl ⟨h1, h⟩, fun h => h.elim And.right And.right⟩
    · exact ⟨fun h => Or.inr ⟨h2, h⟩, fun h => h.elim And.right And.right⟩
  rw [heq]
  have h1 : IsClosed (FA ∩ Φ_X ⁻¹' F) := by
    have hsub : IsClosed ((U_strip ∪ P01_strip) ∩ ΦA ⁻¹' F) :=
      (continuousOn_ΦA.preimage_isClosed_of_isClosed isClosed_U_union_P01 hF)
    have hset : FA ∩ Φ_X ⁻¹' F = Subtype.val ⁻¹' ((U_strip ∪ P01_strip) ∩ ΦA ⁻¹' F) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, FA, Φ_X]
      constructor
      · rintro ⟨hUP, hF'⟩; exact ⟨hUP, by simpa [hUP] using hF'⟩
      · rintro ⟨hUP, hF'⟩; exact ⟨hUP, by simpa [hUP] using hF'⟩
    rw [hset]; exact hsub.preimage continuous_subtype_val
  have h2 : IsClosed (FB ∩ Φ_X ⁻¹' F) := by
    have hsub : IsClosed ((V_strip ∪ P01_strip) ∩ ΦB ⁻¹' F) :=
      (continuousOn_ΦB.preimage_isClosed_of_isClosed isClosed_V_union_P01 hF)
    have hset : FB ∩ Φ_X ⁻¹' F = Subtype.val ⁻¹' ((V_strip ∪ P01_strip) ∩ ΦB ⁻¹' F) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, FB]
      constructor
      · rintro ⟨hVP, hF'⟩; exact ⟨hVP, by rwa [Φ_X_eq_ΦB_of_VP p hVP] at hF'⟩
      · rintro ⟨hVP, hF'⟩; exact ⟨hVP, by rwa [Φ_X_eq_ΦB_of_VP p hVP]⟩
    rw [hset]; exact hsub.preimage continuous_subtype_val
  exact h1.union h2

private lemma Φ_X_mem_C_plan (p : X_strip) : Φ_X p ∈ C_plan := by
  unfold Φ_X
  split_ifs with hUP
  · rcases hUP with hpU | hpP
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨p.1, ⟨p.2, hpU⟩, rfl⟩)))
    · have hpS : p.1 ∈ S01_strip := by
        rcases hpP with h0 | h1
        · left; by_contra h; exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, h⟩)
        · right; by_contra h; exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, h⟩)
      exact Or.inl (Or.inl (Or.inr ⟨p.1, hpS, rfl⟩))
  · have hpV : p.1 ∈ V_strip := by
      have h1 := Set.ext_iff.mp U_union_V_strip p.1
      simp only [Set.mem_union, Set.mem_compl_iff] at h1 hUP
      exact (h1.mpr fun h => hUP (Or.inr h)).resolve_left fun h => hUP (Or.inl h)
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨p.1, ⟨p.2, hpV⟩, rfl⟩)))

private lemma pullback_clopen_X_core {f : X_strip → ℂ} (hf : Continuous f)
    {U₁ U₂ : Set ℂ} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hcov : ∀ p : X_strip, f p ∈ U₁ ∪ U₂) (hdisj : ∀ p : X_strip, ¬ (f p ∈ U₁ ∧ f p ∈ U₂)) :
    (∀ x : Cant,
      f ⟨(x, ⟨0, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩ ∈ U₁ ↔
      f ⟨(x, ⟨1, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩⟩ ∈ U₁) ∧
    ((∀ x : Cant, f ⟨(x, ⟨0, by norm_num, by norm_num⟩),
        boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩ ∉ U₁) → ∀ p : X_strip, f p ∉ U₁) := by
  have hlift : ∀ S : Set X_strip, IsOpen S → ∃ G : Set (Cant × ℝ), IsOpen G ∧
      stripVal '' (Subtype.val '' S) = X_core ∩ G := by
    intro S hS
    rw [isOpen_induced_iff] at hS
    obtain ⟨T, hT_op, hT_eq⟩ := hS
    have hsub_em : Topology.IsEmbedding stripVal :=
      Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
    rw [hsub_em.isInducing.isOpen_iff] at hT_op
    obtain ⟨G, hG_op, hG_eq⟩ := hT_op
    refine ⟨G, hG_op, ?_⟩
    ext z
    constructor
    · rintro ⟨p, ⟨⟨p', hp'X⟩, hp'S, rfl⟩, rfl⟩
      refine ⟨hp'X, ?_⟩
      rw [← Set.mem_preimage, hG_eq, ← Set.mem_preimage, hT_eq]
      exact hp'S
    · rintro ⟨hzX, hzG⟩
      let p : Strip := (z.1, ⟨z.2, (X_core_sub_strip hzX).2⟩)
      exact ⟨p, ⟨⟨p, hzX⟩, hT_eq ▸ (hG_eq ▸ hzG : p ∈ T), rfl⟩, rfl⟩
  obtain ⟨G₁, hG₁, hG₁_eq⟩ := hlift _ (hU₁.preimage hf)
  obtain ⟨G₂, hG₂, hG₂_eq⟩ := hlift _ (hU₂.preimage hf)
  let O : Set (Cant × ℝ) := X_core ∩ G₁
  have hmem_O : ∀ p : X_strip, stripVal p.1 ∈ O ↔ f p ∈ U₁ := by
    intro p
    change stripVal p.1 ∈ X_core ∩ G₁ ↔ f p ∈ U₁
    rw [← hG₁_eq]
    constructor
    · rintro ⟨q, ⟨q', hq', rfl⟩, hqp⟩
      have : q' = p := Subtype.ext (stripVal_injective hqp)
      rwa [← this]
    · intro h; exact ⟨p.1, ⟨p, h, rfl⟩, rfl⟩
  have hO₂ : X_core \ O = X_core ∩ G₂ := by
    ext z
    constructor
    · rintro ⟨hzX, hznotO⟩
      let p : X_strip := ⟨(z.1, ⟨z.2, (X_core_sub_strip hzX).2⟩), hzX⟩
      rcases hcov p with h1 | h2
      · exact (hznotO ((hmem_O p).mpr h1)).elim
      · exact hG₂_eq ▸ ⟨p.1, ⟨p, h2, rfl⟩, rfl⟩
    · rintro ⟨hzX, hzG₂⟩
      refine ⟨hzX, fun hzO => ?_⟩
      let p : X_strip := ⟨(z.1, ⟨z.2, (X_core_sub_strip hzX).2⟩), hzX⟩
      have h1 : f p ∈ U₁ := (hmem_O p).mp hzO
      obtain ⟨q, ⟨q', hq', rfl⟩, hqp⟩ := hG₂_eq.symm ▸ (show z ∈ X_core ∩ G₂ from ⟨hzX, hzG₂⟩)
      have : q' = p := Subtype.ext (stripVal_injective hqp)
      exact hdisj p ⟨h1, this ▸ hq'⟩
  constructor
  · intro x
    have htb := clopen_X_core_eq_top_bot hG₁ hG₂ rfl hO₂
    rw [← hmem_O, ← hmem_O]
    change x ∈ { z : Cant | (z, (0 : ℝ)) ∈ O } ↔ x ∈ { z : Cant | (z, (1 : ℝ)) ∈ O }
    rw [htb]
  · intro hbot p hpU₁
    have hO_emp : O = ∅ := clopen_X_core_empty_of_bot_empty hG₁ hG₂ rfl hO₂ fun x hx =>
      hbot x ((hmem_O ⟨(x, ⟨0, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩).mp hx)
    have : stripVal p.1 ∈ O := (hmem_O p).mpr hpU₁
    rw [hO_emp] at this; exact this

lemma isConnected_C_plan : IsConnected C_plan := by
  refine ⟨⟨0, Or.inl (Or.inr rfl)⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hdisj_pt : ∀ z ∈ C_plan, ¬ (z ∈ U₁ ∧ z ∈ U₂) := fun z hz ⟨h1, h2⟩ => by
    have : z ∈ C_plan ∩ (U₁ ∩ U₂) := ⟨hz, h1, h2⟩
    rw [hdisj] at this; exact this
  have hbase_mem : ∀ z : Cant, ((cEmb z : ℝ) : ℂ) ∈ C_plan := by
    intro z
    cases hz0 : z 0
    · let x : Cant := fun n => z (n + 1)
      have hzeq : consCant false x = z := by
        ext n; cases n with | zero => simp [consCant, hz0] | succ m => rfl
      rw [← hzeq, ← ΦB_at_zero x]
      have hp0X : (x, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ X_strip :=
        boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩
      have hp0V : (x, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ V_strip := by
        left; exact lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (y0_y1_bounds x).1
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨hp0X, hp0V⟩, rfl⟩)))
    · let x : Cant := fun n => !(z (n + 1))
      have hzeq : consCant true (bhU x) = z := by
        ext n; cases n with | zero => simp [consCant, hz0] | succ m => simp [consCant, bhU, x]
      rw [← hzeq, ← ΦB_at_one x]
      have hp1X : (x, (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ X_strip :=
        boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩
      have hp1V : (x, (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ V_strip := by
        right; exact lt_trans (y0_y1_bounds x).2.2.2 (by norm_num : (4 / 5 : ℝ) < 1)
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, ⟨hp1X, hp1V⟩, rfl⟩)))
  let K : Set Cant := { z : Cant | ((cEmb z : ℝ) : ℂ) ∈ U₁ }
  have hc_cont : Continuous (fun z : Cant => ((cEmb z : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_cEmb
  have hK_op : IsOpen K := hU₁.preimage hc_cont
  have hK_cl : IsClosed K := by
    have heq : Kᶜ = (fun z : Cant => ((cEmb z : ℝ) : ℂ)) ⁻¹' U₂ := by
      ext z; simp only [Set.mem_compl_iff, K, Set.mem_preimage]
      constructor
      · intro hnot; exact (hcov (hbase_mem z)).resolve_left hnot
      · intro h2 h1; exact hdisj_pt _ (hbase_mem z) ⟨h1, h2⟩
    rw [← isOpen_compl_iff, heq]; exact hU₂.preimage hc_cont
  have hup := pullback_clopen_X_core continuous_Φ_X hU₁ hU₂
    (fun p => hcov (Φ_X_mem_C_plan p)) (fun p => hdisj_pt _ (Φ_X_mem_C_plan p))
  have hlow : ∀ k : ℕ,
      (∀ x : Cant,
        ψLow k (x, ⟨0, by norm_num, by norm_num⟩) ∈ U₁ ↔
        ψLow k (x, ⟨1, by norm_num, by norm_num⟩) ∈ U₁) ∧
      ((∀ x : Cant, ψLow k (x, ⟨0, by norm_num, by norm_num⟩) ∉ U₁) →
        ∀ p : X_strip, ψLow k p.1 ∉ U₁) := fun k =>
    pullback_clopen_X_core ((continuous_ψLow k).comp continuous_subtype_val) hU₁ hU₂
      (fun p => hcov (Or.inr (Set.mem_iUnion.mpr ⟨k, p.1, p.2, rfl⟩)))
      (fun p => hdisj_pt _ (Or.inr (Set.mem_iUnion.mpr ⟨k, p.1, p.2, rfl⟩)))
  -- bhU-invariance of K from upper strip
  have hK_bhU : ∀ z : Cant, bhU z ∈ K ↔ z ∈ K := by
    intro z
    have h01 : ∀ x : Cant, consCant false x ∈ K ↔ consCant true (bhU x) ∈ K := by
      intro x
      let p0 : X_strip := ⟨(x, ⟨0, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩
      let p1 : X_strip := ⟨(x, ⟨1, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩⟩
      have h : Φ_X p0 ∈ U₁ ↔ Φ_X p1 ∈ U₁ := hup.1 x
      have hp0V : p0.1 ∈ V_strip := Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (y0_y1_bounds x).1)
      have hp1V : p1.1 ∈ V_strip := Or.inr (lt_trans (y0_y1_bounds x).2.2.2 (by norm_num : (4 / 5 : ℝ) < 1))
      rw [Φ_X_eq_ΦB_of_VP p0 (Or.inl hp0V), Φ_X_eq_ΦB_of_VP p1 (Or.inl hp1V)] at h
      dsimp only [p0, p1] at h
      rw [ΦB_at_zero, ΦB_at_one] at h
      exact h
    cases hz0 : z 0
    · let x : Cant := fun n => z (n + 1)
      have h1 : consCant false x = z := by ext n; cases n with | zero => simp [consCant, hz0] | succ m => rfl
      have h2 : consCant true (bhU x) = bhU z := by
        ext n; cases n with | zero => simp [consCant, bhU, hz0] | succ m => simp [consCant, bhU, x]
      rw [← h2, ← h1]; exact (h01 x).symm
    · let x : Cant := fun n => !(z (n + 1))
      have h1 : consCant true (bhU x) = z := by
        ext n; cases n with | zero => simp [consCant, hz0] | succ m => simp [consCant, bhU, x]
      have h2 : consCant false x = bhU z := by
        ext n; cases n with | zero => simp [consCant, bhU, hz0] | succ m => simp [consCant, bhU, x]
      rw [← h2, ← h1]; exact h01 x
  -- bhL-invariance of K from lower strips
  have hK_bhL : ∀ z : Cant, bhL z ∈ K ↔ z ∈ K := by
    intro z
    by_cases hallf : ∀ n : ℕ, z n = false
    · have heq : bhL z = z := by
        ext n; unfold bhL; split_ifs with h
        · obtain ⟨i, _, hi⟩ := h; rw [hallf i] at hi; simp at hi
        · rfl
      rw [heq]
    · push Not at hallf
      let k := Nat.find hallf
      have hk_true : z k = true := by
        have hsp : z k ≠ false := Nat.find_spec hallf
        cases h : z k
        · exact (hsp h).elim
        · rfl
      have hk_lt : ∀ i < k, z i = false := fun i hi => not_not.mp (Nat.find_min hallf hi)
      have hlow_k : ∀ x : Cant, lowerCantL k x ∈ K ↔ lowerCantR k x ∈ K := by
        intro x
        have h := (hlow k).1 x
        rwa [ψLow_at_zero, ψLow_at_one] at h
      cases hz1 : z (k + 1)
      · let x : Cant := fun n => z (n + (k + 2))
        have h1 : lowerCantL k x = z := by
          ext n; unfold lowerCantL
          split_ifs with ha hb hc
          · exact (hk_lt n ha).symm
          · subst hb; exact hk_true.symm
          · subst hc; exact hz1.symm
          · dsimp only [x]; congr 1; omega
        have h2 : lowerCantR k x = bhL z := by rw [← h1, bhL_lowerCantL]
        rw [← h2, ← h1]; exact (hlow_k x).symm
      · let x : Cant := fun n => !(z (n + (k + 2)))
        have h1 : lowerCantR k x = z := by
          ext n; unfold lowerCantR
          split_ifs with ha hb hc
          · exact (hk_lt n ha).symm
          · subst hb; exact hk_true.symm
          · subst hc; exact hz1.symm
          · dsimp only [x]; simp only [Bool.not_not]; congr 1; omega
        have h2 : lowerCantL k x = bhL z := by
          have hb : bhL (bhL (lowerCantL k x)) = lowerCantL k x := by
            ext n; unfold bhL
            have hsame : (∃ i < n, bhL (lowerCantL k x) i = true) ↔ (∃ i < n, lowerCantL k x i = true) := by
              rw [bhL_lowerCantL]
              constructor
              · rintro ⟨i, hi, hti⟩
                by_cases hik : i < k
                · simp [lowerCantR, hik] at hti
                · exact ⟨k, by omega, by simp [lowerCantL]⟩
              · rintro ⟨i, hi, hti⟩
                by_cases hik : i < k
                · simp [lowerCantL, hik] at hti
                · exact ⟨k, by omega, by simp [lowerCantR]⟩
            split_ifs with ha hb hb
            · exact Bool.not_not _
            · exact (hb (hsame.mp ha)).elim
            · exact (ha (hsame.mpr hb)).elim
            · rfl
          rw [← h1, ← bhL_lowerCantL, hb]
        rw [← h2, ← h1]; exact hlow_k x
  -- Hence K = ∅ or K = Set.univ!
  rcases clopen_bhU_bhL_invariant hK_cl hK_op hK_bhU hK_bhL with hK_emp | hK_univ
  · -- Show C_plan ∩ U₁ = ∅, contradicting hne₁
    have hno_up : ∀ p : X_strip, Φ_X p ∉ U₁ := by
      refine hup.2 fun x hx => ?_
      let p0 : X_strip := ⟨(x, ⟨0, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩
      have hp0V : p0.1 ∈ V_strip := Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (y0_y1_bounds x).1)
      change Φ_X p0 ∈ U₁ at hx
      rw [Φ_X_eq_ΦB_of_VP p0 (Or.inl hp0V)] at hx
      dsimp only [p0] at hx
      rw [ΦB_at_zero] at hx
      have : consCant false x ∈ K := hx
      rw [hK_emp] at this; exact this
    have hno_low : ∀ k : ℕ, ∀ p : X_strip, ψLow k p.1 ∉ U₁ := fun k => (hlow k).2 fun x hx => by
      rw [ψLow_at_zero] at hx
      have : lowerCantL k x ∈ K := hx
      rw [hK_emp] at this; exact this
    have hno_zero : (0 : ℂ) ∉ U₁ := by
      intro h0
      have h0c : cEmb (fun _ => false) = 0 := (tsum_congr fun n => by simp).trans tsum_zero
      have : (fun _ => false) ∈ K := by change ((cEmb (fun _ => false) : ℝ) : ℂ) ∈ U₁; rw [h0c]; simpa using h0
      rw [hK_emp] at this; exact this
    obtain ⟨w, hwC, hwU₁⟩ := hne₁
    rcases hwC with ((((⟨p, ⟨hpX, hpU⟩, rfl⟩ | ⟨p, ⟨hpX, hpV⟩, rfl⟩) | ⟨p, hpS, rfl⟩) | rfl) | hU)
    · exact hno_up ⟨p, hpX⟩ (by simpa [Φ_X, hpU] using hwU₁)
    · exact hno_up ⟨p, hpX⟩ (by rwa [Φ_X_eq_ΦB_of_VP ⟨p, hpX⟩ (Or.inl hpV)])
    · have hpX : p ∈ X_strip := by rcases hpS with h | h; exact patchS_sub_X_core (Sum.inl 0) h; exact patchS_sub_X_core (Sum.inl 1) h
      have hpP : p ∈ P01_strip := by rcases hpS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
      exact hno_up ⟨p, hpX⟩ (by simpa [Φ_X, hpP] using hwU₁)
    · exact hno_zero hwU₁
    · obtain ⟨k, p, hpX, rfl⟩ := Set.mem_iUnion.mp hU
      exact hno_low k ⟨p, hpX⟩ hwU₁
  · -- Symmetric: K = Set.univ means C_plan ∩ U₂ = ∅, contradicting hne₂!
    have hup2 := pullback_clopen_X_core continuous_Φ_X hU₂ hU₁
      (fun p => (hcov (Φ_X_mem_C_plan p)).symm) (fun p h => hdisj_pt _ (Φ_X_mem_C_plan p) ⟨h.2, h.1⟩)
    have hlow2 : ∀ k : ℕ,
        ((∀ x : Cant, ψLow k (x, ⟨0, by norm_num, by norm_num⟩) ∉ U₂) →
          ∀ p : X_strip, ψLow k p.1 ∉ U₂) := fun k =>
      (pullback_clopen_X_core ((continuous_ψLow k).comp continuous_subtype_val) hU₂ hU₁
        (fun p => (hcov (Or.inr (Set.mem_iUnion.mpr ⟨k, p.1, p.2, rfl⟩))).symm)
        (fun p h => hdisj_pt _ (Or.inr (Set.mem_iUnion.mpr ⟨k, p.1, p.2, rfl⟩)) ⟨h.2, h.1⟩)).2
    have hK_all : ∀ z : Cant, ((cEmb z : ℝ) : ℂ) ∉ U₂ := fun z hz2 => by
      have hz1 : z ∈ K := by rw [hK_univ]; exact Set.mem_univ _
      exact hdisj_pt _ (hbase_mem z) ⟨hz1, hz2⟩
    have hno_up : ∀ p : X_strip, Φ_X p ∉ U₂ := by
      refine hup2.2 fun x hx => ?_
      let p0 : X_strip := ⟨(x, ⟨0, by norm_num, by norm_num⟩), boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩⟩
      have hp0V : p0.1 ∈ V_strip := Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 5) (y0_y1_bounds x).1)
      change Φ_X p0 ∈ U₂ at hx
      rw [Φ_X_eq_ΦB_of_VP p0 (Or.inl hp0V)] at hx
      dsimp only [p0] at hx
      rw [ΦB_at_zero] at hx
      exact hK_all (consCant false x) hx
    have hno_low : ∀ k : ℕ, ∀ p : X_strip, ψLow k p.1 ∉ U₂ := fun k => hlow2 k fun x hx => by
      rw [ψLow_at_zero] at hx; exact hK_all (lowerCantL k x) hx
    have hno_zero : (0 : ℂ) ∉ U₂ := by
      intro h0
      have h0c : cEmb (fun _ => false) = 0 := (tsum_congr fun n => by simp).trans tsum_zero
      exact hK_all (fun _ => false) (by rw [h0c]; simpa using h0)
    obtain ⟨w, hwC, hwU₂⟩ := hne₂
    rcases hwC with ((((⟨p, ⟨hpX, hpU⟩, rfl⟩ | ⟨p, ⟨hpX, hpV⟩, rfl⟩) | ⟨p, hpS, rfl⟩) | rfl) | hU)
    · exact hno_up ⟨p, hpX⟩ (by simpa [Φ_X, hpU] using hwU₂)
    · exact hno_up ⟨p, hpX⟩ (by rwa [Φ_X_eq_ΦB_of_VP ⟨p, hpX⟩ (Or.inl hpV)])
    · have hpX : p ∈ X_strip := by rcases hpS with h | h; exact patchS_sub_X_core (Sum.inl 0) h; exact patchS_sub_X_core (Sum.inl 1) h
      have hpP : p ∈ P01_strip := by rcases hpS with h | h; exact Or.inl (patchS_sub_Dplus _ h); exact Or.inr (patchS_sub_Dplus _ h)
      exact hno_up ⟨p, hpX⟩ (by simpa [Φ_X, hpP] using hwU₂)
    · exact hno_zero hwU₂
    · obtain ⟨k, p, hpX, rfl⟩ := Set.mem_iUnion.mp hU
      exact hno_low k ⟨p, hpX⟩ hwU₂

/-! ### Nonempty complements, seam cardinalities, and `¬sus (A ∪ B)` -/

lemma C_diff_A_plan_nonempty : (C_plan \ A_plan).Nonempty := by
  refine ⟨0, Or.inl (Or.inr rfl), ?_⟩
  rintro ⟨p, hpUP, hp0⟩
  have hpos := ΦA_im_pos hpUP
  rw [hp0] at hpos; simp at hpos

lemma C_diff_B_plan_nonempty : (C_plan \ B_plan).Nonempty := by
  obtain ⟨r, hrX, _, _, hrIoo⟩ :=
    dense_X_core_inf_in_strip alt 0 (2 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
  let p : Strip := (r.1, ⟨r.2, (X_core_sub_strip hrX).2⟩)
  have hb := y0_y1_bounds r.1
  have hpU : p ∈ U_strip := ⟨lt_trans hb.2.1 hrIoo.1, lt_trans hrIoo.2 hb.2.2.1⟩
  refine ⟨ΦA p, Or.inl (Or.inl (Or.inl (Or.inl ⟨p, ⟨hrX, hpU⟩, rfl⟩))), ?_⟩
  intro hpB
  have hmem : ΦA p ∈ A_plan ∩ B_plan := ⟨⟨p, Or.inl hpU, rfl⟩, hpB⟩
  rw [A_inter_B_plan_eq] at hmem
  obtain ⟨q, hqJ, hqp⟩ := hmem
  have hpeq := ΦA_injective hqp
  subst hpeq
  have hpP : p ∈ P01_strip := by
    rcases hqJ with (h | h) | (h | h)
    · exact Or.inl (patchD_sub_Dplus _ h)
    · exact Or.inl (patchS_sub_Dplus _ h)
    · exact Or.inr (patchD_sub_Dplus _ h)
    · exact Or.inr (patchS_sub_Dplus _ h)
  exact ((Set.ext_iff.mp U_union_V_strip p).mp (Or.inl hpU)) hpP

lemma C_inter_J_plan_eq : C_plan ∩ (A_plan ∩ B_plan) = ΦA '' S01_strip := by
  rw [A_inter_B_plan_eq]
  ext z
  constructor
  · rintro ⟨hzC, ⟨p, hpJ, rfl⟩⟩
    have hpP : p ∈ P01_strip := by
      rcases hpJ with (h | h) | (h | h)
      · exact Or.inl (patchD_sub_Dplus _ h)
      · exact Or.inl (patchS_sub_Dplus _ h)
      · exact Or.inr (patchD_sub_Dplus _ h)
      · exact Or.inr (patchS_sub_Dplus _ h)
    have hpX : p ∈ X_strip := by
      rcases hzC with ((((⟨q, ⟨hqX, _⟩, hq⟩ | ⟨q, ⟨hqX, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
      · exact ΦA_injective hq ▸ hqX
      · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inr hpP) (Or.inl hqV)).mp hq.symm
        exact hqX
      · have hqX : q ∈ X_strip := by rcases hqS with h | h; exact patchS_sub_X_core (Sum.inl 0) h; exact patchS_sub_X_core (Sum.inl 1) h
        exact ΦA_injective hq ▸ hqX
      · exfalso; rw [Set.mem_singleton_iff] at h0; have hpos := ΦA_im_pos (Or.inr hpP); rw [h0] at hpos; simp at hpos
      · exfalso; obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
        linarith [ΦA_im_pos (Or.inr hpP), ψLow_im_nonpos k q, congrArg Complex.im hq]
    refine ⟨p, ?_, rfl⟩
    rcases hpJ with (hD | hS) | (hD | hS)
    · exact (Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inl 0)) hD hpX).elim
    · exact Or.inl hS
    · exact (Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inl 1)) hD hpX).elim
    · exact Or.inr hS
  · rintro ⟨p, hpS, rfl⟩
    exact ⟨Or.inl (Or.inl (Or.inr ⟨p, hpS, rfl⟩)),
      ⟨p, by rcases hpS with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h), rfl⟩⟩

lemma C_inter_J_plan_countable : (C_plan ∩ (A_plan ∩ B_plan)).Countable := by
  rw [C_inter_J_plan_eq]
  have hS01_cnt : S01_strip.Countable := by
    have h0 : (patchS P₀).Countable := by
      have heq : patchS P₀ = (fun p : Cant × ℝ => (p.1, patchScale P₀ p.2)) '' S_base := by
        ext ⟨x, y⟩
        have hdrop : patchDrop P₀ x = x := by ext n; simp [patchDrop, P₀]
        constructor
        · rintro ⟨_, hS⟩
          exact ⟨(x, patchUnscale P₀ y), by simpa [patchMap, hdrop] using hS, Prod.ext rfl (patchScale_unscale P₀ y)⟩
        · rintro ⟨⟨x', y'⟩, hS, hxy⟩
          have hx : x' = x := congrArg Prod.fst hxy
          have hy : patchScale P₀ y' = y := congrArg Prod.snd hxy
          subst hx; subst hy
          exact ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, patchUnscale_scale, hdrop] using hS⟩
      rw [heq]; exact countable_S_base.image _
    have h1 : (patchS P₁).Countable := by
      have heq : patchS P₁ = (fun p : Cant × ℝ => (p.1, patchScale P₁ p.2)) '' S_base := by
        ext ⟨x, y⟩
        have hdrop : patchDrop P₁ x = x := by ext n; simp [patchDrop, P₁]
        constructor
        · rintro ⟨_, hS⟩
          exact ⟨(x, patchUnscale P₁ y), by simpa [patchMap, hdrop] using hS, Prod.ext rfl (patchScale_unscale P₁ y)⟩
        · rintro ⟨⟨x', y'⟩, hS, hxy⟩
          have hx : x' = x := congrArg Prod.fst hxy
          have hy : patchScale P₁ y' = y := congrArg Prod.snd hxy
          subst hx; subst hy
          exact ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, patchUnscale_scale, hdrop] using hS⟩
      rw [heq]; exact countable_S_base.image _
    exact (h0.union h1).preimage stripVal_injective
  exact hS01_cnt.image ΦA

lemma C_inter_J_plan_infinite : (C_plan ∩ (A_plan ∩ B_plan)).Infinite := by
  rw [C_inter_J_plan_eq]
  have hmk : ∀ (x : Cant) (hx : isFin x), (x, patchScale P₀ (hVal x)) ∈ patchS P₀ := fun x hx => by
    have hdrop : patchDrop P₀ x = x := by ext n; simp [patchDrop, P₀]
    refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
    simpa [patchMap, patchUnscale_scale, hdrop] using (show (x, hVal x) ∈ S_base from ⟨hx, rfl⟩)
  let f : { x : Cant // isFin x } → ℂ := fun ⟨x, hx⟩ =>
    let y := patchScale P₀ (hVal x)
    ΦA (x, ⟨y, (X_core_sub_strip (patchS_sub_X_core (Sum.inl 0) (hmk x hx))).2⟩)
  have hf_inj : Function.Injective f := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
    Subtype.ext (congrArg Prod.fst (ΦA_injective h))
  have hf_sub : Set.range f ⊆ ΦA '' S01_strip := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact ⟨(x, ⟨patchScale P₀ (hVal x), (X_core_sub_strip (patchS_sub_X_core (Sum.inl 0) (hmk x hx))).2⟩),
      Or.inl (hmk x hx), rfl⟩
  have : Infinite { x : Cant // isFin x } := infinite_isFin.to_subtype
  exact (Set.infinite_range_of_injective hf_inj).mono hf_sub

lemma not_countable_J_plan : ¬ (A_plan ∩ B_plan).Countable := by
  rw [A_inter_B_plan_eq]
  intro hc
  have hmk : ∀ (x : Cant) (hx : isInf x), (x, patchScale P₀ (hVal x)) ∈ patchD P₀ := fun x hx => by
    have hdrop : patchDrop P₀ x = x := by ext n; simp [patchDrop, P₀]
    refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
    simpa [patchMap, patchUnscale_scale, hdrop] using (show (x, hVal x) ∈ D_base from Or.inl ⟨hx, rfl⟩)
  let f : { x : Cant // isInf x } → ℂ := fun ⟨x, hx⟩ =>
    let y := patchScale P₀ (hVal x)
    have hb := (patchDplus_sub_box P₀ (patchD_sub_Dplus P₀ (hmk x hx))).2
    ΦA (x, ⟨y, le_of_lt (lt_trans P₀.hlo hb.1), le_of_lt (lt_trans hb.2 P₀.hhi)⟩)
  have hf_inj : Function.Injective f := fun ⟨x₁, _⟩ ⟨x₂, _⟩ h =>
    Subtype.ext (congrArg Prod.fst (ΦA_injective h))
  have hf_sub : Set.range f ⊆ ΦA '' J01_strip := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hb := (patchDplus_sub_box P₀ (patchD_sub_Dplus P₀ (hmk x hx))).2
    exact ⟨(x, ⟨patchScale P₀ (hVal x), le_of_lt (lt_trans P₀.hlo hb.1), le_of_lt (lt_trans hb.2 P₀.hhi)⟩),
      Or.inl (Or.inl (hmk x hx)), rfl⟩
  have hcnt : ({ x : Cant | isInf x }).Countable := by
    have h1 : (Set.univ : Set { x : Cant // isInf x }).Countable := by
      have h := (hc.mono hf_sub).preimage hf_inj
      rwa [Set.preimage_range] at h
    have heq : { x : Cant | isInf x } = Subtype.val '' (Set.univ : Set { x : Cant // isInf x }) := by ext x; simp
    rw [heq]; exact h1.image _
  exact not_countable_isInf hcnt

lemma not_sus_AB_plan :
    ¬ (∀ S : Set (Set ℂ),
        (∀ K ∈ S, K ⊆ A_plan ∪ B_plan ∧ IsCompact K ∧ IsConnected K ∧ ¬ K.Subsingleton) →
        (∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → Disjoint K₁ K₂) → S.Countable) := by
  intro hsus
  let seg : { x : Cant // isInf x } → Set ℂ := fun ⟨x, _⟩ =>
    ΦA '' { p : Strip | p.1 = x ∧ p.2.1 ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) }
  have hseg_sub : ∀ u, seg u ⊆ A_plan ∪ B_plan := by
    rintro ⟨x, _⟩ _ ⟨p, ⟨rfl, hy⟩, rfl⟩
    have hb := y0_y1_bounds p.1
    exact Or.inl ⟨p, Or.inl ⟨lt_of_lt_of_le hb.2.1 hy.1, lt_of_le_of_lt hy.2 hb.2.2.1⟩, rfl⟩
  have hseg_comp : ∀ u, IsCompact (seg u) := by
    rintro ⟨x, _⟩
    have hdom_cl : IsClosed { p : Strip | p.1 = x ∧ p.2.1 ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) } :=
      (isClosed_singleton.preimage continuous_fst).inter
        (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd))
    have hdom_sub : { p : Strip | p.1 = x ∧ p.2.1 ∈ Set.Icc (2 / 5 : ℝ) (3 / 5) } ⊆ U_strip ∪ P01_strip := by
      rintro p ⟨rfl, hy⟩
      have hb := y0_y1_bounds p.1
      exact Or.inl ⟨lt_of_lt_of_le hb.2.1 hy.1, lt_of_le_of_lt hy.2 hb.2.2.1⟩
    exact hdom_cl.isCompact.image_of_continuousOn (continuousOn_ΦA.mono hdom_sub)
  have hseg_conn : ∀ u, IsConnected (seg u) := by
    rintro ⟨x, hx⟩
    let g : Set.Icc (2 / 5 : ℝ) (3 / 5) → Strip := fun t =>
      (x, ⟨t.1, by linarith [t.2.1], by linarith [t.2.2]⟩)
    have hg_cont : Continuous g :=
      continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
    have heq : seg ⟨x, hx⟩ = (ΦA ∘ g) '' Set.univ := by
      ext z; simp only [seg, Set.mem_image, Set.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨p, ⟨rfl, hp⟩, rfl⟩; exact ⟨⟨p.2.1, hp⟩, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨g t, ⟨rfl, t.2⟩, rfl⟩
    rw [heq]
    have hcomp_cont : Continuous (ΦA ∘ g) := continuousOn_ΦA.comp_continuous hg_cont fun t => by
      have hb := y0_y1_bounds x
      exact Or.inl ⟨lt_of_lt_of_le hb.2.1 t.2.1, lt_of_le_of_lt t.2.2 hb.2.2.1⟩
    have hIcc_conn : IsConnected (Set.Icc (2 / 5 : ℝ) (3 / 5)) := isConnected_Icc (by norm_num)
    have : ConnectedSpace (Set.Icc (2 / 5 : ℝ) (3 / 5)) := isConnected_iff_connectedSpace.mp hIcc_conn
    exact isConnected_univ.image (ΦA ∘ g) hcomp_cont.continuousOn
  have hseg_nsub : ∀ u, ¬ (seg u).Subsingleton := by
    rintro ⟨x, hx⟩ hsub
    let p1 : Strip := (x, ⟨2 / 5, by norm_num, by norm_num⟩)
    let p2 : Strip := (x, ⟨3 / 5, by norm_num, by norm_num⟩)
    have h1 : ΦA p1 ∈ seg ⟨x, hx⟩ := ⟨p1, ⟨rfl, le_rfl, by norm_num⟩, rfl⟩
    have h2 : ΦA p2 ∈ seg ⟨x, hx⟩ := ⟨p2, ⟨rfl, by norm_num, le_rfl⟩, rfl⟩
    have hp := ΦA_injective (hsub h1 h2)
    have : (2 / 5 : ℝ) = 3 / 5 := congrArg (fun q : Strip => q.2.1) hp
    norm_num at this
  have hseg_disj : ∀ u₁ u₂, u₁ ≠ u₂ → Disjoint (seg u₁) (seg u₂) := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hne
    refine Set.disjoint_left.mpr fun z ⟨p₁, ⟨hp₁, _⟩, h1⟩ ⟨p₂, ⟨hp₂, _⟩, h2⟩ => ?_
    have hpeq := ΦA_injective (h1.trans h2.symm)
    exact hne (Subtype.ext (hp₁.symm.trans ((congrArg Prod.fst hpeq).trans hp₂)))
  have hseg_inj : Function.Injective seg := by
    intro u₁ u₂ heq
    by_contra hne
    have hne1 := (hseg_conn u₁).nonempty
    exact Set.disjoint_left.mp (hseg_disj u₁ u₂ hne) hne1.choose_spec (heq ▸ hne1.choose_spec)
  have hcnt_range : (Set.range seg).Countable := by
    refine hsus (Set.range seg) ?_ ?_
    · rintro _ ⟨u, rfl⟩; exact ⟨hseg_sub u, hseg_comp u, hseg_conn u, hseg_nsub u⟩
    · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne
      exact hseg_disj u₁ u₂ (fun h => hne (congrArg seg h))
  have hcnt_inf : ({ x : Cant | isInf x }).Countable := by
    have h1 : (Set.univ : Set { x : Cant // isInf x }).Countable := by
      have h := hcnt_range.preimage hseg_inj
      rwa [Set.preimage_range] at h
    have heq : { x : Cant | isInf x } = Subtype.val '' (Set.univ : Set { x : Cant // isInf x }) := by ext x; simp
    rw [heq]; exact h1.image _
  exact not_countable_isInf hcnt_inf

/-! ### Total disconnectedness of `(C ∩ A) ∪ J` and `(C ∩ B) ∪ J` in `ℂ` -/

lemma isTotallyDisconnected_CA_J_plan :
    IsTotallyDisconnected ((C_plan ∩ A_plan) ∪ (A_plan ∩ B_plan)) := by
  have hsub_img : (C_plan ∩ A_plan) ∪ (A_plan ∩ B_plan) ⊆
      ΦA '' ((X_strip ∩ U_strip) ∪ J01_strip) := by
    rintro z (⟨hzC, ⟨p, hpUP, rfl⟩⟩ | hzJ)
    · rcases hpUP with hpU | hpP
      · have hpX : p ∈ X_strip := by
          rcases hzC with ((((⟨q, ⟨hqX, _⟩, hq⟩ | ⟨q, ⟨hqX, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
          · exact ΦA_injective hq ▸ hqX
          · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inl hpU) (Or.inl hqV)).mp hq.symm; exact hqX
          · have hqX : q ∈ X_strip := by rcases hqS with h | h; exact patchS_sub_X_core (Sum.inl 0) h; exact patchS_sub_X_core (Sum.inl 1) h
            exact ΦA_injective hq ▸ hqX
          · exfalso; rw [Set.mem_singleton_iff] at h0; have hpos := ΦA_im_pos (Or.inl hpU); rw [h0] at hpos; simp at hpos
          · exfalso; obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
            linarith [ΦA_im_pos (Or.inl hpU), ψLow_im_nonpos k q, congrArg Complex.im hq]
        exact ⟨p, Or.inl ⟨hpX, hpU⟩, rfl⟩
      · have hpS : p ∈ S01_strip := by
          have hpX : p ∈ X_strip := by
            rcases hzC with ((((⟨q, ⟨hqX, _⟩, hq⟩ | ⟨q, ⟨hqX, hqV⟩, hq⟩) | ⟨q, hqS, hq⟩) | h0) | hU)
            · exact ΦA_injective hq ▸ hqX
            · obtain ⟨rfl, _⟩ := (ΦA_eq_ΦB_iff (Or.inr hpP) (Or.inl hqV)).mp hq.symm; exact hqX
            · have hqX : q ∈ X_strip := by rcases hqS with h | h; exact patchS_sub_X_core (Sum.inl 0) h; exact patchS_sub_X_core (Sum.inl 1) h
              exact ΦA_injective hq ▸ hqX
            · exfalso; rw [Set.mem_singleton_iff] at h0; have hpos := ΦA_im_pos (Or.inr hpP); rw [h0] at hpos; simp at hpos
            · exfalso; obtain ⟨k, q, _, hq⟩ := Set.mem_iUnion.mp hU
              linarith [ΦA_im_pos (Or.inr hpP), ψLow_im_nonpos k q, congrArg Complex.im hq]
          rcases hpP with h0 | h1
          · left; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, h⟩)
          · right; by_contra h; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, h⟩)
        exact ⟨p, Or.inr (by rcases hpS with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h)), rfl⟩
    · rw [A_inter_B_plan_eq] at hzJ
      obtain ⟨p, hpJ, rfl⟩ := hzJ
      exact ⟨p, Or.inr hpJ, rfl⟩
  have hcomp_dom : IsCompact (U_strip ∪ P01_strip) := isClosed_U_union_P01.isCompact
  have : CompactSpace (U_strip ∪ P01_strip : Set Strip) := isCompact_iff_compactSpace.mp hcomp_dom
  let gA : (U_strip ∪ P01_strip : Set Strip) → ℂ := fun p => ΦA p.1
  have hgA_cont : Continuous gA := continuousOn_iff_continuous_domRestrict.mp continuousOn_ΦA
  have hgA_inj : Function.Injective gA := fun a b h => Subtype.ext (ΦA_injective h)
  have hgA_emb := hgA_cont.isClosedEmbedding hgA_inj
  intro s hs hpre z₁ hz₁ z₂ hz₂
  have hs_range : s ⊆ Set.range gA := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := hsub_img (hs hz)
    have hpUP : p ∈ U_strip ∪ P01_strip := by
      rcases hp with ⟨_, hU⟩ | hpJ
      · exact Or.inl hU
      · right; rcases hpJ with (h | h) | (h | h)
        · exact Or.inl (patchD_sub_Dplus _ h)
        · exact Or.inl (patchS_sub_Dplus _ h)
        · exact Or.inr (patchD_sub_Dplus _ h)
        · exact Or.inr (patchS_sub_Dplus _ h)
    exact ⟨⟨p, hpUP⟩, rfl⟩
  let s' : Set (U_strip ∪ P01_strip : Set Strip) := gA ⁻¹' s
  have hs'_pre : IsPreconnected s' := by
    have heq : gA '' s' = s := Set.image_preimage_eq_iff.mpr hs_range
    exact (hgA_emb.isEmbedding.isInducing.isPreconnected_image).mp (heq.symm ▸ hpre)
  let s_val : Set (Cant × ℝ) := (fun p : (U_strip ∪ P01_strip : Set Strip) => stripVal p.1) '' s'
  have hs_val_pre : IsPreconnected s_val :=
    hs'_pre.image _ (continuous_stripVal.comp continuous_subtype_val).continuousOn
  have hs_val_sub : s_val ⊆ X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ := by
    rintro _ ⟨⟨p, hpUP⟩, hp_s, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hsub_img (hs hp_s)
    have : q = p := ΦA_injective hqp
    subst this
    rcases hq with ⟨hqX, _⟩ | (hJ0 | hJ1)
    · exact Or.inl (Or.inl (Or.inl hqX))
    · exact Or.inl (Or.inr hJ0)
    · exact Or.inr hJ1
  have hsub := isTotallyDisconnected_X_core_union_J01 _ hs_val_sub hs_val_pre
  obtain ⟨u₁, hu₁⟩ := hs_range hz₁
  obtain ⟨u₂, hu₂⟩ := hs_range hz₂
  have hval_eq : stripVal u₁.1 = stripVal u₂.1 :=
    hsub ⟨u₁, by change gA u₁ ∈ s; rwa [hu₁], rfl⟩ ⟨u₂, by change gA u₂ ∈ s; rwa [hu₂], rfl⟩
  rw [← hu₁, ← hu₂]
  exact congrArg ΦA (stripVal_injective hval_eq)


end

end BrownianBuriedPointsThinSeam
