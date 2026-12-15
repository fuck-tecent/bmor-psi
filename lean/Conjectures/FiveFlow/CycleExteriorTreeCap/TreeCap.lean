import Conjectures.FiveFlow.CycleExteriorTreeCap.ShortestCycle

namespace Conjectures.FiveFlow.CycleExteriorTreeCapProof

private lemma next_prev_iff (k : ℕ) (hk : 2 ≤ k) (i0 j : Fin k) :
    Prev' k j = i0 ↔ j = ⟨(i0.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  constructor
  · intro h
    apply Fin.ext
    have hj := congrArg Fin.val h
    dsimp only [Prev'] at hj
    by_cases hj0 : j.1 = 0
    · rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)] at hj
      dsimp only; rw [← hj, hj0, show k - 1 + 1 = k by omega, Nat.mod_self]
    · rw [show j.1 + k - 1 = (j.1 - 1) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hj
      dsimp only; rw [← hj, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.isLt]
  · intro h
    subst h
    apply Fin.ext
    dsimp only [Prev']
    by_cases hi : i0.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hi, show i0.1 + 1 + k - 1 = i0.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
    · have hik : i0.1 + 1 = k := by omega
      rw [hik, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma prev_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : Prev' k i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [Prev'] at hv
  by_cases hi0 : i.1 = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma prev_dist_one {k : ℕ} (hk : 2 ≤ k) {i0 i1 : Fin k} (hp : Prev' k i1 = i0) :
    min ((i1.val + k - i0.val) % k) ((i0.val + k - i1.val) % k) ≤ 1 := by
  refine min_le_of_left_le ?_
  have hpv := congrArg Fin.val hp
  dsimp only [Prev'] at hpv
  by_cases hi1 : i1.1 = 0
  · rw [hi1, zero_add, Nat.mod_eq_of_lt (by omega)] at hpv
    rw [hi1, ← hpv, show 0 + k - (k - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show i1.1 + k - 1 = (i1.1 - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hpv
    rw [← hpv, show i1.1 + k - (i1.1 - 1) = 1 + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

private lemma path_const_of_sum_zero (r : ℕ) (S : Finset (Fin r))
    (h0 : (∑ j : Fin (r - 1),
      if ¬ (⟨j.1, by omega⟩ ∈ S ↔ ⟨j.1 + 1, by omega⟩ ∈ S) then (1 : ℕ) else 0) = 0) :
    ∀ x y : Fin r, x ∈ S ↔ y ∈ S := by
  have hadj : ∀ j : Fin (r - 1), (⟨j.1, by omega⟩ : Fin r) ∈ S ↔ (⟨j.1 + 1, by omega⟩ : Fin r) ∈ S := by
    intro j
    by_contra hc
    have hge : 1 ≤ ∑ j' : Fin (r - 1),
        if ¬ (⟨j'.1, by omega⟩ ∈ S ↔ ⟨j'.1 + 1, by omega⟩ ∈ S) then (1 : ℕ) else 0 := by
      calc 1 = if ¬ (⟨j.1, by omega⟩ ∈ S ↔ ⟨j.1 + 1, by omega⟩ ∈ S) then (1 : ℕ) else 0 := by
              rw [if_pos hc]
        _ ≤ _ := Finset.single_le_sum
            (f := fun j' : Fin (r - 1) =>
              if ¬ (⟨j'.1, by omega⟩ ∈ S ↔ ⟨j'.1 + 1, by omega⟩ ∈ S) then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hall : ∀ (i : ℕ) (hi : i < r), (⟨i, hi⟩ : Fin r) ∈ S ↔ (⟨0, by omega⟩ : Fin r) ∈ S := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      exact (hadj ⟨i, by omega⟩).symm.trans (ih (by omega))
  intro x y
  exact (hall x.1 x.isLt).trans (hall y.1 y.isLt).symm

private lemma path_split_of_sum_one (r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin r))
    (h1 : (∑ j : Fin (r - 1),
      if ¬ (⟨j.1, by omega⟩ ∈ S ↔ ⟨j.1 + 1, by omega⟩ ∈ S) then (1 : ℕ) else 0) = 1) :
    ∃ j0 : Fin (r - 1),
      (∀ w : Fin r, w.1 ≤ j0.1 → (w ∈ S ↔ (⟨0, hr⟩ : Fin r) ∈ S)) ∧
      (∀ w : Fin r, j0.1 < w.1 → (w ∈ S ↔ (⟨r - 1, by omega⟩ : Fin r) ∈ S)) ∧
      ¬ ((⟨0, hr⟩ : Fin r) ∈ S ↔ (⟨r - 1, by omega⟩ : Fin r) ∈ S) := by
  let B := Finset.univ.filter (fun j : Fin (r - 1) =>
    ¬ (⟨j.1, by omega⟩ ∈ S ↔ ⟨j.1 + 1, by omega⟩ ∈ S))
  have hB_card : B.card = 1 := by
    simpa [B, Finset.card_filter] using h1
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hB_card
  have hj0_mem : j0 ∈ B := by rw [hj0]; exact Finset.mem_singleton_self j0
  have hj0_cross : ¬ ((⟨j0.1, by omega⟩ : Fin r) ∈ S ↔ (⟨j0.1 + 1, by omega⟩ : Fin r) ∈ S) :=
    (Finset.mem_filter.mp hj0_mem).2
  have hother : ∀ j : Fin (r - 1), j ≠ j0 →
      ((⟨j.1, by omega⟩ : Fin r) ∈ S ↔ (⟨j.1 + 1, by omega⟩ : Fin r) ∈ S) := by
    intro j hjne
    by_contra hc
    have hm : j ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    rw [hj0, Finset.mem_singleton] at hm
    exact hjne hm
  have hlo : ∀ (i : ℕ) (hi : i < r), i ≤ j0.1 →
      ((⟨i, hi⟩ : Fin r) ∈ S ↔ (⟨0, hr⟩ : Fin r) ∈ S) := by
    intro i
    induction i with
    | zero => intro _ _; rfl
    | succ i ih =>
      intro hi hle
      have hne : (⟨i, by omega⟩ : Fin (r - 1)) ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact (hother ⟨i, by omega⟩ hne).symm.trans (ih (by omega) (by omega))
  have hhi_aux : ∀ (d : ℕ) (i : ℕ) (hi : i < r), r - 1 - i = d → j0.1 < i →
      ((⟨i, hi⟩ : Fin r) ∈ S ↔ (⟨r - 1, by omega⟩ : Fin r) ∈ S) := by
    intro d
    induction d with
    | zero =>
      intro i hi hd _
      have heq : i = r - 1 := by omega
      subst heq; rfl
    | succ d ih =>
      intro i hi hd hgt
      have hilt : i < r - 1 := by omega
      have hne : (⟨i, hilt⟩ : Fin (r - 1)) ≠ j0 := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      exact (hother ⟨i, hilt⟩ hne).trans (ih (i + 1) (by omega) (by omega) (by omega))
  have h0_j0 : (⟨j0.1, by omega⟩ : Fin r) ∈ S ↔ (⟨0, hr⟩ : Fin r) ∈ S := hlo j0.1 (by omega) le_rfl
  have hj01_last : (⟨j0.1 + 1, by omega⟩ : Fin r) ∈ S ↔ (⟨r - 1, by omega⟩ : Fin r) ∈ S :=
    hhi_aux (r - 1 - (j0.1 + 1)) (j0.1 + 1) (by omega) rfl (Nat.lt_succ_self _)
  refine ⟨j0, fun w hw => hlo w.1 w.isLt hw,
    fun w hw => hhi_aux (r - 1 - w.1) w.1 w.isLt rfl hw, fun hiff => ?_⟩
  exact hj0_cross (h0_j0.trans (hiff.trans hj01_last.symm))

private lemma splice_cycle_ext {n m k : ℕ} (t h : Fin m → Fin n)
    (hk5 : 5 ≤ k) (hnf : ¬ Full' t h)
    (S : Finset (Fin n)) (Eg : Finset (Fin m))
    (cycV : Fin k ≃ ↥S) (cycE : Fin k ≃ ↥Eg)
    (cutE : Fin k ≃ ↥(Cut' t h S)) (attT : Fin k → ↥(Finset.univ \ S))
    (hEint_eq : Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) = Eg)
    (hcyc_adj : ∀ i : Fin k,
      (t (cycE i).1 = (cycV (Prev' k i)).1 ∧ h (cycE i).1 = (cycV i).1) ∨
      (t (cycE i).1 = (cycV i).1 ∧ h (cycE i).1 = (cycV (Prev' k i)).1))
    (hcut_adj : ∀ i : Fin k,
      (t (cutE i).1 = (cycV i).1 ∧ h (cutE i).1 = (attT i).1) ∨
      (t (cutE i).1 = (attT i).1 ∧ h (cutE i).1 = (cycV i).1))
    (eV_T : ↥(Finset.univ \ S) ≃ Fin (Finset.univ \ S).card)
    (ET : Finset (Fin m))
    (hET_def : ET = Finset.univ.filter (fun e : Fin m => t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S))
    (eE_T : ↥ET ≃ Fin ET.card)
    (tL hL : Fin ET.card → Fin (Finset.univ \ S).card)
    (htL : ∀ eL : Fin ET.card,
      tL eL = eV_T ⟨t (eE_T.symm eL).1, by
        have hm : (eE_T.symm eL).1 ∈ Finset.univ.filter (fun e : Fin m => t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S) := by
          rw [← hET_def]; exact (eE_T.symm eL).2
        exact (Finset.mem_filter.mp hm).2.1⟩)
    (hhL : ∀ eL : Fin ET.card,
      hL eL = eV_T ⟨h (eE_T.symm eL).1, by
        have hm : (eE_T.symm eL).1 ∈ Finset.univ.filter (fun e : Fin m => t e ∈ Finset.univ \ S ∧ h e ∈ Finset.univ \ S) := by
          rw [← hET_def]; exact (eE_T.symm eL).2
        exact (Finset.mem_filter.mp hm).2.2⟩)
    (att : Fin k → Fin (Finset.univ \ S).card) (hatt : ∀ i, att i = eV_T (attT i))
    (a : Fin k → K) (ha_nz : ∀ i, a i ≠ 0) (hce : CycleExt' k a) :
    Npole tL hL att a = 0 := by
  by_contra hne0
  have hpos : 0 < Npole tL hL att a := Nat.pos_of_ne_zero hne0
  unfold Npole at hpos
  obtain ⟨fL, hfL_mem⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfL_mem
  rcases hfL_mem with ⟨hfL_nz, hfL_bal⟩
  rcases hce with ⟨fC, hfC_nz, hfC_eq⟩
  have hEg_int : ∀ e ∈ Eg, t e ∈ S ∧ h e ∈ S := fun e he => by
    have he' : e ∈ Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) := by rw [hEint_eq]; exact he
    exact (Finset.mem_filter.mp he').2
  have hdisj_ET_Cut : Disjoint ET (Cut' t h S) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [hET_def, Finset.mem_filter] at he1; rw [mem_cut'] at he2
    exact he2 ⟨fun h => (Finset.mem_sdiff.mp he1.2.1).2 h |>.elim,
      fun h => (Finset.mem_sdiff.mp he1.2.2).2 h |>.elim⟩
  have hdisj_ET_Eg : Disjoint ET Eg := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [hET_def, Finset.mem_filter] at he1
    exact (Finset.mem_sdiff.mp he1.2.1).2 (hEg_int e he2).1
  have hdisj_Cut_Eg : Disjoint (Cut' t h S) Eg := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have hboth := hEg_int e he2
    exact (mem_cut' t h S e).mp he1 ⟨fun _ => hboth.2, fun _ => hboth.1⟩
  have hunion_univ : ET ∪ Cut' t h S ∪ Eg = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S
    · exact Or.inr (hEint_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, hhS⟩)
    · exact Or.inl (Or.inr ((mem_cut' t h S e).mpr (by tauto)))
    · exact Or.inl (Or.inr ((mem_cut' t h S e).mpr (by tauto)))
    · refine Or.inl (Or.inl ?_); rw [hET_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhS⟩⟩
  let f : Fin m → K := fun e =>
    if heET : e ∈ ET then fL (eE_T ⟨e, heET⟩)
    else if heCut : e ∈ Cut' t h S then
      let i := cutE.symm ⟨e, heCut⟩
      if t e = (cycV i).1 then -a i else a i
    else if heEg : e ∈ Eg then
      let j := cycE.symm ⟨e, heEg⟩
      if t e = (cycV (Prev' k j)).1 then -fC (Prev' k j) else fC (Prev' k j)
    else 1
  apply hnf
  refine ⟨f, fun v => ?_, fun e => ?_⟩
  · unfold BI'
    change (∑ e ∈ (Finset.univ : Finset (Fin m)),
      ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = 0
    rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
      Finset.sum_union hdisj_ET_Cut]
    have hf_Cut : ∀ i : Fin k,
        f (cutE i).1 = if t (cutE i).1 = (cycV i).1 then -a i else a i := fun i => by
      have hnET : (cutE i).1 ∉ ET := Finset.disjoint_right.mp hdisj_ET_Cut (cutE i).2
      dsimp only [f]; rw [dif_neg hnET, dif_pos (cutE i).2]
      have hsym : cutE.symm ⟨(cutE i).1, (cutE i).2⟩ = i := cutE.symm_apply_apply i
      rw [hsym]
    have hf_Eg : ∀ j : Fin k,
        f (cycE j).1 = if t (cycE j).1 = (cycV (Prev' k j)).1 then -fC (Prev' k j) else fC (Prev' k j) := fun j => by
      have hnET : (cycE j).1 ∉ ET := Finset.disjoint_right.mp hdisj_ET_Eg (cycE j).2
      have hnCut : (cycE j).1 ∉ Cut' t h S := Finset.disjoint_right.mp hdisj_Cut_Eg (cycE j).2
      dsimp only [f]; rw [dif_neg hnET, dif_neg hnCut, dif_pos (cycE j).2]
      have hsym : cycE.symm ⟨(cycE j).1, (cycE j).2⟩ = j := cycE.symm_apply_apply j
      rw [hsym]
    by_cases hvS : v ∈ S
    · obtain ⟨i0, hi0⟩ := cycV.surjective ⟨v, hvS⟩
      have hv_eq : v = (cycV i0).1 := (congrArg Subtype.val hi0).symm
      have s1 : (∑ e ∈ ET, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rw [hET_def, Finset.mem_filter] at he
        have htne : t e ≠ v := fun ht => (Finset.mem_sdiff.mp he.2.1).2 (ht ▸ hvS)
        have hhne : h e ≠ v := fun hh => (Finset.mem_sdiff.mp he.2.2).2 (hh ▸ hvS)
        simp [htne, hhne]
      have s2 : (∑ e ∈ Cut' t h S, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = -a i0 := by
        rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
        rw [Finset.sum_eq_single i0]
        · rw [hf_Cut i0, hv_eq]
          rcases hcut_adj i0 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have hne : h (cutE i0).1 ≠ (cycV i0).1 := fun h1 =>
              (Finset.mem_sdiff.mp (attT i0).2).2 (by rw [← hh, h1]; exact (cycV i0).2)
            simp [ht, hne]
          · have hne : t (cutE i0).1 ≠ (cycV i0).1 := fun h1 =>
              (Finset.mem_sdiff.mp (attT i0).2).2 (by rw [← ht, h1]; exact (cycV i0).2)
            simp [hh, hne]
        · intro i _ hne
          have hne_c : (cycV i).1 ≠ v := fun heq => hne (cycV.injective (Subtype.ext (heq.trans hv_eq)))
          rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have hne_a : h (cutE i).1 ≠ v := fun h1 =>
              (Finset.mem_sdiff.mp (attT i).2).2 (hh ▸ h1 ▸ hvS)
            simp [ht ▸ hne_c, hne_a]
          · have hne_a : t (cutE i).1 ≠ v := fun h1 =>
              (Finset.mem_sdiff.mp (attT i).2).2 (ht ▸ h1 ▸ hvS)
            simp [hh ▸ hne_c, hne_a]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      let next_i0 : Fin k := ⟨(i0.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_ne : next_i0 ≠ i0 := fun heq => by
        have hp : Prev' k next_i0 = i0 := (next_prev_iff k (by omega) i0 next_i0).mpr rfl
        rw [heq] at hp
        exact prev_ne_self (by omega) i0 hp
      have s3 : (∑ e ∈ Eg, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) =
          fC (Prev' k i0) - fC i0 := by
        rw [← Finset.sum_coe_sort Eg, ← Equiv.sum_comp cycE]
        have hterm : ∀ j : Fin k,
            ((if t (cycE j).1 = v then f (cycE j).1 else 0) -
              (if h (cycE j).1 = v then f (cycE j).1 else 0)) =
            (if j = i0 then fC (Prev' k i0) else 0) - (if j = next_i0 then fC i0 else 0) := by
          intro j
          rw [hf_Eg j, hv_eq]
          have hvp : (cycV (Prev' k j)).1 ≠ (cycV j).1 := fun heq =>
            prev_ne_self (by omega) j (cycV.injective (Subtype.ext heq))
          have hp_eq : Prev' k j = i0 ↔ j = next_i0 := next_prev_iff k (by omega) i0 j
          have hpi : Prev' k i0 ≠ i0 := prev_ne_self (by omega) i0
          have hin : i0 ≠ next_i0 := Ne.symm hnext_ne
          have hp_next : Prev' k next_i0 = i0 := (next_prev_iff k (by omega) i0 next_i0).mpr rfl
          rcases hcyc_adj j with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · simp only [ht, hh, ↓reduceIte]
            by_cases hj1 : j = i0 <;> by_cases hj2 : j = next_i0
            · exact (hnext_ne (hj2.symm.trans hj1)).elim
            · have hnp : (cycV (Prev' k j)).1 ≠ (cycV i0).1 := fun heq =>
                hj2 (hp_eq.mp (cycV.injective (Subtype.ext heq)))
              simp [hj1, hj2, hnp, hpi, hin]
            · have hp' : Prev' k j = i0 := hp_eq.mpr hj2
              have hn1 : (cycV j).1 ≠ (cycV i0).1 := fun heq => hj1 (cycV.injective (Subtype.ext heq))
              simp [hj1, hj2, hp', hn1, hpi, hin, hp_next, hnext_ne]
            · have hnp : (cycV (Prev' k j)).1 ≠ (cycV i0).1 := fun heq =>
                hj2 (hp_eq.mp (cycV.injective (Subtype.ext heq)))
              have hn1 : (cycV j).1 ≠ (cycV i0).1 := fun heq => hj1 (cycV.injective (Subtype.ext heq))
              simp [hj1, hj2, hnp, hn1]
          · simp only [ht, hh, hvp.symm, ↓reduceIte]
            by_cases hj1 : j = i0 <;> by_cases hj2 : j = next_i0
            · exact (hnext_ne (hj2.symm.trans hj1)).elim
            · have hnp : (cycV (Prev' k j)).1 ≠ (cycV i0).1 := fun heq =>
                hj2 (hp_eq.mp (cycV.injective (Subtype.ext heq)))
              simp [hj1, hj2, hnp, hpi, hin]
            · have hp' : Prev' k j = i0 := hp_eq.mpr hj2
              have hn1 : (cycV j).1 ≠ (cycV i0).1 := fun heq => hj1 (cycV.injective (Subtype.ext heq))
              simp [hj1, hj2, hp', hn1, hpi, hin, hp_next, hnext_ne]
            · have hnp : (cycV (Prev' k j)).1 ≠ (cycV i0).1 := fun heq =>
                hj2 (hp_eq.mp (cycV.injective (Subtype.ext heq)))
              have hn1 : (cycV j).1 ≠ (cycV i0).1 := fun heq => hj1 (cycV.injective (Subtype.ext heq))
              simp [hj1, hj2, hnp, hn1]
        rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [s1, s2, s3]
      have hbal := hfC_eq i0
      linear_combination -hbal
    · have hvT : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvS⟩
      let vL : Fin (Finset.univ \ S).card := eV_T ⟨v, hvT⟩
      have s1 : (∑ e ∈ ET, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) =
          BI' tL hL fL vL := by
        rw [← Finset.sum_coe_sort ET, ← Equiv.sum_comp eE_T.symm]
        unfold BI'
        refine Finset.sum_congr rfl fun eL _ => ?_
        have hmem := (eE_T.symm eL).2
        have hf_eq : f (eE_T.symm eL).1 = fL eL := by
          dsimp only [f]; rw [dif_pos hmem]; congr 1; exact eE_T.apply_symm_apply eL
        have ht_iff : t (eE_T.symm eL).1 = v ↔ tL eL = vL := by
          rw [htL eL]
          constructor
          · intro ht; congr 1; exact Subtype.ext ht
          · intro ht; exact congrArg Subtype.val (eV_T.injective ht)
        have hh_iff : h (eE_T.symm eL).1 = v ↔ hL eL = vL := by
          rw [hhL eL]
          constructor
          · intro hh; congr 1; exact Subtype.ext hh
          · intro hh; exact congrArg Subtype.val (eV_T.injective hh)
        simp only [hf_eq, ht_iff, hh_iff]
      have s2 : (∑ e ∈ Cut' t h S, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) =
          ∑ i : Fin k, if att i = vL then a i else 0 := by
        rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hf_Cut i]
        have hatt_iff : (attT i).1 = v ↔ att i = vL := by
          rw [hatt i]
          constructor
          · intro h1; congr 1; exact Subtype.ext h1
          · intro h1; exact congrArg Subtype.val (eV_T.injective h1)
        have hcne : (cycV i).1 ≠ v := fun h1 => hvS (h1 ▸ (cycV i).2)
        rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have hne' : h (cutE i).1 ≠ (cycV i).1 := fun h1 =>
            (Finset.mem_sdiff.mp (attT i).2).2 (hh ▸ h1 ▸ (cycV i).2)
          simp only [ht, hh, hcne, ↓reduceIte, hatt_iff]; split_ifs <;> ring
        · have hne' : (attT i).1 ≠ (cycV i).1 := fun h1 =>
            (Finset.mem_sdiff.mp (attT i).2).2 (h1 ▸ (cycV i).2)
          simp only [ht, hh, hcne, ↓reduceIte, hatt_iff, hne']; split_ifs <;> ring
      have s3 : (∑ e ∈ Eg, ((if t e = v then f e else 0) - (if h e = v then f e else 0))) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hm := hEg_int e he
        have htne : t e ≠ v := fun h1 => hvS (h1 ▸ hm.1)
        have hhne : h e ≠ v := fun h1 => hvS (h1 ▸ hm.2)
        simp [htne, hhne]
      rw [s1, s2, s3, add_zero]
      exact hfL_bal vL
  · by_cases heET : e ∈ ET
    · dsimp only [f]; rw [dif_pos heET]; exact hfL_nz _
    · by_cases heCut : e ∈ Cut' t h S
      · dsimp only [f]; rw [dif_neg heET, dif_pos heCut]
        split_ifs <;> [exact neg_ne_zero.mpr (ha_nz _); exact ha_nz _]
      · by_cases heEg : e ∈ Eg
        · dsimp only [f]; rw [dif_neg heET, dif_neg heCut, dif_pos heEg]
          split_ifs <;> [exact neg_ne_zero.mpr (hfC_nz _); exact hfC_nz _]
        · exfalso
          have hu : e ∈ ET ∪ Cut' t h S ∪ Eg := by rw [hunion_univ]; exact Finset.mem_univ _
          rcases Finset.mem_union.mp hu with h1 | hEg'
          · rcases Finset.mem_union.mp h1 with hET' | hCut'
            · exact heET hET'
            · exact heCut hCut'
          · exact heEg hEg'

private lemma cut_pair_conn_bound {n m k : ℕ} (t h : Fin m → Fin n)
    (hk5 : 5 ≤ k) (hgirth : GirthGe' k t h)
    (hnoloop : ∀ e : Fin m, t e ≠ h e)
    (hnopar : ∀ e1 e2 : Fin m, e1 ≠ e2 → ¬ ((t e1 = t e2 ∧ h e1 = h e2) ∨ (t e1 = h e2 ∧ h e1 = t e2)))
    (S : Finset (Fin n)) (Eg : Finset (Fin m))
    (cycV : Fin k ≃ ↥S) (cycE : Fin k ≃ ↥Eg)
    (cutE : Fin k ≃ ↥(Cut' t h S)) (attT : Fin k → ↥(Finset.univ \ S))
    (hEint_eq : Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) = Eg)
    (hcyc_adj : ∀ i : Fin k,
      (t (cycE i).1 = (cycV (Prev' k i)).1 ∧ h (cycE i).1 = (cycV i).1) ∨
      (t (cycE i).1 = (cycV i).1 ∧ h (cycE i).1 = (cycV (Prev' k i)).1))
    (hcut_adj : ∀ i : Fin k,
      (t (cutE i).1 = (cycV i).1 ∧ h (cutE i).1 = (attT i).1) ∨
      (t (cutE i).1 = (attT i).1 ∧ h (cutE i).1 = (cycV i).1))
    (i0 i1 : Fin k) (hp : Prev' k i1 = i0)
    (X : Finset (Fin n)) (hX_sub : X ⊆ Finset.univ \ S)
    (ha0 : (attT i0).1 ∈ X) (ha1 : (attT i1).1 ∈ X)
    (hX_le : X.card ≤ 3)
    (hX_tree : 3 * X.card = (Cut' t h X).card + 2 * (Finset.univ.filter (fun e : Fin m => t e ∈ X ∧ h e ∈ X)).card)
    (hE_eq : X.card ≤ 1 ∨ (Finset.univ.filter (fun e : Fin m => t e ∈ X ∧ h e ∈ X)).card = X.card - 1)
    (hX_bound : (Cut' t h X).card ≤ k / 2) :
    False := by
  have hi01 : i0 ≠ i1 := fun heq => prev_ne_self (by omega) i1 (hp.trans heq)
  have hcut_ne : (cutE i0).1 ≠ (cutE i1).1 := fun heq => hi01 (cutE.injective (Subtype.ext heq))
  have hdist1 := prev_dist_one (by omega) hp
  have hEg_int : ∀ e ∈ Eg, t e ∈ S ∧ h e ∈ S := fun e he => by
    have he' : e ∈ Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) := by rw [hEint_eq]; exact he
    exact (Finset.mem_filter.mp he').2
  have he_not_cyc : ∀ e ∈ Finset.univ.filter (fun e : Fin m => t e ∈ X ∧ h e ∈ X),
      ∀ j : Fin k, (cycE j).1 ≠ e := by
    intro e he j hje
    rw [Finset.mem_filter] at he
    have htS : t e ∈ S := (hEg_int (cycE j).1 (cycE j).2).1 |> fun h => by rw [hje] at h; exact h
    exact (Finset.mem_sdiff.mp (hX_sub he.2.1)).2 htS
  have hcut_not_cyc : ∀ i j : Fin k, (cycE j).1 ≠ (cutE i).1 := by
    intro i j heq
    have hm : t (cutE i).1 ∈ S ∧ h (cutE i).1 ∈ S := by
      have := hEg_int (cycE j).1 (cycE j).2; rwa [heq] at this
    exact (mem_cut' t h S (cutE i).1).mp (cutE i).2 ⟨fun _ => hm.2, fun _ => hm.1⟩
  have hcut_not_int : ∀ i : Fin k, ∀ e ∈ Finset.univ.filter (fun e : Fin m => t e ∈ X ∧ h e ∈ X),
      (cutE i).1 ≠ e := by
    intro i e he heq
    rw [Finset.mem_filter] at he
    rcases hcut_adj i with ⟨ht, _⟩ | ⟨_, hh⟩
    · exact (Finset.mem_sdiff.mp (hX_sub (heq ▸ he.2.1))).2 (ht ▸ (cycV i).2)
    · exact (Finset.mem_sdiff.mp (hX_sub (heq ▸ he.2.2))).2 (hh ▸ (cycV i).2)
  have hedge_bnd : ∀ (e : Fin m) (u w v : Fin n),
      ((t e = u ∧ h e = w) ∨ (t e = w ∧ h e = u)) → u ≠ w →
      ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0)) =
      (if v = u then 1 else 0) + (if v = w then 1 else 0) := by
    intro e u w v hor _
    rcases hor with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]; congr 1 <;> exact if_congr eq_comm rfl rfl
    · rw [ht, hh, add_comm]; congr 1 <;> exact if_congr eq_comm rfl rfl
  have hcut_u_ne : ∀ i : Fin k, (cycV i).1 ≠ (attT i).1 := fun i heq =>
    (Finset.mem_sdiff.mp (attT i).2).2 (heq ▸ (cycV i).2)
  let EX := Finset.univ.filter (fun e : Fin m => t e ∈ X ∧ h e ∈ X)
  have htwo_eq : (attT i0).1 = (attT i1).1 → False := by
    intro hua
    let P : Finset (Fin m) := {(cutE i0).1, (cutE i1).1}
    have hP_ne : P.Nonempty := ⟨(cutE i0).1, Finset.mem_insert_self _ _⟩
    have hP_disj : ∀ j : Fin k, (cycE j).1 ∉ P := fun j hm => by
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hcut_not_cyc i0 j h1
      · rw [Finset.mem_singleton] at h2; exact hcut_not_cyc i1 j h2
    have hP_bnd : ∀ v : Fin n,
        (∑ e ∈ P, ((if t e = v then (1 : ZMod 2) else 0) + (if h e = v then 1 else 0))) =
        (if v = (cycV i0).1 then 1 else 0) + (if v = (cycV i1).1 then 1 else 0) := by
      intro v
      rw [Finset.sum_pair hcut_ne]
      rw [hedge_bnd _ _ _ v (hcut_adj i0) (hcut_u_ne i0),
          hedge_bnd _ _ _ v (hcut_adj i1) (hcut_u_ne i1), ← hua]
      have hsub : ∀ x : ZMod 2, x + x = 0 := fun x => by
        rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
      linear_combination hsub (if v = (attT i0).1 then (1 : ZMod 2) else 0)
    have hbd := shortest_cycle_bound t h (by omega) hgirth (fun i => (cycV i).1)
      (fun i => (cycE i).1) (fun i j heq => cycE.injective (Subtype.ext heq)) hcyc_adj
      i0 i1 hi01 P hP_ne hP_disj hP_bnd
    have hPc : P.card = 2 := Finset.card_pair hcut_ne
    omega
  by_cases hua : (attT i0).1 = (attT i1).1
  · exact htwo_eq hua
  · have hdir : ∀ (e : Fin m) (he : e ∈ EX),
        ((t e = (attT i0).1 ∧ h e = (attT i1).1) ∨ (t e = (attT i1).1 ∧ h e = (attT i0).1)) → False := by
      intro e he hpair
      let P : Finset (Fin m) := {(cutE i0).1, (cutE i1).1, e}
      have hP_ne : P.Nonempty := ⟨(cutE i0).1, Finset.mem_insert_self _ _⟩
      have hP_disj : ∀ j : Fin k, (cycE j).1 ∉ P := fun j hm => by
        rcases Finset.mem_insert.mp hm with h1 | hm1
        · exact hcut_not_cyc i0 j h1
        · rcases Finset.mem_insert.mp hm1 with h2 | h3
          · exact hcut_not_cyc i1 j h2
          · rw [Finset.mem_singleton] at h3; exact he_not_cyc e he j h3
      have hP_bnd : ∀ v : Fin n,
          (∑ e' ∈ P, ((if t e' = v then (1 : ZMod 2) else 0) + (if h e' = v then 1 else 0))) =
          (if v = (cycV i0).1 then 1 else 0) + (if v = (cycV i1).1 then 1 else 0) := by
        intro v
        have hne1 : (cutE i0).1 ∉ ({(cutE i1).1, e} : Finset (Fin m)) := fun hm => by
          rcases Finset.mem_insert.mp hm with h1 | h2
          · exact hcut_ne h1
          · rw [Finset.mem_singleton] at h2; exact hcut_not_int i0 e he h2
        have hne2 : (cutE i1).1 ∉ ({e} : Finset (Fin m)) := fun hm => by
          rw [Finset.mem_singleton] at hm; exact hcut_not_int i1 e he hm
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
        rw [hedge_bnd _ _ _ v (hcut_adj i0) (hcut_u_ne i0),
            hedge_bnd _ _ _ v (hcut_adj i1) (hcut_u_ne i1),
            hedge_bnd _ _ _ v hpair hua]
        have hsub : ∀ x : ZMod 2, x + x = 0 := fun x => by
          rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
        linear_combination hsub (if v = (attT i0).1 then (1 : ZMod 2) else 0) +
          hsub (if v = (attT i1).1 then (1 : ZMod 2) else 0)
      have hbd := shortest_cycle_bound t h (by omega) hgirth (fun i => (cycV i).1)
        (fun i => (cycE i).1) (fun i j heq => cycE.injective (Subtype.ext heq)) hcyc_adj
        i0 i1 hi01 P hP_ne hP_disj hP_bnd
      have hPc : P.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    have hX2 : 2 ≤ X.card := by
      have hsub : ({(attT i0).1, (attT i1).1} : Finset (Fin n)) ⊆ X := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact ha0
        · rw [Finset.mem_singleton] at hx1; subst hx1; exact ha1
      have hcp := Finset.card_pair hua
      exact hcp ▸ Finset.card_le_card hsub
    have hEX_eq : EX.card = X.card - 1 := hE_eq.resolve_left (by omega)
    rcases (show X.card = 2 ∨ X.card = 3 by omega) with hXc2 | hXc3
    · have hEX1 : EX.card = 1 := by omega
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp hEX1
      have hm : e ∈ EX := by rw [he]; exact Finset.mem_singleton_self e
      have hmf := (Finset.mem_filter.mp hm).2
      have hXeq : X = {(attT i0).1, (attT i1).1} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [Finset.card_pair hua, hXc2])
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot; push Not at hnot
        have h3 : ({(attT i0).1, (attT i1).1, x} : Finset (Fin n)) ⊆ X := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact ha0
          · rcases Finset.mem_insert.mp hy1 with rfl | hy2
            · exact ha1
            · rw [Finset.mem_singleton] at hy2; rw [hy2]; exact hx
        have hnc : (attT i0).1 ∉ ({(attT i1).1, x} : Finset (Fin n)) := fun h => by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hua h1
          · rw [Finset.mem_singleton] at h2; exact hnot.1 h2.symm
        have hnc2 : (attT i1).1 ∉ ({x} : Finset (Fin n)) := fun h => by
          rw [Finset.mem_singleton] at h; exact hnot.2 h.symm
        have h3c : ({(attT i0).1, (attT i1).1, x} : Finset (Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem hnc, Finset.card_insert_of_notMem hnc2, Finset.card_singleton]
        have hle := Finset.card_le_card h3
        omega
      have ht_in : t e ∈ ({(attT i0).1, (attT i1).1} : Finset (Fin n)) := hXeq ▸ hmf.1
      have hh_in : h e ∈ ({(attT i0).1, (attT i1).1} : Finset (Fin n)) := hXeq ▸ hmf.2
      rw [Finset.mem_insert, Finset.mem_singleton] at ht_in hh_in
      rcases ht_in with ht1 | ht2 <;> rcases hh_in with hh1 | hh2
      · exact hnoloop e (ht1.trans hh1.symm)
      · exact hdir e hm (Or.inl ⟨ht1, hh2⟩)
      · exact hdir e hm (Or.inr ⟨ht2, hh1⟩)
      · exact hnoloop e (ht2.trans hh2.symm)
    · have hEX2 : EX.card = 2 := by omega
      have hcut_ge5 : 5 ≤ (Cut' t h X).card := by omega
      have hk10 : 10 ≤ k := by omega
      have hdiff1 : (X \ {(attT i0).1, (attT i1).1}).card = 1 := by
        rw [Finset.card_sdiff]
        have hsub : ({(attT i0).1, (attT i1).1} : Finset (Fin n)) ⊆ X := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact ha0
          · rw [Finset.mem_singleton] at hx1; subst hx1; exact ha1
        rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hua, hXc3]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hw_mem : w ∈ X \ {(attT i0).1, (attT i1).1} := by rw [hw_eq]; exact Finset.mem_singleton_self w
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw_mem
      rcases hw_mem with ⟨hwX, hwu0, hwu1⟩
      have hXeq : X = {(attT i0).1, (attT i1).1, w} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
          rw [Finset.card_insert_of_notMem (fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hua h1
            · rw [Finset.mem_singleton] at h2; exact hwu0 h2.symm),
            Finset.card_insert_of_notMem (fun h => by
              rw [Finset.mem_singleton] at h; exact hwu1 h.symm),
            Finset.card_singleton, hXc3])
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx_diff : x ∈ X \ {(attT i0).1, (attT i1).1} :=
          Finset.mem_sdiff.mpr ⟨hx, fun h => by
            rcases Finset.mem_insert.mp h with h1 | h2
            · exact hnot.1 h1
            · rw [Finset.mem_singleton] at h2; exact hnot.2.1 h2⟩
        rw [hw_eq, Finset.mem_singleton] at hx_diff
        exact hnot.2.2 hx_diff
      have hclass : ∀ e ∈ EX,
          ((t e = (attT i0).1 ∧ h e = w) ∨ (t e = w ∧ h e = (attT i0).1)) ∨
          ((t e = (attT i1).1 ∧ h e = w) ∨ (t e = w ∧ h e = (attT i1).1)) := by
        intro e he
        have hm := (Finset.mem_filter.mp he).2
        have h1 : t e ∈ ({(attT i0).1, (attT i1).1, w} : Finset (Fin n)) := hXeq ▸ hm.1
        have h2 : h e ∈ ({(attT i0).1, (attT i1).1, w} : Finset (Fin n)) := hXeq ▸ hm.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with ht0 | ht1 | htw <;> rcases h2 with hh0 | hh1 | hhw
        · exact (hnoloop e (ht0.trans hh0.symm)).elim
        · exact (hdir e he (Or.inl ⟨ht0, hh1⟩)).elim
        · exact Or.inl (Or.inl ⟨ht0, hhw⟩)
        · exact (hdir e he (Or.inr ⟨ht1, hh0⟩)).elim
        · exact (hnoloop e (ht1.trans hh1.symm)).elim
        · exact Or.inr (Or.inl ⟨ht1, hhw⟩)
        · exact Or.inl (Or.inr ⟨htw, hh0⟩)
        · exact Or.inr (Or.inr ⟨htw, hh1⟩)
        · exact (hnoloop e (htw.trans hhw.symm)).elim
      have hex1 : ∃ e1 ∈ EX, (t e1 = (attT i0).1 ∧ h e1 = w) ∨ (t e1 = w ∧ h e1 = (attT i0).1) := by
        by_contra hnone
        have hall1 : ∀ e ∈ EX, (t e = (attT i1).1 ∧ h e = w) ∨ (t e = w ∧ h e = (attT i1).1) :=
          fun e he => (hclass e he).resolve_left (fun h => hnone ⟨e, he, h⟩)
        obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < EX.card)
        exact hnopar e1 e2 he12 (by
          rcases hall1 e1 he1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hall1 e2 he2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
          · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩
          · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
          · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
          · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩)
      have hex2 : ∃ e2 ∈ EX, (t e2 = (attT i1).1 ∧ h e2 = w) ∨ (t e2 = w ∧ h e2 = (attT i1).1) := by
        by_contra hnone
        have hall0 : ∀ e ∈ EX, (t e = (attT i0).1 ∧ h e = w) ∨ (t e = w ∧ h e = (attT i0).1) :=
          fun e he => (hclass e he).resolve_right (fun h => hnone ⟨e, he, h⟩)
        obtain ⟨e1, he1, e2, he2, he12⟩ := Finset.one_lt_card.mp (by omega : 1 < EX.card)
        exact hnopar e1 e2 he12 (by
          rcases hall0 e1 he1 with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases hall0 e2 he2 with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
          · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩
          · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
          · exact Or.inr ⟨ht1.trans hh2.symm, hh1.trans ht2.symm⟩
          · exact Or.inl ⟨ht1.trans ht2.symm, hh1.trans hh2.symm⟩)
      obtain ⟨e1, he1EX, he1p⟩ := hex1
      obtain ⟨e2, he2EX, he2p⟩ := hex2
      have he12 : e1 ≠ e2 := fun heq => by
        subst heq
        rcases he1p with ⟨ht1, hh1⟩ | ⟨ht1, hh1⟩ <;> rcases he2p with ⟨ht2, hh2⟩ | ⟨ht2, hh2⟩
        · exact hua (ht1.symm.trans ht2)
        · exact hwu0 (ht2.symm.trans ht1)
        · exact hwu1 (ht1.symm.trans ht2)
        · exact hua (hh1.symm.trans hh2)
      let P : Finset (Fin m) := {(cutE i0).1, (cutE i1).1, e1, e2}
      have hP_ne : P.Nonempty := ⟨(cutE i0).1, Finset.mem_insert_self _ _⟩
      have hP_disj : ∀ j : Fin k, (cycE j).1 ∉ P := fun j hm => by
        rcases Finset.mem_insert.mp hm with h1 | hm1
        · exact hcut_not_cyc i0 j h1
        · rcases Finset.mem_insert.mp hm1 with h2 | hm2
          · exact hcut_not_cyc i1 j h2
          · rcases Finset.mem_insert.mp hm2 with h3 | h4
            · exact he_not_cyc e1 he1EX j h3
            · rw [Finset.mem_singleton] at h4; exact he_not_cyc e2 he2EX j h4
      have hP_bnd : ∀ v : Fin n,
          (∑ e' ∈ P, ((if t e' = v then (1 : ZMod 2) else 0) + (if h e' = v then 1 else 0))) =
          (if v = (cycV i0).1 then 1 else 0) + (if v = (cycV i1).1 then 1 else 0) := by
        intro v
        have hne1 : (cutE i0).1 ∉ ({(cutE i1).1, e1, e2} : Finset (Fin m)) := fun hm => by
          rcases Finset.mem_insert.mp hm with h1 | hm1
          · exact hcut_ne h1
          · rcases Finset.mem_insert.mp hm1 with h2 | h3
            · exact hcut_not_int i0 e1 he1EX h2
            · rw [Finset.mem_singleton] at h3; exact hcut_not_int i0 e2 he2EX h3
        have hne2 : (cutE i1).1 ∉ ({e1, e2} : Finset (Fin m)) := fun hm => by
          rcases Finset.mem_insert.mp hm with h2 | h3
          · exact hcut_not_int i1 e1 he1EX h2
          · rw [Finset.mem_singleton] at h3; exact hcut_not_int i1 e2 he2EX h3
        have hne3 : e1 ∉ ({e2} : Finset (Fin m)) := fun hm => by
          rw [Finset.mem_singleton] at hm; exact he12 hm
        rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
        rw [hedge_bnd _ _ _ v (hcut_adj i0) (hcut_u_ne i0),
            hedge_bnd _ _ _ v (hcut_adj i1) (hcut_u_ne i1),
            hedge_bnd _ _ _ v he1p (Ne.symm hwu0),
            hedge_bnd _ _ _ v he2p (Ne.symm hwu1)]
        have hsub : ∀ x : ZMod 2, x + x = 0 := fun x => by
          rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide
        linear_combination hsub (if v = (attT i0).1 then (1 : ZMod 2) else 0) +
          hsub (if v = (attT i1).1 then (1 : ZMod 2) else 0) +
          hsub (if v = w then (1 : ZMod 2) else 0)
      have hbd := shortest_cycle_bound t h (by omega) hgirth (fun i => (cycV i).1)
        (fun i => (cycE i).1) (fun i j heq => cycE.injective (Subtype.ext heq)) hcyc_adj
        i0 i1 hi01 P hP_ne hP_disj hP_bnd
      have hPc : P.card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
      omega

theorem cycle_exterior_tree_cap_proof (n m k : ℕ) (t h : Fin m → Fin n)
    (hk5 : 5 ≤ k) (hk11 : k ≤ 11)
    (hcl : Closed' t h) (hcu : Cubic' t h) (hcyc6 : CycConn' 6 t h)
    (hgirth : GirthGe' k t h) (hng : ¬ GirthGe' (k + 1) t h) (hnf : ¬ Full' t h)
    (hmin : ∀ (n' m' : ℕ) (t' h' : Fin m' → Fin n'),
      n' < n → Closed' t' h' → Cubic' t' h' → Full' t' h') :
    ∃ (nL mL : ℕ) (tL hL : Fin mL → Fin nL) (att : Fin k → Fin nL),
      (∃ a : Fin k → K, (∀ i : Fin k, a i ≠ 0) ∧ (∑ i : Fin k, a i) = 0 ∧
        1 ≤ Npole tL hL att a) ∧
      (∀ a : Fin k → K, (∀ i : Fin k, a i ≠ 0) → (∑ i : Fin k, a i) = 0 →
        CycleExt' k a → Npole tL hL att a = 0) := by
  obtain ⟨S, Eg, cycV, cycE, cutE, attT, hS_card, hEg_card, hEint_eq, hCut_card, hcyc_adj, hcut_adj⟩ :=
    extract_shortest_cycle t h hk5 hcu hgirth hng
  have hnoloop := no_loop_of_girth t h (by omega) hgirth
  have hnopar := no_parallel_of_girth t h (by omega) hgirth
  let T : Finset (Fin n) := Finset.univ \ S
  let nL : ℕ := T.card
  let eV_T : ↥T ≃ Fin nL := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let ET : Finset (Fin m) := Finset.univ.filter (fun e : Fin m => t e ∈ T ∧ h e ∈ T)
  let mL : ℕ := ET.card
  let eE_T : ↥ET ≃ Fin mL := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let tL : Fin mL → Fin nL := fun eL =>
    eV_T ⟨t (eE_T.symm eL).1, (Finset.mem_filter.mp (eE_T.symm eL).2).2.1⟩
  let hL : Fin mL → Fin nL := fun eL =>
    eV_T ⟨h (eE_T.symm eL).1, (Finset.mem_filter.mp (eE_T.symm eL).2).2.2⟩
  let att : Fin k → Fin nL := fun i => eV_T (attT i)
  refine ⟨nL, mL, tL, hL, att, ?_, fun a ha_nz _ hce =>
    splice_cycle_ext t h hk5 hnf S Eg cycV cycE cutE attT hEint_eq hcyc_adj hcut_adj
      eV_T ET rfl eE_T tL hL (fun _ => rfl) (fun _ => rfl) att (fun _ => rfl) a ha_nz hce⟩
  -- Build caterpillar tree cap on V' = Fin nL ⊕ Fin (k - 2), E' = Fin mL ⊕ Fin k ⊕ Fin (k - 3)
  have hS_add_T : S.card + T.card = n := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) S
    simp only [Finset.univ_inter] at h1
    change T.card + S.card = (Finset.univ : Finset (Fin n)).card at h1
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hn_lt : nL + (k - 2) < n := by omega
  let W := Fin (k - 2)
  let J := Fin (k - 3)
  let V' := Fin nL ⊕ W
  let E' := Fin mL ⊕ Fin k ⊕ J
  let capAttach : Fin k → W := fun i =>
    if hi0 : i.1 = 0 then ⟨0, by omega⟩
    else if hik : i.1 = k - 1 then ⟨k - 3, by omega⟩
    else ⟨i.1 - 1, by omega⟩
  let t' : E' → V' := fun e => match e with
    | Sum.inl eL => Sum.inl (tL eL)
    | Sum.inr (Sum.inl i) => Sum.inl (att i)
    | Sum.inr (Sum.inr j) => Sum.inr ⟨j.1, by omega⟩
  let h' : E' → V' := fun e => match e with
    | Sum.inl eL => Sum.inl (hL eL)
    | Sum.inr (Sum.inl i) => Sum.inr (capAttach i)
    | Sum.inr (Sum.inr j) => Sum.inr ⟨j.1 + 1, by omega⟩
  have hEg_int : ∀ e ∈ Eg, t e ∈ S ∧ h e ∈ S := fun e he => by
    have he' : e ∈ Finset.univ.filter (fun e : Fin m => t e ∈ S ∧ h e ∈ S) := by rw [hEint_eq]; exact he
    exact (Finset.mem_filter.mp he').2
  have hdisj_ET_Cut : Disjoint ET (Cut' t h S) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [Finset.mem_filter] at he1; rw [mem_cut'] at he2
    exact he2 ⟨fun h => (Finset.mem_sdiff.mp he1.2.1).2 h |>.elim,
      fun h => (Finset.mem_sdiff.mp he1.2.2).2 h |>.elim⟩
  have hdisj_ET_Eg : Disjoint ET Eg := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [Finset.mem_filter] at he1
    exact (Finset.mem_sdiff.mp he1.2.1).2 (hEg_int e he2).1
  have hdisj_Cut_Eg : Disjoint (Cut' t h S) Eg := by
    rw [Finset.disjoint_left]; intro e he1 he2
    have hboth := hEg_int e he2
    exact (mem_cut' t h S e).mp he1 ⟨fun _ => hboth.2, fun _ => hboth.1⟩
  have hunion_univ : ET ∪ Cut' t h S ∪ Eg = Finset.univ := by
    ext e; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases htS : t e ∈ S <;> by_cases hhS : h e ∈ S
    · exact Or.inr (hEint_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, htS, hhS⟩)
    · exact Or.inl (Or.inr ((mem_cut' t h S e).mpr (by tauto)))
    · exact Or.inl (Or.inr ((mem_cut' t h S e).mpr (by tauto)))
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htS⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hhS⟩⟩))
  have hG'_cubic : Cubic' t' h' := by
    intro v'
    unfold Deg'
    dsimp only [E']
    simp only [Finset.card_filter, Fintype.sum_sum_type]
    rcases v' with vL | w
    · let v : Fin n := (eV_T.symm vL).1
      have hvT : v ∈ T := (eV_T.symm vL).2
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hvT).2
      have hdeg_v := hcu v
      unfold Deg' at hdeg_v
      simp only [Finset.card_filter] at hdeg_v
      change (∑ e ∈ (Finset.univ : Finset (Fin m)), if t e = v then 1 else 0) +
        (∑ e ∈ (Finset.univ : Finset (Fin m)), if h e = v then 1 else 0) = 3 at hdeg_v
      have ht_sum : (∑ e ∈ (Finset.univ : Finset (Fin m)), if t e = v then 1 else 0) =
          (∑ eL : Fin mL, if t' (Sum.inl eL) = Sum.inl vL then 1 else 0) +
          (∑ i : Fin k, if t (cutE i).1 = v then 1 else 0) := by
        rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
          Finset.sum_union hdisj_ET_Cut]
        have s3 : (∑ e ∈ Eg, if t e = v then 1 else 0) = 0 := Finset.sum_eq_zero fun e he => by
          have htS : t e ∈ S := (hEg_int e he).1
          simp [show t e ≠ v from fun h => hvS (h ▸ htS)]
        have s1 : (∑ e ∈ ET, if t e = v then 1 else 0) =
            ∑ eL : Fin mL, if t' (Sum.inl eL) = Sum.inl vL then 1 else 0 := by
          rw [← Finset.sum_coe_sort ET, ← Equiv.sum_comp eE_T.symm]
          refine Finset.sum_congr rfl fun eL _ => ?_
          have ht_iff : t (eE_T.symm eL).1 = v ↔ tL eL = vL := by
            constructor
            · intro h1; apply eV_T.symm.injective; apply Subtype.ext
              simpa [tL, v] using h1
            · intro h1; have h2 := congrArg (fun x => (eV_T.symm x).1) h1
              simpa [tL, v] using h2
          dsimp only [t']
          exact if_congr (ht_iff.trans (Eq.to_iff (Sum.inl.injEq (tL eL) vL)).symm) rfl rfl
        have s2 : (∑ e ∈ Cut' t h S, if t e = v then 1 else 0) =
            ∑ i : Fin k, if t (cutE i).1 = v then 1 else 0 := by
          rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
        rw [s1, s2, s3, add_zero]
      have hh_sum : (∑ e ∈ (Finset.univ : Finset (Fin m)), if h e = v then 1 else 0) =
          (∑ eL : Fin mL, if h' (Sum.inl eL) = Sum.inl vL then 1 else 0) +
          (∑ i : Fin k, if h (cutE i).1 = v then 1 else 0) := by
        rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
          Finset.sum_union hdisj_ET_Cut]
        have s3 : (∑ e ∈ Eg, if h e = v then 1 else 0) = 0 := Finset.sum_eq_zero fun e he => by
          have hhS : h e ∈ S := (hEg_int e he).2
          simp [show h e ≠ v from fun h => hvS (h ▸ hhS)]
        have s1 : (∑ e ∈ ET, if h e = v then 1 else 0) =
            ∑ eL : Fin mL, if h' (Sum.inl eL) = Sum.inl vL then 1 else 0 := by
          rw [← Finset.sum_coe_sort ET, ← Equiv.sum_comp eE_T.symm]
          refine Finset.sum_congr rfl fun eL _ => ?_
          have hh_iff : h (eE_T.symm eL).1 = v ↔ hL eL = vL := by
            constructor
            · intro h1; apply eV_T.symm.injective; apply Subtype.ext
              simpa [hL, v] using h1
            · intro h1; have h2 := congrArg (fun x => (eV_T.symm x).1) h1
              simpa [hL, v] using h2
          dsimp only [h']
          exact if_congr (hh_iff.trans (Eq.to_iff (Sum.inl.injEq (hL eL) vL)).symm) rfl rfl
        have s2 : (∑ e ∈ Cut' t h S, if h e = v then 1 else 0) =
            ∑ i : Fin k, if h (cutE i).1 = v then 1 else 0 := by
          rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
        rw [s1, s2, s3, add_zero]
      have hcut_eq : (∑ i : Fin k, if t (cutE i).1 = v then 1 else 0) +
          (∑ i : Fin k, if h (cutE i).1 = v then 1 else 0) =
          ∑ i : Fin k, if t' (Sum.inr (Sum.inl i)) = Sum.inl vL then 1 else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hatt_iff : (attT i).1 = v ↔ att i = vL := by
          constructor
          · intro h1; simpa [att] using congrArg eV_T (Subtype.ext (by simpa [v] using h1) : attT i = eV_T.symm vL)
          · intro h1; have := congrArg (fun x => (eV_T.symm x).1) h1; simpa [att, v] using this
        have hcne : (cycV i).1 ≠ v := fun h1 => hvS (h1 ▸ (cycV i).2)
        rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · by_cases ha : att i = vL
          · simp [t', ht, hh, hcne, hatt_iff, ha]
          · have hnl : (Sum.inl (att i) : V') ≠ Sum.inl vL := fun h => ha (Sum.inl.inj h)
            simp [t', ht, hh, hcne, hatt_iff, ha, hnl]
        · by_cases ha : att i = vL
          · simp [t', ht, hh, hcne, hatt_iff, ha]
          · have hnl : (Sum.inl (att i) : V') ≠ Sum.inl vL := fun h => ha (Sum.inl.inj h)
            simp [t', ht, hh, hcne, hatt_iff, ha, hnl]
      have h0t : (∑ j : J, if t' (Sum.inr (Sum.inr j)) = Sum.inl vL then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [t']
      have h0h1 : (∑ i : Fin k, if h' (Sum.inr (Sum.inl i)) = Sum.inl vL then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [h']
      have h0h2 : (∑ j : J, if h' (Sum.inr (Sum.inr j)) = Sum.inl vL then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [h']
      rw [ht_sum, hh_sum] at hdeg_v
      rw [h0t, h0h1, h0h2]
      omega
    · have ht1 : (∑ eL : Fin mL, if t' (Sum.inl eL) = Sum.inr w then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [t']
      have ht2 : (∑ i : Fin k, if t' (Sum.inr (Sum.inl i)) = Sum.inr w then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [t']
      have hh1 : (∑ eL : Fin mL, if h' (Sum.inl eL) = Sum.inr w then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [h']
      rw [ht1, ht2, hh1]
      simp only [zero_add]
      have hcap_sum : ∀ (i : Fin k), (h' (Sum.inr (Sum.inl i)) = Sum.inr w) ↔ capAttach i = w :=
        fun i => by dsimp only [h']; rw [Sum.inr.injEq]
      have hj_t : ∀ j : J, (t' (Sum.inr (Sum.inr j)) = Sum.inr w) ↔ j.1 = w.1 := fun j => by
        dsimp only [t']; rw [Sum.inr.injEq, Fin.ext_iff]
      have hj_h : ∀ j : J, (h' (Sum.inr (Sum.inr j)) = Sum.inr w) ↔ j.1 + 1 = w.1 := fun j => by
        dsimp only [h']; rw [Sum.inr.injEq, Fin.ext_iff]
      simp_rw [hcap_sum, hj_t, hj_h]
      by_cases hw0 : w.1 = 0
      · have hA : (∑ i : Fin k, if capAttach i = w then 1 else 0) = 2 := by
          let i0 : Fin k := ⟨0, by omega⟩
          let i1 : Fin k := ⟨1, by omega⟩
          have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
          have heq : Finset.univ.filter (fun i : Fin k => capAttach i = w) = {i0, i1} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hc
              have hcv := congrArg Fin.val hc
              dsimp only [capAttach] at hcv
              split_ifs at hcv with h1 h2
              · left; exact Fin.ext h1
              · dsimp only at hcv; omega
              · right; apply Fin.ext; dsimp only [i1]; dsimp only at hcv; omega
            · rintro (rfl | rfl)
              · apply Fin.ext; dsimp only [capAttach, i0]; rw [dif_pos rfl]; exact hw0.symm
              · apply Fin.ext; dsimp only [capAttach, i1]
                rw [dif_neg (by omega), dif_neg (by omega)]
                dsimp only; omega
          have hc := congrArg Finset.card heq
          rw [Finset.card_filter, Finset.card_pair hi01] at hc
          exact hc
        have ht3 : (∑ j : J, if j.1 = w.1 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [hw0]
          · intro j _ hne; simp only [hw0, ite_eq_right_iff]; intro hj0; exact (hne (Fin.ext hj0)).elim
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hh3 : (∑ j : J, if j.1 + 1 = w.1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [hw0]
        omega
      · by_cases hwk : w.1 = k - 3
        · have hA : (∑ i : Fin k, if capAttach i = w then 1 else 0) = 2 := by
            let i0 : Fin k := ⟨k - 2, by omega⟩
            let i1 : Fin k := ⟨k - 1, by omega⟩
            have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
            have heq : Finset.univ.filter (fun i : Fin k => capAttach i = w) = {i0, i1} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hc
                have hcv := congrArg Fin.val hc
                dsimp only [capAttach] at hcv
                split_ifs at hcv with h1 h2
                · dsimp only at hcv; omega
                · right; exact Fin.ext h2
                · left; apply Fin.ext; dsimp only [i0]; dsimp only at hcv; omega
              · rintro (rfl | rfl)
                · apply Fin.ext; dsimp only [capAttach, i0]
                  rw [dif_neg (by omega), dif_neg (by omega)]
                  dsimp only; omega
                · apply Fin.ext; dsimp only [capAttach, i1]
                  rw [dif_neg (by omega), dif_pos rfl]
                  exact hwk.symm
            have hc := congrArg Finset.card heq
            rw [Finset.card_filter, Finset.card_pair hi01] at hc
            exact hc
          have ht3 : (∑ j : J, if j.1 = w.1 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by have := j.isLt; simp [show j.1 ≠ w.1 by omega]
          have hh3 : (∑ j : J, if j.1 + 1 = w.1 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨k - 4, by omega⟩]
            · dsimp only; simp [show k - 4 + 1 = w.1 by omega]
            · intro j _ hne; simp only [ite_eq_right_iff]; intro hj; exact (hne (Fin.ext (by dsimp only; omega))).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          omega
        · have hA : (∑ i : Fin k, if capAttach i = w then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨w.1 + 1, by omega⟩]
            · have : capAttach ⟨w.1 + 1, by omega⟩ = w := by
                apply Fin.ext; dsimp only [capAttach]
                rw [dif_neg (by omega), dif_neg (by omega)]
                dsimp only; omega
              simp [this]
            · intro i _ hne
              simp only [ite_eq_right_iff]
              intro hc
              have hcv := congrArg Fin.val hc
              dsimp only [capAttach] at hcv
              split_ifs at hcv with h1 h2
              · dsimp only at hcv; omega
              · dsimp only at hcv; omega
              · exact (hne (Fin.ext (by dsimp only at hcv ⊢; omega))).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have ht3 : (∑ j : J, if j.1 = w.1 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨w.1, by omega⟩]
            · simp
            · intro j _ hne; simp only [ite_eq_right_iff]; intro hj; exact (hne (Fin.ext hj)).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hh3 : (∑ j : J, if j.1 + 1 = w.1 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single ⟨w.1 - 1, by omega⟩]
            · dsimp only; simp [show w.1 - 1 + 1 = w.1 by omega]
            · intro j _ hne; simp only [ite_eq_right_iff]; intro hj; exact (hne (Fin.ext (by dsimp only; omega))).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          omega
  have hS_hasCycle : HasCycle' t h S := by
    let gS : Fin m → ZMod 2 := fun e => if e ∈ Eg then 1 else 0
    have hgS_supp : ∀ e : Fin m, gS e ≠ 0 → t e ∈ S ∧ h e ∈ S := fun e he => by
      have heEg : e ∈ Eg := by by_contra hne; simp [gS, hne] at he
      exact hEg_int e heEg
    refine ⟨gS, ⟨(cycE ⟨0, by omega⟩).1, by simp [gS, (cycE _).2]⟩, hgS_supp, fun v => ?_⟩
    change (∑ e ∈ (Finset.univ : Finset (Fin m)), _) = 0
    rw [← Finset.sum_subset (Finset.subset_univ Eg) (fun e _ he => by simp [gS, he])]
    rw [← Finset.sum_coe_sort Eg, ← Equiv.sum_comp cycE]
    by_cases hvS : v ∈ S
    · obtain ⟨i0, hi0⟩ := cycV.surjective ⟨v, hvS⟩
      have hv_eq : v = (cycV i0).1 := (congrArg Subtype.val hi0).symm
      let next_i0 : Fin k := ⟨(i0.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_ne : next_i0 ≠ i0 := fun heq => by
        have hp : Prev' k next_i0 = i0 := (next_prev_iff k (by omega) i0 next_i0).mpr rfl
        rw [heq] at hp
        exact prev_ne_self (by omega) i0 hp
      have hterm : ∀ j : Fin k,
          ((if t (cycE j).1 = v then gS (cycE j).1 else 0) +
            (if h (cycE j).1 = v then gS (cycE j).1 else 0)) =
          (if j = i0 then (1 : ZMod 2) else 0) + (if j = next_i0 then 1 else 0) := by
        intro j
        have hjEg : gS (cycE j).1 = 1 := if_pos (cycE j).2
        rw [hjEg, hv_eq]
        have hp_eq : Prev' k j = i0 ↔ j = next_i0 := next_prev_iff k (by omega) i0 j
        rcases hcyc_adj j with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · rw [ht, hh]
          have h1 : ((cycV (Prev' k j)).1 = (cycV i0).1) ↔ j = next_i0 :=
            ⟨fun h => hp_eq.mp (cycV.injective (Subtype.ext h)), fun h => by rw [hp_eq.mpr h]⟩
          have h2 : ((cycV j).1 = (cycV i0).1) ↔ j = i0 :=
            ⟨fun h => cycV.injective (Subtype.ext h), fun h => by rw [h]⟩
          simp only [h1, h2, add_comm]
        · rw [ht, hh]
          have h1 : ((cycV (Prev' k j)).1 = (cycV i0).1) ↔ j = next_i0 :=
            ⟨fun h => hp_eq.mp (cycV.injective (Subtype.ext h)), fun h => by rw [hp_eq.mpr h]⟩
          have h2 : ((cycV j).1 = (cycV i0).1) ↔ j = i0 :=
            ⟨fun h => cycV.injective (Subtype.ext h), fun h => by rw [h]⟩
          simp only [h1, h2]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; decide
    · refine Finset.sum_eq_zero fun j _ => ?_
      have hm := hEg_int (cycE j).1 (cycE j).2
      simp [show t (cycE j).1 ≠ v from fun h => hvS (h ▸ hm.1),
            show h (cycE j).1 ≠ v from fun h => hvS (h ▸ hm.2)]
  have hG'_closed : Closed' t' h' := by
    intro X' hcard1
    let A_raw : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => Sum.inr (capAttach i) ∈ X')
    let X0 : Finset V' := if k < 2 * A_raw.card then Finset.univ \ X' else X'
    have hcard0 : (Cut' t' h' X0).card = 1 := by
      dsimp only [X0]; split_ifs
      · rw [cut_compl]; exact hcard1
      · exact hcard1
    have hsplit : (Cut' t' h' X0).card =
        (∑ eL : Fin mL, if ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0) then 1 else 0) +
        (∑ i : Fin k, if ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0) then 1 else 0) +
        (∑ j : J, if ¬ (t' (Sum.inr (Sum.inr j)) ∈ X0 ↔ h' (Sum.inr (Sum.inr j)) ∈ X0) then 1 else 0) := by
      unfold Cut'
      rw [Finset.card_filter]
      change (∑ e : Fin mL ⊕ Fin k ⊕ J, if ¬ (t' e ∈ X0 ↔ h' e ∈ X0) then 1 else 0) = _
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    rw [hcard0] at hsplit
    let cL := ∑ eL : Fin mL, if ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0) then 1 else 0
    let cA := ∑ i : Fin k, if ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0) then 1 else 0
    let cJ := ∑ j : J, if ¬ (t' (Sum.inr (Sum.inr j)) ∈ X0 ↔ h' (Sum.inr (Sum.inr j)) ∈ X0) then 1 else 0
    have hsplit' : 1 = cL + cA + cJ := hsplit
    let XT : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => ∃ hv : v ∈ T, Sum.inl (eV_T ⟨v, hv⟩) ∈ X0)
    have hXT_sub : XT ⊆ T := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hXT_iff : ∀ vL : Fin nL, (eV_T.symm vL).1 ∈ XT ↔ Sum.inl vL ∈ X0 := fun vL => by
      simp only [XT, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, hmem⟩; rwa [show (⟨(eV_T.symm vL).1, hv⟩ : ↥T) = eV_T.symm vL from Subtype.ext rfl, eV_T.apply_symm_apply] at hmem
      · intro hmem; exact ⟨(eV_T.symm vL).2, by simpa using hmem⟩
    have htL_val : ∀ eL : Fin mL, (eV_T.symm (tL eL)).1 = t (eE_T.symm eL).1 := fun eL => by simp [tL]
    have hhL_val : ∀ eL : Fin mL, (eV_T.symm (hL eL)).1 = h (eE_T.symm eL).1 := fun eL => by simp [hL]
    have hatt_val : ∀ i : Fin k, (eV_T.symm (att i)).1 = (attT i).1 := fun i => by simp [att]
    let XW : Finset W := Finset.univ.filter (fun w : W => Sum.inr w ∈ X0)
    have hXW_iff : ∀ w : W, w ∈ XW ↔ Sum.inr w ∈ X0 := fun w => by
      simp [XW]
    by_cases hcJ0 : cJ = 0
    · have hcJ0' : (∑ j : Fin (k - 3),
          if ¬ (⟨j.1, by omega⟩ ∈ XW ↔ ⟨j.1 + 1, by omega⟩ ∈ XW) then 1 else 0) = 0 := by
        simpa [cJ, t', h', hXW_iff] using hcJ0
      have hW_const := path_const_of_sum_zero (k - 2) XW hcJ0'
      by_cases h0in : (⟨0, by omega⟩ : W) ∈ XW
      · have hW_all : ∀ w : W, Sum.inr w ∈ X0 := fun w => (hXW_iff w).mp ((hW_const w ⟨0, by omega⟩).mpr h0in)
        have hcut_eq : (Cut' t h (XT ∪ S)).card = cL + cA := by
          unfold Cut'
          rw [Finset.card_filter]
          change (∑ e ∈ (Finset.univ : Finset (Fin m)), _) = _
          rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
            Finset.sum_union hdisj_ET_Cut]
          have s3 : (∑ e ∈ Eg, if ¬ (t e ∈ XT ∪ S ↔ h e ∈ XT ∪ S) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun e he => by
              have hm := hEg_int e he
              simp [Finset.mem_union_right _ hm.1, Finset.mem_union_right _ hm.2]
          have s1 : (∑ e ∈ ET, if ¬ (t e ∈ XT ∪ S ↔ h e ∈ XT ∪ S) then 1 else 0) = cL := by
            rw [← Finset.sum_coe_sort ET, ← Equiv.sum_comp eE_T.symm]
            refine Finset.sum_congr rfl fun eL _ => ?_
            have hm := (Finset.mem_filter.mp (eE_T.symm eL).2).2
            have htS : t (eE_T.symm eL).1 ∉ S := (Finset.mem_sdiff.mp hm.1).2
            have hhS : h (eE_T.symm eL).1 ∉ S := (Finset.mem_sdiff.mp hm.2).2
            have ht_eq : (t (eE_T.symm eL).1 ∈ XT ∪ S) ↔ Sum.inl (tL eL) ∈ X0 := by
              rw [Finset.mem_union, or_iff_left htS, ← htL_val eL, hXT_iff]
            have hh_eq : (h (eE_T.symm eL).1 ∈ XT ∪ S) ↔ Sum.inl (hL eL) ∈ X0 := by
              rw [Finset.mem_union, or_iff_left hhS, ← hhL_val eL, hXT_iff]
            simp [t', h', ht_eq, hh_eq]
          have s2 : (∑ e ∈ Cut' t h S, if ¬ (t e ∈ XT ∪ S ↔ h e ∈ XT ∪ S) then 1 else 0) = cA := by
            rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
            refine Finset.sum_congr rfl fun i _ => ?_
            have ha_eq : ((attT i).1 ∈ XT ∪ S) ↔ Sum.inl (att i) ∈ X0 := by
              have haS : (attT i).1 ∉ S := (Finset.mem_sdiff.mp (attT i).2).2
              rw [Finset.mem_union, or_iff_left haS, ← hatt_val i, hXT_iff]
            have hcap := hW_all (capAttach i)
            rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · have hcS : t (cutE i).1 ∈ XT ∪ S := Finset.mem_union_right _ (ht ▸ (cycV i).2)
              dsimp only [t', h']
              by_cases ha : Sum.inl (att i) ∈ X0 <;> simp [ht, hh, hcS, ha_eq, hcap, ha]
            · have hcS : h (cutE i).1 ∈ XT ∪ S := Finset.mem_union_right _ (hh ▸ (cycV i).2)
              dsimp only [t', h']
              by_cases ha : Sum.inl (att i) ∈ X0 <;> simp [ht, hh, hcS, ha_eq, hcap, ha]
          rw [s1, s2, s3, add_zero]
        exact hcl (XT ∪ S) (by omega)
      · have hW_none : ∀ w : W, Sum.inr w ∉ X0 := fun w hm => h0in ((hW_const w ⟨0, by omega⟩).mp ((hXW_iff w).mpr hm))
        have hcut_eq : (Cut' t h XT).card = cL + cA := by
          unfold Cut'
          rw [Finset.card_filter]
          change (∑ e ∈ (Finset.univ : Finset (Fin m)), _) = _
          rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
            Finset.sum_union hdisj_ET_Cut]
          have s3 : (∑ e ∈ Eg, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun e he => by
              have hm := hEg_int e he
              have htX : t e ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 hm.1
              have hhX : h e ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 hm.2
              simp [htX, hhX]
          have s1 : (∑ e ∈ ET, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = cL := by
            rw [← Finset.sum_coe_sort ET, ← Equiv.sum_comp eE_T.symm]
            refine Finset.sum_congr rfl fun eL _ => ?_
            have ht_eq : (t (eE_T.symm eL).1 ∈ XT) ↔ Sum.inl (tL eL) ∈ X0 := by
              rw [← htL_val eL, hXT_iff]
            have hh_eq : (h (eE_T.symm eL).1 ∈ XT) ↔ Sum.inl (hL eL) ∈ X0 := by
              rw [← hhL_val eL, hXT_iff]
            simp [t', h', ht_eq, hh_eq]
          have s2 : (∑ e ∈ Cut' t h S, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = cA := by
            rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE]
            refine Finset.sum_congr rfl fun i _ => ?_
            have ha_eq : ((attT i).1 ∈ XT) ↔ Sum.inl (att i) ∈ X0 := by
              rw [← hatt_val i, hXT_iff]
            have hcap := hW_none (capAttach i)
            have hcX : (cycV i).1 ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 (cycV i).2
            rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · rw [ht, hh]; dsimp only [t', h']
              by_cases ha : Sum.inl (att i) ∈ X0 <;> simp [hcX, ha_eq, hcap, ha]
            · rw [ht, hh]; dsimp only [t', h']
              by_cases ha : Sum.inl (att i) ∈ X0 <;> simp [hcX, ha_eq, hcap, ha]
          rw [s1, s2, s3, add_zero]
        exact hcl XT (by omega)
    · have hcJ_pos : 1 ≤ cJ := Nat.pos_of_ne_zero hcJ0
      have hcL0 : cL = 0 := by omega
      have hcA0 : cA = 0 := by omega
      have hcJ1 : cJ = 1 := by omega
      have hcJ1' : (∑ j : Fin (k - 3),
          if ¬ (⟨j.1, by omega⟩ ∈ XW ↔ ⟨j.1 + 1, by omega⟩ ∈ XW) then 1 else 0) = 1 := by
        dsimp only [cJ, t', h'] at hcJ1
        convert hcJ1 using 2 with j _
        simp only [hXW_iff]
      obtain ⟨j0, hlo, hhi, hdiff0⟩ := path_split_of_sum_one (k - 2) (by omega) XW hcJ1'
      let A : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => capAttach i ∈ XW)
      have hA_le : A.card ≤ k / 2 := by
        have hA_raw_eq : A = Finset.univ.filter (fun i : Fin k => Sum.inr (capAttach i) ∈ X0) := by
          ext i; simp [A, hXW_iff]
        rw [hA_raw_eq]
        dsimp only [X0]
        split_ifs with hbig
        · have hA_comp : Finset.univ.filter (fun i : Fin k => Sum.inr (capAttach i) ∈ Finset.univ \ X') =
              Finset.univ \ A_raw := by
            ext i; simp [A_raw]
          rw [hA_comp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
          omega
        · exact (show A_raw.card ≤ k / 2 by omega)
      have hcut_A_eq : ∀ i : Fin k, ((attT i).1 ∈ XT ↔ i ∈ A) := fun i => by
        have hzero : (if ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0) then (1 : ℕ) else 0) = 0 := by
          by_contra hc
          have h1 : 1 ≤ if ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0) then (1 : ℕ) else 0 := by
            by_cases h : ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0)
            · simp [h]
            · simp [h] at hc
          have h2 : (if ¬ (t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0) then (1 : ℕ) else 0) ≤ cA :=
            Finset.single_le_sum
              (f := fun i' : Fin k => if ¬ (t' (Sum.inr (Sum.inl i')) ∈ X0 ↔ h' (Sum.inr (Sum.inl i')) ∈ X0) then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        have hiff : t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ h' (Sum.inr (Sum.inl i)) ∈ X0 := by
          by_contra hc; simp [hc] at hzero
        have h1 : t' (Sum.inr (Sum.inl i)) ∈ X0 ↔ (attT i).1 ∈ XT := by
          dsimp only [t']; rw [← hatt_val i, hXT_iff]
        have h2 : h' (Sum.inr (Sum.inl i)) ∈ X0 ↔ i ∈ A := by
          simp [h', A, hXW_iff]
        exact h1.symm.trans (hiff.trans h2)
      have hcL_zero : ∀ e ∈ ET, t e ∈ XT ↔ h e ∈ XT := fun e he => by
        let eL := eE_T ⟨e, he⟩
        have hzero : (if ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0) then (1 : ℕ) else 0) = 0 := by
          by_contra hc
          have h1 : 1 ≤ if ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0) then (1 : ℕ) else 0 := by
            by_cases h : ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0)
            · simp [h]
            · simp [h] at hc
          have h2 : (if ¬ (t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0) then (1 : ℕ) else 0) ≤ cL :=
            Finset.single_le_sum
              (f := fun eL' : Fin mL => if ¬ (t' (Sum.inl eL') ∈ X0 ↔ h' (Sum.inl eL') ∈ X0) then (1 : ℕ) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ eL)
          omega
        have hiff : t' (Sum.inl eL) ∈ X0 ↔ h' (Sum.inl eL) ∈ X0 := by
          by_contra hc; simp [hc] at hzero
        have ht_eq : t e ∈ XT ↔ t' (Sum.inl eL) ∈ X0 := by
          have : (eV_T.symm (tL eL)).1 = t e := by simp [tL, eL]
          dsimp only [t']; rw [← this, hXT_iff]
        have hh_eq : h e ∈ XT ↔ h' (Sum.inl eL) ∈ X0 := by
          have : (eV_T.symm (hL eL)).1 = h e := by simp [hL, eL]
          dsimp only [h']; rw [← this, hXT_iff]
        exact ht_eq.trans (hiff.trans hh_eq.symm)
      have hCut_XT_card : (Cut' t h XT).card = A.card := by
        unfold Cut'
        rw [Finset.card_filter]
        change (∑ e ∈ (Finset.univ : Finset (Fin m)), _) = _
        rw [← hunion_univ, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_ET_Eg, hdisj_Cut_Eg⟩),
          Finset.sum_union hdisj_ET_Cut]
        have s1 : (∑ e ∈ ET, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun e he => by simp [hcL_zero e he]
        have s3 : (∑ e ∈ Eg, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun e he => by
            have hm := hEg_int e he
            have htX : t e ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 hm.1
            have hhX : h e ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 hm.2
            simp [htX, hhX]
        have s2 : (∑ e ∈ Cut' t h S, if ¬ (t e ∈ XT ↔ h e ∈ XT) then 1 else 0) = A.card := by
          rw [← Finset.sum_coe_sort (Cut' t h S), ← Equiv.sum_comp cutE, Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hcX : (cycV i).1 ∉ XT := fun h => (Finset.mem_sdiff.mp (hXT_sub h)).2 (cycV i).2
          have hcapA : capAttach i ∈ XW ↔ i ∈ A := by simp [A]
          rcases hcut_adj i with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · rw [ht, hh]; by_cases hiA : i ∈ A <;> simp [hcapA, hcX, hcut_A_eq i, hiA]
          · rw [ht, hh]; by_cases hiA : i ∈ A <;> simp [hcapA, hcX, hcut_A_eq i, hiA]
        rw [s1, s2, s3, zero_add, add_zero]
      have hex_pair : ∃ i0 i1 : Fin k, i0 ∈ A ∧ i1 ∈ A ∧ Prev' k i1 = i0 := by
        by_cases h0in : (⟨0, by omega⟩ : W) ∈ XW
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, capAttach]
            exact h0in
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [capAttach]
            rw [dif_neg (by omega), dif_neg (by omega)]
            convert h0in
          · apply Fin.ext; dsimp [Prev']; rw [show 1 + k - 1 = k by omega, Nat.mod_self]
        · have hkin : (⟨k - 3, by omega⟩ : W) ∈ XW := by tauto
          refine ⟨⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩, ?_, ?_, ?_⟩
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [capAttach]
            rw [dif_neg (by omega), dif_neg (by omega)]
            convert hkin using 2
          · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [capAttach]
            rw [dif_neg (by omega), dif_pos rfl]
            exact hkin
          · apply Fin.ext; dsimp [Prev']
            rw [show (k - 1) + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
      obtain ⟨i0, i1, hi0A, hi1A, hp01⟩ := hex_pair
      have ha0 : (attT i0).1 ∈ XT := (hcut_A_eq i0).mpr hi0A
      have ha1 : (attT i1).1 ∈ XT := (hcut_A_eq i1).mpr hi1A
      have hXT_ne : XT.Nonempty := ⟨(attT i0).1, ha0⟩
      have hS_sub_compl : S ⊆ Finset.univ \ XT := fun v hvS =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvX => (Finset.mem_sdiff.mp (hXT_sub hvX)).2 hvS⟩
      have hcompl_cycle : HasCycle' t h (Finset.univ \ XT) := by
        rcases hS_hasCycle with ⟨g, hne, hsupp, hcirc⟩
        exact ⟨g, hne, fun e he => ⟨hS_sub_compl (hsupp e he).1, hS_sub_compl (hsupp e he).2⟩, hcirc⟩
      have hXT_nocyc : ¬ HasCycle' t h XT := fun hc => by
        have h6 := hcyc6 XT hc hcompl_cycle
        omega
      have hE_lt : (Finset.univ.filter (fun e : Fin m => t e ∈ XT ∧ h e ∈ XT)).card ≤ XT.card - 1 := by
        by_contra hge
        exact hXT_nocyc (hasCycle_of_le_card_edges t h XT hXT_ne (by
          have hpos : 0 < XT.card := Finset.card_pos.mpr hXT_ne; omega))
      have hsum_XT := sum_deg_eq_cut_add_two_internal t h XT
      have hsum3 : ∑ v ∈ XT, Deg' t h v = 3 * XT.card := by
        rw [Finset.sum_congr rfl fun v _ => hcu v]; simp [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hsum3] at hsum_XT
      have hXT_le : XT.card ≤ 3 := by omega
      have hE_eq : XT.card ≤ 1 ∨ (Finset.univ.filter (fun e : Fin m => t e ∈ XT ∧ h e ∈ XT)).card = XT.card - 1 := by
        omega
      exact cut_pair_conn_bound t h hk5 hgirth hnoloop hnopar S Eg cycV cycE cutE attT hEint_eq
        hcyc_adj hcut_adj i0 i1 hp01 XT hXT_sub ha0 ha1 hXT_le hsum_XT hE_eq (by omega)
  let eV' : V' ≃ Fin (nL + (k - 2)) := Equiv.sumCongr (Equiv.refl _) (Equiv.refl _) |>.trans finSumFinEquiv
  let eE' : E' ≃ Fin (mL + (k + (k - 3))) :=
    Equiv.sumCongr (Equiv.refl _) finSumFinEquiv |>.trans finSumFinEquiv
  let t'' : Fin (mL + (k + (k - 3))) → Fin (nL + (k - 2)) := fun e => eV' (t' (eE'.symm e))
  let h'' : Fin (mL + (k + (k - 3))) → Fin (nL + (k - 2)) := fun e => eV' (h' (eE'.symm e))
  have hG''_closed : Closed' t'' h'' := fun S'' h1 => by
    let S' : Finset V' := Finset.univ.filter (fun v : V' => eV' v ∈ S'')
    apply hG'_closed S'
    rw [← h1]
    unfold Cut'
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp eE']
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [S', t'', h'']
  have hG''_cubic : Cubic' t'' h'' := fun v'' => by
    let v' : V' := eV'.symm v''
    have hdeg_eq : Deg' t'' h'' v'' = Deg' t' h' v' := by
      unfold Deg'
      simp only [Finset.card_filter]
      congr 1
      · rw [← Equiv.sum_comp eE']
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [t'', v']
        simp only [Equiv.symm_apply_apply]
        congr 1; exact propext ⟨fun h => by rw [← h, eV'.symm_apply_apply],
          fun h => by rw [h, eV'.apply_symm_apply]⟩
      · rw [← Equiv.sum_comp eE']
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [h'', v']
        simp only [Equiv.symm_apply_apply]
        congr 1; exact propext ⟨fun h => by rw [← h, eV'.symm_apply_apply],
          fun h => by rw [h, eV'.apply_symm_apply]⟩
    exact hdeg_eq.trans (hG'_cubic v')
  have hG''_full : Full' t'' h'' := hmin (nL + (k - 2)) (mL + (k + (k - 3))) t'' h'' hn_lt hG''_closed hG''_cubic
  have hG'_full : Full' t' h' := full_of_equiv t'' h'' t' h' eV'.symm eE'.symm
    (fun e => by simp [t'']) (fun e => by simp [h'']) hG''_full
  obtain ⟨f', hf'_bal, hf'_nz⟩ := hG'_full
  let a : Fin k → K := fun i => f' (Sum.inr (Sum.inl i))
  let fL : Fin mL → K := fun eL => f' (Sum.inl eL)
  refine ⟨a, fun i => hf'_nz _, ?_, ?_⟩
  · have hsum_W : (∑ w : W, BI' t' h' f' (Sum.inr w)) = 0 :=
      Finset.sum_eq_zero fun w _ => hf'_bal (Sum.inr w)
    unfold BI' at hsum_W
    rw [Finset.sum_comm] at hsum_W
    have hsum_split : (∑ e : E', ∑ w : W,
        ((if t' e = Sum.inr w then f' e else (0 : K)) - (if h' e = Sum.inr w then f' e else 0))) =
        -(∑ i : Fin k, a i) := by
      dsimp only [E']
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have sL : (∑ eL : Fin mL, ∑ w : W,
          ((if t' (Sum.inl eL) = Sum.inr w then f' (Sum.inl eL) else (0 : K)) -
           (if h' (Sum.inl eL) = Sum.inr w then f' (Sum.inl eL) else 0))) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [t', h']
      have sA : (∑ i : Fin k, ∑ w : W,
          ((if t' (Sum.inr (Sum.inl i)) = Sum.inr w then f' (Sum.inr (Sum.inl i)) else (0 : K)) -
           (if h' (Sum.inr (Sum.inl i)) = Sum.inr w then f' (Sum.inr (Sum.inl i)) else 0))) =
          -(∑ i : Fin k, a i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [t', h', a]
        rw [Finset.sum_sub_distrib]
        have hs0 : (∑ w : W, if (Sum.inl (att i) : V') = Sum.inr w then f' (Sum.inr (Sum.inl i)) else (0 : K)) = 0 :=
          Finset.sum_eq_zero fun w _ => by simp
        have hs1 : (∑ w : W, if (Sum.inr (capAttach i) : V') = Sum.inr w then f' (Sum.inr (Sum.inl i)) else (0 : K)) =
            f' (Sum.inr (Sum.inl i)) := by
          rw [Finset.sum_eq_single (capAttach i) (fun w _ hw => by simp [show (Sum.inr (capAttach i) : V') ≠ Sum.inr w from fun h => hw (Sum.inr.inj h).symm])
            (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        rw [hs0, hs1, zero_sub]
      have sJ : (∑ j : J, ∑ w : W,
          ((if t' (Sum.inr (Sum.inr j)) = Sum.inr w then f' (Sum.inr (Sum.inr j)) else (0 : K)) -
           (if h' (Sum.inr (Sum.inr j)) = Sum.inr w then f' (Sum.inr (Sum.inr j)) else 0))) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          dsimp only [t', h']
          rw [Finset.sum_sub_distrib,
            Finset.sum_eq_single (⟨j.1, by omega⟩ : W)
              (fun w _ hw => by simp [show (Sum.inr ⟨j.1, by omega⟩ : V') ≠ Sum.inr w from fun h => hw (Sum.inr.inj h).symm])
              (fun h => (h (Finset.mem_univ _)).elim),
            Finset.sum_eq_single (⟨j.1 + 1, by omega⟩ : W)
              (fun w _ hw => by simp [show (Sum.inr ⟨j.1 + 1, by omega⟩ : V') ≠ Sum.inr w from fun h => hw (Sum.inr.inj h).symm])
              (fun h => (h (Finset.mem_univ _)).elim)]
          simp
      rw [sL, sA, sJ, zero_add, add_zero]
    rw [hsum_split] at hsum_W
    exact neg_eq_zero.mp hsum_W
  · unfold Npole
    apply Nat.succ_le_iff.mpr
    rw [Finset.card_pos]
    refine ⟨fL, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun eL => hf'_nz _, fun vL => ?_⟩
    have hbv := hf'_bal (Sum.inl vL)
    unfold BI' at hbv ⊢
    dsimp only [E'] at hbv
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hbv
    have sL : (∑ eL : Fin mL,
        ((if t' (Sum.inl eL) = Sum.inl vL then f' (Sum.inl eL) else (0 : K)) -
         (if h' (Sum.inl eL) = Sum.inl vL then f' (Sum.inl eL) else 0))) =
        ∑ eL : Fin mL, ((if tL eL = vL then fL eL else (0 : K)) - (if hL eL = vL then fL eL else 0)) := by
      refine Finset.sum_congr rfl fun eL _ => ?_
      dsimp only [t', h', fL]
      have ht_if : (if (Sum.inl (tL eL) : V') = Sum.inl vL then f' (Sum.inl eL) else (0 : K)) =
          if tL eL = vL then f' (Sum.inl eL) else 0 := by simp
      have hh_if : (if (Sum.inl (hL eL) : V') = Sum.inl vL then f' (Sum.inl eL) else (0 : K)) =
          if hL eL = vL then f' (Sum.inl eL) else 0 := by simp
      rw [ht_if, hh_if]
    have sA : (∑ i : Fin k,
        ((if t' (Sum.inr (Sum.inl i)) = Sum.inl vL then f' (Sum.inr (Sum.inl i)) else (0 : K)) -
         (if h' (Sum.inr (Sum.inl i)) = Sum.inl vL then f' (Sum.inr (Sum.inl i)) else 0))) =
        ∑ i : Fin k, if att i = vL then a i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [t', h', a]
      have ht_if : (if (Sum.inl (att i) : V') = Sum.inl vL then f' (Sum.inr (Sum.inl i)) else (0 : K)) =
          if att i = vL then f' (Sum.inr (Sum.inl i)) else 0 := by simp
      have hh_if : (if (Sum.inr (capAttach i) : V') = Sum.inl vL then f' (Sum.inr (Sum.inl i)) else (0 : K)) = 0 := by simp
      rw [ht_if, hh_if, sub_zero]
    have sJ : (∑ j : J,
        ((if t' (Sum.inr (Sum.inr j)) = Sum.inl vL then f' (Sum.inr (Sum.inr j)) else (0 : K)) -
         (if h' (Sum.inr (Sum.inr j)) = Sum.inl vL then f' (Sum.inr (Sum.inr j)) else 0))) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [t', h']
    rw [sL, sA, sJ, add_zero] at hbv
    exact hbv

end Conjectures.FiveFlow.CycleExteriorTreeCapProof