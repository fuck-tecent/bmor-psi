import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore_P05
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedCertCheck
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge_P02

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical Topology

open Complex MeasureTheory Set Filter ArithmeticFunction

noncomputable section

private theorem swUpdGapRow28_sound {cap : ℕ} (coeffHi : ℤ) (kStart shift addFirst addStop : ℕ)
    (cur old : List ℤ) (cReal : ℝ) (cF oF : ℕ → ℝ)
    (hc0 : 0 ≤ cReal) (hc : cReal ≤ (coeffHi : ℝ) / (SW28 : ℝ))
    (hcl : cur.length = cap + 1) (hol : old.length = cap + 1)
    (ho : ∀ k (hk : k < cap + 1), 0 ≤ oF k ∧ oF k ≤ (old[k]'(hol ▸ hk) : ℝ) / (SW28 : ℝ))
    (hcf : ∀ k (hk : k < cap + 1), cF k ≤ (cur[k]'(hcl ▸ hk) : ℝ) / (SW28 : ℝ))
    (_hsh : shift ≤ kStart) :
    let out := swUpdGapRow28 coeffHi kStart shift addFirst addStop cur old
    ∃ hout : out.length = cap + 1,
    ∀ k (hk : k < cap + 1),
      cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) +
        (if addFirst ≤ k ∧ k < addStop then cReal else 0) ≤ (out[k]'(hout ▸ hk) : ℝ) / (SW28 : ℝ) := by
  have hgo : ∀ (k : ℕ) (cs os acc : List ℤ),
      k + cs.length = cap + 1 →
      ∀ (hacc : acc.length = k),
      os = old.drop (k - shift) →
      (∀ j (hj : j < k),
        cF j + (if kStart ≤ j then cReal * oF (j - shift) else 0) +
          (if addFirst ≤ j ∧ j < addStop then cReal else 0) ≤
          (acc.reverse[j]'(by rw [List.length_reverse, hacc]; exact hj) : ℝ) / (SW28 : ℝ)) →
      (∀ j (hj : j < cs.length), cF (k + j) ≤ (cs[j] : ℝ) / (SW28 : ℝ)) →
      let out := swUpdGapRow28.go coeffHi kStart shift addFirst addStop k cs os acc
      ∃ hout : out.length = cap + 1,
      ∀ j (hj : j < cap + 1),
        cF j + (if kStart ≤ j then cReal * oF (j - shift) else 0) +
          (if addFirst ≤ j ∧ j < addStop then cReal else 0) ≤ (out[j]'(hout ▸ hj) : ℝ) / (SW28 : ℝ) := by
    intro k cs
    induction cs generalizing k with
    | nil =>
      intro os acc hlen hacc _ hprev _
      simp only [List.length_nil, Nat.add_zero] at hlen
      subst hlen
      exact ⟨by simp [swUpdGapRow28.go, hacc], fun j hj => by simpa [swUpdGapRow28.go] using hprev j hj⟩
    | cons cVal cs' ih =>
      intro os acc hlen hacc hos hprev hcur
      unfold swUpdGapRow28.go
      set v1 : ℤ := if kStart ≤ k then match (generalizing := false) os with | [] => cVal | oVal :: _ => cVal + mulHi28 coeffHi oVal else cVal
      set v2 : ℤ := if addFirst ≤ k && k < addStop then v1 + coeffHi else v1
      have hlen' : k + cs'.length = cap := by simp only [List.length_cons] at hlen; lia
      have hv1 : cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) ≤ (v1 : ℝ) / (SW28 : ℝ) := by
        dsimp [v1]
        by_cases hks : kStart ≤ k
        · simp only [hks, ↓reduceIte]
          have hlt_old : k - shift < old.length := by lia
          have hos_ne : os ≠ [] := by rw [hos]; intro h; have := congrArg List.length h; simp at this; lia
          rcases List.exists_cons_of_ne_nil hos_ne with ⟨oVal, os', hos_eq⟩
          simp only [hos_eq]
          have hoVal : oVal = old[k - shift] := by
            have h1 : (oVal :: os')[0]? = (old.drop (k - shift))[0]? := by rw [← hos_eq, hos]
            simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hlt_old] at h1
            exact Option.some.inj h1
          rw [hoVal]
          have h0c := hcur 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0c
          have ho_bd := ho (k - shift) (by lia)
          have hmul := mulHi28_sound hc0 ho_bd.1 hc ho_bd.2
          push_cast; rw [add_div]; linarith
        · simp only [hks, ↓reduceIte, add_zero]
          have h0c := hcur 0 (by simp)
          simpa using h0c
      have hv2 : cF k + (if kStart ≤ k then cReal * oF (k - shift) else 0) +
          (if addFirst ≤ k ∧ k < addStop then cReal else 0) ≤ (v2 : ℝ) / (SW28 : ℝ) := by
        dsimp [v2]
        by_cases ha : addFirst ≤ k ∧ k < addStop
        · simp only [ha.1, ha.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
          push_cast; rw [add_div]; linarith [hv1, hc]
        · have hfl : (decide (addFirst ≤ k) && decide (k < addStop)) = false := by
            rw [Bool.and_eq_false_iff]; by_cases h1 : addFirst ≤ k
            · right; exact decide_eq_false (fun h2 => ha ⟨h1, h2⟩)
            · left; exact decide_eq_false h1
          simp only [ha, hfl, Bool.false_eq_true, ↓reduceIte, add_zero]; exact hv1
      have hos_next : (if k < shift then os else os.drop 1) = old.drop (k + 1 - shift) := by
        rw [hos, List.drop_drop]
        by_cases hks : k < shift
        · simp only [hks, ↓reduceIte, show k - shift = 0 by lia, show k + 1 - shift = 0 by lia]
        · simp only [hks, ↓reduceIte, show k - shift + 1 = k + 1 - shift by lia]
      dsimp only
      exact ih (k + 1) (if k < shift then os else os.drop 1) (v2 :: acc)
        (by lia) (by simp [hacc]) hos_next
        (fun j hj => by
          simp only [List.reverse_cons]
          by_cases hjk : j < k
          · rw [List.getElem_append_left (by rw [List.length_reverse]; lia)]
            exact hprev j hjk
          · have heq : j = k := by lia
            subst heq
            rw [List.getElem_append_right (by rw [List.length_reverse]; lia)]
            simp only [List.length_reverse, hacc, Nat.sub_self, List.getElem_singleton]
            exact hv2)
        (fun j hj => by
          have := hcur (j + 1) (by simp; lia)
          simpa [show k + (j + 1) = k + 1 + j by lia] using this)
  exact hgo 0 cur old [] (by lia) rfl (by simp) (fun j hj => by simp at hj)
    (fun j hj => by simpa using hcf j (by lia))

private theorem swAddGapBin28_fold_sound {gAll : ℕ → ℝ} {ps : List ℕ}
    {j cap rMax : ℕ} {tp0 tm0 : ℕ → ℝ} {st0 st1 coeffsL : List ℤ}
    (hj1 : 1 ≤ j) (hps_nn : ∀ p ∈ ps, 0 ≤ gAll p)
    (hnn0 : (∀ k, 0 ≤ tp0 k) ∧ (∀ k, 0 ≤ tm0 k))
    (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1)
    (hst0 : ∀ k (hk : k < cap + 1), tp0 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hst1 : ∀ k (hk : k < cap + 1), tm0 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hlen_coeffs : coeffsL.length ≤ rMax)
    (hconv : ∀ r, 1 ≤ r → r ≤ rMax → elemSymReal gAll ps r ≤
      if h : r - 1 < coeffsL.length then (coeffsL[r - 1] : ℝ) / (SW28 : ℝ) else 0) :
    let out := (coeffsL.foldl (fun ((c0, c1), r) coeffHi =>
      if coeffHi == 0 then ((c0, c1), r + 1)
      else
        let shift := r * j
        let k0 := swMinCap 0 r j
        let k1 := swMinCap 1 r j
        let addEnd := min st0.length ((r + 2) * j + 1)
        let old0 := if r % 2 == 1 then st1 else st0
        let old1 := if r % 2 == 1 then st0 else st1
        let (f0, e0) := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) j, addEnd) else (st0.length, 0)
        let (f1, e1) := if r % 2 == 0 then (swMinCap 1 (r - 1) j, addEnd) else (st0.length, 0)
        ((swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0, swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1), r + 1))
      ((st0, st1), 1)).1
    ∃ hol0 : out.1.length = cap + 1, ∃ hol1 : out.2.length = cap + 1,
    (∀ k (hk : k < cap + 1),
      tp0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      (out.1[k]'(hol0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
    (∀ k (hk : k < cap + 1),
      tm0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      (out.2[k]'(hol1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
  have hfold : ∀ (cs : List ℤ) (r0 : ℕ) (c0 c1 : List ℤ),
      1 ≤ r0 → ∀ (hlen : r0 - 1 + cs.length = coeffsL.length),
      (∀ i (hi : i < cs.length), cs[i] = coeffsL[r0 - 1 + i]'(by lia)) →
      ∀ (hc0l : c0.length = cap + 1) (hc1l : c1.length = cap + 1),
      (∀ k (hk : k < cap + 1),
        tp0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
          ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
           (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (c0[k]'(hc0l ▸ hk) : ℝ) / (SW28 : ℝ)) →
      (∀ k (hk : k < cap + 1),
        tm0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
          ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
           (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (c1[k]'(hc1l ▸ hk) : ℝ) / (SW28 : ℝ)) →
      let out := (cs.foldl (fun ((c0, c1), r) coeffHi =>
        if coeffHi == 0 then ((c0, c1), r + 1)
        else
          let shift := r * j
          let k0 := swMinCap 0 r j
          let k1 := swMinCap 1 r j
          let addEnd := min st0.length ((r + 2) * j + 1)
          let old0 := if r % 2 == 1 then st1 else st0
          let old1 := if r % 2 == 1 then st0 else st1
          let (f0, e0) := if r % 2 == 1 then (if r == 1 then 0 else swMinCap 0 (r - 1) j, addEnd) else (st0.length, 0)
          let (f1, e1) := if r % 2 == 0 then (swMinCap 1 (r - 1) j, addEnd) else (st0.length, 0)
          ((swUpdGapRow28 coeffHi k0 shift f0 e0 c0 old0, swUpdGapRow28 coeffHi k1 shift f1 e1 c1 old1), r + 1))
        ((c0, c1), r0)).1
      ∃ hol0 : out.1.length = cap + 1, ∃ hol1 : out.2.length = cap + 1,
      (∀ k (hk : k < cap + 1),
        tp0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
          ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
           (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (out.1[k]'(hol0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
      (∀ k (hk : k < cap + 1),
        tm0 k + ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
          ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
           (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
        (out.2[k]'(hol1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
    intro cs
    induction cs with
    | nil =>
      intro r0 c0 c1 hr0 hlen _ hc0l hc1l hc0 hc1
      have hr0_eq : Finset.Ico 1 r0 = Finset.Icc 1 coeffsL.length := by ext r; simp at hlen ⊢; lia
      exact ⟨hc0l, hc1l, fun k hk => by simpa [hr0_eq] using hc0 k hk, fun k hk => by simpa [hr0_eq] using hc1 k hk⟩
    | cons ch cs' ih =>
      intro r0 c0 c1 hr0 hlen hcs hc0l hc1l hc0 hc1
      simp only [List.foldl_cons]
      have hlen_lt : r0 - 1 < coeffsL.length := by simp only [List.length_cons] at hlen; lia
      have hlen_next : r0 + 1 - 1 + cs'.length = coeffsL.length := by simp only [List.length_cons] at hlen; lia
      have hr0_le : r0 ≤ rMax := by simp only [List.length_cons] at hlen; lia
      have hj_pos : 0 < j := Nat.lt_of_lt_of_le Nat.zero_lt_one hj1
      have hch_eq : ch = coeffsL[r0 - 1]'hlen_lt := by
        have h0 := hcs 0 (by simp)
        simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
      have hcs_next : ∀ i (hi : i < cs'.length), cs'[i] = coeffsL[r0 + 1 - 1 + i]'(by lia) := fun i hi => by
        have h1 := hcs (i + 1) (by simp only [List.length_cons]; exact Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h1
        have hidx : r0 - 1 + (i + 1) = r0 + 1 - 1 + i := by lia
        simpa only [hidx] using h1
      have he_le : elemSymReal gAll ps r0 ≤ (ch : ℝ) / (SW28 : ℝ) := by
        have := hconv r0 hr0 hr0_le
        simp only [hlen_lt, ↓reduceDIte] at this
        rwa [hch_eq]
      have he_nn : 0 ≤ elemSymReal gAll ps r0 := elemSymReal_nonneg ps hps_nn r0
      have hIco_step : ∀ F : ℕ → ℝ,
          ∑ r ∈ Finset.Ico 1 (r0 + 1), F r = (∑ r ∈ Finset.Ico 1 r0, F r) + F r0 := fun F =>
        Finset.sum_Ico_succ_top hr0 F
      by_cases hch0 : ch = 0
      · simp only [hch0, beq_self_eq_true, ↓reduceIte]
        have he0 : elemSymReal gAll ps r0 = 0 := by
          rw [hch0, Int.cast_zero, zero_div] at he_le; exact le_antisymm he_le he_nn
        exact ih (r0 + 1) c0 c1 (Nat.le_succ_of_le hr0) hlen_next hcs_next
          hc0l hc1l
          (fun k hk => by rw [hIco_step, he0, zero_mul, add_zero]; exact hc0 k hk)
          (fun k hk => by rw [hIco_step, he0, zero_mul, add_zero]; exact hc1 k hk)
      · simp only [beq_false_of_ne hch0, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hu0l, hu0b⟩ := swUpdGapRow28_sound ch (swMinCap 0 r0 j) (r0 * j)
          (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1
          (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2
          c0 (if r0 % 2 == 1 then st1 else st0)
          (elemSymReal gAll ps r0)
          (fun k => tp0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
            ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
             (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)))
          (if r0 % 2 = 1 then tm0 else tp0)
          he_nn he_le hc0l (by split_ifs <;> assumption)
          (fun k hk => by
            by_cases hodd : r0 % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]; exact ⟨hnn0.2 k, hst1 k hk⟩
            · simp only [hodd, beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]; exact ⟨hnn0.1 k, hst0 k hk⟩)
          hc0 (swMinCap_ge_one hr0 hj_pos)
        obtain ⟨hu1l, hu1b⟩ := swUpdGapRow28_sound ch (swMinCap 1 r0 j) (r0 * j)
          (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1
          (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2
          c1 (if r0 % 2 == 1 then st0 else st1)
          (elemSymReal gAll ps r0)
          (fun k => tm0 k + ∑ r ∈ Finset.Ico 1 r0, elemSymReal gAll ps r *
            ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
             (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)))
          (if r0 % 2 = 1 then tp0 else tm0)
          he_nn he_le hc1l (by split_ifs <;> assumption)
          (fun k hk => by
            by_cases hodd : r0 % 2 = 1
            · simp only [hodd, beq_self_eq_true, ↓reduceIte]; exact ⟨hnn0.1 k, hst0 k hk⟩
            · simp only [hodd, beq_false_of_ne hodd, Bool.false_eq_true, ↓reduceIte]; exact ⟨hnn0.2 k, hst1 k hk⟩)
          hc1 (swMinCap_ge_one hr0 hj_pos)
        exact ih (r0 + 1) _ _ (Nat.le_succ_of_le hr0) hlen_next hcs_next
          hu0l hu1l
          (fun k hk => by
            have h := hu0b k hk
            rw [hIco_step]
            have hcond_eq :
                ((if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1 ≤ k ∧
                 k < (if r0 % 2 == 1 then (if r0 == 1 then 0 else swMinCap 0 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2) ↔
                (r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1) := by
              by_cases hodd : r0 % 2 = 1
              · simp only [hodd, beq_self_eq_true, ↓reduceIte, true_and, hl0, lt_min_iff, hk]
                by_cases hr1eq : r0 = 1
                · simp only [hr1eq, beq_self_eq_true, ↓reduceIte]
                · simp only [hr1eq, beq_false_of_ne hr1eq, Bool.false_eq_true, ↓reduceIte]
              · simp [beq_false_of_ne hodd, hodd]
            have hrw :
                elemSymReal gAll ps r0 *
                  ((if swMinCap 0 r0 j ≤ k then (if r0 % 2 = 1 then tm0 else tp0) (k - r0 * j) else 0) +
                   (if r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1 then 1 else 0)) =
                (if swMinCap 0 r0 j ≤ k then elemSymReal gAll ps r0 * (if r0 % 2 = 1 then tm0 else tp0) (k - r0 * j) else 0) +
                (if r0 % 2 = 1 ∧ (if r0 = 1 then 0 else swMinCap 0 (r0 - 1) j) ≤ k ∧ k < (r0 + 2) * j + 1 then elemSymReal gAll ps r0 else 0) := by
              split_ifs <;> ring
            rw [hrw]; simp only [hcond_eq] at h; linarith)
          (fun k hk => by
            have h := hu1b k hk
            rw [hIco_step]
            have hcond_eq :
                ((if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).1 ≤ k ∧
                 k < (if r0 % 2 == 0 then (swMinCap 1 (r0 - 1) j, min st0.length ((r0 + 2) * j + 1)) else (st0.length, 0)).2) ↔
                (r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1) := by
              by_cases hev : r0 % 2 = 0
              · simp only [hev, beq_self_eq_true, ↓reduceIte, true_and, hl0, lt_min_iff, hk]
              · simp [beq_false_of_ne hev, hev]
            have hrw :
                elemSymReal gAll ps r0 *
                  ((if swMinCap 1 r0 j ≤ k then (if r0 % 2 = 1 then tp0 else tm0) (k - r0 * j) else 0) +
                   (if r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1 then 1 else 0)) =
                (if swMinCap 1 r0 j ≤ k then elemSymReal gAll ps r0 * (if r0 % 2 = 1 then tp0 else tm0) (k - r0 * j) else 0) +
                (if r0 % 2 = 0 ∧ swMinCap 1 (r0 - 1) j ≤ k ∧ k < (r0 + 2) * j + 1 then elemSymReal gAll ps r0 else 0) := by
              split_ifs <;> ring
            rw [hrw]; simp only [hcond_eq] at h; linarith)
  exact hfold coeffsL 1 st0 st1 le_rfl (by simp) (fun i hi => by simp) hl0 hl1
    (fun k hk => by simpa using hst0 k hk) (fun k hk => by simpa using hst1 k hk)

private theorem swAddGapBin28_sound {stepInv cutoff cap j : ℕ} {binOf : ℕ → SwBin18}
    (hcut : 3 * cutoff < cap) (hj1 : 1 ≤ j) (hjcut : j ≤ cutoff)
    (hbv : SwBin18Valid stepInv j (binOf j))
    (rest : List (ℕ × ℕ)) (hrest : ∀ q ∈ rest, 0 ≤ 1 / ((q.1 : ℝ) - 1) ∧ 1 / ((q.1 : ℝ) - 1) < 1)
    (st0 st1 : List ℤ) (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1)
    (hst0 : ∀ k (hk : k < cap + 1), (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) rest).1 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ))
    (hst1 : ∀ k (hk : k < cap + 1), (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) rest).2 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ)) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let binList : List (ℕ × ℕ) :=
      ((binOf j).small ++ ((swBinPrimes stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
    let b := binOf j
    let rMax := cap / j
    let coeffs := convolveElem28 (exactElemTail28 b.small rMax) (swBinElemCoeffs28 b.restMassHi28 rMax) rMax
    let res := swAddGapBin28 st0 st1 j coeffs b.survLo28
    ∃ hrl0 : res.1.length = cap + 1, ∃ hrl1 : res.2.length = cap + 1,
    (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).1 k ≤ (res.1[k]'(hrl0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
    (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).2 k ≤ (res.2[k]'(hrl1 ▸ hk) : ℝ) / (SW28 : ℝ)) := by
  intro gAll binList b rMax coeffs res
  set psS := b.small
  set psR := (swBinPrimes stepInv j \ b.small.toFinset).sort (· ≤ ·)
  set ps := psS ++ psR
  have hps_perm : ∀ p, p ∈ ps ↔ p ∈ swBinPrimes stepInv j := fun p => by
    simp only [ps, psS, psR, List.mem_append, Finset.mem_sort, Finset.mem_sdiff, List.mem_toFinset]
    constructor
    · rintro (h | ⟨h, _⟩); exact hbv.small_sub p h; exact h
    · intro hp; by_cases hm : p ∈ b.small; exact Or.inl hm; exact Or.inr ⟨hp, hm⟩
  have hps_nodup : ps.Nodup := by
    refine List.nodup_append.mpr ⟨hbv.small_nodup, Finset.sort_nodup _ _, fun p h1 q h2 heq => ?_⟩
    subst heq
    have := (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp h2)).2
    exact this (List.mem_toFinset.mpr h1)
  have hps_g : ∀ p ∈ ps, 0 ≤ gAll p ∧ gAll p < 1 := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp ((hps_perm p).mp hp)).2.2.1
    dsimp [gAll]
    exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hS_prod : (ps.map (fun p => 1 - gAll p)).prod =
      ∏ p ∈ swBinPrimes stepInv j, (1 - (1 : ℝ) / ((p : ℝ) - 1)) := by
    have hto : ps.toFinset = swBinPrimes stepInv j := by ext p; simp [hps_perm]
    rw [← hto, List.prod_toFinset _ hps_nodup]
  have hsurv_le : (b.survLo28 : ℝ) / (SW28 : ℝ) ≤ (ps.map (fun p => 1 - gAll p)).prod := by
    rw [hS_prod]; exact hbv.survLo_le
  have hsT := exactElemTail28_sound (fun p hp => by
    have := (Finset.mem_filter.mp (hbv.small_sub p hp)).2.2.1; lia) rMax
  have hR_sum : (psR.map gAll).sum ≤ (b.restMassHi28 : ℝ) / (SW28 : ℝ) := by
    have hto : psR.toFinset = swBinPrimes stepInv j \ b.small.toFinset := by
      ext p; simp [psR]
    have hnd : psR.Nodup := Finset.sort_nodup _ _
    rw [← List.sum_toFinset _ hnd, hto]
    exact hbv.restMass_ge
  have hR_g : ∀ p ∈ psR, 0 ≤ gAll p := fun p hp => (hps_g p (List.mem_append_right psS hp)).1
  have hR_sum_nn : 0 ≤ (psR.map gAll).sum := List.sum_nonneg fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hR_g p hp
  have hrBd : ∀ r, 1 ≤ r → r ≤ rMax →
      elemSymReal gAll psR r ≤
        if h : r - 1 < (swBinElemCoeffs28 b.restMassHi28 rMax).length
        then ((swBinElemCoeffs28 b.restMassHi28 rMax)[r - 1] : ℝ) / (SW28 : ℝ) else 0 := by
    intro r hr1 hrm
    have h1 := elemSymReal_le_pow_div_factorial psR hR_g r
    have hsw := swBinElemCoeffs28_sound hR_sum_nn hR_sum rMax
    by_cases hmpos : 0 < b.restMassHi28
    · obtain ⟨hlen, hbd⟩ := hsw.2 (by lia) hmpos
      simp only [show r - 1 < (swBinElemCoeffs28 b.restMassHi28 rMax).length by lia, ↓reduceDIte]
      have hb := hbd (r - 1) (by lia)
      rw [Nat.sub_add_cancel hr1] at hb
      exact h1.trans hb
    · have hzero : (psR.map gAll).sum = 0 := by
        have hle0 : (b.restMassHi28 : ℝ) / (SW28 : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by lia : b.restMassHi28 ≤ 0)) SW28_real_pos.le
        exact le_antisymm (hR_sum.trans hle0) hR_sum_nn
      rw [hsw.1 (Or.inr (by lia))]
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceDIte]
      rw [hzero, zero_pow (by lia), zero_div] at h1
      exact h1
  have hconv := convolveElem28_sound (fun p hp => (hps_g p (List.mem_append_left psR hp)).1) hR_g
    hsT.1 hsT.2 hrBd
  have hgap := rosserExpectedGap_sameCost_le (by lia : 0 < j) ps rest hps_g hrest
  set tp0 := (rosserExpectedGap gAll rest).1
  set tm0 := (rosserExpectedGap gAll rest).2
  have hnn0 := rosserExpectedGap_nonneg (g := gAll) rest hrest
  have hrMax_ge3 : 3 ≤ rMax := by
    dsimp [rMax]
    have : 3 * j ≤ cap := by lia
    exact (Nat.le_div_iff_mul_le (by lia)).mpr this
  have hlen_coeffs : coeffs.length ≤ rMax := by
    dsimp [coeffs, convolveElem28]
    split_ifs <;> simp
  dsimp only [res]
  suffices haux : ∀ (coeffsL : List ℤ), coeffsL.length ≤ rMax →
      (∀ r, 1 ≤ r → r ≤ rMax → elemSymReal gAll ps r ≤
        if h : r - 1 < coeffsL.length then (coeffsL[r - 1] : ℝ) / (SW28 : ℝ) else 0) →
      ∃ hrl0 : (swAddGapBin28 st0 st1 j coeffsL b.survLo28).1.length = cap + 1,
      ∃ hrl1 : (swAddGapBin28 st0 st1 j coeffsL b.survLo28).2.length = cap + 1,
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).1 k ≤
        ((swAddGapBin28 st0 st1 j coeffsL b.survLo28).1[k]'(hrl0 ▸ hk) : ℝ) / (SW28 : ℝ)) ∧
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll (binList ++ rest)).2 k ≤
        ((swAddGapBin28 st0 st1 j coeffsL b.survLo28).2[k]'(hrl1 ▸ hk) : ℝ) / (SW28 : ℝ)) from
    haux coeffs hlen_coeffs hconv
  intro coeffsL hlen_coeffs hconv
  have htrunc0 : ∀ k, k < cap + 1 →
      ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := by
    intro k hk
    set T0 : ℕ → ℝ := fun r => elemSymReal gAll ps r *
      ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
       (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0))
    have hT0_nn : ∀ r, 0 ≤ T0 r := fun r => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
      (add_nonneg (by split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl) (by split_ifs <;> norm_num))
    have hT0_zero : ∀ r, coeffsL.length < r → T0 r = 0 := fun r hr => by
      by_cases hrm : r ≤ rMax
      · have hc := hconv r (by lia) hrm
        simp only [show ¬ r - 1 < coeffsL.length by lia, ↓reduceDIte] at hc
        have he0 : elemSymReal gAll ps r = 0 := le_antisymm hc (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        dsimp only [T0]; rw [he0, zero_mul]
      · have hrj_gt : cap < r * j := by
          have h1 : (cap / j + 1) * j ≤ r * j := Nat.mul_le_mul_right j (by lia)
          have h2 : cap < (cap / j + 1) * j := by
            rw [Nat.add_mul, Nat.one_mul]
            have hdm := Nat.div_add_mod cap j
            have hmlt := Nat.mod_lt cap (by lia : 0 < j)
            rw [Nat.mul_comm] at hdm; lia
          exact lt_of_lt_of_le h2 h1
        have h1 : ¬ swMinCap 0 r j ≤ k := by have := swMinCap_ge_one (side := 0) (by lia : 1 ≤ r) (by lia : 0 < j); lia
        have h2 : ¬ (r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1) := by
          rintro ⟨hodd, hle, _⟩
          have hne1 : r ≠ 1 := by lia
          simp only [hne1, ↓reduceIte] at hle
          unfold swMinCap at hle
          have hrm1 : 2 * ((r - 1 - 1) / 2) + 3 = r := by lia
          rw [hrm1] at hle; lia
        dsimp only [T0]; simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    by_cases hle : ps.length ≤ coeffsL.length
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) (fun r _ _ => hT0_nn r)
    · apply le_of_eq; symm
      exact Finset.sum_subset (Finset.Icc_subset_Icc_right (by lia)) fun r hr_mem hnot =>
        hT0_zero r (by simp only [Finset.mem_Icc] at hr_mem hnot; lia)
  have htrunc1 : ∀ k, k < cap + 1 →
      ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) ≤
      ∑ r ∈ Finset.Icc 1 coeffsL.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := by
    intro k hk
    set T1 : ℕ → ℝ := fun r => elemSymReal gAll ps r *
      ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
       (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0))
    have hT1_nn : ∀ r, 0 ≤ T1 r := fun r => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
      (add_nonneg (by split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl) (by split_ifs <;> norm_num))
    have hT1_zero : ∀ r, coeffsL.length < r → T1 r = 0 := fun r hr => by
      by_cases hrm : r ≤ rMax
      · have hc := hconv r (by lia) hrm
        simp only [show ¬ r - 1 < coeffsL.length by lia, ↓reduceDIte] at hc
        have he0 : elemSymReal gAll ps r = 0 := le_antisymm hc (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        dsimp only [T1]; rw [he0, zero_mul]
      · have hrj_gt : cap < r * j := by
          have h1 : (cap / j + 1) * j ≤ r * j := Nat.mul_le_mul_right j (by lia)
          have h2 : cap < (cap / j + 1) * j := by
            rw [Nat.add_mul, Nat.one_mul]
            have hdm := Nat.div_add_mod cap j
            have hmlt := Nat.mod_lt cap (by lia : 0 < j)
            rw [Nat.mul_comm] at hdm; lia
          exact lt_of_lt_of_le h2 h1
        have h1 : ¬ swMinCap 1 r j ≤ k := by have := swMinCap_ge_one (side := 1) (by lia : 1 ≤ r) (by lia : 0 < j); lia
        have h2 : ¬ (r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1) := by
          rintro ⟨hev, hle, _⟩
          have hr4 : 4 ≤ r := by lia
          unfold swMinCap at hle
          have hne1 : (r - 1 == 1) = false := beq_false_of_ne (by lia)
          simp only [hne1, Bool.false_eq_true, ↓reduceIte] at hle
          have hrm1 : 2 * ((r - 1 - 2) / 2) + 4 = r := by lia
          rw [hrm1] at hle; lia
        dsimp only [T1]; simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    by_cases hle : ps.length ≤ coeffsL.length
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) (fun r _ _ => hT1_nn r)
    · apply le_of_eq; symm
      exact Finset.sum_subset (Finset.Icc_subset_Icc_right (by lia)) fun r hr_mem hnot =>
        hT1_zero r (by simp only [Finset.mem_Icc] at hr_mem hnot; lia)
  unfold swAddGapBin28
  have hsurv_pos : 0 < b.survLo28 := hbv.survLo_pos
  have hfl : (j == 0 || st0.length == 0 || bleInt b.survLo28 0) = false := by
    simp [beq_false_of_ne (by lia : j ≠ 0), hl0, bleInt_eq, decide_eq_false (by lia : ¬ b.survLo28 ≤ 0)]
  simp only [hfl, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hrl0, hrl1, hbd0, hbd1⟩ :=
    swAddGapBin28_fold_sound hj1 (fun p hp => (hps_g p hp).1) hnn0 hl0 hl1 hst0 hst1 hlen_coeffs hconv
  refine ⟨by rw [List.length_map]; exact hrl0, by rw [List.length_map]; exact hrl1, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem_map]
    have hnum_nn : 0 ≤ tp0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 0 r j ≤ k then (if r % 2 = 1 then tm0 else tp0) (k - r * j) else 0) +
         (if r % 2 = 1 ∧ (if r = 1 then 0 else swMinCap 0 (r - 1) j) ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := add_nonneg (hnn0.1 k) (Finset.sum_nonneg fun r _ => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        (add_nonneg (by split_ifs; exact hnn0.2 _; exact hnn0.1 _; exact le_rfl) (by split_ifs <;> norm_num)))
    have hdiv := divHi28_sound hnum_nn hbv.survLo_pos ((add_le_add le_rfl (htrunc0 k hk)).trans (hbd0 k hk)) hsurv_le
    exact (hgap.1 k).trans (by rw [one_div_mul_eq_div]; exact hdiv)
  · rw [List.getElem_map]
    have hnum_nn : 0 ≤ tm0 k + ∑ r ∈ Finset.Icc 1 ps.length, elemSymReal gAll ps r *
        ((if swMinCap 1 r j ≤ k then (if r % 2 = 1 then tp0 else tm0) (k - r * j) else 0) +
         (if r % 2 = 0 ∧ swMinCap 1 (r - 1) j ≤ k ∧ k < (r + 2) * j + 1 then 1 else 0)) := add_nonneg (hnn0.2 k) (Finset.sum_nonneg fun r _ => mul_nonneg (elemSymReal_nonneg ps (fun p hp => (hps_g p hp).1) r)
        (add_nonneg (by split_ifs; exact hnn0.1 _; exact hnn0.2 _; exact le_rfl) (by split_ifs <;> norm_num)))
    have hdiv := divHi28_sound hnum_nn hbv.survLo_pos ((add_le_add le_rfl (htrunc1 k hk)).trans (hbd1 k hk)) hsurv_le
    exact (hgap.2 k).trans (by rw [one_div_mul_eq_div]; exact hdiv)

theorem runSwGapDp28_sound {stepInv cutoff cap : ℕ} {binOf : ℕ → SwBin18} {gap28 : ℤ}
    (_hsi : 0 < stepInv) (hcut : 3 * cutoff < cap)
    (hvalid : ∀ j ∈ Finset.Icc 1 cutoff, SwBin18Valid stepInv j (binOf j))
    (hrun : runSwGapDp28 binOf cutoff cap = some gap28) :
    let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
    let binList (j : ℕ) : List (ℕ × ℕ) :=
      ((binOf j).small ++ ((swBinPrimes stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
    let allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
    (rosserExpectedGap gAll allPrimes).1 cap ≤ (gap28 : ℝ) / (SW28 : ℝ) := by
  intro gAll binList allPrimes
  have hloop : ∀ (f j : ℕ) (st0 st1 : List ℤ),
      1 ≤ j → j + f = cutoff + 1 →
      let prefixPrimes : List (ℕ × ℕ) := ((List.range (j - 1)).reverse.map fun idx => binList (idx + 1)).flatten
      ∀ (hl0 : st0.length = cap + 1) (hl1 : st1.length = cap + 1),
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll prefixPrimes).1 k ≤ (st0[k]'(hl0 ▸ hk) : ℝ) / (SW28 : ℝ)) →
      (∀ k (hk : k < cap + 1), (rosserExpectedGap gAll prefixPrimes).2 k ≤ (st1[k]'(hl1 ▸ hk) : ℝ) / (SW28 : ℝ)) →
      let out := runSwGapDp28.loop binOf cap f j st0 st1
      ∃ hout : out.1.length = cap + 1,
      ∀ k (hk : k < cap + 1), (rosserExpectedGap gAll allPrimes).1 k ≤ (out.1[k]'(hout ▸ hk) : ℝ) / (SW28 : ℝ) := by
    intro f
    induction f with
    | zero =>
      intro j st0 st1 hj1 hjf prefixPrimes hl0 _ h0 _
      have hj_eq : j - 1 = cutoff := by lia
      exact ⟨by simpa [runSwGapDp28.loop] using hl0, fun k hk => by simpa [runSwGapDp28.loop, allPrimes, prefixPrimes, hj_eq] using h0 k hk⟩
    | succ f ih =>
      intro j st0 st1 hj1 hjf prefixPrimes hl0 hl1 h0 h1
      unfold runSwGapDp28.loop
      dsimp only
      have hjcut : j ≤ cutoff := by lia
      have hpref_next : ((List.range j).reverse.map fun idx => binList (idx + 1)).flatten =
          binList j ++ prefixPrimes := by
        dsimp [prefixPrimes]
        rw [show j = (j - 1) + 1 by lia, List.range_succ, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.map_cons, List.flatten_cons, show j - 1 + 1 = j by lia]
      have hpref_g : ∀ q ∈ prefixPrimes, 0 ≤ gAll q.1 ∧ gAll q.1 < 1 := by
        intro q hq
        dsimp [prefixPrimes] at hq
        obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hql
        have hp_bin : p ∈ swBinPrimes stepInv (idx + 1) := by
          rcases List.mem_append.mp hp with hs | hr
          · exact (hvalid (idx + 1) (Finset.mem_Icc.mpr ⟨by lia, by
              have := List.mem_range.mp (List.mem_reverse.mp hidx); lia⟩)).small_sub p hs
          · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).1
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_bin).2.2.1
        dsimp [gAll]
        exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      by_cases hskip : cap / j = 0 ∨ ((binOf j).small.isEmpty ∧ (binOf j).restMassHi28 ≤ 0)
      · have hcond : (cap / j == 0 || (binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0) = true := by
          rcases hskip with h1' | ⟨h2', h3'⟩
          · simp [h1']
          · simp [h2', h3']
        simp only [hcond, ↓reduceIte]
        have hbin_empty : binList j = [] := by
          rcases hskip with h1' | ⟨h2', h3'⟩
          · exfalso; have : 1 ≤ cap / j := (Nat.le_div_iff_mul_le (by lia)).mpr (by lia); lia
          · have hbv := hvalid j (Finset.mem_Icc.mpr ⟨hj1, hjcut⟩)
            have hsm0 : (binOf j).small = [] := by cases hsb : (binOf j).small with | nil => rfl | cons _ _ => simp [hsb] at h2'
            have hsum_le : ∑ p ∈ swBinPrimes stepInv j \ (binOf j).small.toFinset, (1 : ℝ) / ((p : ℝ) - 1) ≤ 0 :=
              hbv.restMass_ge.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h3') SW28_real_pos.le)
            have hempty : swBinPrimes stepInv j \ (binOf j).small.toFinset = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro p hp
              have hterm : 0 < (1 : ℝ) / ((p : ℝ) - 1) := by
                have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2.1
                exact div_pos one_pos (by linarith)
              have hge : (1 : ℝ) / ((p : ℝ) - 1) ≤ ∑ q ∈ swBinPrimes stepInv j \ (binOf j).small.toFinset, (1 : ℝ) / ((q : ℝ) - 1) :=
                Finset.single_le_sum (f := fun q : ℕ => (1 : ℝ) / ((q : ℝ) - 1)) (fun q hq => by
                  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2.2.1
                  exact div_nonneg zero_le_one (by linarith)) hp
              linarith
            rw [hsm0] at hempty
            simp only [List.toFinset_nil, Finset.sdiff_empty] at hempty
            simp [binList, hsm0, hempty]
        exact ih (j + 1) st0 st1 (Nat.succ_pos _) (by rw [Nat.add_right_comm]; exact hjf) hl0 hl1
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next, hbin_empty, List.nil_append]; exact h0 k hk)
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next, hbin_empty, List.nil_append]; exact h1 k hk)
      · push Not at hskip
        have hcond : (cap / j == 0 || (binOf j).small.isEmpty && bleInt (binOf j).restMassHi28 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff, bleInt_eq, decide_eq_false_iff_not]
          refine ⟨hskip.1, ?_⟩
          by_cases hsm : (binOf j).small.isEmpty = true
          · right; exact not_le.mpr (hskip.2 hsm)
          · left; exact Bool.eq_false_iff.mpr hsm
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hsl0, hsl1, hsb0, hsb1⟩ :=
          swAddGapBin28_sound hcut hj1 hjcut (hvalid j (Finset.mem_Icc.mpr ⟨hj1, hjcut⟩))
            prefixPrimes hpref_g st0 st1 hl0 hl1 h0 h1
        exact ih (j + 1) _ _ (Nat.succ_pos _) (by rw [Nat.add_right_comm]; exact hjf) hsl0 hsl1
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next]; exact hsb0 k hk)
          (fun k hk => by rw [Nat.add_sub_cancel, hpref_next]; exact hsb1 k hk)
  obtain ⟨hfinl, hfinb⟩ := hloop cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)
    le_rfl (by lia) (by simp) (by simp) (by intro k hk; simp [rosserExpectedGap]) (by intro k hk; simp [rosserExpectedGap])
  unfold runSwGapDp28 at hrun
  have hget : (runSwGapDp28.loop binOf cap cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)).1[cap]? =
      some ((runSwGapDp28.loop binOf cap cutoff 1 (List.replicate (cap + 1) 0) (List.replicate (cap + 1) 0)).1[cap]'(by lia)) :=
    List.getElem?_eq_getElem (by lia)
  rw [hget, Option.some.injEq] at hrun
  rw [← hrun]
  exact hfinb cap (by lia)

theorem integral_sqrt_mul_le_Ioi {f g : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hg_nn : ∀ t, 0 ≤ g t)
    (hf_int : IntegrableOn f (Ioi (0 : ℝ)) volume)
    (hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume)
    (hfg_int : IntegrableOn (fun t => Real.sqrt (f t * g t)) (Ioi (0 : ℝ)) volume) :
    ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t) ≤
      Real.sqrt ((∫ t in Ioi (0 : ℝ), f t) * (∫ t in Ioi (0 : ℝ), g t)) := by
  set A := ∫ t in Ioi (0 : ℝ), f t
  set B := ∫ t in Ioi (0 : ℝ), g t
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun t _ => hf_nn t
  have hB : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun t _ => hg_nn t
  have hamgm : ∀ (lam : ℝ), 0 < lam →
      ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t) ≤ (lam * A + lam⁻¹ * B) / 2 := by
    intro lam hlam
    have hpw : ∀ t : ℝ, Real.sqrt (f t * g t) ≤ (lam * f t + lam⁻¹ * g t) / 2 := fun t => by
      have h1 := sq_nonneg (Real.sqrt (lam * f t) - Real.sqrt (lam⁻¹ * g t))
      have h2 : Real.sqrt (lam * f t) * Real.sqrt (lam⁻¹ * g t) = Real.sqrt (f t * g t) := by
        rw [← Real.sqrt_mul (mul_nonneg hlam.le (hf_nn t))]
        congr 1; field_simp [hlam.ne']
      rw [sub_sq, Real.sq_sqrt (mul_nonneg hlam.le (hf_nn t)), Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hlam.le) (hg_nn t)), mul_assoc, h2] at h1
      linarith
    have hint_rhs : IntegrableOn (fun t => (lam * f t + lam⁻¹ * g t) / 2) (Ioi (0 : ℝ)) volume :=
      ((hf_int.const_mul lam).add (hg_int.const_mul lam⁻¹)).div_const 2
    calc ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
        ≤ ∫ t in Ioi (0 : ℝ), (lam * f t + lam⁻¹ * g t) / 2 :=
          setIntegral_mono_on hfg_int hint_rhs measurableSet_Ioi fun t _ => hpw t
      _ = (lam * A + lam⁻¹ * B) / 2 := by
          rw [integral_div, integral_add (hf_int.const_mul lam) (hg_int.const_mul lam⁻¹),
            integral_const_mul, integral_const_mul]
  by_cases hA0 : A = 0
  · rw [hA0, zero_mul, Real.sqrt_zero]
    by_contra hpos
    push Not at hpos
    set I := ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
    have h1 := hamgm (B / I + 1) (by positivity)
    rw [hA0, mul_zero, zero_add] at h1
    have hBI : (B / I + 1)⁻¹ * B < 2 * I := by
      rw [inv_mul_eq_div, div_lt_iff₀ (by positivity)]
      have : (B / I + 1) * (2 * I) = 2 * B + 2 * I := by field_simp [hpos.ne']
      linarith
    linarith
  · by_cases hB0 : B = 0
    · rw [hB0, mul_zero, Real.sqrt_zero]
      by_contra hpos
      push Not at hpos
      set I := ∫ t in Ioi (0 : ℝ), Real.sqrt (f t * g t)
      have h1 := hamgm (I / A) (div_pos hpos (lt_of_le_of_ne hA (Ne.symm hA0)))
      rw [hB0, mul_zero, add_zero, div_mul_cancel₀ I hA0] at h1
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have h1 := hamgm (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBp hAp))
      have heq : (Real.sqrt (B / A) * A + (Real.sqrt (B / A))⁻¹ * B) / 2 = Real.sqrt (A * B) := by
        rw [Real.sqrt_div hB, inv_div, Real.sqrt_mul hA]
        have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hAp).ne'
        have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hBp).ne'
        field_simp [hsA, hsB]
        rw [Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
      rwa [heq] at h1

private theorem integrable_of_even_Ioi {f : ℝ → ℝ}
    (hf_ev : ∀ t, f (-t) = f t) (hf : IntegrableOn f (Ioi (0 : ℝ)) volume) : Integrable f := by
  have hneg : IntegrableOn f (Iio (0 : ℝ)) volume := by
    have h1 : IntegrableOn (f ∘ Neg.neg) (Ioi (0 : ℝ)) volume :=
      hf.congr_fun (fun t _ => (hf_ev t).symm) measurableSet_Ioi
    have hmp := Measure.measurePreserving_neg (G := ℝ) (μ := volume)
    have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext x; simp
    exact (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio (0 : ℝ))).mp
      (hpre.symm ▸ h1)
  have hu : (Iio (0 : ℝ) ∪ Ioi (0 : ℝ) : Set ℝ) = ({(0 : ℝ)}ᶜ : Set ℝ) := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hcompl : IntegrableOn f ({(0 : ℝ)}ᶜ) volume := hu ▸ hneg.union hf
  have hae : ({(0 : ℝ)}ᶜ : Set ℝ) =ᵐ[volume] (Set.univ : Set ℝ) := by
    rw [MeasureTheory.ae_eq_univ, compl_compl]; exact MeasureTheory.measure_singleton 0
  rw [← integrableOn_univ]
  exact hcompl.congr_set_ae hae.symm

theorem single_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w logF : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hlogF : ∀ i ∈ S, 0 ≤ logF i)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (hK_even : ∀ t, K (-t) = K t)
    (hK0_int : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hK1_int : IntegrableOn (fun t => Real.log (4 + t) * K t) (Ioi (0 : ℝ)) volume)
    {m0 m1 scale c s f_c mass logM : ℝ}
    (hm0_bd : ∫ t in Ioi (0 : ℝ), K t ≤ m0 * scale)
    (hm1_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t ≤ m1 * scale)
    (hc : 0 ≤ c) (hs : 0 ≤ s) (hf : 0 ≤ f_c)
    (hmass : ∑ i ∈ S, w i ≤ mass) (hlogM : ∑ i ∈ S, w i * logF i ≤ logM)
    {G : ℝ → ℝ} (hG_int : Integrable G)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|))) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤ singleEnvReal m0 m1 scale c s f_c mass logM := by
  let M : ℝ → ℝ := fun t => K t * ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|))
  have hW : ∑ i ∈ S, w i * (c + s * logF i) = c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hM_eq : ∀ t : ℝ, M t = (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * K t +
      (f_c * (∑ i ∈ S, w i)) * (Real.log (4 + |t|) * K t) := fun t => by
    dsimp [M]
    have hsplit : ∑ i ∈ S, w i * (c + s * logF i + f_c * Real.log (4 + |t|)) =
        (∑ i ∈ S, w i * (c + s * logF i)) + (f_c * (∑ i ∈ S, w i)) * Real.log (4 + |t|) := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, hW]; ring
  have hM_even : ∀ t : ℝ, M (-t) = M t := fun t => by dsimp [M]; rw [hK_even t, abs_neg]
  have hK0_all : Integrable K := integrable_of_even_Ioi hK_even hK0_int
  have hK1_all : Integrable (fun t => Real.log (4 + |t|) * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK1_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hM_int : Integrable M := by
    rw [show M = fun t => (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * K t +
        (f_c * (∑ i ∈ S, w i)) * (Real.log (4 + |t|) * K t) from funext hM_eq]
    exact (hK0_all.const_mul _).add (hK1_all.const_mul _)
  have hG_le_M : ∫ t : ℝ, G t ≤ ∫ t : ℝ, M t := integral_mono hG_int hM_int hG_le
  rw [integral_even_real_eq_two_mul_Ioi hM_int hM_even] at hG_le_M
  have hM_Ioi : ∫ t in Ioi (0 : ℝ), M t =
      (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * (∫ t in Ioi (0 : ℝ), K t) +
      (f_c * (∑ i ∈ S, w i)) * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => by rw [hM_eq t, abs_of_pos ht]),
      integral_add (hK0_int.const_mul _) (hK1_int.const_mul _), integral_const_mul, integral_const_mul]
  have hI0_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), K t := setIntegral_nonneg measurableSet_Ioi fun t _ => hK_nn t
  have hI1_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (hK_nn t)
  have hsw_nn : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  have hsl_nn : 0 ≤ ∑ i ∈ S, w i * logF i := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hlogF i hi)
  have hM_bd : ∫ t in Ioi (0 : ℝ), M t ≤ ((m0 * c + m1 * f_c) * mass + (m0 * s) * logM) * scale := by
    rw [hM_Ioi]
    have h1 : (c * (∑ i ∈ S, w i) + s * (∑ i ∈ S, w i * logF i)) * (∫ t in Ioi (0 : ℝ), K t) ≤
        (c * mass + s * logM) * (m0 * scale) :=
      mul_le_mul (add_le_add (mul_le_mul_of_nonneg_left hmass hc) (mul_le_mul_of_nonneg_left hlogM hs))
        hm0_bd hI0_nn (add_nonneg (mul_nonneg hc (hsw_nn.trans hmass)) (mul_nonneg hs (hsl_nn.trans hlogM)))
    have h2 : (f_c * (∑ i ∈ S, w i)) * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) ≤
        (f_c * mass) * (m1 * scale) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hmass hf) hm1_bd hI1_nn (mul_nonneg hf (hsw_nn.trans hmass))
    linarith
  unfold singleEnvReal
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, G t
      ≤ (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), M t) :=
        mul_le_mul_of_nonneg_left hG_le_M (by positivity)
    _ = (∫ t in Ioi (0 : ℝ), M t) / Real.pi := by field_simp [hpi.ne']
    _ ≤ (((m0 * c + m1 * f_c) * mass + (m0 * s) * logM) * scale) / Real.pi :=
        div_le_div_of_nonneg_right hM_bd hpi.le

theorem double_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w logF : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hlogF : ∀ i ∈ S, 0 ≤ logF i)
    {maxLog : ℝ} (hmaxLog : 0 ≤ maxLog) (hlogF_le : ∀ i ∈ S, logF i ≤ maxLog)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (hK_even : ∀ t, K (-t) = K t)
    (hK0_int : IntegrableOn K (Ioi (0 : ℝ)) volume)
    (hK1_int : IntegrableOn (fun t => Real.log (4 + t) * K t) (Ioi (0 : ℝ)) volume)
    (hK2_int : IntegrableOn (fun t => Real.log (4 + t) ^ 2 * K t) (Ioi (0 : ℝ)) volume)
    {m0 m1 m2 scale r0 rd rt s0 sd st mass logM : ℝ}
    (hm0_bd : ∫ t in Ioi (0 : ℝ), K t ≤ m0 * scale)
    (hm1_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t ≤ m1 * scale)
    (hm2_bd : ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t ≤ m2 * scale)
    (hr0 : 0 ≤ r0) (hrd : 0 ≤ rd) (hrt : 0 ≤ rt)
    (hs0 : 0 ≤ s0) (hsd : 0 ≤ sd) (hst : 0 ≤ st)
    (hmass : ∑ i ∈ S, w i ≤ mass) (hlogM : ∑ i ∈ S, w i * logF i ≤ logM)
    {G : ℝ → ℝ} (hG_int : Integrable G)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i *
      ((r0 + rd * logF i + rt * Real.log (4 + |t|)) * (s0 + sd * logF i + st * Real.log (4 + |t|)))) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤
      doubleEnvReal m0 m1 m2 scale r0 rd rt s0 sd st mass logM maxLog := by
  set W0 := ∑ i ∈ S, w i
  set W1 := ∑ i ∈ S, w i * logF i
  set W2 := ∑ i ∈ S, w i * logF i ^ 2
  have hW0_nn : 0 ≤ W0 := Finset.sum_nonneg hw
  have hW1_nn : 0 ≤ W1 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hlogF i hi)
  have hW2_nn : 0 ≤ W2 := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hW2_le : W2 ≤ maxLog * logM := by
    have h1 : W2 ≤ ∑ i ∈ S, maxLog * (w i * logF i) :=
      Finset.sum_le_sum fun i hi => by
        have hwi := hw i hi; have hli := hlogF i hi; have hlm := hlogF_le i hi
        have hsq : logF i ^ 2 ≤ maxLog * logF i := by rw [sq]; exact mul_le_mul_of_nonneg_right hlm hli
        calc w i * logF i ^ 2 ≤ w i * (maxLog * logF i) := mul_le_mul_of_nonneg_left hsq hwi
          _ = maxLog * (w i * logF i) := by ring
    rw [← Finset.mul_sum] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlogM hmaxLog)
  set C0 := r0 * s0 * W0 + (rd * s0 + r0 * sd) * W1 + rd * sd * W2
  set C1 := (rt * s0 + r0 * st) * W0 + (rd * st + rt * sd) * W1
  set C2 := rt * st * W0
  let M : ℝ → ℝ := fun t => C0 * K t + C1 * (Real.log (4 + |t|) * K t) + C2 * (Real.log (4 + |t|) ^ 2 * K t)
  have hM_eq : ∀ t : ℝ,
      K t * ∑ i ∈ S, w i * ((r0 + rd * logF i + rt * Real.log (4 + |t|)) *
        (s0 + sd * logF i + st * Real.log (4 + |t|))) = M t := fun t => by
    set L := Real.log (4 + |t|)
    have hsum : ∑ i ∈ S, w i * ((r0 + rd * logF i + rt * L) * (s0 + sd * logF i + st * L)) =
        C0 + C1 * L + C2 * L ^ 2 := by
      have hexp : ∀ i ∈ S,
          w i * ((r0 + rd * logF i + rt * L) * (s0 + sd * logF i + st * L)) =
          (r0 * s0 + (rt * s0 + r0 * st) * L + rt * st * L ^ 2) * w i +
          ((rd * s0 + r0 * sd) + (rd * st + rt * sd) * L) * (w i * logF i) +
          (rd * sd) * (w i * logF i ^ 2) := fun i _ => by ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [C0, C1, C2, W0, W1, W2]; ring
    rw [hsum]; dsimp [M, L]; ring
  have hM_even : ∀ t : ℝ, M (-t) = M t := fun t => by dsimp [M]; rw [hK_even t, abs_neg]
  have hK0_all : Integrable K := integrable_of_even_Ioi hK_even hK0_int
  have hK1_all : Integrable (fun t => Real.log (4 + |t|) * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK1_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hK2_all : Integrable (fun t => Real.log (4 + |t|) ^ 2 * K t) :=
    integrable_of_even_Ioi (fun t => by rw [abs_neg, hK_even t])
      (hK2_int.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi)
  have hM_int : Integrable M := ((hK0_all.const_mul C0).add (hK1_all.const_mul C1)).add (hK2_all.const_mul C2)
  have hG_le_M : ∫ t : ℝ, G t ≤ ∫ t : ℝ, M t := integral_mono hG_int hM_int fun t => by
    rw [← hM_eq t]; exact hG_le t
  rw [integral_even_real_eq_two_mul_Ioi hM_int hM_even] at hG_le_M
  have hM_Ioi : ∫ t in Ioi (0 : ℝ), M t =
      C0 * (∫ t in Ioi (0 : ℝ), K t) +
      C1 * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t) +
      C2 * (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t) := by
    have hcongr : ∫ t in Ioi (0 : ℝ), M t =
        ∫ t in Ioi (0 : ℝ), (C0 * K t + C1 * (Real.log (4 + t) * K t)) + C2 * (Real.log (4 + t) ^ 2 * K t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => by dsimp [M]; rw [abs_of_pos ht]
    have h1 : IntegrableOn (fun t => C0 * K t) (Ioi (0 : ℝ)) volume := hK0_int.const_mul C0
    have h2 : IntegrableOn (fun t => C1 * (Real.log (4 + t) * K t)) (Ioi (0 : ℝ)) volume := hK1_int.const_mul C1
    have h12 : IntegrableOn (fun t => C0 * K t + C1 * (Real.log (4 + t) * K t)) (Ioi (0 : ℝ)) volume := h1.add h2
    have h3 : IntegrableOn (fun t => C2 * (Real.log (4 + t) ^ 2 * K t)) (Ioi (0 : ℝ)) volume := hK2_int.const_mul C2
    rw [hcongr,
      MeasureTheory.integral_add h12 h3,
      MeasureTheory.integral_add h1 h2,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  have hI0_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), K t := setIntegral_nonneg measurableSet_Ioi fun t _ => hK_nn t
  have hI1_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (hK_nn t)
  have hI2_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * K t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => mul_nonneg (sq_nonneg _) (hK_nn t)
  have hC0_le : C0 ≤ r0 * s0 * mass + (rd * s0 + r0 * sd) * logM + rd * sd * (maxLog * logM) := by
    dsimp [C0]; nlinarith [mul_nonneg hr0 hs0, mul_nonneg hrd hs0, mul_nonneg hr0 hsd, mul_nonneg hrd hsd]
  have hC1_le : C1 ≤ (rt * s0 + r0 * st) * mass + (rd * st + rt * sd) * logM := by
    dsimp [C1]; nlinarith [mul_nonneg hrt hs0, mul_nonneg hr0 hst, mul_nonneg hrd hst, mul_nonneg hrt hsd]
  have hC2_le : C2 ≤ rt * st * mass := by dsimp [C2]; nlinarith [mul_nonneg hrt hst]
  have hC0_nn : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC1_nn : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2_nn : 0 ≤ C2 := by dsimp [C2]; positivity
  have hM_bd : ∫ t in Ioi (0 : ℝ), M t ≤
      ((m0 * r0 * s0 + m1 * (rt * s0 + r0 * st) + m2 * rt * st) * mass +
       (m0 * (rd * s0 + r0 * sd) + m1 * (rd * st + rt * sd)) * logM +
       (m0 * rd * sd) * (maxLog * logM)) * scale := by
    rw [hM_Ioi]
    have h0 := mul_le_mul hC0_le hm0_bd hI0_nn (hC0_nn.trans hC0_le)
    have h1 := mul_le_mul hC1_le hm1_bd hI1_nn (hC1_nn.trans hC1_le)
    have h2 := mul_le_mul hC2_le hm2_bd hI2_nn (hC2_nn.trans hC2_le)
    linarith
  unfold doubleEnvReal
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) * ∫ t : ℝ, G t
      ≤ (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), M t) :=
        mul_le_mul_of_nonneg_left hG_le_M (by positivity)
    _ = (∫ t in Ioi (0 : ℝ), M t) / Real.pi := by field_simp [hpi.ne']
    _ ≤ _ := div_le_div_of_nonneg_right hM_bd hpi.le

theorem hybrid_branch_spectral_integral_le {ι : Type*} (S : Finset ι)
    (w D C : ι → ℝ) (E_R E_S : ι → ℝ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hD : ∀ i ∈ S, 0 ≤ D i) (hC : ∀ i ∈ S, 0 ≤ C i)
    (hR : ∀ i ∈ S, ∀ t, 0 ≤ E_R i t) (hS : ∀ i ∈ S, ∀ t, 0 ≤ E_S i t)
    (_hR_even : ∀ i ∈ S, ∀ t, E_R i (-t) = E_R i t)
    (_hS_even : ∀ i ∈ S, ∀ t, E_S i (-t) = E_S i t)
    {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t) (_hK_even : ∀ t, K (-t) = K t)
    {r1Val sQVal dQVal sHVal d0Val : ℝ} (hr1 : 0 ≤ r1Val)
    (hsQ_int : IntegrableOn (fun t => K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)) (Ioi (0 : ℝ)) volume)
    (hdQ_int : IntegrableOn (fun t => K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t) (Ioi (0 : ℝ)) volume)
    (hsqrt_int : IntegrableOn (fun t => Real.sqrt ((K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)) *
      (K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t))) (Ioi (0 : ℝ)) volume)
    (hb1_int : IntegrableOn (fun t => K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t)) (Ioi (0 : ℝ)) volume)
    (hb2_int : IntegrableOn (fun t => K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t) (Ioi (0 : ℝ)) volume)
    (hsH_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t ≤ sHVal)
    (hd0_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t ≤ d0Val)
    (hsQ_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t ≤ sQVal)
    (hdQ_bd : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t ≤ dQVal)
    {G : ℝ → ℝ} (hG_int : Integrable G) (hG_even : ∀ t, G (-t) = G t)
    (hG_le : ∀ t : ℝ, G t ≤ K t * ∑ i ∈ S, w i *
      min (Real.sqrt (C i) * r1Val * E_S i t) (Real.sqrt (D i) * E_R i t * E_S i t)) :
    (1 / (2 * Real.pi)) * ∫ t : ℝ, G t ≤
      min (r1Val * sHVal) (min d0Val (Real.sqrt ((r1Val * sQVal) * dQVal))) := by
  rw [integral_even_real_eq_two_mul_Ioi hG_int hG_even]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpre : (1 / (2 * Real.pi)) * (2 * ∫ t in Ioi (0 : ℝ), G t) =
      (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t := by field_simp [hpi.ne']
  rw [hpre]
  have hG_ioi : IntegrableOn G (Ioi (0 : ℝ)) volume := hG_int.integrableOn
  refine le_min ?_ (le_min ?_ ?_)
  ·
    have hle1 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) :=
      setIntegral_mono_on hG_ioi hb1_int measurableSet_Ioi fun t _ =>
        (hG_le t).trans (mul_le_mul_of_nonneg_left
          ((hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
            (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans (min_le_left _ _)) (hK_nn t))
    have hpull : ∫ t in Ioi (0 : ℝ), K t * (r1Val * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) =
        r1Val * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
    calc (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t
        ≤ (1 / Real.pi) * (r1Val * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) :=
          mul_le_mul_of_nonneg_left (hpull ▸ hle1) (by positivity)
      _ = r1Val * ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (C i) * E_S i t) := by ring
      _ ≤ r1Val * sHVal := mul_le_mul_of_nonneg_left hsH_bd hr1
  ·
    have hle2 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), K t * ∑ i ∈ S, w i * Real.sqrt (D i) * E_R i t * E_S i t :=
      setIntegral_mono_on hG_ioi hb2_int measurableSet_Ioi fun t _ =>
        (hG_le t).trans (mul_le_mul_of_nonneg_left
          ((hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
            (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (hK_nn t))
    exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans hd0_bd
  ·
    let f1 : ℝ → ℝ := fun t => K t * (r1Val * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t)
    let f2 : ℝ → ℝ := fun t => K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_R i t * E_S i t
    have hf1_nn : ∀ t, 0 ≤ f1 t := fun t => mul_nonneg (hK_nn t) (mul_nonneg hr1 (Finset.sum_nonneg fun i hi => by
      have := hw i hi; have := hD i hi; have := hC i hi; have := hS i hi t; positivity))
    have hf2_nn : ∀ t, 0 ≤ f2 t := fun t => mul_nonneg (hK_nn t) (Finset.sum_nonneg fun i hi => by
      have := hw i hi; have := hD i hi; have := hC i hi; have := hR i hi t; have := hS i hi t; positivity)
    have hle3 : ∫ t in Ioi (0 : ℝ), G t ≤ ∫ t in Ioi (0 : ℝ), Real.sqrt (f1 t * f2 t) :=
      setIntegral_mono_on hG_ioi hsqrt_int measurableSet_Ioi fun t _ => by
        have hcap := (hybrid_geometric_mean_cap S w D C (fun i => E_R i t) (fun i => E_S i t) hr1 hw hD hC
          (fun i hi => hR i hi t) (fun i hi => hS i hi t)).trans ((min_le_right _ _).trans (min_le_right _ _))
        refine (hG_le t).trans ((mul_le_mul_of_nonneg_left hcap (hK_nn t)).trans (le_of_eq ?_))
        rw [← Real.sqrt_sq (hK_nn t), ← Real.sqrt_mul (sq_nonneg (K t))]
        congr 1; dsimp [f1, f2]; ring
    have hcs := integral_sqrt_mul_le_Ioi hf1_nn hf2_nn hsQ_int hdQ_int hsqrt_int
    have hpull1 : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t ≤ r1Val * sQVal := by
      have heq : ∫ t in Ioi (0 : ℝ), f1 t = r1Val * ∫ t in Ioi (0 : ℝ),
          K t * ∑ i ∈ S, w i * (D i ^ (1 / 4 : ℝ) * C i ^ (1 / 4 : ℝ)) * E_S i t := by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by dsimp [f1]; ring
      rw [heq]; calc (1 / Real.pi) * (r1Val * _) = r1Val * ((1 / Real.pi) * _) := by ring
        _ ≤ r1Val * sQVal := mul_le_mul_of_nonneg_left hsQ_bd hr1
    have hpull2 : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t ≤ dQVal := hdQ_bd
    have hA1_nn : 0 ≤ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => hf1_nn t)
    have hA2_nn : 0 ≤ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t _ => hf2_nn t)
    calc (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), G t
        ≤ (1 / Real.pi) * Real.sqrt ((∫ t in Ioi (0 : ℝ), f1 t) * (∫ t in Ioi (0 : ℝ), f2 t)) :=
          mul_le_mul_of_nonneg_left (hle3.trans hcs) (by positivity)
      _ = Real.sqrt (((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f1 t) * ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ), f2 t)) := by
          have hpi_sq : (1 / Real.pi) = Real.sqrt ((1 / Real.pi) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          conv_lhs => rw [hpi_sq]
          rw [← Real.sqrt_mul (sq_nonneg (1 / Real.pi))]
          congr 1; ring
      _ ≤ Real.sqrt ((r1Val * sQVal) * dQVal) :=
          Real.sqrt_le_sqrt (mul_le_mul hpull1 hpull2 hA2_nn (hA1_nn.trans hpull1))

theorem construct_familyAnalyticHyp_single
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx sIdx : ℕ}
    (hkm : checkKernelMomentsCert grids = true)
    {remReal q0 qh r0 rh m0 l0 mH lH m1 l1 c s f_c : ℝ}
    (hrem0 : 0 ≤ remReal)
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hr0 : 0 ≤ r0) (hrh : 0 ≤ rh)
    (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH) (hm1 : 0 ≤ m1) (hl1 : 0 ≤ l1)
    (hc0 : 0 ≤ c) (hs0 : 0 ≤ s) (hf0 : 0 ≤ f_c)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr →
      SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh ∧
      SciHi.MemUpper r0 qr.r0 ∧ SciHi.MemUpper rh qr.rh)
    (hEnv : ∀ e, envTab.get sIdx = some e →
      SciHi.MemUpper c e.1 ∧ SciHi.MemUpper s e.2.1 ∧ SciHi.MemUpper f_c e.2.2)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hM1 : SciHi.MemUpper m1 g.m1.1) (hL1 : SciHi.MemUpper l1 g.m1.2)
    (hSpec :
      let (km0, km1, ksc) := match mode with
        | .quad =>
          (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           (1 : ℝ))
        | .linear =>
          ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           Real.exp (3 / 2000 : ℝ))
      remReal ≤ (1 / (facDen : ℝ)) * singleEnvReal km0 km1 ksc c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1)) :
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv (.single facDen qrIdx sIdx) remReal 0 := by
  have hkmS := checkKernelMomentsCert_sound hkm
  refine ⟨hrem0, le_rfl, fun tSci exHi heval => ?_⟩
  have hmass_nn : 0 ≤ (q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1 := by positivity
  have hlog_nn : 0 ≤ (q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1 := by positivity
  cases mode with
  | quad =>
    set km0 : ℝ := ∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km1 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hkm0_nn : 0 ≤ km0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    have hkm1_nn : 0 ≤ km1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)
    have hint_nn : 0 ≤ singleEnvReal km0 km1 1 c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1) := by
      unfold singleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex0, hmem⟩ := evalFamilyWitness_single_sound heval hq0 hqh hr0 hrh hm0 hl0 hmH hlH hm1 hl1 hint_nn
      hQr hM0 hL0 hMH hLH hM1 hL1
      (fun cntS lcntS intS hcnt hlcnt hes =>
        evalSingleEnv_sound hes hkm0_nn hkm1_nn zero_le_one hc0 hs0 hf0 hmass_nn hlog_nn
          ⟨hkmS.2.2.1, hkmS.2.2.2.1, SciHi.ofNat_mem 1⟩ hEnv hcnt hlcnt)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, by rw [hex0]; simp⟩
  | linear =>
    set km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set ksc : ℝ := Real.exp (3 / 2000 : ℝ)
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) (Real.exp_pos _).le
    have hksc_nn : 0 ≤ ksc := (Real.exp_pos _).le
    have hint_nn : 0 ≤ singleEnvReal km0 km1 ksc c s f_c
        ((q0 * r0) * m0 + (qh * r0 + q0 * rh) * mH + (qh * rh) * m1)
        ((q0 * r0) * l0 + (qh * r0 + q0 * rh) * lH + (qh * rh) * l1) := by
      unfold singleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex0, hmem⟩ := evalFamilyWitness_single_sound heval hq0 hqh hr0 hrh hm0 hl0 hmH hlH hm1 hl1 hint_nn
      hQr hM0 hL0 hMH hLH hM1 hL1
      (fun cntS lcntS intS hcnt hlcnt hes =>
        evalSingleEnv_sound hes hkm0_nn hkm1_nn hksc_nn hc0 hs0 hf0 hmass_nn hlog_nn
          ⟨hkmS.2.1.1, hkmS.2.1.2.1, hkmS.1⟩ hEnv hcnt hlcnt)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, by rw [hex0]; simp⟩

theorem construct_familyAnalyticHyp_double
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen qrIdx rIdx sIdx : ℕ} {extraMainHi : ℤ}
    (hstep : 0 < stepInv)
    (hkm : checkKernelMomentsCert grids = true)
    {remReal extraMainReal q0 qh m0 l0 mH lH r0 rd rt s0 sd st : ℝ}
    (hrem0 : 0 ≤ remReal) (hex0 : 0 ≤ extraMainReal)
    (hex_bd : extraMainReal ≤ (extraMainHi : ℝ) / (SCALE : ℝ))
    (hq0 : 0 ≤ q0) (hqh : 0 ≤ qh) (hm0 : 0 ≤ m0) (hl0 : 0 ≤ l0) (hmH : 0 ≤ mH) (hlH : 0 ≤ lH)
    (hr0 : 0 ≤ r0) (hrd : 0 ≤ rd) (hrt : 0 ≤ rt) (hs0 : 0 ≤ s0) (hsd : 0 ≤ sd) (hst : 0 ≤ st)
    (hQr : ∀ qr, qrTab.get qrIdx = some qr → SciHi.MemUpper q0 qr.q0 ∧ SciHi.MemUpper qh qr.qh)
    (hEnvR : ∀ e, envTab.get rIdx = some e →
      SciHi.MemUpper r0 e.1 ∧ SciHi.MemUpper rd e.2.1 ∧ SciHi.MemUpper rt e.2.2)
    (hEnvS : ∀ e, envTab.get sIdx = some e →
      SciHi.MemUpper s0 e.1 ∧ SciHi.MemUpper sd e.2.1 ∧ SciHi.MemUpper st e.2.2)
    (hM0 : SciHi.MemUpper m0 g.m0.1) (hL0 : SciHi.MemUpper l0 g.m0.2)
    (hMH : SciHi.MemUpper mH g.mHalf.1) (hLH : SciHi.MemUpper lH g.mHalf.2)
    (hSpec :
      let (km0, km1, km2, ksc) := match mode with
        | .quad =>
          (∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖,
           (1 : ℝ))
        | .linear =>
          ((∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ),
           Real.exp (3 / 2000 : ℝ))
      remReal ≤ (1 / (facDen : ℝ)) * doubleEnvReal km0 km1 km2 ksc r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ))) :
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv (.double facDen qrIdx rIdx sIdx extraMainHi) remReal extraMainReal := by
  have hkmS := checkKernelMomentsCert_sound hkm
  refine ⟨hrem0, hex0, fun tSci exHi heval => ?_⟩
  cases mode with
  | quad =>
    set km0 : ℝ := ∫ t in Ioi (0 : ℝ), ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km1 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    set km2 : ℝ := ∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinQuad ((1 / 2 : ℂ) + (t : ℂ) * I)‖
    have hkm0_nn : 0 ≤ km0 := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
    have hkm1_nn : 0 ≤ km1 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)
    have hkm2_nn : 0 ≤ km2 := setIntegral_nonneg measurableSet_Ioi fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hpair_nn : 0 ≤ doubleEnvReal km0 km1 km2 1 r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ)) := by
      unfold doubleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex_eq, _, hmem⟩ := evalFamilyWitness_double_sound heval hq0 hqh hm0 hl0 hmH hlH hpair_nn
      hQr hM0 hL0 hMH hLH
      (fun qCntS qLogS pairS hqCnt hqLog hed =>
        evalDoubleEnv_sound hstep hed hkm0_nn hkm1_nn hkm2_nn zero_le_one hr0 hrd hrt hs0 hsd hst
          (by positivity) (by positivity)
          ⟨hkmS.2.2.1, hkmS.2.2.2.1, hkmS.2.2.2.2, SciHi.ofNat_mem 1⟩ hEnvR hEnvS hqCnt hqLog)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, hex_eq ▸ hex_bd⟩
  | linear =>
    set km0 : ℝ := (∫ t in Ioi (0 : ℝ), ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km1 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set km2 : ℝ := (∫ t in Ioi (0 : ℝ), Real.log (4 + t) ^ 2 * ‖mellinLogSmoothLinear (1 / 1000 : ℝ) ((1 / 2 : ℂ) + (t : ℂ) * I)‖) / Real.exp (3 / 2000 : ℝ)
    set ksc : ℝ := Real.exp (3 / 2000 : ℝ)
    have hkm0_nn : 0 ≤ km0 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _) (Real.exp_pos _).le
    have hkm1_nn : 0 ≤ km1 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.log_nonneg (by linarith [Set.mem_Ioi.mp ht])) (norm_nonneg _)) (Real.exp_pos _).le
    have hkm2_nn : 0 ≤ km2 := div_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ =>
      mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    have hksc_nn : 0 ≤ ksc := (Real.exp_pos _).le
    have hpair_nn : 0 ≤ doubleEnvReal km0 km1 km2 ksc r0 rd rt s0 sd st
        (q0 * m0 + qh * mH) (q0 * l0 + qh * lH) ((g.cap : ℝ) / (stepInv : ℝ)) := by
      unfold doubleEnvReal; exact div_nonneg (by positivity) Real.pi_pos.le
    obtain ⟨hex_eq, _, hmem⟩ := evalFamilyWitness_double_sound heval hq0 hqh hm0 hl0 hmH hlH hpair_nn
      hQr hM0 hL0 hMH hLH
      (fun qCntS qLogS pairS hqCnt hqLog hed =>
        evalDoubleEnv_sound hstep hed hkm0_nn hkm1_nn hkm2_nn hksc_nn hr0 hrd hrt hs0 hsd hst
          (by positivity) (by positivity)
          ⟨hkmS.2.1.1, hkmS.2.1.2.1, hkmS.2.1.2.2, hkmS.1⟩ hEnvR hEnvS hqCnt hqLog)
    exact ⟨⟨hmem.1, hSpec.trans hmem.2⟩, hex_eq ▸ hex_bd⟩

theorem construct_familyAnalyticHyp_hybrid
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {mode : WeightMode}
    {g : SwitchGroupCert} {stepInv facDen : ℕ} {sharp : Bool} {qrIdx : ℕ}
    {br0 br1 : HybridBranch} {extraMainHi : ℤ}
    {remReal extraMainReal diagVal t0Val t1Val : ℝ}
    (hrem0 : 0 ≤ remReal) (hex0 : 0 ≤ extraMainReal)
    (ht0 : 0 ≤ t0Val) (ht1 : 0 ≤ t1Val)
    (hex_bd : extraMainReal ≤ (extraMainHi : ℝ) / (SCALE : ℝ))
    (hrem_bd : remReal ≤ (1 / (facDen : ℝ)) * (t0Val + t1Val))
    (hDiag : ∀ qr, qrTab.get qrIdx = some qr →
      let r0Act := if sharp then qr.r0 else qr.rs0
      let e0Act := if sharp then qr.e0 else SciHi.zero
      SciHi.MemUpper diagVal r0Act ∨ SciHi.MemUpper diagVal e0Act)
    (hBranches : ∀ qr, qrTab.get qrIdx = some qr →
      let r0Act := if sharp then qr.r0 else qr.rs0
      let r1Act := if sharp then qr.rh else qr.rs1
      let e0Act := if sharp then qr.e0 else SciHi.zero
      let e1Act := if sharp then qr.e1 else SciHi.zero
      let diagFactor := SciHi.max r0Act e0Act
      SciHi.MemUpper diagVal diagFactor →
      (∀ t0S, evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.q0
          g.m0 g.mQuarter g.mHalf br0 = some t0S → SciHi.MemUpper t0Val t0S) ∧
      (∀ t1S, evalHybridBranch grids envTab mode g.cap stepInv diagFactor r1Act e1Act qr.qh
          g.mHalf g.mThreeQuarter g.m1 br1 = some t1S → SciHi.MemUpper t1Val t1S)) :
    FamilyAnalyticHyp grids envTab qrTab mode g stepInv
      (.hybrid facDen sharp qrIdx br0 br1 extraMainHi) remReal extraMainReal := by
  refine ⟨hrem0, hex0, fun tSci exHi heval => ?_⟩
  obtain ⟨hex_eq, _, _, hmem⟩ := evalFamilyWitness_hybrid_sound heval ht0 ht1 hDiag hBranches
  exact ⟨⟨hmem.1, hrem_bd.trans hmem.2⟩, hex_eq ▸ hex_bd⟩

noncomputable def construct_switchGroupAnalyticHyp
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab}
    {c : FiniteCellCert} {g : SwitchGroupCert} {binOf : ℕ → SwBin18} {missPrimes : List ℕ}
    {N : ℕ} {Qlo Qhi : ℝ} {incZero : Bool} {v28 gap28 : ℤ}
    (heven : Even N) (hN_pos : 0 < N)
    (hsi : 0 < c.stepInv)
    (ha2 : 2 ≤ (c.aNum : ℝ) / (c.aDen : ℝ))
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hz2 : 2 ≤ Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
    (hb_mod : 16 * c.bNum ≤ c.bDen * 2 ^ 64)
    (hcut_mod : 16 * ((g.cap - 1) / 3) ≤ c.stepInv * 2 ^ 64)
    (hz_mod : 16 * c.zBin ≤ c.stepInv * 2 ^ 64)
    (hcut_lt : 3 * ((g.cap - 1) / 3) < g.cap)
    (hJ4 : c.mode = .quad → c.primeLogSteps ≤ 4 ∧ harmonicSum c.primeLogSteps ≤ Real.log (N : ℝ))
    (hBinsVol : ∀ j ∈ Finset.Icc 1 c.zBin, SwBin18Valid c.stepInv j (binOf j))
    (hBinsAll : ∀ j ∈ Finset.Icc 1 ((g.cap - 1) / 3), SwBin18Valid c.stepInv j (binOf j))
    (hv28_eq : v28 = computeVolLo28 binOf c.zBin)
    (hv_lo : (c.volumeLo : ℝ) / (SCALE : ℝ) ≤ sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
    (hNormChk : checkSwNormCert28 c v28 = true)
    (hEndChk : checkEndFeeCert c g = true)
    (hVRChk : checkVolumeRatioCert28 c binOf g missPrimes = true)
    (hMissConsec : missPrimes ≠ [] →
      ∀ q : ℕ, q.Prime → 3 ≤ q → Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)) < (q : ℝ) →
        q < missPrimes.getLast! → q ∈ missPrimes.dropLast)
    (hGapRun : runSwGapDp28 binOf ((g.cap - 1) / 3) g.cap = some gap28)
    (hGapChk : ceilDiv gap28 SW18 ≤ g.sieveGapHi)
    {smoothedMass : ℝ} {remOf extraOf : FamilyWitness → ℝ}
    (hsm0 : 0 ≤ smoothedMass)
    (hsm_encl : smoothedMass ≤ (g.smoothedMassHi : ℝ) / (SCALE : ℝ))
    (hfam_encl : ∀ f ∈ g.families, FamilyAnalyticHyp grids envTab qrTab c.mode g c.stepInv f (remOf f) (extraOf f))
    (hsieved_decomp :
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      let cutoff := (g.cap - 1) / 3
      let zs := Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))
      let gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
      let binList (j : ℕ) : List (ℕ × ℕ) :=
        ((binOf j).small ++ ((swBinPrimes c.stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
      let allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
      groupSievedSum c.mode N Z Y Qlo Qhi zs incZero ≤
        ((smoothedMass * ((sieveVolume N zs / sieveVolume N Z) * (1 + (rosserExpectedGap gAll allPrimes).1 g.cap)) +
          (g.families.map extraOf).sum) +
         swMellinNorm c N Z * (g.families.map remOf).sum) *
        (weightNormalizer c.mode (N : ℝ) * sieveVolume N Z)) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    SwitchGroupAnalyticHyp grids envTab qrTab c g N (sieveVolume N Z)
      (groupTripleSum c.mode N Z Y Qlo Qhi incZero) := by
  intro Z Y
  set cutoff := (g.cap - 1) / 3
  set zs := Real.exp ((cutoff : ℝ) / (c.stepInv : ℝ))
  set gAll : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1)
  set binList : ℕ → List (ℕ × ℕ) := fun j =>
    ((binOf j).small ++ ((swBinPrimes c.stepInv j \ (binOf j).small.toFinset).sort (· ≤ ·))).map (fun p => (p, j))
  set allPrimes : List (ℕ × ℕ) := ((List.range cutoff).reverse.map fun idx => binList (idx + 1)).flatten
  have hVNz_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even heven Z
  have hVzs_pos : 0 < sieveVolume N zs := sieveVolume_pos_of_even heven zs
  have hv28_le : (v28 : ℝ) / (SW28 : ℝ) ≤ sieveVolume N Z :=
    hv28_eq ▸ computeVolLo28_sound hsi heven hBinsVol
  have hnorm_encl : SciHi.MemUpper (swMellinNorm c N Z) c.swNormSci :=
    checkSwNormCert28_sound hNormChk heven hN_pos ha2 hlo hhi hJ4 hv28_le
  have hend_sum := checkEndFeeCert_sound (Z := Z) (Y := Y) (Qlo := Qlo) (Qhi := Qhi) incZero
    hEndChk heven hN_pos hlo hhi hv_lo
  have hvr_encl : sieveVolume N zs / sieveVolume N Z ≤ (g.volumeRatioHi : ℝ) / (SCALE : ℝ) :=
    checkVolumeRatioCert28_sound hVRChk heven hN_pos hz2 hhi hb_mod hcut_mod hz_mod
      (fun j hj => hBinsAll j (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; lia, (Finset.mem_Icc.mp hj).2⟩))
      hMissConsec
  have hgap_le28 : (rosserExpectedGap gAll allPrimes).1 g.cap ≤ (gap28 : ℝ) / (SW28 : ℝ) :=
    runSwGapDp28_sound hsi hcut_lt hBinsAll hGapRun
  have hgap_encl : (rosserExpectedGap gAll allPrimes).1 g.cap ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := by
    have hcd := le_ceilDiv_real gap28 SW18_pos
    have hS28 : (SW28 : ℝ) = (SW18 : ℝ) * (SCALE : ℝ) := by
      rw [mul_comm]; exact_mod_cast SW28_eq_SCALE_mul_SW18
    calc (rosserExpectedGap gAll allPrimes).1 g.cap
        ≤ (gap28 : ℝ) / (SW28 : ℝ) := hgap_le28
      _ = ((gap28 : ℝ) / (SW18 : ℝ)) / (SCALE : ℝ) := by rw [hS28, div_div]
      _ ≤ (ceilDiv gap28 SW18 : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right hcd SCALE_real_pos.le
      _ ≤ (g.sieveGapHi : ℝ) / (SCALE : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hGapChk) SCALE_real_pos.le
  have hgap_nn : 0 ≤ (rosserExpectedGap gAll allPrimes).1 g.cap := by
    refine (rosserExpectedGap_nonneg allPrimes ?_).1 g.cap
    intro q hq
    obtain ⟨l, hl, hql⟩ := List.mem_flatten.mp hq
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hql
    have hidx_le : idx + 1 ≤ cutoff := by have := List.mem_range.mp (List.mem_reverse.mp hidx); lia
    have hp_bin : p ∈ swBinPrimes c.stepInv (idx + 1) := by
      rcases List.mem_append.mp hp with hs | hr
      · exact (hBinsAll (idx + 1) (Finset.mem_Icc.mpr ⟨by lia, hidx_le⟩)).small_sub p hs
      · exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp hr)).1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp_bin).2.2.1
    dsimp [gAll]; exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hswNorm_nn : 0 ≤ swMellinNorm c N Z := by
    have hL_pos : 0 < Real.log (N : ℝ) := by linarith
    unfold swMellinNorm
    cases hmode : c.mode with
    | quad =>
      obtain ⟨hK4, hHK⟩ := hJ4 hmode
      have hbm_nn : 0 ≤ betaLogMellinBound (Real.log (N : ℝ)) c.primeLogSteps := by
        unfold betaLogMellinBound; simp only [hK4, ↓reduceIte]
        have h1 : harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        have hsum_le : ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
            (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) ≤ harmonicSum c.primeLogSteps := by
          unfold harmonicSum
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h15 : (15 : ℝ) ≤ (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right h15 (by linarith : (0 : ℝ) ≤ (j : ℝ))
          linarith
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 c.primeLogSteps,
            (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ)) :=
          Finset.sum_nonneg fun j _ => by positivity
        have hH_nn : 0 ≤ harmonicSum c.primeLogSteps := by unfold harmonicSum; exact Finset.sum_nonneg fun _ _ => by positivity
        have hprod_le : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
            (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) ≤
            Real.log (N : ℝ) := by
          have hfac_le1 : 1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) ≤ 1 := by
            have : 0 ≤ harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ)) := by positivity
            linarith
          nlinarith
        have hdiv_le1 : (1 - harmonicSum c.primeLogSteps / (2 * Real.log (N : ℝ))) *
            (∑ j ∈ Finset.Icc 1 c.primeLogSteps, (15 : ℝ) / ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (j : ℝ))) /
            Real.log (N : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hprod_le
        linarith
      exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hVNz_pos.le)
    | linear =>

      have hlin_nn : 0 ≤ ∑ i ∈ Finset.range (c.primeLogSteps + 1),
          linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i := by

        have heq : ∑ i ∈ Finset.range (c.primeLogSteps + 1),
            linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) i * linearProfileScale i =
            1 - (Real.log 2 / Real.log (N : ℝ)) * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
          rw [Finset.sum_range_succ']
          have h0 : linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) 0 * linearProfileScale 0 =
              1 - (c.primeLogSteps : ℝ) * (Real.log 2 / Real.log (N : ℝ)) := by
            simp [linearProfileCoeff, linearProfileScale]
          rw [h0]
          have hrest : ∑ i ∈ Finset.range c.primeLogSteps,
              linearProfileCoeff c.primeLogSteps (Real.log (N : ℝ)) (i + 1) * linearProfileScale (i + 1) =
              ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (Real.log 2 / Real.log (N : ℝ)) * (1 - (1 / 2 : ℝ) ^ i) := by
            refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Finset.mem_range.mp hi⟩
            · intro i₁ _ i₂ _ h; lia
            · intro j hj
              obtain ⟨h1, hK⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
              exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by lia)), by lia⟩
            · intro i _; simp [linearProfileCoeff, linearProfileScale]
          rw [hrest]
          have hsum1 : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (Real.log 2 / Real.log (N : ℝ)) * (1 - (1 / 2 : ℝ) ^ i) =
              (c.primeLogSteps : ℝ) * (Real.log 2 / Real.log (N : ℝ)) -
                (Real.log 2 / Real.log (N : ℝ)) * ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i := by
            have hcard : ((Finset.Icc 1 c.primeLogSteps).card : ℝ) = (c.primeLogSteps : ℝ) := by simp
            calc _ = ∑ i ∈ Finset.Icc 1 c.primeLogSteps,
                  ((Real.log 2 / Real.log (N : ℝ)) - (Real.log 2 / Real.log (N : ℝ)) * (1 / 2 : ℝ) ^ i) :=
                    Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
          linarith
        rw [heq]
        have hgeom_le1 : ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i ≤ 1 := by
          rw [sum_Icc_half_pow]
          rw [div_le_one (by positivity)]
          exact_mod_cast Nat.sub_le (2 ^ c.primeLogSteps) 1
        have hl2_le2 : Real.log 2 ≤ 2 := by linarith [Real.log_two_lt_d9]
        have hdiv_le1 : Real.log 2 / Real.log (N : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by linarith)
        have hgeom_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 c.primeLogSteps, (1 / 2 : ℝ) ^ i :=
          Finset.sum_nonneg fun _ _ => by positivity
        nlinarith
      exact div_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hVNz_pos.le)
  exact {
    smoothedMass := smoothedMass
    volRatio := sieveVolume N zs / sieveVolume N Z
    sieveGap := (rosserExpectedGap gAll allPrimes).1 g.cap
    swNorm := swMellinNorm c N Z
    remOf := remOf
    extraOf := extraOf
    endFee := (g.endHi : ℝ) / (SCALE : ℝ)
    hVNz_pos := hVNz_pos
    hsm0 := hsm0
    hvr0 := div_nonneg hVzs_pos.le hVNz_pos.le
    hgap0 := by linarith
    hswNorm0 := hswNorm_nn
    hdecomp := by
      rw [groupTripleSum_eq_endpoint_add_sieved c.mode N Z Y Qlo Qhi zs incZero]
      have h1 := hend_sum
      have h2 := hsieved_decomp
      dsimp only at h1 h2
      linarith
    hsm_encl := hsm_encl
    hvr_encl := hvr_encl
    hgap_encl := hgap_encl
    hnorm_encl := hnorm_encl
    hend_encl := le_rfl
    hfam_encl := hfam_encl
  }

theorem switchedTripleSum_le_of_certs
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N) (hN_pos : 0 < N)
    (hstep : 0 < c.stepInv) (hzy : c.zBin ≤ c.yBin)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (qLo qHi : SwitchGroupCert → ℝ) (incZero : SwitchGroupCert → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))),
        ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true)
    (hGroups : ∀ g ∈ c.switchGroups,
        SwitchGroupAnalyticHyp grids envTab qrTab c g N
          (sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
          (groupTripleSum c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) (qLo g) (qHi g) (incZero g))) :
    let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    switchedTripleSum c.mode N Z Y ≤
      (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
        (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) := by
  intro Z Y
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hzy) (Nat.cast_pos.mpr hstep).le)
  have h1 := switchedTripleSum_le_sum_groups c.mode N hZY c.switchGroups qLo qHi incZero hCoverOne hCoverZero
  have h2 := foldSwitchGroups_sound hGRH c.switchGroups hsw heven hN_pos hlo hhi
    (fun g => groupTripleSum c.mode N Z Y (qLo g) (qHi g) (incZero g)) hGroups
  simp only [sub_zero] at h2
  rw [modeVolumeX_eq_weightNormalizer]
  exact h1.trans h2

theorem cell_chen_1p2_of_certs
    (hGRH : CitedPremises.UpstreamGRHPremise)
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (qLo qHi : SwitchGroupCert → ℝ) (incZero : SwitchGroupCert → Bool)
    (hCoverOne : ∀ t ∈ oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))),
        ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true)
    (hGroups : ∀ g ∈ c.switchGroups,
        SwitchGroupAnalyticHyp grids envTab qrTab c g N
          (sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
          (groupTripleSum c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) (qLo g) (qHi g) (incZero g))) :
    ∃ p m : ℕ, p.Prime ∧ p + m = N ∧ 2 ≤ m ∧ omegaMult m ≤ 2 ∧
      (m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q * r) := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]; exact_mod_cast d.ha42
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlo; linarith
  exact cell_chen_1p2_of_ordinary_and_switched hchk hfg hsw heven hlo hhi hGrid hProg
    (switchedTripleSum_le_of_certs hGRH hsw heven hN_pos d.hstepInv d.hz_lt_y.le hlo hhi
      qLo qHi incZero hCoverOne hCoverZero hGroups)

end

end BuchstabSwitchingK2.FiniteSlabs
