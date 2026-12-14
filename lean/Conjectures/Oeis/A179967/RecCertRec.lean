import Conjectures.Oeis.A179967.RecCertBase
import Conjectures.Oeis.A179967.Reductions

noncomputable section

namespace A179967RecCertRec

open scoped Matrix
open A179967Paths
open A179967HalfGraphBulk
open A179967RecCert

/-! ## Exact 5-Step Integer Root Annihilation (`P_5(T^T) wLive = 0`) -/

noncomputable def annihRoots : List ℤ := [8, 14, 18, 20, 20]

noncomputable def annihVec : List ℤ → (Fin 229 → ℤ) → (Fin 229 → ℤ)
  | [], z => z
  | r :: rs, z => annihVec rs (fun i => (TMatᵀ *ᵥ z) i - r * z i)

noncomputable def stepSparseRow (zTree : BTree ℤ) : List (ℕ × ℕ) → ℤ
  | [] => 0
  | (j, c) :: es => (c : ℤ) * zTree.get j + stepSparseRow zTree es

noncomputable def annihStepList (r : ℤ) (z : List ℤ) : List ℤ :=
  forceBTree (BTree.ofList 0 8 z) fun zTree =>
    List.zipWith (fun es zi => stepSparseRow zTree es - r * zi) liveEdgesRaw z

noncomputable def annihRunList : List ℤ → List ℤ → List ℤ
  | [], z => z
  | r :: rs, z => forceIntList (annihStepList r z) (annihRunList rs)

private lemma stepSparseRow_eq (z : List ℤ) (zVec : Fin 229 → ℤ)
    (hz : ∀ j : Fin 229, z.getD j.val 0 = zVec j) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 < 229) →
      stepSparseRow (BTree.ofList 0 8 z) es =
        ((es.map fun p => (Fin.ofNat 229 p.1, p.2)).map fun e => (e.2 : ℤ) * zVec e.1).sum
  | [], _ => rfl
  | (j, c) :: es, hb => by
    have hj : j < 229 := hb (j, c) (List.mem_cons_self ..)
    have hmod : (Fin.ofNat 229 j).val = j := Nat.mod_eq_of_lt hj
    have hget : z.getD j 0 = zVec (Fin.ofNat 229 j) := by
      simpa only [hmod] using hz (Fin.ofNat 229 j)
    simp only [stepSparseRow, List.map_cons, List.sum_cons]
    rw [BTree.get_ofList 0 8 z j (by omega), hget]
    rw [stepSparseRow_eq z zVec hz es (fun e he => hb e (List.mem_cons_of_mem _ he))]

private lemma list_getD_zipWith {α β γ : Type} (f : α → β → γ) (da : α) (db : β) (dc : γ) :
    ∀ (as : List α) (bs : List β) (i : ℕ), i < as.length → i < bs.length →
      (List.zipWith f as bs).getD i dc = f (as.getD i da) (bs.getD i db)
  | [], _, _, ha, _ => by simp at ha
  | _, [], _, _, hb => by simp at hb
  | a :: as, b :: bs, 0, _, _ => rfl
  | a :: as, b :: bs, i + 1, ha, hb =>
    list_getD_zipWith f da db dc as bs i (by simp at ha; omega) (by simp at hb; omega)

private lemma annihStepList_length (r : ℤ) (z : List ℤ) (hz : z.length = 229) :
    (annihStepList r z).length = 229 := by
  simp [annihStepList, forceBTree_eq, liveEdgesRaw_length, hz]

private lemma annihStepList_getD (r : ℤ) (z : List ℤ) (zVec : Fin 229 → ℤ)
    (hlen : z.length = 229) (hz : ∀ j : Fin 229, z.getD j.val 0 = zVec j) (i : Fin 229) :
    (annihStepList r z).getD i.val 0 = (TMatᵀ *ᵥ zVec) i - r * zVec i := by
  unfold annihStepList
  rw [forceBTree_eq]
  rw [list_getD_zipWith _ [] 0 0 liveEdgesRaw z i.val
    (by rw [liveEdgesRaw_length]; exact i.isLt) (by rw [hlen]; exact i.isLt)]
  rw [stepSparseRow_eq z zVec hz (liveEdgesRaw.getD i.val []) (liveEdgesRaw_bounds i)]
  rw [hz i, transpose_mulVec_eq_sparse]
  rfl

private lemma annihRunList_spec :
    ∀ (rs : List ℤ) (z : List ℤ) (zVec : Fin 229 → ℤ),
      z.length = 229 → (∀ j : Fin 229, z.getD j.val 0 = zVec j) →
      (annihRunList rs z).length = 229 ∧
        ∀ i : Fin 229, (annihRunList rs z).getD i.val 0 = annihVec rs zVec i
  | [], z, zVec, hlen, hz => ⟨hlen, hz⟩
  | r :: rs, z, zVec, hlen, hz => by
    simp only [annihRunList, forceIntList_eq, annihVec]
    exact annihRunList_spec rs (annihStepList r z) (fun i => (TMatᵀ *ᵥ zVec) i - r * zVec i)
      (annihStepList_length r z hlen) (annihStepList_getD r z zVec hlen hz)

private lemma wLiveList_length : wLiveList.length = 229 := by
  simp [wLiveList, wLiveNatList_length]

private lemma wLiveList_getD (i : Fin 229) : wLiveList.getD i.val 0 = wLive i := by
  unfold wLiveList wLive
  have hlt : i.val < wLiveNatList.length := by rw [wLiveNatList_length]; exact i.isLt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]

private theorem annihRunList_check_5 :
    annihRunList annihRoots wLiveList = List.replicate 229 0 := by decide +kernel

theorem annihilator_zero_5 : annihVec annihRoots wLive = 0 := by
  funext i
  have hspec := (annihRunList_spec annihRoots wLiveList wLive wLiveList_length wLiveList_getD).2 i
  rw [annihRunList_check_5, getD_replicate] at hspec
  exact hspec.symm

/-! ## Exact 5-Term Recurrence Directly From 5-Step Annihilation -/

noncomputable def shiftSubInt (r : ℤ) (g : ℕ → ℤ) (m : ℕ) : ℤ :=
  g (m + 1) - r * g m

noncomputable def applyShiftsInt : List ℤ → (ℕ → ℤ) → (ℕ → ℤ)
  | [], g => g
  | r :: rs, g => applyShiftsInt rs (shiftSubInt r g)

private lemma transfer_applyShiftsInt_aux (u : Fin 229 → ℤ) :
    ∀ (rs : List ℤ) (z : Fin 229 → ℤ) (m : ℕ),
      applyShiftsInt rs (fun k => ∑ i : Fin 229, z i * ((TMat ^ k) *ᵥ u) i) m =
        ∑ i : Fin 229, annihVec rs z i * ((TMat ^ m) *ᵥ u) i
  | [], _, _ => rfl
  | r :: rs, z, m => by
    simp only [applyShiftsInt, annihVec]
    have hstep :
        shiftSubInt r (fun k => ∑ i : Fin 229, z i * ((TMat ^ k) *ᵥ u) i) =
          fun k => ∑ i : Fin 229, ((TMatᵀ *ᵥ z) i - r * z i) * ((TMat ^ k) *ᵥ u) i := by
      funext k
      simp only [shiftSubInt]
      have h1 :
          ∑ i : Fin 229, z i * ((TMat ^ (k + 1)) *ᵥ u) i =
            ∑ i : Fin 229, (TMatᵀ *ᵥ z) i * ((TMat ^ k) *ᵥ u) i := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, dotProduct_TMat_mulVec]
      have h2 :
          ∑ i : Fin 229, ((TMatᵀ *ᵥ z) i - r * z i) * ((TMat ^ k) *ᵥ u) i =
            ∑ i : Fin 229, (TMatᵀ *ᵥ z) i * ((TMat ^ k) *ᵥ u) i -
              r * ∑ i : Fin 229, z i * ((TMat ^ k) *ᵥ u) i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
      rw [h1, h2]
    rw [hstep]
    exact transfer_applyShiftsInt_aux u rs (fun i => (TMatᵀ *ᵥ z) i - r * z i) m

theorem transfer_recurrence_5_general (u : Fin 229 → ℤ) (m : ℕ) :
    (∑ i : Fin 229, wLive i * ((TMat ^ (m + 5)) *ᵥ u) i) =
      80 * (∑ i : Fin 229, wLive i * ((TMat ^ (m + 4)) *ᵥ u) i)
      - 2508 * (∑ i : Fin 229, wLive i * ((TMat ^ (m + 3)) *ᵥ u) i)
      + 38336 * (∑ i : Fin 229, wLive i * ((TMat ^ (m + 2)) *ᵥ u) i)
      - 283840 * (∑ i : Fin 229, wLive i * ((TMat ^ (m + 1)) *ᵥ u) i)
      + 806400 * (∑ i : Fin 229, wLive i * ((TMat ^ m) *ᵥ u) i) := by
  have h0 :
      applyShiftsInt annihRoots (fun k => ∑ i : Fin 229, wLive i * ((TMat ^ k) *ᵥ u) i) m = 0 := by
    rw [transfer_applyShiftsInt_aux u annihRoots wLive m, annihilator_zero_5]
    simp
  simp only [annihRoots, applyShiftsInt, shiftSubInt] at h0
  have h5 : m + 1 + 1 + 1 + 1 + 1 = m + 5 := by omega
  have h4 : m + 1 + 1 + 1 + 1 = m + 4 := by omega
  have h3 : m + 1 + 1 + 1 = m + 3 := by omega
  have h2 : m + 1 + 1 = m + 2 := by omega
  rw [h5, h4, h3, h2] at h0
  linarith

/-! ## Final Identification `a (m + 6) = wLive · (TMat ^ m *ᵥ uH0)` -/

noncomputable def uH0 (i : Fin 229) : ℤ :=
  (countH0 (liveStates i) : ℤ)

theorem a_add_six_eq_transfer (m : ℕ) :
    (OMA.S_oeis_a179967.a (m + 6) : ℤ) =
      ∑ i : Fin 229, wLive i * ((TMat ^ m) *ᵥ uH0) i := by
  rw [a_eq_sum_stateBox_closeKUV (m + 6) (by omega)]
  have hsub : m + 6 - 6 = m := by omega
  rw [hsub]
  push_cast
  rw [sum_stateBox_bulkStep_iter m (fun t => (closeKUV t : ℤ))]
  have hsubset : (Finset.univ : Finset (Fin 229)).image liveStates ⊆ stateBox := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    exact (liveStates_bounded i).mem_stateBox
  rw [← Finset.sum_subset hsubset]
  · rw [Finset.sum_image (fun i _ j _ hij => liveStates_injective hij)]
    rw [dotProduct_TMat_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bulkDual_live m i, mul_comm]
    rfl
  · intro s _ hs_not_img
    by_cases hc : countH0 s = 0
    · simp [hc]
    · have hpos : 0 < Fintype.card { F : ValidH0Forest // F.sig = s } := by
        unfold countH0 at hc; omega
      rcases Fintype.card_pos_iff.mp hpos with ⟨⟨F, hF⟩⟩
      have hb : BoundedState s := hF ▸ validH0Forest_bounded F
      have hsum : s.uu + s.uv + s.vu + s.vv = 7 := hF ▸ validH0Forest_core_sum F
      have hv : ValidState s := ⟨hb.2.2.1, hb.2.2.2⟩
      by_cases hd : DeadState s
      · rw [bulkDual_dead s hv hd m, mul_zero]
      · exfalso
        rcases mem_liveStates_of_bounded_sum7_not_dead s hb hsum hd with ⟨i, hi⟩
        exact hs_not_img (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)


end A179967RecCertRec

theorem A179967RecCertRec.h4_r1_h1 : OMA.R_oeis_a179967_R1_H4_R1.H1 := by
  intro n hn
  have hrec := A179967RecCertRec.transfer_recurrence_5_general A179967RecCertRec.uH0 (n - 6)
  have h0 : n - 6 + 6 = n := by omega
  have h1 : n - 6 + 1 + 6 = n + 1 := by omega
  have h2 : n - 6 + 2 + 6 = n + 2 := by omega
  have h3 : n - 6 + 3 + 6 = n + 3 := by omega
  have h4 : n - 6 + 4 + 6 = n + 4 := by omega
  have h5 : n - 6 + 5 + 6 = n + 5 := by omega
  rw [← A179967RecCertRec.a_add_six_eq_transfer (n - 6 + 5),
      ← A179967RecCertRec.a_add_six_eq_transfer (n - 6 + 4),
      ← A179967RecCertRec.a_add_six_eq_transfer (n - 6 + 3),
      ← A179967RecCertRec.a_add_six_eq_transfer (n - 6 + 2),
      ← A179967RecCertRec.a_add_six_eq_transfer (n - 6 + 1),
      ← A179967RecCertRec.a_add_six_eq_transfer (n - 6),
      h5, h4, h3, h2, h1, h0] at hrec
  omega
