import Conjectures.TwinPrimes.ChenAllRangeGrh.Core2E

namespace MidZoneSwarSound
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedFold19Proto SwitchedHead19TableProto
open MidZoneSwarDp
open scoped Classical
theorem runGapStream_sound {M : SwarGapMasks} (hM : M.Valid)
    {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p) :
    ∀ (steps : List (SwarGapSpec × List GapQuery)) (bins : List (List ℕ))
      (ps0 : List ℕ) (maxDeg0 gU0 gL0 : ℕ) (hlen : steps.length = bins.length),
      (∀ i (hi : i < steps.length),
        (if i = 0 then maxDeg0 else (steps[i - 1]'(by omega)).1.j) ≤ (steps[i]'hi).1.j ∧
        GapBinSound deg g M.K (steps[i]'hi).1 (bins[i]'(by omega))) →
      GapStateValid M deg g ps0 maxDeg0 gU0 gL0 →
      runGapStream M steps gU0 gL0 = true →
      ∀ (i : ℕ) (hi : i < steps.length) (q : GapQuery), q ∈ (steps[i]'hi).2 →
        q.k ≤ M.K → (q.u = false → (steps[i]'hi).1.j ≤ q.k) →
        let ps_i := prefixBins ps0 bins i
        gapColumn deg g q.k ps_i (some (q.u, 0)) ≤
          ((q.limG : ℝ) / (S : ℝ)) * sieveProduct g ps_i := by
  intro steps
  induction steps with
  | nil => intro _ _ _ _ _ _ _ _ _ i hi; simp at hi
  | cons hd rest ih =>
    intro bins ps0 maxDeg0 gU0 gL0 hlen hbins hst0 hrun
    cases bins with
    | nil => simp at hlen
    | cons Bs brest =>
      obtain ⟨sp, qs⟩ := hd
      have hbin0 := hbins 0 (by simp)
      simp only [↓reduceIte, List.getElem_cons_zero] at hbin0
      unfold runGapStream at hrun; dsimp only at hrun
      by_cases hchk : (0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) &&
          (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0
      · rw [hchk, Bool.not_true, ite_eq_right (by decide)] at hrun
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        obtain ⟨⟨⟨hj0, hcl⟩, htl⟩, hok⟩ := hchk
        split_ifs at hrun with hguard
        simp only [Bool.and_eq_true, beq_iff_eq] at hguard
        obtain ⟨⟨hg1, hg2⟩, hqs_ok⟩ := hguard
        have hst1 := swarGap_single_step_sound hM hg hbin0.1 hbin0.2 hst0
          ⟨hj0, hcl, htl, hok⟩ hg1 hg2
        intro i hi q hq hqk hqu
        cases i with
        | zero =>
          simp only [prefixBins, List.getElem_cons_zero] at hq hqu ⊢
          have hg_le := checkGapQueries_sound hqs_ok q hq
          have hsem := hst1.2.2.2.2.2 q.k hqk q.u 0 (by simpa using hqu)
          simp only [Nat.sub_zero] at hsem
          have hV_nn : 0 ≤ sieveProduct g (Bs ++ ps0) := (sieveProduct_pos hst1.1).le
          exact hsem.trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast hg_le) (by positivity)) hV_nn)
        | succ i' =>
          simp only [prefixBins, List.getElem_cons_succ] at hq hqu ⊢
          have hlen' : rest.length = brest.length := by simp at hlen; exact hlen
          have hbins' : ∀ j (hj : j < rest.length),
              (if j = 0 then sp.j else (rest[j - 1]'(by omega)).1.j) ≤ (rest[j]'hj).1.j ∧
              GapBinSound deg g M.K (rest[j]'hj).1 (brest[j]'(by omega)) := fun j hj => by
            have h := hbins (j + 1) (by simp; omega)
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, List.getElem_cons_succ] at h
            cases j <;> exact h
          exact ih brest (Bs ++ ps0) sp.j _ _ hlen' hbins' hst1 hrun i' (by simp at hi; omega) q hq hqk hqu
      · rw [Bool.eq_false_iff.mpr hchk, Bool.not_false, ite_eq_left rfl] at hrun; simp at hrun
end MidZoneSwarSound
namespace MidZoneBinBounds
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open SwitchedMainTermProto SwitchedFold19Proto
open MidZoneSwarDp MidZoneSwarSound
open scoped Classical
private def U64_b : ℕ := 2 ^ 64
private theorem U64_b_pos : 0 < U64_b := by unfold U64_b; positivity
theorem invPowVal_sound {eNum eDen : ℕ} {E : ℝ} (hEn : 0 < eNum) (hEd : 0 < eDen)
    (hE : 0 < E) (h_le : (eNum : ℝ) / (eDen : ℝ) ≤ E) :
    ∀ k : ℕ, 1 / E ^ k ≤ (invPowVal eNum eDen k : ℝ) / (U64_b : ℝ) := by
  have hU_pos : (0 : ℝ) < (U64_b : ℝ) := by exact_mod_cast U64_b_pos
  have hEn_pos : (0 : ℝ) < (eNum : ℝ) := by exact_mod_cast hEn
  have hEd_pos : (0 : ℝ) < (eDen : ℝ) := by exact_mod_cast hEd
  have hinvE : 1 / E ≤ (eDen : ℝ) / (eNum : ℝ) := by
    rw [div_le_div_iff₀ hE hEn_pos, one_mul, mul_comm]
    exact (div_le_iff₀ hEd_pos).mp h_le
  intro k
  induction k with
  | zero =>
    simp only [pow_zero, div_one, invPowVal, Nat.shiftLeft_eq, one_mul]
    unfold U64_b; rw [div_self (by positivity)]
  | succ m ih =>
    simp only [invPowVal]
    have hdiv : ((invPowVal eNum eDen m * eDen : ℕ) : ℝ) / (eNum : ℝ) ≤
        (((invPowVal eNum eDen m * eDen + eNum - 1) / eNum : ℕ) : ℝ) := by
      have h1 : (invPowVal eNum eDen m * eDen : ℕ) ≤
          ((invPowVal eNum eDen m * eDen + eNum - 1) / eNum) * eNum := by
        have hm := Nat.div_add_mod (invPowVal eNum eDen m * eDen + eNum - 1) eNum
        have hlt := Nat.mod_lt (invPowVal eNum eDen m * eDen + eNum - 1) hEn
        rw [mul_comm] at hm; omega
      exact (div_le_iff₀ hEn_pos).mpr (by exact_mod_cast h1)
    calc 1 / E ^ (m + 1) = (1 / E ^ m) * (1 / E) := by rw [pow_succ]; ring
      _ ≤ ((invPowVal eNum eDen m : ℝ) / (U64_b : ℝ)) * ((eDen : ℝ) / (eNum : ℝ)) :=
          mul_le_mul ih hinvE (by positivity) (by positivity)
      _ = (((invPowVal eNum eDen m * eDen : ℕ) : ℝ) / (eNum : ℝ)) / (U64_b : ℝ) := by
          push_cast; ring
      _ ≤ (((invPowVal eNum eDen m * eDen + eNum - 1) / eNum : ℕ) : ℝ) / (U64_b : ℝ) :=
          div_le_div_of_nonneg_right hdiv hU_pos.le
def primeBinList (A B : ℕ) : List ℕ :=
  ((List.range (B + 1)).filter (fun p => decide (A < p ∧ p.Prime))).reverse
theorem mem_primeBinList {A B p : ℕ} :
    p ∈ primeBinList A B ↔ A < p ∧ p ≤ B ∧ p.Prime := by
  simp only [primeBinList, List.mem_reverse, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩
theorem primeBinList_nodup (A B : ℕ) : (primeBinList A B).Nodup := by
  simp only [primeBinList, List.nodup_reverse]
  exact List.nodup_range.filter _
theorem primeBinList_toFinset (A B : ℕ) :
    (primeBinList A B).toFinset = (Finset.Ioc A B).filter Nat.Prime := by
  ext p
  simp only [List.mem_toFinset, mem_primeBinList, Finset.mem_filter, Finset.mem_Ioc]
  tauto
theorem primeBinList_length_eq_card (A B : ℕ) :
    (primeBinList A B).length = ((Finset.Ioc A B).filter Nat.Prime).card := by
  rw [← primeBinList_toFinset, List.toFinset_card_of_nodup (primeBinList_nodup A B)]
theorem primeBinList_map_sum {α : Type*} [AddCommMonoid α] (A B : ℕ) (f : ℕ → α) :
    ((primeBinList A B).map f).sum = ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f p := by
  rw [← primeBinList_toFinset, List.sum_toFinset f (primeBinList_nodup A B)]
theorem sievePrimes_eq_primeBinList_append {A B : ℕ} (h2 : 2 ≤ A) (hAB : A ≤ B) :
    sievePrimes B = primeBinList A B ++ sievePrimes A := by
  unfold sievePrimes primeBinList
  rw [← List.reverse_append]
  congr 1
  induction B, hAB using Nat.le_induction with
  | base =>
    have hempty : (List.range (A + 1)).filter (fun p => decide (A < p ∧ p.Prime)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp; simp only [List.mem_range] at hp; simp only [decide_eq_true_eq]; omega
    rw [hempty, List.append_nil]
  | succ m hm ih =>
    rw [List.range_succ, List.filter_append, List.filter_append, ih, List.append_assoc]
    congr 1
    simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]
    by_cases hp : (m + 1).Prime
    · have h2m : 2 < m + 1 := by omega
      have hAm : A < m + 1 := by omega
      simp [hp, h2m, hAm]
    · simp [hp]
theorem sievePrimes_filter_gt19_eq_primeBinList {z : ℕ} :
    (sievePrimes z).filter (fun p => decide (19 < p)) = primeBinList 19 z := by
  unfold sievePrimes primeBinList
  rw [List.filter_reverse, List.filter_filter]
  congr 1
  refine List.filter_congr fun p _ => ?_
  by_cases h19 : 19 < p <;> by_cases hp : p.Prime <;> simp [h19, hp]
  omega
theorem initGapState_valid {M : SwarGapMasks} (deg : ℕ → ℕ) (g : ℕ → ℝ) :
    GapStateValid M deg g [] 0 0 0 := by
  have hslot0 : ∀ k, slot 0 k = 0 := fun k => by unfold slot; rw [Nat.zero_div, Nat.zero_mod]
  refine ⟨(fun _ h => nomatch h), pow_pos B_pos _, pow_pos B_pos _,
    fun k _ => by rw [hslot0]; positivity,
    fun k _ => by rw [hslot0]; positivity,
    fun _ _ _ _ _ => ?_⟩
  simp only [gapColumn, sieveProduct, ite_self, hslot0, Nat.cast_zero, zero_div, mul_one, le_rfl]
def packList : List ℕ → ℕ
  | [] => 0
  | v :: vs => v + (packList vs <<< 128)
private theorem add_mul_lt_mul_B {a b m : ℕ} (ha : a < B) (hb : b < m) :
    a + B * b < B * m := by
  calc a + B * b < B + B * b := Nat.add_lt_add_right ha _
    _ = B * (b + 1) := by ring
    _ ≤ B * m := Nat.mul_le_mul_left B hb
theorem packList_spec : ∀ (vs : List ℕ), (∀ v ∈ vs, v < B) →
    packList vs < B ^ vs.length ∧
    ∀ k, slot (packList vs) k = vs.getD k 0 := by
  intro vs
  induction vs with
  | nil =>
    intro _
    refine ⟨?_, fun k => ?_⟩
    · change 0 < B ^ 0; rw [pow_zero]; exact Nat.zero_lt_one
    · change slot 0 k = 0; unfold slot; rw [Nat.zero_div, Nat.zero_mod]
  | cons v rest ih =>
    intro hall
    have hv : v < B := hall v List.mem_cons_self
    obtain ⟨hlt, hsl⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
    have hsh : packList rest <<< 128 = B * packList rest := by
      have h1 := shiftLeft_128_eq_mul_B_pow (packList rest) 1
      simpa [pow_one, mul_comm] using h1
    refine ⟨?_, fun k => ?_⟩
    · change v + (packList rest <<< 128) < B ^ (rest.length + 1)
      rw [hsh, pow_succ']
      exact add_mul_lt_mul_B hv hlt
    · change slot (v + (packList rest <<< 128)) k = (v :: rest).getD k 0
      rw [hsh]
      cases k with
      | zero =>
        rw [slot_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv, List.getD_cons_zero]
      | succ k' =>
        rw [slot_succ, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hv, zero_add, hsl k', List.getD_cons_succ]
def mkHeadMDListAux (tbl : List SwitchedHead19TableProto.Head19Entry) (maxT eNum eDen : ℕ) (isQ1 : Bool) :
    ℕ → ℕ → ℕ → List ℕ × List ℕ
  | 0, _, _ => ([], [])
  | rem + 1, k, uCur =>
    let e := SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k
    let den := if isQ1 then 16588800000 * S else 1658880 * S
    let mRaw := if isQ1 then e.m1 else e.m0
    let dRaw := if isQ1 then e.d1 else e.d0
    let mVal := (mRaw * uCur + den - 1) / den
    let dVal := (dRaw * uCur + den - 1) / den
    let uNext := (uCur * eDen + eNum - 1) / eNum
    let (ms, ds) := mkHeadMDListAux tbl maxT eNum eDen isQ1 rem (k + 1) uNext
    (mVal :: ms, dVal :: ds)
theorem mkHeadMDListAux_spec (tbl : List SwitchedHead19TableProto.Head19Entry) (maxT eNum eDen : ℕ) (isQ1 : Bool) :
    ∀ (len k : ℕ),
      let res := mkHeadMDListAux tbl maxT eNum eDen isQ1 len k (invPowVal eNum eDen k)
      res.1.length = len ∧ res.2.length = len ∧
      (∀ i < len,
        let e := SwitchedHead19TableProto.lookupHeadTable19 tbl maxT (k + i)
        let den := if isQ1 then 16588800000 * S else 1658880 * S
        res.1.getD i 0 = ((if isQ1 then e.m1 else e.m0) * invPowVal eNum eDen (k + i) + den - 1) / den ∧
        res.2.getD i 0 = ((if isQ1 then e.d1 else e.d0) * invPowVal eNum eDen (k + i) + den - 1) / den) := by
  intro len
  induction len with
  | zero => intro k; simp [mkHeadMDListAux]
  | succ m ih =>
    intro k
    have hstep : (invPowVal eNum eDen k * eDen + eNum - 1) / eNum = invPowVal eNum eDen (k + 1) := rfl
    have hrec := ih (k + 1)
    dsimp only [mkHeadMDListAux] at hrec ⊢
    rw [hstep]
    refine ⟨by simp [hrec.1], by simp [hrec.2.1], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ i' =>
      have hsub := hrec.2.2 i' (by omega)
      have hki : k + 1 + i' = k + (i' + 1) := by omega
      rw [hki] at hsub
      simpa only [List.getD_cons_succ] using hsub
def initMDStates (K : ℕ) (deg : ℕ → ℕ) (eNum eDen : ℕ) (isQ1 : Bool) : ℕ × ℕ × ℕ × ℕ :=
  let tblT := SwitchedHead19TableProto.buildHeadTable19 deg true
  let tblF := SwitchedHead19TableProto.buildHeadTable19 deg false
  let maxTT := SwitchedHead19TableProto.maxThr19 deg true
  let maxTF := SwitchedHead19TableProto.maxThr19 deg false
  let pT := mkHeadMDListAux tblT maxTT eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
  let pF := mkHeadMDListAux tblF maxTF eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
  (packList pT.1, packList pF.1, packList pT.2, packList pF.2)
private theorem packHeadMD_slots {K limM limD eNum eDen : ℕ} {isQ1 : Bool}
    (hlimM : limM ≤ 64) (hlimD : limD ≤ 64)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ)
    (hmTb : ∀ v ∈ (mkHeadMDListAux tblT maxTT eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)).1, v < 2 ^ limM)
    (hmFb : ∀ v ∈ (mkHeadMDListAux tblF maxTF eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)).1, v < 2 ^ limM)
    (hdTb : ∀ v ∈ (mkHeadMDListAux tblT maxTT eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)).2, v < 2 ^ limD)
    (hdFb : ∀ v ∈ (mkHeadMDListAux tblF maxTF eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)).2, v < 2 ^ limD) :
    let pT := mkHeadMDListAux tblT maxTT eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
    let pF := mkHeadMDListAux tblF maxTF eNum eDen isQ1 (K + 1) 0 (invPowVal eNum eDen 0)
    let mT := packList pT.1
    let mF := packList pF.1
    let dT := packList pT.2
    let dF := packList pF.2
    mT < B ^ (K + 1) ∧ mF < B ^ (K + 1) ∧ dT < B ^ (K + 1) ∧ dF < B ^ (K + 1) ∧
    (∀ k ≤ K, slot mT k < 2 ^ limM) ∧ (∀ k ≤ K, slot mF k < 2 ^ limM) ∧
    (∀ k ≤ K, slot dT k < 2 ^ limD) ∧ (∀ k ≤ K, slot dF k < 2 ^ limD) ∧
    (∀ k ≤ K,
      let eT := SwitchedHead19TableProto.lookupHeadTable19 tblT maxTT k
      let eF := SwitchedHead19TableProto.lookupHeadTable19 tblF maxTF k
      let den := if isQ1 then 16588800000 * S else 1658880 * S
      slot mT k = ((if isQ1 then eT.m1 else eT.m0) * invPowVal eNum eDen k + den - 1) / den ∧
      slot dT k = ((if isQ1 then eT.d1 else eT.d0) * invPowVal eNum eDen k + den - 1) / den ∧
      slot mF k = ((if isQ1 then eF.m1 else eF.m0) * invPowVal eNum eDen k + den - 1) / den ∧
      slot dF k = ((if isQ1 then eF.d1 else eF.d0) * invPowVal eNum eDen k + den - 1) / den) := by
  have h2m_lt_B : 2 ^ limM < B := by
    rw [B_eq_pow2]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have h2d_lt_B : 2 ^ limD < B := by
    rw [B_eq_pow2]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hspecT := mkHeadMDListAux_spec tblT maxTT eNum eDen isQ1 (K + 1) 0
  have hspecF := mkHeadMDListAux_spec tblF maxTF eNum eDen isQ1 (K + 1) 0
  have hpMT := packList_spec _ (fun v hv => (hmTb v hv).trans h2m_lt_B)
  have hpMF := packList_spec _ (fun v hv => (hmFb v hv).trans h2m_lt_B)
  have hpDT := packList_spec _ (fun v hv => (hdTb v hv).trans h2d_lt_B)
  have hpDF := packList_spec _ (fun v hv => (hdFb v hv).trans h2d_lt_B)
  rw [hspecT.1] at hpMT; rw [hspecF.1] at hpMF; rw [hspecT.2.1] at hpDT; rw [hspecF.2.1] at hpDF
  have hget_lt : ∀ (xs : List ℕ) (U k : ℕ), xs.length = K + 1 → (∀ v ∈ xs, v < U) → k ≤ K → xs.getD k 0 < U := by
    intro xs U k hlen hall hk
    have hlt : k < xs.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact hall _ (List.getElem_mem hlt)
  refine ⟨hpMT.1, hpMF.1, hpDT.1, hpDF.1,
    fun k hk => by rw [hpMT.2 k]; exact hget_lt _ _ k hspecT.1 hmTb hk,
    fun k hk => by rw [hpMF.2 k]; exact hget_lt _ _ k hspecF.1 hmFb hk,
    fun k hk => by rw [hpDT.2 k]; exact hget_lt _ _ k hspecT.2.1 hdTb hk,
    fun k hk => by rw [hpDF.2 k]; exact hget_lt _ _ k hspecF.2.1 hdFb hk,
    fun k hk => ?_⟩
  have hT := hspecT.2.2 k (by omega)
  have hF := hspecF.2.2 k (by omega)
  simp only [Nat.zero_add] at hT hF
  exact ⟨(hpMT.2 k).trans hT.1, (hpDT.2 k).trans hT.2, (hpMF.2 k).trans hF.1, (hpDF.2 k).trans hF.2⟩
private theorem init_ceil_step {eNum eDen k raw c : ℕ} {E cR : ℝ}
    (hEn : 0 < eNum) (hEd : 0 < eDen) (hE : 0 < E) (hE_le : (eNum : ℝ) / (eDen : ℝ) ≤ E)
    (hc : 0 < c) (hcR_eq : ((c : ℕ) : ℝ) = cR) :
    ((raw : ℝ) / cR) ≤
      ((((raw * invPowVal eNum eDen k + c * S - 1) / (c * S) : ℕ) : ℝ) / (S : ℝ)) * E ^ k := by
  subst hcR_eq
  have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
  have hU_eq_SS : (U64_b : ℝ) = (S : ℝ) * (S : ℝ) := by
    unfold U64_b; rw [S_eq_pow2]; norm_num
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hcs_pos : 0 < c * S := Nat.mul_pos hc S_pos
  have hnat : raw * invPowVal eNum eDen k ≤ ((raw * invPowVal eNum eDen k + c * S - 1) / (c * S)) * (c * S) := by
    have hm := Nat.div_add_mod (raw * invPowVal eNum eDen k + c * S - 1) (c * S)
    have hlt := Nat.mod_lt (raw * invPowVal eNum eDen k + c * S - 1) hcs_pos
    rw [mul_comm] at hm; omega
  have hreal : (raw : ℝ) * (invPowVal eNum eDen k : ℝ) / ((c : ℝ) * (U64_b : ℝ)) ≤
      (((raw * invPowVal eNum eDen k + c * S - 1) / (c * S) : ℕ) : ℝ) / (S : ℝ) := by
    rw [hU_eq_SS]
    have hle' : ((raw * invPowVal eNum eDen k : ℕ) : ℝ) ≤
        (((raw * invPowVal eNum eDen k + c * S - 1) / (c * S) : ℕ) : ℝ) * ((c * S : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) hS_posR]
    push_cast at hle'
    nlinarith only [hle', hS_posR, hcR]
  have hEk_pos : 0 < E ^ k := pow_pos hE k
  have hinv := invPowVal_sound hEn hEd hE hE_le k
  rw [← div_le_iff₀ hEk_pos]
  calc (raw : ℝ) / (c : ℝ) / E ^ k = ((raw : ℝ) / (c : ℝ)) * (1 / E ^ k) := by ring
    _ ≤ ((raw : ℝ) / (c : ℝ)) * ((invPowVal eNum eDen k : ℝ) / (U64_b : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (raw : ℝ) * (invPowVal eNum eDen k : ℝ) / ((c : ℝ) * (U64_b : ℝ)) := by ring
    _ ≤ (((raw * invPowVal eNum eDen k + c * S - 1) / (c * S) : ℕ) : ℝ) / (S : ℝ) := hreal
private theorem wSmall0_proto_eq :
    SwitchedFold19Proto.wSmall0 = SwitchedHead19TableProto.wSmall0 := rfl
private theorem wSmall1_proto_eq :
    SwitchedFold19Proto.wSmall1 = SwitchedHead19TableProto.wSmall1 := rfl
private theorem smallWords19_proto_eq (deg : ℕ → ℕ) (u : Bool) (rem : ℕ) :
    SwitchedFold19Proto.smallWords19 deg u rem = SwitchedHead19TableProto.smallWords19 deg u rem := by
  have hS : SwitchedFold19Proto.smallPs19 = SwitchedHead19TableProto.smallPs19 := rfl
  have hbg : SwitchedFold19Proto.binGateRem deg rem = SwitchedHead19TableProto.binGateRem deg rem := rfl
  unfold SwitchedFold19Proto.smallWords19 SwitchedHead19TableProto.smallWords19
  rw [hS, hbg]
private theorem foldedCoeff19_proto_eq (deg : ℕ → ℕ) (u : Bool) (rem r2 : ℕ) :
    SwitchedFold19Proto.foldedCoeff19 deg u rem r2 =
    SwitchedHead19TableProto.foldedCoeff19 deg u rem r2 := by
  unfold SwitchedFold19Proto.foldedCoeff19 SwitchedHead19TableProto.foldedCoeff19
  rw [smallWords19_proto_eq]
private theorem headMass19_proto_eq (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) :
    SwitchedFold19Proto.headMass19 deg W u rem =
    SwitchedHead19TableProto.headMass19 deg W u rem := by
  have hM : SwitchedFold19Proto.M19 = SwitchedHead19TableProto.M19 := rfl
  unfold SwitchedFold19Proto.headMass19 SwitchedHead19TableProto.headMass19
  refine Finset.sum_congr (congrArg Nat.divisors hM) fun r2 _ => by rw [foldedCoeff19_proto_eq]
private theorem headDeg19_proto_eq (deg : ℕ → ℕ) (W : ℕ → ℝ) (u : Bool) (rem : ℕ) :
    SwitchedFold19Proto.headDeg19 deg W u rem =
    SwitchedHead19TableProto.headDeg19 deg W u rem := by
  have hM : SwitchedFold19Proto.M19 = SwitchedHead19TableProto.M19 := rfl
  have hd : ∀ r2, SwitchedFold19Proto.degSum deg r2 = SwitchedHead19TableProto.degSum deg r2 := fun _ => rfl
  unfold SwitchedFold19Proto.headDeg19 SwitchedHead19TableProto.headDeg19
  refine Finset.sum_congr (congrArg Nat.divisors hM) fun r2 _ => by rw [foldedCoeff19_proto_eq, hd r2]
private theorem tailMassSum_singleton_nil (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ)
    (Φ : Bool → ℕ → ℝ) (u : Bool) (s : List ℕ) :
    tailMassSum deg K g Φ u s [[]] = Φ u (K - (s.map deg).sum) := by
  unfold tailMassSum wordWeight parityNext
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil,
    List.nil_append, List.length_nil, ↓reduceIte, one_mul, add_zero]
private theorem tailLogSum_singleton_nil (deg : ℕ → ℕ) (K : ℕ) (g : ℕ → ℝ)
    (Φ Ψ : Bool → ℕ → ℝ) (u : Bool) (s : List ℕ) :
    tailLogSum deg K g Φ Ψ u s [[]] = Ψ u (K - (s.map deg).sum) := by
  unfold tailLogSum wordWeight parityNext
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil,
    List.nil_append, List.length_nil, ↓reduceIte, one_mul, Nat.cast_zero,
    zero_mul, add_zero]
theorem initMDStates_valid {M : SwarMDMasks} (hM : M.Valid)
    (deg : ℕ → ℕ) (g : ℕ → ℝ) (eNum eDen : ℕ) (isQ1 : Bool) {E : ℝ}
    (hEn : 0 < eNum) (hEd : 0 < eDen) (hE : 0 < E)
    (hE_le : (eNum : ℝ) / (eDen : ℝ) ≤ E)
    (hlist_lt :
      let tblT := SwitchedHead19TableProto.buildHeadTable19 deg true
      let tblF := SwitchedHead19TableProto.buildHeadTable19 deg false
      let pT := mkHeadMDListAux tblT (SwitchedHead19TableProto.maxThr19 deg true) eNum eDen isQ1 (M.K + 1) 0 (invPowVal eNum eDen 0)
      let pF := mkHeadMDListAux tblF (SwitchedHead19TableProto.maxThr19 deg false) eNum eDen isQ1 (M.K + 1) 0 (invPowVal eNum eDen 0)
      (∀ v ∈ pT.1, v < 2 ^ M.limMPow) ∧ (∀ v ∈ pF.1, v < 2 ^ M.limMPow) ∧
      (∀ v ∈ pT.2, v < 2 ^ M.limDPow) ∧ (∀ v ∈ pF.2, v < 2 ^ M.limDPow)) :
    let st := initMDStates M.K deg eNum eDen isQ1
    let w := if isQ1 then wSmall1 else wSmall0
    MDStateValid M deg g (headMass19 deg w) (headDeg19 deg w) E [] 0 st.1 st.2.1 st.2.2.1 st.2.2.2 := by
  obtain ⟨hlimM, hlimD, _, _, _, _, _, _, _⟩ := hM
  obtain ⟨hmTb, hmFb, hdTb, hdFb⟩ := hlist_lt
  dsimp only [initMDStates]
  generalize htblT : SwitchedHead19TableProto.buildHeadTable19 deg true = tblT at hmTb hdTb ⊢
  generalize htblF : SwitchedHead19TableProto.buildHeadTable19 deg false = tblF at hmFb hdFb ⊢
  generalize hmaxTT : SwitchedHead19TableProto.maxThr19 deg true = maxTT at hmTb hdTb ⊢
  generalize hmaxTF : SwitchedHead19TableProto.maxThr19 deg false = maxTF at hmFb hdFb ⊢
  obtain ⟨h1, h2, h3, h4, b1, b2, b3, b4, hslots⟩ :=
    packHeadMD_slots hlimM hlimD tblT tblF maxTT maxTF hmTb hmFb hdTb hdFb
  refine ⟨h1, h2, h3, h4, b1, b2, b3, b4, ?_⟩
  intro K_cell hKc u s _
  set k := K_cell - (s.map deg).sum
  have hkM : k ≤ M.K := (Nat.sub_le _ _).trans hKc
  have hret : retainedWords (binGate deg K_cell) u [] s = [[]] := rfl
  rw [hret, tailMassSum_singleton_nil, tailLogSum_singleton_nil]
  have hsnd := SwitchedHead19TableProto.headTable19_sound deg u k
  have hsl := hslots k hkM
  have hc0_pos : (0 : ℕ) < 1658880 := by norm_num
  have hc1_pos : (0 : ℕ) < 16588800000 := by norm_num
  have hc0_cast : ((1658880 : ℕ) : ℝ) = (1658880 : ℝ) := by norm_num
  have hc1_cast : ((16588800000 : ℕ) : ℝ) = (16588800000 : ℝ) := by norm_num
  cases u
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsnd hsl ⊢
    rw [htblF, hmaxTF] at hsnd
    cases isQ1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      rw [hsl.2.2.1, hsl.2.2.2, headMass19_proto_eq, headDeg19_proto_eq, wSmall0_proto_eq]
      exact ⟨hsnd.1.le.trans (init_ceil_step hEn hEd hE hE_le hc0_pos hc0_cast),
        hsnd.2.1.le.trans (init_ceil_step hEn hEd hE hE_le hc0_pos hc0_cast)⟩
    · simp only [↓reduceIte] at hsl ⊢
      rw [hsl.2.2.1, hsl.2.2.2, headMass19_proto_eq, headDeg19_proto_eq, wSmall1_proto_eq]
      exact ⟨hsnd.2.2.1.trans (init_ceil_step hEn hEd hE hE_le hc1_pos hc1_cast),
        hsnd.2.2.2.1.trans (init_ceil_step hEn hEd hE hE_le hc1_pos hc1_cast)⟩
  · simp only [↓reduceIte] at hsnd hsl ⊢
    rw [htblT, hmaxTT] at hsnd
    cases isQ1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsl ⊢
      rw [hsl.1, hsl.2.1, headMass19_proto_eq, headDeg19_proto_eq, wSmall0_proto_eq]
      exact ⟨hsnd.1.le.trans (init_ceil_step hEn hEd hE hE_le hc0_pos hc0_cast),
        hsnd.2.1.le.trans (init_ceil_step hEn hEd hE hE_le hc0_pos hc0_cast)⟩
    · simp only [↓reduceIte] at hsl ⊢
      rw [hsl.1, hsl.2.1, headMass19_proto_eq, headDeg19_proto_eq, wSmall1_proto_eq]
      exact ⟨hsnd.2.2.1.trans (init_ceil_step hEn hEd hE hE_le hc1_pos hc1_cast),
        hsnd.2.2.2.1.trans (init_ceil_step hEn hEd hE hE_le hc1_pos hc1_cast)⟩
theorem g_q1_le_inv_add_sqrt2 {p : ℕ} (hp : 3 ≤ p) :
    g_q1 p ≤ 1 / ((p : ℝ) - 1) + Real.sqrt 2 / Real.sqrt ((p : ℝ) - 1) := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hrad : ((p : ℝ) - 2) * (2 - 3 / (p : ℝ)) ≤ 2 * ((p : ℝ) - 1) := by
    have : 2 * ((p : ℝ) - 1) - ((p : ℝ) - 2) * (2 - 3 / (p : ℝ)) = 5 - 6 / (p : ℝ) := by
      field_simp [hp_pos.ne']; ring
    have h6 : 6 / (p : ℝ) ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
    linarith
  have hsq : Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) ≤ Real.sqrt 2 * Real.sqrt ((p : ℝ) - 1) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hrad
  unfold g_q1
  have hdiv : (1 + Real.sqrt 2 * Real.sqrt ((p : ℝ) - 1)) / ((p : ℝ) - 1) =
      1 / ((p : ℝ) - 1) + Real.sqrt 2 / Real.sqrt ((p : ℝ) - 1) := by
    rw [add_div]
    congr 1
    have hsq_pos : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hp1_pos
    rw [div_eq_div_iff hp1_pos.ne' hsq_pos.ne']
    calc Real.sqrt 2 * Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)
        = Real.sqrt 2 * (Real.sqrt ((p : ℝ) - 1) * Real.sqrt ((p : ℝ) - 1)) := by ring
      _ = Real.sqrt 2 * ((p : ℝ) - 1) := by rw [Real.mul_self_sqrt hp1_pos.le]
  rw [← hdiv]
  exact div_le_div_of_nonneg_right (by linarith) hp1_pos.le
theorem sieveProduct_ge_exp_neg {A : ℕ} (hA : 3 ≤ A) (Bs : List ℕ)
    (hBs : ∀ p ∈ Bs, A < p) {B_ub : ℝ}
    (hB : (Bs.map primeDensity).sum ≤ B_ub) :
    Real.exp (-B_ub * (1 + 1 / ((A : ℝ) - 1))) ≤ sieveProduct primeDensity Bs := by
  have hA1_pos : (0 : ℝ) < (A : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    linarith
  have hprod : Real.exp (-(Bs.map primeDensity).sum * (1 + 1 / ((A : ℝ) - 1))) ≤
      sieveProduct primeDensity Bs := by
    clear hB
    induction Bs with
    | nil => simp [sieveProduct]
    | cons p rest ih =>
      have hpA : A < p := hBs p List.mem_cons_self
      have hrest := ih fun q hq => hBs q (List.mem_cons_of_mem _ hq)
      have hp_ge : (A : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpA
      have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hfac : Real.exp (-primeDensity p * (1 + 1 / ((A : ℝ) - 1))) ≤ 1 - primeDensity p := by
        unfold primeDensity
        have h1m : 1 - 1 / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
          field_simp [hp1_pos.ne']; ring
        have hinv : 1 / (1 - 1 / ((p : ℝ) - 1)) = 1 + 1 / ((p : ℝ) - 2) := by
          rw [h1m, one_div_div]; field_simp [hp2_pos.ne']; ring
        have hexp_ub : 1 / (1 - 1 / ((p : ℝ) - 1)) ≤ Real.exp (1 / ((p : ℝ) - 2)) := by
          rw [hinv]; linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]
        have hstep1 : Real.exp (-(1 / ((p : ℝ) - 2))) ≤ 1 - 1 / ((p : ℝ) - 1) := by
          rw [Real.exp_neg]
          have hpos : 0 < 1 - 1 / ((p : ℝ) - 1) := by rw [h1m]; positivity
          exact (inv_le_iff_one_le_mul₀' (Real.exp_pos _)).mpr
            (by have := (div_le_iff₀ hpos).mp hexp_ub; linarith)
        have hle_exp : -(1 / ((p : ℝ) - 1)) * (1 + 1 / ((A : ℝ) - 1)) ≤ -(1 / ((p : ℝ) - 2)) := by
          have hdecomp : 1 / ((p : ℝ) - 2) = 1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
            field_simp [hp1_pos.ne', hp2_pos.ne']; ring
          have hcomp : 1 / (((p : ℝ) - 1) * ((p : ℝ) - 2)) ≤ 1 / (((p : ℝ) - 1) * ((A : ℝ) - 1)) :=
            one_div_le_one_div_of_le (mul_pos hp1_pos hA1_pos)
              (mul_le_mul_of_nonneg_left (by linarith) hp1_pos.le)
          have hrhs : (1 / ((p : ℝ) - 1)) * (1 + 1 / ((A : ℝ) - 1)) =
              1 / ((p : ℝ) - 1) + 1 / (((p : ℝ) - 1) * ((A : ℝ) - 1)) := by
            field_simp [hp1_pos.ne', hA1_pos.ne']
          linarith
        exact (Real.exp_le_exp.mpr hle_exp).trans hstep1
      simp only [List.map_cons, List.sum_cons, sieveProduct]
      have hrew : -((primeDensity p + (rest.map primeDensity).sum) * (1 + 1 / ((A : ℝ) - 1))) =
          -primeDensity p * (1 + 1 / ((A : ℝ) - 1)) + -(rest.map primeDensity).sum * (1 + 1 / ((A : ℝ) - 1)) := by ring
      rw [show -(primeDensity p + (rest.map primeDensity).sum) * (1 + 1 / ((A : ℝ) - 1)) =
          -primeDensity p * (1 + 1 / ((A : ℝ) - 1)) + -(rest.map primeDensity).sum * (1 + 1 / ((A : ℝ) - 1)) by ring,
        Real.exp_add]
      exact mul_le_mul hfac hrest (Real.exp_pos _).le (by
        unfold primeDensity; linarith [show 1 / ((p : ℝ) - 1) ≤ 1 from (div_le_one hp1_pos).mpr (by linarith)])
  refine (Real.exp_le_exp.mpr ?_).trans hprod
  have h1 : 0 ≤ 1 + 1 / ((A : ℝ) - 1) := by positivity
  nlinarith
theorem sieveProduct_le_exp_neg (Bs : List ℕ) (hBs : ∀ p ∈ Bs, 2 < p) {B_lb : ℝ}
    (hB : B_lb ≤ (Bs.map primeDensity).sum) :
    sieveProduct primeDensity Bs ≤ Real.exp (-B_lb) := by
  have hprod : sieveProduct primeDensity Bs ≤ Real.exp (-(Bs.map primeDensity).sum) := by
    clear hB
    induction Bs with
    | nil => simp [sieveProduct]
    | cons p rest ih =>
      have hp2 : 2 < p := hBs p List.mem_cons_self
      have hrest := ih fun q hq => hBs q (List.mem_cons_of_mem _ hq)
      have hfac : 1 - primeDensity p ≤ Real.exp (-primeDensity p) := by
        linarith [Real.add_one_le_exp (-primeDensity p)]
      have h1nn : 0 ≤ 1 - primeDensity p := by
        unfold primeDensity
        have hp1 : (1 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
          linarith
        linarith [show 1 / ((p : ℝ) - 1) ≤ 1 from (div_le_one (by linarith)).mpr (by linarith)]
      have hsnn : 0 ≤ sieveProduct primeDensity rest := by
        refine (sieveProduct_pos fun q hq => ?_).le
        unfold primeDensity
        have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast hBs q (List.mem_cons_of_mem _ hq)
        exact (div_lt_one (by linarith)).mpr (by linarith)
      simp only [List.map_cons, List.sum_cons, sieveProduct, neg_add, Real.exp_add]
      exact mul_le_mul hfac hrest hsnn (Real.exp_pos _).le
  exact hprod.trans (Real.exp_le_exp.mpr (by linarith))
theorem primeBinList_card_sum_of_prefixStats {A B cA sA cB sB : ℕ}
    (h2 : 2 ≤ A) (hAB : A ≤ B)
    (hA : PrimeBitmap.prefixStats A = (cA, sA))
    (hB : PrimeBitmap.prefixStats B = (cB, sB)) :
    (primeBinList A B).length = cB - cA ∧
    (primeBinList A B).sum = sB - sA ∧
    cA ≤ cB ∧ sA ≤ sB := by
  have hsplit : (Finset.Icc 2 B).filter Nat.Prime =
      (Finset.Icc 2 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h3⟩, hp⟩
      by_cases h : p ≤ A
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h3⟩, hp⟩
    · rintro (⟨⟨h1, h3⟩, hp⟩ | ⟨⟨h1, h3⟩, hp⟩)
      · exact ⟨⟨h1, h3.trans hAB⟩, hp⟩
      · exact ⟨⟨by omega, h3⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 2 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hcA : ((Finset.Icc 2 A).filter Nat.Prime).card = cA := congrArg Prod.fst hA
  have hsA : ∑ p ∈ (Finset.Icc 2 A).filter Nat.Prime, p = sA := congrArg Prod.snd hA
  have hcB : ((Finset.Icc 2 B).filter Nat.Prime).card = cB := congrArg Prod.fst hB
  have hsB : ∑ p ∈ (Finset.Icc 2 B).filter Nat.Prime, p = sB := congrArg Prod.snd hB
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcA] at hcB
  rw [hsplit, Finset.sum_union hdisj, hsA] at hsB
  have hlen : (primeBinList A B).length = ((Finset.Ioc A B).filter Nat.Prime).card :=
    primeBinList_length_eq_card A B
  have hsum : (primeBinList A B).sum = ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, p := by
    have := primeBinList_map_sum A B (fun p => p)
    simpa only [List.map_id'] using this
  exact ⟨by omega, by omega, by omega, by omega⟩
theorem primeBinList_density_sum_ub {A B : ℕ} (h2 : 2 ≤ A) (hAB : A < B) :
    let C := (primeBinList A B).length
    let Sp := (primeBinList A B).sum
    ((primeBinList A B).map primeDensity).sum ≤
      ((C : ℝ) * ((A : ℝ) + (B : ℝ)) - (Sp : ℝ)) / ((A : ℝ) * ((B : ℝ) - 1)) := by
  dsimp only
  rw [primeBinList_map_sum, primeBinList_length_eq_card]
  have hsum_eq : ((primeBinList A B).sum : ℝ) = ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ) := by
    rw [Nat.cast_list_sum, primeBinList_map_sum]
  rw [hsum_eq]
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hB1_pos : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (2 : ℝ) < (B : ℝ) := by exact_mod_cast (show 2 < B by omega)
    linarith
  have hpt : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      primeDensity p ≤ ((A : ℝ) + (B : ℝ) - (p : ℝ)) / ((A : ℝ) * ((B : ℝ) - 1)) := by
    intro p hp
    have hI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hAp1 : (A : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hI.1
    have hpB' : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast hI.2
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    unfold primeDensity
    rw [div_le_div_iff₀ hp1_pos (mul_pos hA_pos hB1_pos)]
    have hdiff : ((A : ℝ) + (B : ℝ) - (p : ℝ)) * ((p : ℝ) - 1) - (A : ℝ) * ((B : ℝ) - 1) =
        ((p : ℝ) - ((A : ℝ) + 1)) * ((B : ℝ) - (p : ℝ)) := by ring
    have hnn : 0 ≤ ((p : ℝ) - ((A : ℝ) + 1)) * ((B : ℝ) - (p : ℝ)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  calc ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity p
      ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          ((A : ℝ) + (B : ℝ) - (p : ℝ)) / ((A : ℝ) * ((B : ℝ) - 1)) := Finset.sum_le_sum hpt
    _ = (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, ((A : ℝ) + (B : ℝ) - (p : ℝ))) /
          ((A : ℝ) * ((B : ℝ) - 1)) := by rw [Finset.sum_div]
    _ = (((((Finset.Ioc A B).filter Nat.Prime).card : ℕ) : ℝ) * ((A : ℝ) + (B : ℝ)) -
          ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)) / ((A : ℝ) * ((B : ℝ) - 1)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
theorem primeBinList_density_sum_lb {A B : ℕ} (h2 : 2 ≤ A) :
    let C := (primeBinList A B).length
    let Sp := (primeBinList A B).sum
    ((C : ℝ) ^ 2) / ((Sp : ℝ) - (C : ℝ)) ≤ ((primeBinList A B).map primeDensity).sum := by
  dsimp only
  set Sset := (Finset.Ioc A B).filter Nat.Prime
  rw [primeBinList_map_sum, primeBinList_length_eq_card]
  have hsum_eq : ((primeBinList A B).sum : ℝ) = ∑ p ∈ Sset, (p : ℝ) := by
    rw [Nat.cast_list_sum, primeBinList_map_sum]
  rw [hsum_eq]
  by_cases hC0 : Sset.card = 0
  · change ((Sset.card : ℝ) ^ 2) / ((∑ p ∈ Sset, (p : ℝ)) - (Sset.card : ℝ)) ≤ ∑ p ∈ Sset, primeDensity p
    rw [Finset.card_eq_zero.mp hC0]; simp
  · have hpos_den : 0 < ∑ p ∈ Sset, ((p : ℝ) - 1) := by
      refine Finset.sum_pos (fun p hp => ?_) (Finset.card_pos.mp (Nat.pos_of_ne_zero hC0))
      have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      linarith
    have hden_eq : (∑ p ∈ Sset, (p : ℝ)) - (Sset.card : ℝ) = ∑ p ∈ Sset, ((p : ℝ) - 1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hden_eq, div_le_iff₀ hpos_den]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sset
      (fun p => Real.sqrt ((p : ℝ) - 1))
      (fun p => 1 / Real.sqrt ((p : ℝ) - 1))
    have hlhs : (∑ p ∈ Sset, Real.sqrt ((p : ℝ) - 1) * (1 / Real.sqrt ((p : ℝ) - 1))) = (Sset.card : ℝ) := by
      have : ∀ p ∈ Sset, Real.sqrt ((p : ℝ) - 1) * (1 / Real.sqrt ((p : ℝ) - 1)) = 1 := fun p hp => by
        have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
          linarith
        have hne : Real.sqrt ((p : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
        field_simp [hne]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hr1 : ∑ p ∈ Sset, (Real.sqrt ((p : ℝ) - 1)) ^ 2 = ∑ p ∈ Sset, ((p : ℝ) - 1) :=
      Finset.sum_congr rfl fun p hp => by
        have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
          linarith
        exact Real.sq_sqrt hp1
    have hr2 : ∑ p ∈ Sset, (1 / Real.sqrt ((p : ℝ) - 1)) ^ 2 = ∑ p ∈ Sset, primeDensity p :=
      Finset.sum_congr rfl fun p hp => by
        have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
          linarith
        rw [div_pow, one_pow, Real.sq_sqrt hp1]; rfl
    rw [hlhs, hr1, hr2, mul_comm] at hcs
    exact hcs
theorem primeBinList_gq1_sum_ub {A B : ℕ} (h2 : 2 ≤ A) {B_ub : ℝ}
    (hB : ((primeBinList A B).map primeDensity).sum ≤ B_ub) :
    let C := (primeBinList A B).length
    ((primeBinList A B).map g_q1).sum ≤ B_ub + Real.sqrt (2 * (C : ℝ) * B_ub) := by
  dsimp only
  set Sset := (Finset.Ioc A B).filter Nat.Prime
  rw [primeBinList_map_sum, primeBinList_length_eq_card]
  rw [primeBinList_map_sum] at hB
  have hB_nn : 0 ≤ B_ub :=
    (Finset.sum_nonneg fun p hp => by
      have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      unfold primeDensity
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      exact div_nonneg zero_le_one (by linarith)).trans hB
  have hpt : ∑ p ∈ Sset, g_q1 p ≤
      (∑ p ∈ Sset, primeDensity p) + Real.sqrt 2 * (∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h := g_q1_le_inv_add_sqrt2 (show 3 ≤ p by omega)
    unfold primeDensity; linarith [show Real.sqrt 2 * (1 / Real.sqrt ((p : ℝ) - 1)) =
      Real.sqrt 2 / Real.sqrt ((p : ℝ) - 1) by ring]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sset (fun _ => (1 : ℝ)) (fun p => 1 / Real.sqrt ((p : ℝ) - 1))
  have hlhs : ∑ p ∈ Sset, (1 : ℝ) * (1 / Real.sqrt ((p : ℝ) - 1)) = ∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1) :=
    Finset.sum_congr rfl fun _ _ => one_mul _
  have hr1 : ∑ _ ∈ Sset, (1 : ℝ) ^ 2 = (Sset.card : ℝ) := by simp
  have hr2 : ∑ p ∈ Sset, (1 / Real.sqrt ((p : ℝ) - 1)) ^ 2 = ∑ p ∈ Sset, primeDensity p :=
    Finset.sum_congr rfl fun p hp => by
      have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
        linarith
      rw [div_pow, one_pow, Real.sq_sqrt hp1]; rfl
  rw [hlhs, hr1, hr2] at hcs
  have hsum_nn : 0 ≤ ∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1) := Finset.sum_nonneg fun _ _ => by positivity
  have hsq : ∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1) ≤ Real.sqrt ((Sset.card : ℝ) * B_ub) := by
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)))
  have hmul : Real.sqrt 2 * (∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1)) ≤
      Real.sqrt (2 * (Sset.card : ℝ) * B_ub) := by
    calc Real.sqrt 2 * (∑ p ∈ Sset, 1 / Real.sqrt ((p : ℝ) - 1))
        ≤ Real.sqrt 2 * Real.sqrt ((Sset.card : ℝ) * B_ub) :=
          mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 2)
      _ = Real.sqrt (2 * ((Sset.card : ℝ) * B_ub)) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * (Sset.card : ℝ) * B_ub) := by ring_nf
  linarith
theorem primeBinList_card_rh (H : ChenMidRange.GRH) {A B : ℕ} (hA : 2657 ≤ A) (hAB : A ≤ B) :
    ((primeBinList A B).length : ℝ) ≤
      ((B : ℝ) - (A : ℝ)) / Real.log (A : ℝ) +
      (Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (B : ℝ) + Real.sqrt (A : ℝ)) := by
  have hA2 : (2 : ℝ) < (A : ℝ) := by exact_mod_cast (show 2 < A by omega)
  have hAB_R : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hLA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hrh := prime_sum_inc_rh H hA hAB (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) continuousOn_const
    (fun _ _ => hasDerivAt_const _ _)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sub_self, zero_div, zero_add,
    mul_zero, intervalIntegral.integral_zero, add_zero] at hrh
  have hint_le : ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / Real.log t ≤ ((B : ℝ) - (A : ℝ)) / Real.log (A : ℝ) := by
    have hint1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / Real.log t) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div
        (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])
        fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
    calc ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / Real.log t
        ≤ ∫ _ in (A : ℝ)..(B : ℝ), (1 : ℝ) / Real.log (A : ℝ) :=
          intervalIntegral.integral_mono_on hAB_R hint1 intervalIntegrable_const fun t ht =>
            one_div_le_one_div_of_le hLA_pos (Real.log_le_log (by linarith) ht.1)
      _ = ((B : ℝ) - (A : ℝ)) / Real.log (A : ℝ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [primeBinList_length_eq_card]
  linarith [(abs_le.mp hrh).2, hint_le]
theorem primeBinList_inv_sqrt_rh (H : ChenMidRange.GRH) {A B : ℕ} (hA : 2657 ≤ A) (hAB : A ≤ B) :
    ((primeBinList A B).map (fun (p : ℕ) => (1 : ℝ) / Real.sqrt (p : ℝ))).sum ≤
      2 * (Real.sqrt (B : ℝ) - Real.sqrt (A : ℝ)) / Real.log (A : ℝ) +
      (1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (B : ℝ)) / Real.log (A : ℝ) +
      (Real.log (B : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((B : ℝ) / (A : ℝ)) + (1 / 2) * Real.log ((B : ℝ) / (A : ℝ))) := by
  have hA2 : (2 : ℝ) < (A : ℝ) := by exact_mod_cast (show 2 < A by omega)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hAB_R : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast hAB
  have hLA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by linarith)
  have hsqA_pos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA_pos
  have hsqB_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB_pos
  set f : ℝ → ℝ := fun t => 1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt t
  set f' : ℝ → ℝ := fun t => 1 / (2 * t * Real.sqrt t)
  have hf_nn : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ f t := fun t ht =>
    sub_nonneg.mpr (one_div_le_one_div_of_le hsqA_pos (Real.sqrt_le_sqrt ht.1))
  have hf'_nn : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), 0 ≤ f' t := fun t ht => by
    have : 0 < t := by linarith [ht.1]
    positivity
  have hf'_cont : ContinuousOn f' (Set.Icc (A : ℝ) (B : ℝ)) :=
    continuousOn_const.div
      ((continuousOn_const.mul continuousOn_id).mul Real.continuous_sqrt.continuousOn)
      fun t ht => by
        have ht_pos : 0 < t := by linarith [ht.1]
        exact mul_ne_zero (mul_ne_zero two_ne_zero ht_pos.ne') (Real.sqrt_pos.mpr ht_pos).ne'
  have hderiv : ∀ t ∈ Set.Icc (A : ℝ) (B : ℝ), HasDerivAt f (f' t) t := fun t ht => by
    have ht_pos : 0 < t := by linarith [ht.1]
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
    have hinv : HasDerivAt (fun u => (Real.sqrt u)⁻¹) (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2) t :=
      hsq.inv (Real.sqrt_pos.mpr ht_pos).ne'
    have hsub : HasDerivAt (fun u => (Real.sqrt (A : ℝ))⁻¹ - (Real.sqrt u)⁻¹)
        (0 - (-(1 / (2 * Real.sqrt t)) / (Real.sqrt t) ^ 2)) t :=
      (hasDerivAt_const t ((Real.sqrt (A : ℝ))⁻¹)).sub hinv
    have hfeq : (fun u => (Real.sqrt (A : ℝ))⁻¹ - (Real.sqrt u)⁻¹) = f := by
      ext u; simp only [f, one_div]
    rw [hfeq] at hsub
    refine hsub.congr_deriv ?_
    rw [Real.sq_sqrt ht_pos.le]
    have hne1 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    dsimp only [f']
    field_simp [ht_pos.ne', hne1]
    ring
  have hrh1 := prime_sum_inc_rh H hA hAB (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl) continuousOn_const
    (fun _ _ => hasDerivAt_const _ _)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sub_self, zero_div, zero_add,
    mul_zero, intervalIntegral.integral_zero, add_zero] at hrh1
  have hrhf := prime_sum_inc_rh H hA hAB f f' hf_nn hf'_nn hf'_cont hderiv
  have hint_f'_eq : ∫ t in (A : ℝ)..(B : ℝ), Real.sqrt t * f' t = (1 / 2) * Real.log ((B : ℝ) / (A : ℝ)) := by
    have hcongr : ∫ t in (A : ℝ)..(B : ℝ), Real.sqrt t * f' t = ∫ t in (A : ℝ)..(B : ℝ), (1 / 2) * (1 / t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht_pos : 0 < t := by linarith [(Set.uIcc_of_le hAB_R ▸ ht).1]
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      dsimp only [f']
      field_simp [ht_pos.ne', hne]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_one_div_of_pos hA_pos hB_pos]
  have hint_invsq_le : ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / (Real.sqrt t * Real.log t) ≤
      2 * (Real.sqrt (B : ℝ) - Real.sqrt (A : ℝ)) / Real.log (A : ℝ) := by
    have h1 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (Real.sqrt t * Real.log t)) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div
        (Real.continuous_sqrt.continuousOn.mul (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]))
        fun t ht => mul_ne_zero (Real.sqrt_pos.mpr (by linarith [ht.1])).ne' (Real.log_pos (by linarith [ht.1])).ne'
    have h2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (Real.sqrt t * Real.log (A : ℝ))) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div
        (Real.continuous_sqrt.continuousOn.mul continuousOn_const)
        fun t ht => mul_ne_zero (Real.sqrt_pos.mpr (by linarith [ht.1])).ne' hLA_pos.ne'
    have hmono := intervalIntegral.integral_mono_on hAB_R h1 h2 fun t ht => by
      have ht_pos : 0 < t := by linarith [ht.1]
      exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr ht_pos) hLA_pos)
        (mul_le_mul_of_nonneg_left (Real.log_le_log hA_pos ht.1) (Real.sqrt_nonneg t))
    have hftc : ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / (Real.sqrt t * Real.log (A : ℝ)) =
        2 * (Real.sqrt (B : ℝ) - Real.sqrt (A : ℝ)) / Real.log (A : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (A : ℝ) (B : ℝ),
          HasDerivAt (fun u => 2 * Real.sqrt u / Real.log (A : ℝ)) (1 / (Real.sqrt t * Real.log (A : ℝ))) t := fun t ht => by
        have ht_pos : 0 < t := by linarith [(Set.uIcc_of_le hAB_R ▸ ht).1]
        have h := ((Real.hasDerivAt_sqrt ht_pos.ne').const_mul (2 : ℝ)).div_const (Real.log (A : ℝ))
        refine h.congr_deriv ?_
        have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        field_simp [hne, hLA_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd h2]; ring
    exact hmono.trans_eq hftc
  have hint_sub : (1 / Real.sqrt (A : ℝ)) * (∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / Real.log t) -
      ∫ t in (A : ℝ)..(B : ℝ), f t / Real.log t =
      ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / (Real.sqrt t * Real.log t) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / Real.sqrt (A : ℝ)) / Real.log t) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div
        (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1])
        fun t ht => (Real.log_pos (by linarith [ht.1])).ne'
    have hi2 : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (Real.sqrt t * Real.log t)) MeasureTheory.volume (A : ℝ) (B : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hAB_R]
      exact continuousOn_const.div
        (Real.continuous_sqrt.continuousOn.mul (Real.continuousOn_log.mono fun t ht => show t ≠ 0 by linarith [ht.1]))
        fun t ht => mul_ne_zero (Real.sqrt_pos.mpr (by linarith [ht.1])).ne' (Real.log_pos (by linarith [ht.1])).ne'
    have hf_rew : ∫ t in (A : ℝ)..(B : ℝ), f t / Real.log t =
        (∫ t in (A : ℝ)..(B : ℝ), (1 / Real.sqrt (A : ℝ)) / Real.log t) -
        ∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / (Real.sqrt t * Real.log t) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun t _ => ?_; dsimp only [f]; ring
    have hmul_eq : (1 / Real.sqrt (A : ℝ)) * (∫ t in (A : ℝ)..(B : ℝ), (1 : ℝ) / Real.log t) =
        ∫ t in (A : ℝ)..(B : ℝ), (1 / Real.sqrt (A : ℝ)) / Real.log t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by ring
    linarith
  have hsum_id : ((primeBinList A B).map (fun (p : ℕ) => (1 : ℝ) / Real.sqrt (p : ℝ))).sum =
      (1 / Real.sqrt (A : ℝ)) * (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) -
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f (p : ℝ) := by
    rw [primeBinList_map_sum A B (fun (p : ℕ) => (1 : ℝ) / Real.sqrt (p : ℝ))]
    have : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, f (p : ℝ) =
        (1 / Real.sqrt (A : ℝ)) * (((Finset.Ioc A B).filter Nat.Prime).card : ℝ) -
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / Real.sqrt (p : ℝ) := by
      simp only [f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have h1_ub := mul_le_mul_of_nonneg_left (abs_le.mp hrh1).2 (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (A : ℝ))
  have hf_lb := (abs_le.mp hrhf).1
  rw [hint_f'_eq] at hf_lb
  have hfA0 : f (A : ℝ) = 0 := sub_self _
  have hsq_rat : Real.sqrt (B : ℝ) / Real.sqrt (A : ℝ) = Real.sqrt ((B : ℝ) / (A : ℝ)) :=
    (Real.sqrt_div hB_pos.le (A : ℝ)).symm
  have hcomb : (1 / Real.sqrt (A : ℝ)) * ((Real.log (B : ℝ) / (8 * Real.pi)) * (Real.sqrt (B : ℝ) + Real.sqrt (A : ℝ))) +
      (Real.log (B : ℝ) / (8 * Real.pi)) *
        (Real.sqrt (B : ℝ) * f (B : ℝ) + Real.sqrt (A : ℝ) * f (A : ℝ) + (1 / 2) * Real.log ((B : ℝ) / (A : ℝ))) =
      (Real.log (B : ℝ) / (8 * Real.pi)) *
        (2 * Real.sqrt ((B : ℝ) / (A : ℝ)) + (1 / 2) * Real.log ((B : ℝ) / (A : ℝ))) := by
    rw [hfA0, ← hsq_rat]; dsimp only [f]
    field_simp [hsqA_pos.ne', hsqB_pos.ne']; ring
  have hfBA : f (B : ℝ) - f (A : ℝ) = 1 / Real.sqrt (A : ℝ) - 1 / Real.sqrt (B : ℝ) := by
    rw [hfA0, sub_zero]
  rw [hfBA] at hf_lb
  linarith
private theorem sum_inv_mul_pred_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 / (A : ℝ) := by
  have hteles : ∀ n ∈ Finset.Ioc A B,
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := fun n hn => by
    have h1 := (Finset.mem_Ioc.mp hn).1
    have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [Finset.sum_congr rfl hteles]
  have hind : ∀ k : ℕ, A ≤ k →
      ∑ n ∈ Finset.Ioc A k, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) = 1 / (A : ℝ) - 1 / (k : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIoc : Finset.Ioc A (m + 1) = insert (m + 1) (Finset.Ioc A m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      push_cast; ring
  rw [hind B hAB]
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  linarith [show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]
theorem primeBinList_density_rh (H : ChenMidRange.GRH) {A B : ℕ} (hA : 2657 ≤ A) (hAB : A ≤ B) :
    let err := 1 / ((A : ℝ) * Real.log (A : ℝ)) + Real.log (B : ℝ) / (5 * Real.sqrt (A : ℝ))
    Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) - err ≤ ((primeBinList A B).map primeDensity).sum ∧
    ((primeBinList A B).map primeDensity).sum ≤
      Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + err + 1 / (A : ℝ) := by
  dsimp only
  have hrh := prime_recip_sum_rh H hA hAB
  rw [primeBinList_map_sum]
  have hge : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity p :=
    Finset.sum_le_sum fun p hp => by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      unfold primeDensity
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hdiff : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity p -
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 1 / (A : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime,
        primeDensity p - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := fun p hp => by
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
      unfold primeDensity
      field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
    rw [Finset.sum_congr rfl hpt]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_).trans
      (sum_inv_mul_pred_le (by omega) hAB)
    have h1 := (Finset.mem_Ioc.mp hn).1
    have hnR : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (show 2 < n by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    positivity
  exact ⟨by linarith [(abs_le.mp hrh).1, hge], by linarith [(abs_le.mp hrh).2, hdiff]⟩
theorem primeBinList_gq1_rh {A B : ℕ} (hA : 3 ≤ A) {B_ub R_sq_ub : ℝ}
    (hB : ((primeBinList A B).map primeDensity).sum ≤ B_ub)
    (hR : ((primeBinList A B).map (fun (p : ℕ) => (1 : ℝ) / Real.sqrt (p : ℝ))).sum ≤ R_sq_ub) :
    ((primeBinList A B).map g_q1).sum ≤
      B_ub + Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) * R_sq_ub := by
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  rw [primeBinList_map_sum] at hB
  rw [primeBinList_map_sum A B (fun (p : ℕ) => (1 : ℝ) / Real.sqrt (p : ℝ))] at hR
  rw [primeBinList_map_sum]
  have hpt : ∀ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      g_q1 p ≤ primeDensity p + Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
    intro p hp
    have hAp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have h1 := g_q1_le_inv_add_sqrt2 (show 3 ≤ p by omega)
    have hp_ge : (A : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hAp
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hrat : (p : ℝ) / ((p : ℝ) - 1) ≤ ((A : ℝ) + 1) / (A : ℝ) := by
      rw [div_le_div_iff₀ hp1_pos hA_pos]; nlinarith
    have hsq : Real.sqrt 2 / Real.sqrt ((p : ℝ) - 1) ≤
        Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by
      have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
      have hsq1_pos : 0 < Real.sqrt ((p : ℝ) - 1) := Real.sqrt_pos.mpr hp1_pos
      rw [mul_one_div, div_le_div_iff₀ hsq1_pos hsq_pos, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hrew : 2 * ((A : ℝ) + 1) / (A : ℝ) * ((p : ℝ) - 1) = 2 * (((A : ℝ) + 1) / (A : ℝ) * ((p : ℝ) - 1)) := by ring
      rw [hrew]
      have h2 := (div_le_iff₀ hp1_pos).mp hrat
      linarith
    unfold primeDensity; linarith
  calc ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, g_q1 p
      ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          (primeDensity p + Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) * (1 / Real.sqrt (p : ℝ))) :=
        Finset.sum_le_sum hpt
    _ = (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, primeDensity p) +
          Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) *
            (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, 1 / Real.sqrt (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ B_ub + Real.sqrt (2 * ((A : ℝ) + 1) / (A : ℝ)) * R_sq_ub := add_le_add hB (mul_le_mul_of_nonneg_left hR (Real.sqrt_nonneg _))
theorem mdBinSound_of_wt {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    {E w_tilde : ℝ} (hE : 0 < E) (hw_nn : 0 ≤ w_tilde)
    {K : ℕ} {sp : SwarMDSpec} {Bs : List ℕ}
    (hdeg : ∀ p ∈ Bs, deg p = sp.j)
    (hwt : (Bs.map g).sum / E ^ sp.j ≤ w_tilde)
    (hratio : w_tilde / ((sp.rCap + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcoeffs : ∀ r ≤ sp.rCap, w_tilde ^ r / (r.factorial : ℝ) ≤ (sp.coeffs.getD r 0 : ℝ) / (S : ℝ))
    (htail : 2 * (w_tilde ^ (sp.rCap + 1) / ((sp.rCap + 1).factorial : ℝ)) ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ)) :
    MDBinSound deg g E K sp Bs := by
  have hterm : ∀ r : ℕ, sublistWeightSum g Bs r / E ^ (r * sp.j) ≤ w_tilde ^ r / (r.factorial : ℝ) := fun r => by
    have h1 := sublistWeightSum_le_pow_div_factorial hg Bs r
    have hpow : E ^ (r * sp.j) = (E ^ sp.j) ^ r := by rw [mul_comm, pow_mul]
    rw [hpow]
    calc sublistWeightSum g Bs r / (E ^ sp.j) ^ r
        ≤ ((Bs.map g).sum ^ r / (r.factorial : ℝ)) / (E ^ sp.j) ^ r :=
          div_le_div_of_nonneg_right h1 (pow_pos (pow_pos hE sp.j) r).le
      _ = ((Bs.map g).sum / E ^ sp.j) ^ r / (r.factorial : ℝ) := by rw [div_pow]; ring
      _ ≤ w_tilde ^ r / (r.factorial : ℝ) := by
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hwt r) (by positivity)
          exact div_nonneg (List.sum_nonneg fun x hx => by
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact hg q) (pow_pos hE sp.j).le
  refine ⟨hdeg, fun r hr => (hterm r).trans (hcoeffs r hr), fun k _ => ?_⟩
  calc ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1), sublistWeightSum g Bs r / E ^ (r * sp.j)
      ≤ ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1), w_tilde ^ r / (r.factorial : ℝ) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ ≤ 2 * (w_tilde ^ (sp.rCap + 1) / ((sp.rCap + 1).factorial : ℝ)) :=
        geom_tail_factorial_le hw_nn hratio (k / sp.j + 1)
    _ ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ) := htail
theorem gapBinSound_of_wt {deg : ℕ → ℕ} {g : ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    {B_ub V_lb : ℝ} (hB_nn : 0 ≤ B_ub) (hV_pos : 0 < V_lb)
    {K : ℕ} {sp : SwarGapSpec} {Bs : List ℕ}
    (hdeg : ∀ p ∈ Bs, deg p = sp.j ∧ g p < 1)
    (hrc : 2 ≤ sp.rCap ∨ Bs.length ≤ sp.rCap)
    (hB : (Bs.map g).sum ≤ B_ub)
    (hV : V_lb ≤ sieveProduct g Bs)
    (hratio : B_ub / ((sp.rCap + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcoeffs : ∀ r ≤ sp.rCap, B_ub ^ r / ((r.factorial : ℝ) * V_lb) ≤ (sp.coeffs.getD r 0 : ℝ) / (S : ℝ))
    (htail : 2 * (B_ub ^ (sp.rCap + 1) / (((sp.rCap + 1).factorial : ℝ) * V_lb)) ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ)) :
    GapBinSound deg g K sp Bs := by
  have hVB_pos : 0 < sieveProduct g Bs := hV_pos.trans_le hV
  have hterm : ∀ r : ℕ, sublistWeightSum g Bs r / sieveProduct g Bs ≤ B_ub ^ r / ((r.factorial : ℝ) * V_lb) := fun r => by
    have h1 := sublistWeightSum_le_pow_div_factorial hg Bs r
    have h2 : (Bs.map g).sum ^ r ≤ B_ub ^ r :=
      pow_le_pow_left₀ (List.sum_nonneg fun x hx => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact hg q) hB r
    calc sublistWeightSum g Bs r / sieveProduct g Bs
        ≤ sublistWeightSum g Bs r / V_lb :=
          div_le_div_of_nonneg_left (sublistWeightSum_nonneg hg Bs r) hV_pos hV
      _ ≤ ((Bs.map g).sum ^ r / (r.factorial : ℝ)) / V_lb := div_le_div_of_nonneg_right h1 hV_pos.le
      _ = (Bs.map g).sum ^ r / ((r.factorial : ℝ) * V_lb) := by rw [div_div]
      _ ≤ B_ub ^ r / ((r.factorial : ℝ) * V_lb) := div_le_div_of_nonneg_right h2 (by positivity)
  refine ⟨hdeg, hrc, fun r hr => (hterm r).trans (hcoeffs r hr), fun k _ => ?_⟩
  calc ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), sublistWeightSum g Bs r / sieveProduct g Bs
      ≤ ∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), B_ub ^ r / ((r.factorial : ℝ) * V_lb) :=
        Finset.sum_le_sum fun r _ => hterm r
    _ = (∑ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), B_ub ^ r / (r.factorial : ℝ)) / V_lb := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by rw [div_div]
    _ ≤ (2 * (B_ub ^ (sp.rCap + 1) / ((sp.rCap + 1).factorial : ℝ))) / V_lb :=
        div_le_div_of_nonneg_right (geom_tail_factorial_le hB_nn hratio (k / sp.j + 2)) hV_pos.le
    _ = 2 * (B_ub ^ (sp.rCap + 1) / (((sp.rCap + 1).factorial : ℝ) * V_lb)) := by ring
    _ ≤ (sp.tailC : ℝ) / (S_TAIL : ℝ) := htail
theorem singlePrime_mdBinSound {deg : ℕ → ℕ} {g : ℕ → ℝ} {E : ℝ} (_hE : 0 < E)
    {K p : ℕ} {sp : SwarMDSpec}
    (hdeg : deg p = sp.j) (hrc : sp.rCap = 1)
    (hc0 : (1 : ℝ) ≤ (sp.coeffs.getD 0 0 : ℝ) / (S : ℝ))
    (hc1 : g p / E ^ sp.j ≤ (sp.coeffs.getD 1 0 : ℝ) / (S : ℝ)) :
    MDBinSound deg g E K sp [p] := by
  refine ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact hdeg, fun r hr => ?_, fun k _ => ?_⟩
  · have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with rfl | rfl
    · simpa [sublistWeightSum] using hc0
    · simpa [sublistWeightSum] using hc1
  · have hzero : ∀ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 1), sublistWeightSum g [p] r / E ^ (r * sp.j) = 0 := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hr2 : 2 ≤ r := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr2
      simp [sublistWeightSum]
    rw [Finset.sum_eq_zero hzero]
    positivity
theorem singlePrime_gapBinSound {deg : ℕ → ℕ} {g : ℕ → ℝ} {K p : ℕ} {sp : SwarGapSpec}
    (hdeg : deg p = sp.j) (hg1 : g p < 1) (hrc : sp.rCap = 1)
    (hc0 : 1 / (1 - g p) ≤ (sp.coeffs.getD 0 0 : ℝ) / (S : ℝ))
    (hc1 : g p / (1 - g p) ≤ (sp.coeffs.getD 1 0 : ℝ) / (S : ℝ)) :
    GapBinSound deg g K sp [p] := by
  refine ⟨fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨hdeg, hg1⟩,
    Or.inr (by simp [hrc]), fun r hr => ?_, fun k _ => ?_⟩
  · have hr1 : r = 0 ∨ r = 1 := by omega
    rcases hr1 with rfl | rfl
    · simpa [sublistWeightSum, sieveProduct] using hc0
    · simpa [sublistWeightSum, sieveProduct] using hc1
  · have hzero : ∀ r ∈ Finset.Ico (sp.rCap + 1) (k / sp.j + 2), sublistWeightSum g [p] r / sieveProduct g [p] = 0 := by
      intro r hr; rw [Finset.mem_Ico] at hr
      have hr2 : 2 ≤ r := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr2
      simp [sublistWeightSum]
    rw [Finset.sum_eq_zero hzero]
    positivity
theorem sieveProduct_sievePrimes_eq_volume (z : ℕ) :
    sieveProduct primeDensity (sievePrimes z) = CellSpec.volume z := by
  unfold CellSpec.volume
  have h1 : ∀ ps : List ℕ, sieveProduct primeDensity ps = (ps.map fun q => 1 - primeDensity q).prod := by
    intro ps; induction ps with
    | nil => simp [sieveProduct]
    | cons p rest ih => simp [sieveProduct, ih]
  rw [h1, ← List.prod_toFinset _ (sievePrimes_nodup z)]
  refine Finset.prod_congr ?_ fun q _ => rfl
  ext q; simp only [List.mem_toFinset, mem_sievePrimes, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨by omega, h3, h1⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h3, by omega⟩, h2⟩⟩
theorem volume_step_bounds {A B : ℕ} (hA : 3 ≤ A) (hAB : A ≤ B) {B_lb B_ub : ℝ}
    (hBlb : B_lb ≤ ((primeBinList A B).map primeDensity).sum)
    (hBub : ((primeBinList A B).map primeDensity).sum ≤ B_ub) :
    CellSpec.volume A * Real.exp (-B_ub * (1 + 1 / ((A : ℝ) - 1))) ≤ CellSpec.volume B ∧
    CellSpec.volume B ≤ CellSpec.volume A * Real.exp (-B_lb) := by
  rw [← sieveProduct_sievePrimes_eq_volume A, ← sieveProduct_sievePrimes_eq_volume B,
    sievePrimes_eq_primeBinList_append (by omega) hAB, sieveProduct_append]
  have hVA_pos : 0 < sieveProduct primeDensity (sievePrimes A) :=
    sieveProduct_pos fun p hp => by
      have hp2 := (mem_sievePrimes.mp hp).1.1
      unfold primeDensity
      have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      exact (div_lt_one (by linarith)).mpr (by linarith)
  have hge := sieveProduct_ge_exp_neg hA (primeBinList A B) (fun p hp => (mem_primeBinList.mp hp).1) hBub
  have hle := sieveProduct_le_exp_neg (primeBinList A B)
    (fun p hp => lt_of_le_of_lt (by omega : 2 ≤ A) (mem_primeBinList.mp hp).1) hBlb
  exact ⟨by rw [mul_comm (sieveProduct primeDensity (primeBinList A B))]; exact mul_le_mul_of_nonneg_left hge hVA_pos.le,
    by rw [mul_comm (sieveProduct primeDensity (primeBinList A B))]; exact mul_le_mul_of_nonneg_left hle hVA_pos.le⟩
end MidZoneBinBounds
namespace MidZoneAnalytic
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open ChenSections.UpperMassProof ChenSections.PrimitiveCharacters
open SwitchedMainTermProto SwitchedFold19Proto SwitchedSourceAndSieveProto SwitchedPrincipalAssemblyProto
open SwitchedMasterGlueProto SwitchedPrincipalBridgeProto SwitchedCertCoreProto
open MidZoneSwarDp MidZoneSwarSound MidZoneBinBounds
open scoped BigOperators Classical
private def listHeadDegGen (deg : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: _ => deg p
private theorem retainedWords_binGate_deg_sum_le_gen (deg : ℕ → ℕ) (K : ℕ) (ps : List ℕ)
    (hanti : (ps.map deg).Pairwise (· ≥ ·)) :
    ∀ (u : Bool) (s w : List ℕ),
      (if u then (s.map deg).sum ≤ K else (s.map deg).sum + 2 * listHeadDegGen deg ps ≤ K) →
      w ∈ retainedWords (binGate deg K) u ps s →
      ((w ++ s).map deg).sum ≤ K := by
  induction ps with
  | nil =>
    intro u s w hinv hw
    simp only [retainedWords, List.mem_singleton] at hw
    subst hw
    simp only [List.nil_append]
    cases u <;> simp [listHeadDegGen] at hinv <;> omega
  | cons p t ih =>
    intro u s w hinv hw
    obtain ⟨hp_ge, ht_anti⟩ := List.pairwise_cons.mp (by simpa only [List.map_cons] using hanti)
    have hhd_le : listHeadDegGen deg t ≤ deg p := by
      cases t with
      | nil => exact Nat.zero_le _
      | cons q _ => exact hp_ge (deg q) (List.mem_map.mpr ⟨q, List.mem_cons_self, rfl⟩)
    simp only [retainedWords, List.mem_append] at hw
    rcases hw with hskip | htake
    · refine ih ht_anti u s w ?_ hskip
      cases u
      · simp only [Bool.false_eq_true, ↓reduceIte] at hinv ⊢
        change (s.map deg).sum + 2 * deg p ≤ K at hinv
        have := hhd_le; omega
      · simpa using hinv
    · split_ifs at htake with hcond
      · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp htake
        have hstep : if !u then ((p :: s).map deg).sum ≤ K
            else ((p :: s).map deg).sum + 2 * listHeadDegGen deg t ≤ K := by
          cases u
          · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons]
            simp only [Bool.false_eq_true, ↓reduceIte] at hinv
            change (s.map deg).sum + 2 * deg p ≤ K at hinv
            omega
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
            simp only [Bool.not_true, Bool.false_or, binGate, decide_eq_true_eq] at hcond
            have := hhd_le; omega
        have hres := ih ht_anti (!u) (p :: s) w' hstep hw'
        simpa only [List.cons_append, List.map_append, List.map_cons, List.sum_append, List.sum_cons, add_left_comm, add_assoc] using hres
      · simp at htake
private theorem word_log_prod_le {deg : ℕ → ℕ} {h : ℝ} :
    ∀ (w : List ℕ), (∀ p ∈ w, 0 < p ∧ Real.log (p : ℝ) ≤ (deg p : ℝ) * h) →
      Real.log (w.prod : ℝ) ≤ ((w.map deg).sum : ℝ) * h := by
  intro w
  induction w with
  | nil => intro _; simp
  | cons p t ih =>
    intro hall
    have hp := hall p List.mem_cons_self
    have ht_all : ∀ q ∈ t, 0 < q ∧ Real.log (q : ℝ) ≤ (deg q : ℝ) * h := fun q hq =>
      hall q (List.mem_cons_of_mem _ hq)
    have ht_pos : 0 < t.prod := List.prod_pos fun q hq => (ht_all q hq).1
    simp only [List.prod_cons, Nat.cast_mul, List.map_cons, List.sum_cons, Nat.cast_add]
    rw [Real.log_mul (by exact_mod_cast hp.1.ne') (by exact_mod_cast ht_pos.ne')]
    have hrec := ih ht_all
    linarith
private theorem word_prod_arith_gen :
    ∀ {w : List ℕ}, w.Nodup → (∀ p ∈ w, p.Prime) → (∀ p ∈ w, Odd p) →
      Squarefree w.prod ∧ Odd w.prod ∧ 0 < w.prod ∧ w.prod.primeFactors = w.toFinset := by
  intro w
  induction w with
  | nil => intro _ _ _; simp
  | cons p t ih =>
    intro hnd hpr hodd
    obtain ⟨hpt, ht_nd⟩ := List.nodup_cons.mp hnd
    have hp := hpr p List.mem_cons_self
    have hpo := hodd p List.mem_cons_self
    have ht_pr : ∀ q ∈ t, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have ht_odd : ∀ q ∈ t, Odd q := fun q hq => hodd q (List.mem_cons_of_mem _ hq)
    obtain ⟨hsq_t, hodd_t, hpos_t, hpf_t⟩ := ih ht_nd ht_pr ht_odd
    have hcop : p.Coprime t.prod := hp.coprime_iff_not_dvd.mpr fun hd =>
      hpt (prime_dvd_list_product p hp t ht_pr hd)
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq_t⟩, hpo.mul hodd_t,
      Nat.mul_pos hp.pos hpos_t, ?_⟩
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hpos_t.ne', hp.primeFactors, hpf_t,
      List.toFinset_cons, Finset.singleton_union]
theorem stoppedRow_arith_gen (deg : ℕ → ℕ) (K z : ℕ) (u : Bool) {h : ℝ} (hh : 0 ≤ h)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hfalse : u = false → ∀ p ∈ sievePrimes z, 2 * deg p ≤ K)
    {d : ℕ} (hd : d ∈ (stoppedRow (binGate deg K) u z).divisors) :
    Real.log (d : ℝ) ≤ (K : ℝ) * h ∧ Squarefree d ∧ Odd d ∧ 0 < d ∧
      (∀ p ∈ d.primeFactors, p ≤ z) ∧
      |(stoppedRow (binGate deg K) u z).coefficient d| = 1 := by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  have hsub := retained_sublist (binGate deg K) u (sievePrimes z) [] w hw
  have hnd_all := sievePrimes_nodup z
  have hpr_all : ∀ p ∈ sievePrimes z, p.Prime := fun _ hp => (mem_sievePrimes.mp hp).2
  have hnd : w.Nodup := hnd_all.sublist hsub
  have hmem : ∀ p ∈ w, p ∈ sievePrimes z := fun p hp => hsub.subset hp
  have hpr : ∀ p ∈ w, p.Prime := fun p hp => hpr_all p (hmem p hp)
  have hodd : ∀ p ∈ w, Odd p := fun p hp =>
    (hpr p hp).odd_of_ne_two (by have := (mem_sievePrimes.mp (hmem p hp)).1.1; omega)
  obtain ⟨hsq, ho, hpos, hpf⟩ := word_prod_arith_gen hnd hpr hodd
  have hinit : if u then (([] : List ℕ).map deg).sum ≤ K
      else (([] : List ℕ).map deg).sum + 2 * listHeadDegGen deg (sievePrimes z) ≤ K := by
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil, zero_add]
      cases hs : sievePrimes z with
      | nil => simp [listHeadDegGen]
      | cons p rest =>
        simp only [listHeadDegGen]
        exact hfalse rfl p (by rw [hs]; exact List.mem_cons_self)
    · simp
  have hdeg_le : (w.map deg).sum ≤ K := by
    have h1 := retainedWords_binGate_deg_sum_le_gen deg K (sievePrimes z) hanti u [] w hinit hw
    simpa only [List.append_nil] using h1
  have hlog_d : Real.log (w.prod : ℝ) ≤ (K : ℝ) * h :=
    (word_log_prod_le w fun p hp => ⟨(hpr p hp).pos, hlog p (hmem p hp)⟩).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_le) hh)
  have hsm : ∀ p ∈ w.prod.primeFactors, p ≤ z := fun p hp => by
    rw [hpf, List.mem_toFinset] at hp
    exact (mem_sievePrimes.mp (hmem p hp)).1.2
  have habs : |(stoppedRow (binGate deg K) u z).coefficient w.prod| = 1 := by
    change |retainedCoefficient (binGate deg K) u (sievePrimes z) w.prod| = 1
    rw [retainedCoefficient_of_word (binGate deg K) u (sievePrimes z) w hnd_all hpr_all hw,
      abs_pow, abs_neg, abs_one, one_pow]
  exact ⟨hlog_d, hsq, ho, hpos, hsm, habs⟩
theorem stoppedRow_deletion_bound (deg : ℕ → ℕ) (K z m : ℕ) (u : Bool) {h : ℝ} (hh : 0 ≤ h)
    (hanti : ((sievePrimes z).map deg).Pairwise (· ≥ ·))
    (hlog : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h)
    (hfalse : u = false → ∀ p ∈ sievePrimes z, 2 * deg p ≤ K) :
    let R := stoppedRow (binGate deg K) u z
    (∑ d ∈ R.divisors, |R.coefficient d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ))) ≤
      Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + (m.primeFactors.card : ℝ)) := by
  intro R
  have hlog3_ge1 : (1 : ℝ) ≤ Real.log (3 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hsub : R.divisors ⊆ Finset.Icc 1 ⌊Real.exp ((K : ℝ) * h)⌋₊ := by
    intro d hd
    obtain ⟨hld, _, _, hpos, _, _⟩ := stoppedRow_arith_gen deg K z u hh hanti hlog hfalse hd
    refine Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor ?_⟩
    exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hld
  have hpt : ∀ d ∈ R.divisors,
      |R.coefficient d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ)) ≤
        (K : ℝ) * h + (m.primeFactors.card : ℝ) := by
    intro d hd
    obtain ⟨hld, _, hodd, hpos, _, habs⟩ := stoppedRow_arith_gen deg K z u hh hanti hlog hfalse hd
    have h3pow : 3 ^ d.primeFactors.card ≤ d := by
      have hprod_le : ∏ p ∈ d.primeFactors, p ≤ d :=
        Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd d)
      have h3le : ∀ p ∈ d.primeFactors, 3 ≤ p := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le; omega
      calc 3 ^ d.primeFactors.card = ∏ _ ∈ d.primeFactors, 3 := by simp
        _ ≤ ∏ p ∈ d.primeFactors, p := by gcongr with p hp; exact h3le p hp
        _ ≤ d := hprod_le
    have hcard_le : (d.primeFactors.card : ℝ) ≤ (K : ℝ) * h := by
      have h1 : (d.primeFactors.card : ℝ) * Real.log (3 : ℝ) ≤ Real.log (d : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast h3pow)
      have h2 : (d.primeFactors.card : ℝ) ≤ (d.primeFactors.card : ℝ) * Real.log (3 : ℝ) := by
        nlinarith [hlog3_ge1, Nat.cast_nonneg (α := ℝ) d.primeFactors.card]
      linarith
    rw [habs, one_mul]; linarith
  calc ∑ d ∈ R.divisors, |R.coefficient d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ))
      ≤ ∑ _ ∈ R.divisors, ((K : ℝ) * h + (m.primeFactors.card : ℝ)) := Finset.sum_le_sum hpt
    _ = (R.divisors.card : ℝ) * ((K : ℝ) * h + (m.primeFactors.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((⌊Real.exp ((K : ℝ) * h)⌋₊ : ℕ) : ℝ) * ((K : ℝ) * h + (m.primeFactors.card : ℝ)) := by
        have hcard : R.divisors.card ≤ ⌊Real.exp ((K : ℝ) * h)⌋₊ :=
          (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ Real.exp ((K : ℝ) * h) * ((K : ℝ) * h + (m.primeFactors.card : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) (by positivity)
private theorem coprime_M19_decomp (r : ℕ) (hsq : Squarefree r) :
    let r2 := r.gcd M19
    let r1 := r / r2
    r = r1 * r2 ∧ r1.Coprime M19 ∧ r2 ∣ M19 ∧ r1.Coprime r2 := by
  intro r2 r1
  have hr2_dvd : r2 ∣ r := Nat.gcd_dvd_left r M19
  have hr2_M : r2 ∣ M19 := Nat.gcd_dvd_right r M19
  have hmul : r1 * r2 = r := Nat.div_mul_cancel hr2_dvd
  have hcop_r12 : r1.Coprime r2 := (Nat.squarefree_mul_iff.mp (hmul.symm ▸ hsq)).1
  have hcop_M : r1.Coprime M19 := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ r1 := dvd_trans hpd (Nat.gcd_dvd_left r1 M19)
    have hpM : p ∣ M19 := dvd_trans hpd (Nat.gcd_dvd_right r1 M19)
    have hpr : p ∣ r := hmul ▸ dvd_mul_of_dvd_left hp1 r2
    have hp2 : p ∣ r2 := Nat.dvd_gcd hpr hpM
    exact hp.not_dvd_one (hcop_r12.gcd_eq_one ▸ Nat.dvd_gcd hp1 hp2)
  exact ⟨hmul.symm, hcop_M, hr2_M, hcop_r12⟩
private theorem totient_sqfree_eq_prod {r : ℕ} (hsq : Squarefree r) :
    r.totient = ∏ p ∈ r.primeFactors, (p - 1) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  conv_lhs => rw [← hprod]
  generalize hS : r.primeFactors = S
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS ▸ hp)
  clear hprod hS hsq r
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hcop : a.Coprime (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
      (Nat.coprime_primes ha_pr (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun heq => ha (heq ▸ hp))
    rw [Nat.totient_mul hcop, Nat.totient_prime ha_pr, ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))]
private theorem primitiveFamily_card_eq_wSmall0 {r : ℕ} (hsq : Squarefree r) (hodd : Odd r) :
    ((primitiveFamily r).card : ℝ) = (r.totient : ℝ) * ChenSections.SharedWindows.density r := by
  have h1 := primitive_card_squarefree hsq
  have h2 := totient_sqfree_eq_prod hsq
  rw [h1, h2]
  unfold ChenSections.SharedWindows.density
  rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpo := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
  rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_ofNat, Nat.cast_one]
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
private theorem density_mul_coprime {a b : ℕ} (hcop : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ChenSections.SharedWindows.density (a * b) =
      ChenSections.SharedWindows.density a * ChenSections.SharedWindows.density b := by
  unfold ChenSections.SharedWindows.density
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
private theorem coprime_divisors_mul_sum_local {d1 d2 : ℕ} (hcop : d1.Coprime d2)
    (hd1 : 0 < d1) (hd2 : 0 < d2) {α : Type*} [AddCommMonoid α] (F : ℕ → α) :
    (∑ r ∈ (d1 * d2).divisors, F r) = ∑ r1 ∈ d1.divisors, ∑ r2 ∈ d2.divisors, F (r1 * r2) := by
  have hbij : (d1 * d2).divisors = (d1.divisors ×ˢ d2.divisors).image (fun p => p.1 * p.2) := by
    ext r
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hrd, _⟩
      obtain ⟨r1, r2, hr1, hr2, rfl⟩ := Nat.dvd_mul.mp hrd
      exact ⟨r1, r2, ⟨⟨hr1, hd1.ne'⟩, ⟨hr2, hd2.ne'⟩⟩, rfl⟩
    · rintro ⟨r1, r2, ⟨⟨hr1, _⟩, ⟨hr2, _⟩⟩, rfl⟩
      exact ⟨Nat.mul_dvd_mul hr1 hr2, (Nat.mul_pos hd1 hd2).ne'⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d1.divisors ×ˢ d2.divisors) := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at ha hb
    dsimp only at heq
    have hcop_a1b2 : a1.Coprime b2 := hcop.coprime_dvd_left ha.1.1 |>.coprime_dvd_right hb.2.1
    have hcop_b1a2 : b1.Coprime a2 := hcop.coprime_dvd_left hb.1.1 |>.coprime_dvd_right ha.2.1
    have h1 : a1 ∣ b1 := hcop_a1b2.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 a2)
    have h2 : b1 ∣ a1 := hcop_b1a2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right b1 b2)
    have he1 : a1 = b1 := Nat.dvd_antisymm h1 h2
    have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos ha.1.1 hd1
    have he2 : a2 = b2 := Nat.eq_of_mul_eq_mul_left ha1_pos (he1 ▸ heq)
    exact Prod.ext he1 he2
  rw [hbij, Finset.sum_image hinj, Finset.sum_product]
private theorem list_sum_map_le {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
private theorem wordWeight_const_one (w : List ℕ) : wordWeight (fun _ => 1) w = 1 := by
  induction w with
  | nil => rfl
  | cons _ t ih =>
    unfold wordWeight at ih ⊢
    simp only [List.map_cons, List.prod_cons, one_mul]
    exact ih
private theorem finset_sum_linear_comb (S : Finset ℕ) (f g : ℕ → ℝ) (h c : ℝ) :
    (∑ x ∈ S, f x * (h * (c + g x))) = h * ((∑ x ∈ S, f x * g x) + c * (∑ x ∈ S, f x)) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring
private theorem tailLogSum_const_one_mul (deg : ℕ → ℕ) (K : ℕ) (Φ Ψ : Bool → ℕ → ℝ)
    (u : Bool) (ws : List (List ℕ)) (h : ℝ) :
    h * tailLogSum deg K (fun _ => 1) Φ Ψ u [] ws =
    (ws.map fun w1 =>
      h * (Ψ (parityNext u w1.length) (K - (w1.map deg).sum) +
        ((w1.map deg).sum : ℝ) * Φ (parityNext u w1.length) (K - (w1.map deg).sum))).sum := by
  induction ws with
  | nil => simp [tailLogSum]
  | cons w1 t ih =>
    unfold tailLogSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, mul_add, wordWeight_const_one, one_mul, List.append_nil] at ih ⊢
    rw [ih]
theorem folded19_signedCoeff_bound (deg : ℕ → ℕ) (K z : ℕ) (u : Bool) (hz : 19 ≤ z)
    {h : ℝ} (_hh : 0 ≤ h)
    (hlog_all : ∀ p ∈ sievePrimes z, Real.log (p : ℝ) ≤ (deg p : ℝ) * h) :
    let R := stoppedRow (binGate deg K) u z
    let bigPs := (sievePrimes z).filter (fun p => decide (19 < p))
    let wsBig := retainedWords (binGate deg K) u bigPs []
    (∑ r ∈ R.divisors.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient r| *
        ((primitiveFamily r).card : ℝ)) ≤
      tailMassSum deg K (fun _ => 1) (headMass19 deg wSmall0) u [] wsBig ∧
    (∑ r ∈ R.divisors.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient r| *
        ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) ≤
      h * tailLogSum deg K (fun _ => 1) (headMass19 deg wSmall0) (headDeg19 deg wSmall0) u [] wsBig := by
  intro R bigPs wsBig
  have hnd_all := sievePrimes_nodup z
  have hpr_all : ∀ p ∈ sievePrimes z, p.Prime := fun _ hp => (mem_sievePrimes.mp hp).2
  have hodd_all : ∀ p ∈ sievePrimes z, Odd p := fun p hp =>
    (hpr_all p hp).odd_of_ne_two (by have := (mem_sievePrimes.mp hp).1.1; omega)
  have hsplit := sievePrimes_split_19 hz
  have hbig_sub : ∀ p ∈ bigPs, p ∈ sievePrimes z ∧ 19 < p := fun p hp => by
    simp only [bigPs, List.mem_filter, decide_eq_true_eq] at hp; exact hp
  have hbig_nd : bigPs.Nodup := hnd_all.filter _
  have hM19_pos : 0 < M19 := by decide
  have hlog_M19 : ∀ p ∈ M19.primeFactors, Real.log (p : ℝ) ≤ (deg p : ℝ) * h := fun p hp => by
    have hmem : p ∈ smallPs19 := by
      have ha := word_prod_arith_gen smallPs19_nodup smallPs19_prime
        (fun q hq => hodd_all q (by rw [hsplit]; exact List.mem_append_right _ hq))
      rw [smallPs19_prod] at ha
      exact List.mem_toFinset.mp (ha.2.2.2 ▸ hp)
    exact hlog_all p (by rw [hsplit]; exact List.mem_append_right _ hmem)
  have hw1_arith : ∀ w1 ∈ wsBig,
      Squarefree w1.prod ∧ Odd w1.prod ∧ 0 < w1.prod ∧ w1.prod.Coprime M19 ∧
      Real.log (w1.prod : ℝ) ≤ ((w1.map deg).sum : ℝ) * h := fun w1 hw1 => by
    have hsub := retained_sublist (binGate deg K) u bigPs [] w1 hw1
    have hnd1 := hbig_nd.sublist hsub
    have hpr1 : ∀ p ∈ w1, p.Prime := fun p hp => hpr_all p (hbig_sub p (hsub.subset hp)).1
    have hodd1 : ∀ p ∈ w1, Odd p := fun p hp => hodd_all p (hbig_sub p (hsub.subset hp)).1
    obtain ⟨hsq1, ho1, hpos1, _⟩ := word_prod_arith_gen hnd1 hpr1 hodd1
    have hcop1 : w1.prod.Coprime M19 := by
      have hcop_all : ∀ p ∈ w1, p.Coprime M19 := fun p hp => by
        have hgt19 := (hbig_sub p (hsub.subset hp)).2
        refine (hpr1 p hp).coprime_iff_not_dvd.mpr fun hd => ?_
        rw [← smallPs19_prod] at hd
        have hm := prime_dvd_list_product p (hpr1 p hp) smallPs19 smallPs19_prime hd
        have h19 : smallPs19.all (fun q => decide (q ≤ 19)) = true := by decide
        have := of_decide_eq_true (List.all_eq_true.mp h19 p hm)
        omega
      revert hcop_all
      generalize w1 = L
      intro hcop_all
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.prod_cons]
        exact (hcop_all a List.mem_cons_self).mul_left (ih fun q hq => hcop_all q (List.mem_cons_of_mem _ hq))
    have hlog1 := word_log_prod_le w1 fun p hp =>
      ⟨(hpr1 p hp).pos, hlog_all p (hbig_sub p (hsub.subset hp)).1⟩
    exact ⟨hsq1, ho1, hpos1, hcop1, hlog1⟩
  have hT_arith : ∀ r ∈ R.divisors.biUnion Nat.divisors, Squarefree r ∧ Odd r ∧ 0 < r := by
    intro r hr
    obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    have hsub := retained_sublist (binGate deg K) u (sievePrimes z) [] w hw
    obtain ⟨hsq_d, ho_d, _, _⟩ := word_prod_arith_gen (hnd_all.sublist hsub)
      (fun p hp => hpr_all p (hsub.subset hp)) (fun p hp => hodd_all p (hsub.subset hp))
    have hdvd := Nat.dvd_of_mem_divisors hrd
    exact ⟨hsq_d.squarefree_of_dvd hdvd, ho_d.of_dvd_nat hdvd, Nat.pos_of_mem_divisors hrd⟩
  have hsc_eq : ∀ r ∈ R.divisors.biUnion Nat.divisors,
      let r2 := r.gcd M19
      let r1 := r / r2
      WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient r =
        (wsBig.map fun w1 =>
          if r1 ∣ w1.prod then
            ((-1 : ℝ) ^ w1.length / (w1.prod.totient : ℝ)) *
              foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2
          else 0).sum := by
    intro r hr r2 r1
    obtain ⟨hsq_r, _, _⟩ := hT_arith r hr
    obtain ⟨hr_eq, hr1_cop, hr2_M, _⟩ := coprime_M19_decomp r hsq_r
    unfold WeightedChenRows.Folded.signedCoeff
    dsimp only [R, stoppedRow]
    rw [List.sum_toFinset _ (retained_moduli_nodup _ _ _ _ hnd_all hpr_all), List.map_map]
    have hwords : ((retainedWords (binGate deg K) u (sievePrimes z) []).map
          ((fun d => if r ∈ d.divisors then retainedCoefficient (binGate deg K) u (sievePrimes z) d / (d.totient : ℝ) else 0) ∘ List.prod)).sum =
        ((retainedWords (binGate deg K) u (sievePrimes z) []).map fun w' =>
          if r ∣ w'.prod then (-1 : ℝ) ^ w'.length / (w'.prod.totient : ℝ) else 0).sum := by
      congr 1; refine List.map_congr_left fun w' hw' => ?_
      dsimp only [Function.comp_def]
      have hsub' := retained_sublist (binGate deg K) u (sievePrimes z) [] w' hw'
      have hpos' : 0 < w'.prod := List.prod_pos fun p hp => (hpr_all p (hsub'.subset hp)).pos
      by_cases hm : r ∈ w'.prod.divisors
      · have hd : r ∣ w'.prod := Nat.dvd_of_mem_divisors hm
        rw [ite_eq_left hm, ite_eq_left hd,
          retainedCoefficient_of_word (binGate deg K) u (sievePrimes z) w' hnd_all hpr_all hw']
      · have hd : ¬ r ∣ w'.prod := fun h => hm (Nat.mem_divisors.mpr ⟨h, hpos'.ne'⟩)
        rw [ite_eq_right hm, ite_eq_right hd]
    rw [hwords, hsplit, retainedWords_append_sum]
    congr 1; refine List.map_congr_left fun w1 hw1 => ?_
    obtain ⟨_, _, _, hcop1, _⟩ := hw1_arith w1 hw1
    simp only [List.append_nil]
    have hterm : ∀ w2 ∈ smallWords19 deg (parityNext u w1.length) (K - (w1.map deg).sum),
        (if r ∣ (w1 ++ w2).prod then (-1 : ℝ) ^ (w1 ++ w2).length / ((w1 ++ w2).prod.totient : ℝ) else 0) =
        (if r1 ∣ w1.prod then ((-1 : ℝ) ^ w1.length / (w1.prod.totient : ℝ)) *
          (if r2 ∣ w2.prod then (-1 : ℝ) ^ w2.length / (w2.prod.totient : ℝ) else 0) else 0) := by
      intro w2 hw2
      have hw2_M : w2.prod ∣ M19 := smallWords19_dvd_M19 deg _ _ hw2
      have hcop12 : w1.prod.Coprime w2.prod := hcop1.coprime_dvd_right hw2_M
      have hdvd_iff : r ∣ w1.prod * w2.prod ↔ r1 ∣ w1.prod ∧ r2 ∣ w2.prod := by
        rw [hr_eq]
        constructor
        · intro h
          have h1 : r1 ∣ w1.prod * w2.prod := dvd_trans (dvd_mul_right r1 r2) h
          have h2 : r2 ∣ w1.prod * w2.prod := dvd_trans (dvd_mul_left r2 r1) h
          exact ⟨(hr1_cop.coprime_dvd_right hw2_M).dvd_of_dvd_mul_right h1,
            (hcop1.symm.coprime_dvd_left hr2_M).dvd_of_dvd_mul_left h2⟩
        · rintro ⟨h1, h2⟩; exact Nat.mul_dvd_mul h1 h2
      rw [List.prod_append, List.length_append]
      by_cases h1 : r1 ∣ w1.prod
      · by_cases h2 : r2 ∣ w2.prod
        · have h12 : r ∣ w1.prod * w2.prod := hdvd_iff.mpr ⟨h1, h2⟩
          rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, Nat.totient_mul hcop12, Nat.cast_mul, pow_add]; ring
        · have h12 : ¬ r ∣ w1.prod * w2.prod := fun h => h2 (hdvd_iff.mp h).2
          rw [ite_eq_right h12, ite_eq_left h1, ite_eq_right h2, mul_zero]
      · have h12 : ¬ r ∣ w1.prod * w2.prod := fun h => h1 (hdvd_iff.mp h).1
        rw [ite_eq_right h12, ite_eq_right h1]
    change ((smallWords19 deg (parityNext u w1.length) (K - (w1.map deg).sum)).map _).sum = _
    rw [List.map_congr_left hterm]
    by_cases h1 : r1 ∣ w1.prod
    · simp only [h1, ↓reduceIte, foldedCoeff19]
      clear hterm
      induction smallWords19 deg (parityNext u w1.length) (K - (w1.map deg).sum) with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    · simp only [h1, ↓reduceIte]
      clear hterm
      induction smallWords19 deg (parityNext u w1.length) (K - (w1.map deg).sum) with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hgen : ∀ (W_r : ℕ → ℝ) (W_w : List ℕ → ℕ → ℝ),
      (∀ r : ℕ, 0 ≤ W_r r) →
      (∀ w1 ∈ wsBig, ∀ r1 ∈ w1.prod.divisors, ∀ r2 ∈ M19.divisors, W_r (r1 * r2) ≤ W_w w1 r2) →
      (∑ r ∈ R.divisors.biUnion Nat.divisors,
          |WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient r| *
            ((primitiveFamily r).card : ℝ) * W_r r) ≤
        (wsBig.map fun w1 =>
          ∑ r2 ∈ M19.divisors,
            |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| *
              wSmall0 r2 * W_w w1 r2).sum := by
    intro W_r W_w hWr_nn hWle
    set T := R.divisors.biUnion Nat.divisors
    have htri : ∀ r ∈ T,
        |WeightedChenRows.Folded.signedCoeff R.divisors R.coefficient r| *
          ((primitiveFamily r).card : ℝ) * W_r r ≤
        (wsBig.map fun w1 =>
          let r2 := r.gcd M19
          let r1 := r / r2
          if r1 ∣ w1.prod then
            ((1 : ℝ) / (w1.prod.totient : ℝ)) *
              |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| *
              ((primitiveFamily r).card : ℝ) * W_r r
          else 0).sum := by
      intro r hr
      rw [hsc_eq r hr]
      have habs_sum : ∀ (L : List ℝ), |L.sum| ≤ (L.map abs).sum := fun L => by
        induction L with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons]; exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
      have hmul_sum : ∀ (L : List ℝ) (c : ℝ), L.sum * c = (L.map (· * c)).sum := fun L c => by
        induction L with
        | nil => simp
        | cons a t ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
      have h1 : |((wsBig.map fun w1 =>
            if r / r.gcd M19 ∣ w1.prod then
              (-1 : ℝ) ^ w1.length / (w1.prod.totient : ℝ) *
                foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) (r.gcd M19)
            else 0).sum)| * (((primitiveFamily r).card : ℝ) * W_r r) ≤
          ((wsBig.map fun w1 =>
            if r / r.gcd M19 ∣ w1.prod then
              (-1 : ℝ) ^ w1.length / (w1.prod.totient : ℝ) *
                foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) (r.gcd M19)
            else 0).map abs).sum * (((primitiveFamily r).card : ℝ) * W_r r) :=
        mul_le_mul_of_nonneg_right (habs_sum _) (mul_nonneg (Nat.cast_nonneg _) (hWr_nn r))
      rw [mul_assoc]
      rw [hmul_sum, List.map_map, List.map_map] at h1
      refine h1.trans_eq (congrArg List.sum (List.map_congr_left fun w1 _ => ?_))
      dsimp only [Function.comp_def]
      split_ifs with h1d
      · rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]; ring
      · simp
    have hsum_swap : ∀ (L : List (List ℕ)) (F : List ℕ → ℕ → ℝ),
        (∑ r ∈ T, (L.map fun w1 => F w1 r).sum) = (L.map fun w1 => ∑ r ∈ T, F w1 r).sum := by
      intro L F
      induction L with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
    refine (Finset.sum_le_sum htri).trans ?_
    rw [hsum_swap]
    refine list_sum_map_le wsBig _ _ fun w1 hw1 => ?_
    obtain ⟨hsq1, ho1, hpos1, hcop1, _⟩ := hw1_arith w1 hw1
    let g_fn : ℕ → ℝ := fun r =>
      let r2 := r.gcd M19
      ((1 : ℝ) / (w1.prod.totient : ℝ)) *
        |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| *
        ((primitiveFamily r).card : ℝ) * W_r r
    have hstep1 : (∑ r ∈ T, if r / r.gcd M19 ∣ w1.prod then g_fn r else 0) ≤
        ∑ r ∈ (w1.prod * M19).divisors, g_fn r := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => by
        dsimp only [g_fn]
        exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) (abs_nonneg _))
          (Nat.cast_nonneg _)) (hWr_nn r))
      obtain ⟨hrT, hr1d⟩ := Finset.mem_filter.mp hr
      obtain ⟨hsq_r, _, _⟩ := hT_arith r hrT
      obtain ⟨hr_eq, _, hr2_M, _⟩ := coprime_M19_decomp r hsq_r
      exact Nat.mem_divisors.mpr ⟨hr_eq ▸ Nat.mul_dvd_mul hr1d hr2_M, (Nat.mul_pos hpos1 hM19_pos).ne'⟩
    refine hstep1.trans ?_
    rw [coprime_divisors_mul_sum_local hcop1 hpos1 hM19_pos, Finset.sum_comm]
    refine Finset.sum_le_sum fun r2 hr2 => ?_
    have hr2_M : r2 ∣ M19 := Nat.dvd_of_mem_divisors hr2
    have hr2_pos : 0 < r2 := Nat.pos_of_mem_divisors hr2
    have hr2_sq : Squarefree r2 := M19_sqfree.squarefree_of_dvd hr2_M
    have hr2_odd : Odd r2 := M19_odd.of_dvd_nat hr2_M
    have hinner : ∑ r1 ∈ w1.prod.divisors, g_fn (r1 * r2) ≤
        (∑ r1 ∈ w1.prod.divisors, ((r1.totient : ℝ) / (w1.prod.totient : ℝ)) * ChenSections.SharedWindows.density r1) *
        (|foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2 * W_w w1 r2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r1 hr1 => ?_
      have hr1_d : r1 ∣ w1.prod := Nat.dvd_of_mem_divisors hr1
      have hr1_pos : 0 < r1 := Nat.pos_of_mem_divisors hr1
      have hr1_sq : Squarefree r1 := hsq1.squarefree_of_dvd hr1_d
      have hr1_odd : Odd r1 := ho1.of_dvd_nat hr1_d
      have hcop12 : r1.Coprime r2 := (hcop1.coprime_dvd_left hr1_d).coprime_dvd_right hr2_M
      have hgcd_eq : (r1 * r2).gcd M19 = r2 := by
        rw [(hcop1.coprime_dvd_left hr1_d).gcd_mul_left_cancel r2, Nat.gcd_eq_left hr2_M]
      have hpf_eq : ((primitiveFamily (r1 * r2)).card : ℝ) =
          (r1.totient : ℝ) * ChenSections.SharedWindows.density r1 * wSmall0 r2 := by
        rw [primitiveFamily_card_eq_wSmall0 ((Nat.squarefree_mul hcop12).mpr ⟨hr1_sq, hr2_sq⟩) (hr1_odd.mul hr2_odd),
          Nat.totient_mul hcop12, Nat.cast_mul, density_mul_coprime hcop12 hr1_pos.ne' hr2_pos.ne']
        unfold wSmall0; ring
      dsimp only [g_fn]
      rw [hgcd_eq, hpf_eq]
      have hdens1_nn : 0 ≤ ChenSections.SharedWindows.density r1 := by
        unfold ChenSections.SharedWindows.density
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hr1_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      have hw0_nn : 0 ≤ wSmall0 r2 := by
        unfold wSmall0 ChenSections.SharedWindows.density
        refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p hp => ?_)
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hr2_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      have hrew1 : 1 / (w1.prod.totient : ℝ) * |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| *
            ((r1.totient : ℝ) * ChenSections.SharedWindows.density r1 * wSmall0 r2) * W_r (r1 * r2) =
          (((r1.totient : ℝ) / (w1.prod.totient : ℝ)) * ChenSections.SharedWindows.density r1 *
            |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2) * W_r (r1 * r2) := by ring
      have hrew2 : ((r1.totient : ℝ) / (w1.prod.totient : ℝ)) * ChenSections.SharedWindows.density r1 *
            (|foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2 * W_w w1 r2) =
          (((r1.totient : ℝ) / (w1.prod.totient : ℝ)) * ChenSections.SharedWindows.density r1 *
            |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2) * W_w w1 r2 := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (hWle w1 hw1 r1 hr1 r2 hr2) (by positivity)
    refine hinner.trans ?_
    have hsum1 := sum_all_div_density_le_one w1.prod hsq1 ho1
    have hfac_nn : 0 ≤ |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2 * W_w w1 r2 := by
      have hw0_nn : 0 ≤ wSmall0 r2 := by
        unfold wSmall0 ChenSections.SharedWindows.density
        refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun p hp => ?_)
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpo := hr2_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        obtain ⟨k, hk⟩ := hpo; have := hpr.two_le
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      have hWw_nn : 0 ≤ W_w w1 r2 := (hWr_nn (1 * r2)).trans (hWle w1 hw1 1 (Nat.one_mem_divisors.mpr hpos1.ne') r2 hr2)
      positivity
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsum1 hfac_nn
  constructor
  · have h1 := hgen (fun _ => 1) (fun _ _ => 1) (fun _ => zero_le_one) (fun _ _ _ _ _ _ => le_rfl)
    refine (le_of_eq (Finset.sum_congr rfl fun _ _ => (mul_one _).symm)).trans (h1.trans_eq ?_)
    unfold tailMassSum
    refine congrArg List.sum (List.map_congr_left fun w1 _ => ?_)
    rw [wordWeight_const_one, one_mul, List.append_nil]
    unfold headMass19
    exact Finset.sum_congr rfl fun _ _ => mul_one _
  · have h2 := hgen (fun r => Real.log (r : ℝ)) (fun w1 r2 => h * (((w1.map deg).sum : ℝ) + (degSum deg r2 : ℝ)))
      (fun r => Real.log_natCast_nonneg r) (fun w1 hw1 r1 hr1 r2 hr2 => by
        obtain ⟨_, _, hpos1, _, hlog1⟩ := hw1_arith w1 hw1
        have hr1_pos : 0 < r1 := Nat.pos_of_mem_divisors hr1
        have hr2_pos : 0 < r2 := Nat.pos_of_mem_divisors hr2
        have hlr1 : Real.log (r1 : ℝ) ≤ ((w1.map deg).sum : ℝ) * h :=
          (Real.log_le_log (by exact_mod_cast hr1_pos)
            (by exact_mod_cast Nat.le_of_dvd hpos1 (Nat.dvd_of_mem_divisors hr1))).trans hlog1
        have hlr2 : Real.log (r2 : ℝ) ≤ (degSum deg r2 : ℝ) * h := by
          have hr2_sq : Squarefree r2 := M19_sqfree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr2)
          have hr2_prod : ∏ p ∈ r2.primeFactors, p = r2 := Nat.prod_primeFactors_of_squarefree hr2_sq
          have hlog_prod : Real.log (r2 : ℝ) = ∑ p ∈ r2.primeFactors, Real.log (p : ℝ) := by
            conv_lhs => rw [← hr2_prod, Nat.cast_prod]
            exact Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
          rw [hlog_prod]
          unfold degSum; rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun p hp => hlog_M19 p (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hr2) hM19_pos.ne' hp)
        rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hr1_pos.ne') (by exact_mod_cast hr2_pos.ne')]
        linarith)
    refine h2.trans_eq ?_
    rw [tailLogSum_const_one_mul]
    refine congrArg List.sum (List.map_congr_left fun w1 _ => ?_)
    unfold headMass19 headDeg19
    exact finset_sum_linear_comb M19.divisors
      (fun r2 => |foldedCoeff19 deg (parityNext u w1.length) (K - (w1.map deg).sum) r2| * wSmall0 r2)
      (fun r2 => (degSum deg r2 : ℝ)) h ((w1.map deg).sum : ℝ)
theorem columnBound_one_mid {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hL : Real.log (x : ℝ) ≤ 4600) :
    columnBound x 1 ≤ 600000 * Real.sqrt (x : ℝ) := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hs0 := Real.sqrt_nonneg (x : ℝ)
  have hs1 : (1 : ℝ) ≤ Real.sqrt (x : ℝ) := Real.le_sqrt_of_sq_le (by simpa using hx1)
  have hlog0 := Real.log_nonneg hx1
  have h3 : Real.log (3 : ℝ) ≤ 2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h4 : Real.log (4 : ℝ) ≤ 3 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hlog2 : (Real.log (x : ℝ)) ^ 2 ≤ 4600 ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hL) (by linarith : (0 : ℝ) ≤ 4600 + Real.log (x : ℝ))]
  have hf : (Real.log (x : ℝ)) ^ 2 / (8 * Real.pi) ≤ 882000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hlog2, Real.pi_gt_three]
  have hf' : Real.log (3 : ℝ) * Real.log (x : ℝ) / (2 * Real.pi) ≤ 1600 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul h3 hL hlog0 (by norm_num : (0 : ℝ) ≤ 2), Real.pi_gt_three]
  have hgm : Conjectures.Goldbach.GmUnsmoothPsiApAux.rhsBound x 3 ≤ 900000 * Real.sqrt (x : ℝ) := by
    unfold Conjectures.Goldbach.GmUnsmoothPsiApAux.rhsBound
    push_cast
    rw [mul_comm (900000 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hf, hf', hL, h3]) hs0
  have hthird : (x : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hpow : (Real.log 4 * Real.sqrt (x : ℝ) + 2 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log (x : ℝ)) / 4 ≤
      2400 * Real.sqrt (x : ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right h4 hs0, mul_le_mul hthird hL hlog0 hs0, hs0]
  have hw := (weight_bounds (x := x) (p := 2) (by omega) (by omega)).2
  unfold columnBound
  rw [ite_eq_left (rfl : (1 : ℕ) = 1)]
  unfold powerDebit
  linarith only [hgm, hpow, hL, hs1, hw]
theorem column_offset_mid {x r : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hr : Real.log (r : ℝ) ≤ 4600) :
    1 / 2 + (Real.log (r : ℝ) + 70) * (x : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.sqrt (x : ℝ) / 10 ^ 6 := by
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have hlog : Real.log (r : ℝ) + 70 ≤ 4670 := by linarith only [hr]
  have hprod := mul_le_mul hlog hpow (Real.rpow_nonneg (Nat.cast_nonneg x) _) (by norm_num : (0 : ℝ) ≤ 4670)
  have hs : (2 * 10 ^ 10 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact (by norm_num : (2 * 10 ^ 10 : ℝ) ^ 2 ≤ 4 * 10 ^ 20).trans (by exact_mod_cast hx)
  linarith only [hs, hprod]
theorem columnBound_nonprincipal_mid {x r : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hne : r ≠ 1)
    (hr : Real.log (r : ℝ) ≤ 4600) :
    columnBound x r ≤ ((primitiveFamily r).card : ℝ) *
      ((50 / 193 * Real.log (r : ℝ) - 1 / 16 + 1 / 10 ^ 6) * Real.sqrt (x : ℝ)) := by
  unfold columnBound
  rw [ite_eq_right hne]
  exact mul_le_mul_of_nonneg_left (by linarith only [column_offset_mid hx hr]) (Nat.cast_nonneg _)
theorem marked_fee_mid {x m : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hL : Real.log (x : ℝ) ≤ 4600)
    (hm : 0 < m) (D : Finset ℕ) (a : ℕ → ℝ) (hdpos : ∀ d ∈ D, 0 < d)
    (hc : ∀ d ∈ D, m.Coprime d) (hlog : ∀ d ∈ D, Real.log ((m * d : ℕ) : ℝ) ≤ 4600) :
    mangoldtFee x (D.image (fun d => m * d)) (fun v => a (v / m)) ≤
      ((-1 / 16 + 1 / 10 ^ 6 + (50 / 193) * Real.log (m : ℝ)) *
          (∑ r ∈ D.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ)) +
        (50 / 193) *
          (∑ r ∈ D.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) +
        (600000 + 1 / 16) * |WeightedChenRows.Folded.signedCoeff D a 1| / (m.totient : ℝ)) * Real.sqrt (x : ℝ) +
      (∑ d ∈ D, |a d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ))) * (Real.log (x : ℝ) / 4) := by
  let E := D.image (fun d => m * d)
  let C := WeightedChenRows.Folded.signedCoeff E (fun v => a (v / m))
  let T := E.biUnion Nat.divisors
  let A : ℝ := -1 / 16 + 1 / 10 ^ 6
  let B : ℝ := 50 / 193
  let G : ℕ → ℝ := fun r => |C r| * ((primitiveFamily r).card : ℝ) * (A + B * Real.log (r : ℝ))
  let P : ℝ := (600000 + 1 / 16) * |C 1|
  have hphi : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have principal : C 1 = WeightedChenRows.Folded.signedCoeff D a 1 / (m.totient : ℝ) := by
    simpa only [one_mul] using WeightedChenRows.Folded.signedCoeff_mark D a hm (one_dvd m) (Nat.coprime_one_left m) hc
  have cardOne : ((primitiveFamily 1).card : ℝ) = 1 := by
    simpa using primitive_card_divisors (m := 1) (by decide)
  have point : ∀ r ∈ T, |C r| * columnBound x r ≤ (G r + (if r = 1 then P else 0)) * Real.sqrt (x : ℝ) := by
    intro r hr
    by_cases he : r = 1
    · subst he
      have h := mul_le_mul_of_nonneg_left (columnBound_one_mid hx hL) (abs_nonneg (C 1))
      simp only [G, P, A, B, cardOne, Nat.cast_one, Real.log_one, mul_zero, add_zero, mul_one, ite_true]
      nlinarith only [h, mul_nonneg (abs_nonneg (C 1)) (Real.sqrt_nonneg (x : ℝ))]
    · obtain ⟨v, hv, hrv⟩ := Finset.mem_biUnion.mp hr
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
      have hrv' : (r : ℝ) ≤ ((m * d : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hm (hdpos d hd)) (Nat.dvd_of_mem_divisors hrv)
      have hrl := (Real.log_le_log (by exact_mod_cast Nat.pos_of_mem_divisors hrv) hrv').trans (hlog d hd)
      have h := mul_le_mul_of_nonneg_left (columnBound_nonprincipal_mid hx he hrl) (abs_nonneg (C r))
      simp only [G, A, B, ite_eq_right he, add_zero]
      linarith only [h]
  have hp : (∑ r ∈ T, if r = 1 then P else 0) ≤ P := by
    rw [show (∑ r ∈ T, if r = 1 then P else 0) = if 1 ∈ T then P else 0 from
      by rw [Finset.sum_ite_eq' T 1 (fun _ => P)]]
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (by norm_num) (abs_nonneg _)
  have hmain : (∑ r ∈ T, G r) ≤
      (A + B * Real.log (m : ℝ)) *
        (∑ r ∈ D.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ)) +
      B * (∑ r ∈ D.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) := by
    rw [sum_mark_conductors D hm hdpos hc G]
    have hsplit : ∀ r ∈ D.biUnion Nat.divisors,
        (∑ s ∈ m.divisors, G (s * r)) ≤
        |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) *
          (A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ)) := by
      intro r hr
      obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp hr
      have hrpos : 0 < r := Nat.pos_of_mem_divisors hrd
      have hcop_rm : r.Coprime m := (hc d hd).symm.of_dvd_left (Nat.dvd_of_mem_divisors hrd)
      have hsum_prim : (∑ s ∈ m.divisors, ((primitiveFamily s).card : ℝ)) = (m.totient : ℝ) := by
        exact_mod_cast primitive_card_divisors hm
      have hterm : ∀ s ∈ m.divisors,
          G (s * r) ≤
          |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) *
            (((primitiveFamily s).card : ℝ) / (m.totient : ℝ)) *
            (A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ)) := by
        intro s hs
        have hspos : 0 < s := Nat.pos_of_mem_divisors hs
        have hsdvd : s ∣ m := Nat.dvd_of_mem_divisors hs
        have hcs : s.Coprime r := hcop_rm.symm.coprime_dvd_left hsdvd
        have hCs : C (s * r) = WeightedChenRows.Folded.signedCoeff D a r / (m.totient : ℝ) := by
          simpa only [C, E] using WeightedChenRows.Folded.signedCoeff_mark D a hm hsdvd hcop_rm hc
        have : NeZero s := ⟨hspos.ne'⟩
        have : NeZero r := ⟨hrpos.ne'⟩
        have hcard_mul : ((primitiveFamily (s * r)).card : ℝ) = ((primitiveFamily s).card : ℝ) * ((primitiveFamily r).card : ℝ) := by
          exact_mod_cast primitive_card_coprime hcs
        have hlog_sr : Real.log ((s * r : ℕ) : ℝ) ≤ Real.log (m : ℝ) + Real.log (r : ℝ) := by
          rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hspos.ne') (by exact_mod_cast hrpos.ne')]
          have hs_posR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
          have hs_le_mR : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hsdvd
          exact add_le_add (Real.log_le_log hs_posR hs_le_mR) le_rfl
        dsimp only [G]
        rw [hCs, abs_div, abs_of_pos hphi, hcard_mul]
        have hcoeff_nn : 0 ≤ |WeightedChenRows.Folded.signedCoeff D a r| / (m.totient : ℝ) *
            (((primitiveFamily s).card : ℝ) * ((primitiveFamily r).card : ℝ)) := by positivity
        have hstep := mul_le_mul_of_nonneg_left (show A + B * Real.log ((s * r : ℕ) : ℝ) ≤
            A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ) by dsimp [B]; linarith) hcoeff_nn
        refine hstep.trans_eq (by ring)
      calc ∑ s ∈ m.divisors, G (s * r)
          ≤ ∑ s ∈ m.divisors,
              |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) *
                (((primitiveFamily s).card : ℝ) / (m.totient : ℝ)) *
                (A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ)) := Finset.sum_le_sum hterm
        _ = |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) *
              ((∑ s ∈ m.divisors, ((primitiveFamily s).card : ℝ)) / (m.totient : ℝ)) *
              (A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ)) := by
            rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
        _ = _ := by rw [hsum_prim, div_self hphi.ne', mul_one]
    calc ∑ r ∈ D.biUnion Nat.divisors, ∑ s ∈ m.divisors, G (s * r)
        ≤ ∑ r ∈ D.biUnion Nat.divisors,
            |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) *
              (A + B * Real.log (m : ℝ) + B * Real.log (r : ℝ)) := Finset.sum_le_sum hsplit
      _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by ring
  have hdel : (∑ v ∈ E, |a (v / m)| * ((v.primeFactors.card : ℝ) * (Real.log (x : ℝ) / 4))) =
      (∑ d ∈ D, |a d| * ((d.primeFactors.card : ℝ) + (m.primeFactors.card : ℝ))) * (Real.log (x : ℝ) / 4) := by
    have hinj : Set.InjOn (fun d => m * d) ↑D := fun d1 _ d2 _ h => Nat.eq_of_mul_eq_mul_left hm h
    rw [Finset.sum_image hinj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.mul_div_cancel_left d hm, Nat.primeFactors_mul hm.ne' (hdpos d hd).ne',
      Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors (hc d hd)), Nat.cast_add]
    ring
  unfold mangoldtFee
  have hcol_sum : (∑ r ∈ T, |C r| * columnBound x r) ≤ ((∑ r ∈ T, G r) + P) * Real.sqrt (x : ℝ) := by
    calc ∑ r ∈ T, |C r| * columnBound x r
        ≤ ∑ r ∈ T, (G r + (if r = 1 then P else 0)) * Real.sqrt (x : ℝ) := Finset.sum_le_sum point
      _ = ((∑ r ∈ T, G r) + ∑ r ∈ T, if r = 1 then P else 0) * Real.sqrt (x : ℝ) := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ ≤ ((∑ r ∈ T, G r) + P) * Real.sqrt (x : ℝ) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hp) (Real.sqrt_nonneg _)
  have hP_eq : P = (600000 + 1 / 16) * |WeightedChenRows.Folded.signedCoeff D a 1| / (m.totient : ℝ) := by
    dsimp only [P]; rw [principal, abs_div, abs_of_pos hphi]; ring
  rw [hdel]
  have h1 := mul_le_mul_of_nonneg_right (add_le_add hmain (le_of_eq hP_eq)) (Real.sqrt_nonneg (x : ℝ))
  dsimp only [A, B] at h1
  linarith only [hcol_sum, h1]
theorem marked_fee_mid_m1 {x : ℕ} (hx : 4 * 10 ^ 20 ≤ x) (hL : Real.log (x : ℝ) ≤ 4600)
    (D : Finset ℕ) (a : ℕ → ℝ) (hdpos : ∀ d ∈ D, 0 < d)
    (hlog : ∀ d ∈ D, Real.log (d : ℝ) ≤ 4600) :
    mangoldtFee x D a ≤
      ((50 / 193 : ℝ) *
          (∑ r ∈ D.biUnion Nat.divisors, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) +
        (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1|) * Real.sqrt (x : ℝ) +
      (∑ d ∈ D, |a d| * (d.primeFactors.card : ℝ)) * (Real.log (x : ℝ) / 4) := by
  set T := D.biUnion Nat.divisors
  have hpt : ∀ r ∈ T, |WeightedChenRows.Folded.signedCoeff D a r| * columnBound x r ≤
      ((50 / 193 : ℝ) * (|WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) +
        if r = 1 then (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1| else 0) * Real.sqrt (x : ℝ) := by
    intro r hr
    by_cases h1 : r = 1
    · subst h1
      have hc := mul_le_mul_of_nonneg_left (columnBound_one_mid hx hL) (abs_nonneg (WeightedChenRows.Folded.signedCoeff D a 1))
      simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, ite_true]
      linarith only [hc]
    · obtain ⟨d, hd, hrd⟩ := Finset.mem_biUnion.mp hr
      have hrpos : 0 < r := Nat.pos_of_mem_divisors hrd
      have hrl : Real.log (r : ℝ) ≤ 4600 :=
        (Real.log_le_log (by exact_mod_cast hrpos) (by exact_mod_cast Nat.le_of_dvd (hdpos d hd) (Nat.dvd_of_mem_divisors hrd))).trans (hlog d hd)
      have hc := mul_le_mul_of_nonneg_left (columnBound_nonprincipal_mid hx h1 hrl) (abs_nonneg (WeightedChenRows.Folded.signedCoeff D a r))
      have hfac_nn : 0 ≤ |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.sqrt (x : ℝ) := by positivity
      rw [ite_eq_right h1, add_zero]
      have hcb : (50 / 193 : ℝ) * Real.log (r : ℝ) - 1 / 16 + 1 / 10 ^ 6 ≤ (50 / 193 : ℝ) * Real.log (r : ℝ) := by linarith
      have hstep := mul_le_mul_of_nonneg_left hcb hfac_nn
      linarith only [hc, hstep]
  have h1sum : (∑ r ∈ T, if r = 1 then (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1| else 0) ≤
      (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1| := by
    rw [Finset.sum_ite_eq' T 1]
    split_ifs <;> first | exact le_rfl | positivity
  unfold mangoldtFee
  have hdel : (∑ d ∈ D, |a d| * ((d.primeFactors.card : ℝ) * (Real.log (x : ℝ) / 4))) =
      (∑ d ∈ D, |a d| * (d.primeFactors.card : ℝ)) * (Real.log (x : ℝ) / 4) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hdel]
  refine add_le_add ?_ le_rfl
  calc ∑ r ∈ T, |WeightedChenRows.Folded.signedCoeff D a r| * columnBound x r
      ≤ ∑ r ∈ T, ((50 / 193 : ℝ) * (|WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) +
          if r = 1 then (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1| else 0) * Real.sqrt (x : ℝ) :=
        Finset.sum_le_sum hpt
    _ = ((50 / 193 : ℝ) * (∑ r ∈ T, |WeightedChenRows.Folded.signedCoeff D a r| * ((primitiveFamily r).card : ℝ) * Real.log (r : ℝ)) +
          ∑ r ∈ T, if r = 1 then (600000 : ℝ) * |WeightedChenRows.Folded.signedCoeff D a 1| else 0) * Real.sqrt (x : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add le_rfl h1sum) (Real.sqrt_nonneg _)
theorem mid_cell_counted {x z y : ℕ} {lo hi V_lb ord_lb sw_ub : ℝ}
    (hx : 4 * 10 ^ 20 ≤ x)
    (hL_lo : lo ≤ Real.log (x : ℝ)) (hL_hi : Real.log (x : ℝ) ≤ hi)
    (hcap : x + 2 < (z + 1) * (y + 1) ^ 3)
    (hV : V_lb ≤ CellSpec.volume z) (hV_pos : 0 < V_lb)
    (hord : ord_lb * ((x : ℝ) / 6 * CellSpec.volume z) ≤
      ∑ p ∈ sifted x z, ordinaryWeight y (p + 2) (weight x p))
    (hsw : (∑ p ∈ sifted x z, switchedWeight y (p + 2) (profile x hi (p + 2))) ≤
      sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) - 3)
    (hmargin : 3 ≤ 500 * lo * V_lb * (ord_lb - sw_ub))
    (hnet_nn : 0 ≤ ord_lb - sw_ub) :
    (1 / 250 : ℝ) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ ((counted x).card : ℝ) := by
  have hxpos : 0 < x := by omega
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hw : ∀ p ∈ Finset.range (x + 1), 0 ≤ weight x p := fun p hp =>
    (weight_bounds hxpos (Nat.le_of_lt_succ (Finset.mem_range.mp hp))).1
  have hcharge := ChenMidRange.charging hcap (weight x) hw
  have hshift := shifted_weight_sum x z y hi (by omega) hL_hi
  have hlog4 : 2 * Real.log 4 ≤ 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num; linarith only [Real.log_two_lt_d9]
  have hsw_w : (∑ p ∈ sifted x z, switchedWeight y (p + 2) (weight x p)) ≤
      sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) := by linarith only [hsw, hshift, hlog4]
  have hcount : (∑ p ∈ counted x, weight x p) ≤ ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by
    calc ∑ p ∈ counted x, weight x p
        ≤ ∑ _ ∈ counted x, Real.log (x : ℝ) / 4 :=
          Finset.sum_le_sum fun p hp =>
            (weight_bounds hxpos (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1))).2
      _ = ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by simp
  have hV_mul : (ord_lb - sw_ub) * ((x : ℝ) / 6 * V_lb) ≤
      (ord_lb - sw_ub) * ((x : ℝ) / 6 * CellSpec.volume z) := by
    gcongr
  have hweight : (ord_lb - sw_ub) * ((x : ℝ) / 6 * V_lb) ≤ ((counted x).card : ℝ) * (Real.log (x : ℝ) / 4) := by
    refine hV_mul.trans ?_
    have hdiff : (ord_lb - sw_ub) * ((x : ℝ) / 6 * CellSpec.volume z) =
        ord_lb * ((x : ℝ) / 6 * CellSpec.volume z) - sw_ub * ((x : ℝ) / 6 * CellSpec.volume z) := by ring
    linarith only [hord, hsw_w, hcharge, hcount, hdiff]
  have hcoeff : 3 ≤ 500 * Real.log (x : ℝ) * V_lb * (ord_lb - sw_ub) :=
    hmargin.trans (by gcongr)
  apply (div_le_iff₀ (sq_pos_of_pos hlog)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg x : (0 : ℝ) ≤ (x : ℝ)),
    mul_le_mul_of_nonneg_right hweight hlog.le]
end MidZoneAnalytic
namespace MidZoneOrdCell
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof ChenSections.UpperMass
open ChenSections.UpperMassProof ChenSections.PrimitiveCharacters
open SwitchedFold19Proto MidZoneBinBounds MidZoneAnalytic
open scoped BigOperators Classical
noncomputable def unitRow : ChenSections.UpperBranchWeights.DivisorRow :=
  ⟨{1}, fun _ => 1⟩
theorem unitRow_mass : unitRow.mass = 1 := by
  unfold unitRow ChenSections.UpperBranchWeights.DivisorRow.mass
  simp
theorem unitRow_value (n : ℕ) : unitRow.value n = 1 := by
  unfold unitRow ChenSections.UpperBranchWeights.DivisorRow.value ChenSections.UpperBranchProof.divisorWeight
  simp [Finset.filter_true_of_mem]
end MidZoneOrdCell
