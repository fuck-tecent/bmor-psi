import Mathlib

namespace KcOmegaHalfJ50.Beta25
open Finset

/-- Exact rational exponent `θ_k = (k - 6)/(2k + 4) - 1/10000` for `7 ≤ k ≤ 25`. -/
def thetaQ (k : ℕ) : ℚ :=
  ((k : ℚ) - 6) / (2 * (k : ℚ) + 4) - 1 / 10000

/-- Real version of `thetaQ`. -/
noncomputable def thetaK (k : ℕ) : ℝ := (thetaQ k : ℝ)

/-- Cell probability weights `wQ i` for `i : Fin 20`:
`i = 0` is `[0, θ_7]`, `1 ≤ i ≤ 18` is `(θ_{i+6}, θ_{i+7}]`, `i = 19` is `(θ_25, 1]`. -/
def wQ (i : Fin 20) : ℚ :=
  if i.val = 0 then thetaQ 7
  else if i.val < 19 then thetaQ (i.val + 7) - thetaQ (i.val + 6)
  else 1 - thetaQ 25

lemma wQ_pos (i : Fin 20) : 0 < wQ i := by
  fin_cases i <;> norm_num [wQ, thetaQ]

lemma wQ_nonneg (i : Fin 20) : 0 ≤ wQ i := (wQ_pos i).le

lemma sum_wQ : ∑ i : Fin 20, wQ i = 1 := by
  norm_num [Fin.sum_univ_succ, wQ, thetaQ]

lemma thetaQ_pos {k : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 25) : 0 < thetaQ k := by
  interval_cases k <;> norm_num [thetaQ]

lemma thetaQ_lt_bound {k : ℕ} (_hk1 : 7 ≤ k) (_hk2 : k ≤ 25) :
    thetaQ k < ((k : ℚ) - 6) / (2 * (k : ℚ) + 4) := by
  unfold thetaQ; linarith

lemma thetaQ_mono {k : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 24) :
    thetaQ k < thetaQ (k + 1) := by
  interval_cases k <;> norm_num [thetaQ]

lemma thetaK_eq (k : ℕ) :
    thetaK k = ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) - 1 / 10000 := by
  unfold thetaK thetaQ
  push_cast
  ring

lemma thetaK_pos {k : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 25) : 0 < thetaK k := by
  unfold thetaK; exact_mod_cast thetaQ_pos hk1 hk2

lemma thetaK_lt_bound {k : ℕ} (_hk1 : 7 ≤ k) (_hk2 : k ≤ 25) :
    thetaK k < ((k : ℝ) - 6) / (2 * (k : ℝ) + 4) := by
  rw [thetaK_eq]; linarith

lemma thetaK_25_lt_half : thetaK 25 < 1 / 2 := by
  rw [thetaK_eq]; norm_num

lemma thetaK_mono {k : ℕ} (hk1 : 7 ≤ k) (hk2 : k ≤ 24) :
    thetaK k < thetaK (k + 1) := by
  unfold thetaK; exact_mod_cast thetaQ_mono hk1 hk2

/-- Good assignment of `n` coordinates into the 20 cells: some `k = r + 7 ∈ [7, 25]`
has at least `k` coordinates falling in cells `0..r`. -/
def isGoodAssign (n : ℕ) (c : Fin n → Fin 20) : Prop :=
  ∃ r ∈ Finset.range 19, r + 7 ≤ (Finset.univ.filter (fun u : Fin n => (c u).val ≤ r)).card

instance (n : ℕ) : DecidablePred (isGoodAssign n) := fun c => by
  unfold isGoodAssign; infer_instance

/-- Exact multinomial mass of good assignments in `ℚ`. -/
def beta25Q (n : ℕ) : ℚ :=
  ∑ c : Fin n → Fin 20, if isGoodAssign n c then ∏ u : Fin n, wQ (c u) else 0

/-- Exact multinomial mass of bad assignments in `ℚ`. -/
def bad25Q (n : ℕ) : ℚ :=
  ∑ c : Fin n → Fin 20, if ¬ isGoodAssign n c then ∏ u : Fin n, wQ (c u) else 0

/-- Real version of `beta25Q`. -/
noncomputable def beta25 (n : ℕ) : ℝ := (beta25Q n : ℝ)

lemma sum_all_assign (n : ℕ) :
    (∑ c : Fin n → Fin 20, ∏ u : Fin n, wQ (c u)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Fin 20) => wQ x)]
  simp [sum_wQ]

lemma beta25Q_add_bad25Q (n : ℕ) : beta25Q n + bad25Q n = 1 := by
  unfold beta25Q bad25Q
  rw [← Finset.sum_add_distrib]
  have h : ∀ c : Fin n → Fin 20,
      (if isGoodAssign n c then ∏ u : Fin n, wQ (c u) else 0) +
      (if ¬ isGoodAssign n c then ∏ u : Fin n, wQ (c u) else 0) =
      ∏ u : Fin n, wQ (c u) := fun c => by by_cases hc : isGoodAssign n c <;> simp [hc]
  simp_rw [h]
  exact sum_all_assign n

private def snocEquiv (n : ℕ) : (Fin n → Fin 20) × Fin 20 ≃ (Fin (n + 1) → Fin 20) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := by
    ext i
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv f := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j; simp [Fin.snoc_castSucc, Fin.init]

theorem beta25Q_mono_step (n : ℕ) : beta25Q n ≤ beta25Q (n + 1) := by
  have h1 : beta25Q n = ∑ p : (Fin n → Fin 20) × Fin 20,
      (if isGoodAssign n p.1 then (∏ u : Fin n, wQ (p.1 u)) * wQ p.2 else 0) := by
    rw [Fintype.sum_prod_type]
    unfold beta25Q
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : isGoodAssign n c
    · simp only [hc, ite_true, ← Finset.mul_sum, sum_wQ, mul_one]
    · simp [hc]
  rw [h1]
  unfold beta25Q
  rw [← Equiv.sum_comp (snocEquiv n)]
  refine Finset.sum_le_sum fun p _ => ?_
  have hprod : (∏ u : Fin (n + 1), wQ ((snocEquiv n p) u)) =
      (∏ u : Fin n, wQ (p.1 u)) * wQ p.2 := by
    rw [Fin.prod_univ_castSucc]
    simp [snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod]
  by_cases hc : isGoodAssign n p.1
  · have hc' : isGoodAssign (n + 1) (snocEquiv n p) := by
      obtain ⟨r, hr, hcard⟩ := hc
      refine ⟨r, hr, hcard.trans ?_⟩
      let S := Finset.univ.filter (fun u : Fin n => (p.1 u).val ≤ r)
      let T := Finset.univ.filter (fun v : Fin (n + 1) => ((snocEquiv n p) v).val ≤ r)
      have hsub : S.map Fin.castSuccEmb ⊆ T := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
        have hu' := (Finset.mem_filter.mp hu).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [snocEquiv, Fin.snoc_castSucc] using hu'⟩
      simpa [Finset.card_map] using Finset.card_le_card hsub
    simp [hc, hc']
  · simp only [hc, ite_false]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => wQ_nonneg _) (wQ_nonneg _)
    · exact le_rfl

theorem beta25Q_mono {m n : ℕ} (hmn : m ≤ n) : beta25Q m ≤ beta25Q n := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (beta25Q_mono_step _)

theorem beta25_mono {m n : ℕ} (hmn : m ≤ n) : beta25 m ≤ beta25 n := by
  unfold beta25; exact_mod_cast beta25Q_mono hmn

/-! ### Exact DP identity for `bad25Q` -/

def dpValid (s m : ℕ) (c : Fin m → Fin 20) : Prop :=
  (∀ u : Fin m, (c u).val < s) ∧
  (∀ r ∈ Finset.range (min s 19), (Finset.univ.filter (fun u : Fin m => (c u).val ≤ r)).card ≤ r + 6)

instance (s m : ℕ) : DecidablePred (dpValid s m) := fun c => by
  unfold dpValid; infer_instance

def dpSum (s m : ℕ) : ℚ :=
  ∑ c ∈ (Finset.univ : Finset (Fin m → Fin 20)).filter (dpValid s m), ∏ u : Fin m, wQ (c u)

lemma dpSum_20 (n : ℕ) : dpSum 20 n = bad25Q n := by
  unfold dpSum bad25Q
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : dpValid 20 n c ↔ ¬ isGoodAssign n c := by
    unfold dpValid isGoodAssign
    simp only [Nat.min_eq_right (by decide : 19 ≤ 20), not_exists, not_and, not_le]
    constructor
    · intro h r hr; have := h.2 r hr; omega
    · intro h; refine ⟨fun u => (c u).isLt, fun r hr => ?_⟩
      have := h r hr; omega
  by_cases h : dpValid 20 n c
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

lemma dpSum_zero_zero : dpSum 0 0 = 1 := by
  unfold dpSum
  have huniv : ((Finset.univ : Finset (Fin 0 → Fin 20)).filter (dpValid 0 0)) = Finset.univ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨fun u => u.elim0, fun r hr => by simp at hr⟩
  rw [huniv]
  simp

lemma dpSum_zero_succ (m : ℕ) : dpSum 0 (m + 1) = 0 := by
  unfold dpSum
  apply Finset.sum_eq_zero
  intro c hc
  exfalso
  have h := (Finset.mem_filter.mp hc).2.1 ⟨0, Nat.succ_pos m⟩
  omega

lemma dpSum_succ_zero_of_gt {s m : ℕ} (hs : s < 19) (hm : s + 6 < m) :
    dpSum (s + 1) m = 0 := by
  unfold dpSum
  apply Finset.sum_eq_zero
  intro c hc
  exfalso
  have hv := (Finset.mem_filter.mp hc).2
  have hcard : (Finset.univ.filter (fun u : Fin m => (c u).val ≤ s)).card = m := by
    have heq : Finset.univ.filter (fun u : Fin m => (c u).val ≤ s) = Finset.univ := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hv.1 u; omega
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hle := hv.2 s (Finset.mem_range.mpr (by omega))
  omega

private lemma dpSum_fiber {s m t : ℕ} (hs : s < 20) (hlim : ¬ (s < 19 ∧ s + 6 < m))
    (S : Finset (Fin m)) (hS : S.card = t) :
    (∑ c ∈ ((Finset.univ : Finset (Fin m → Fin 20)).filter (dpValid (s + 1) m)).filter
        (fun c => Finset.univ.filter (fun u => (c u).val = s) = S),
      ∏ u : Fin m, wQ (c u)) =
    (wQ ⟨s, hs⟩) ^ t * dpSum s (m - t) := by
  classical
  let R : Finset (Fin m) := Finset.univ \ S
  have hRcard : R.card = m - t := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hS]
  let e : Fin (m - t) ↪o Fin m := R.orderEmbOfFin hRcard
  have he_mem : ∀ v : Fin (m - t), e v ∈ R := fun v => Finset.orderEmbOfFin_mem R hRcard v
  have he_range : (Finset.univ : Finset (Fin (m - t))).image e = R := by
    ext u
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩; exact he_mem v
    · intro hu
      have : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hu
      exact this
  let lift : (Fin (m - t) → Fin 20) → (Fin m → Fin 20) := fun c' u =>
    if hu : u ∈ R then
      c' (Classical.choose (Finset.mem_image.mp (he_range ▸ hu)))
    else ⟨s, hs⟩
  have hlift_e : ∀ (c' : Fin (m - t) → Fin 20) (v : Fin (m - t)), lift c' (e v) = c' v := by
    intro c' v
    have hmem : e v ∈ R := he_mem v
    simp only [lift, dite_eq_left hmem]
    have hspec := Classical.choose_spec (Finset.mem_image.mp (he_range ▸ hmem))
    exact congrArg c' (e.injective hspec.2)
  have hlift_S : ∀ (c' : Fin (m - t) → Fin 20) (u : Fin m), u ∈ S → lift c' u = ⟨s, hs⟩ := by
    intro c' u hu
    have hnot : u ∉ R := fun h => (Finset.mem_sdiff.mp h).2 hu
    simp [lift, dite_eq_right hnot]
  rw [dpSum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun c' _ => lift c') ?_ ?_ ?_ ?_
  · intro c' hc'
    have hv := (Finset.mem_filter.mp hc').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩
    · intro u
      by_cases hu : u ∈ R
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (he_range ▸ hu)
        rw [hlift_e]; exact Nat.lt_succ_of_lt (hv.1 v)
      · have huS : u ∈ S := by
          by_contra hn; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩)
        rw [hlift_S c' u huS]; exact Nat.lt_succ_self s
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      by_cases hrs : r < s
      · have hfilt : Finset.univ.filter (fun u : Fin m => (lift c' u).val ≤ r) =
            (Finset.univ.filter (fun v : Fin (m - t) => (c' v).val ≤ r)).image e := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hle
            have huR : u ∈ R := by
              by_contra hn
              have huS : u ∈ S := by
                by_contra hns; exact hn (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hns⟩)
              rw [hlift_S c' u huS] at hle; simp at hle; omega
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (he_range ▸ huR)
            rw [hlift_e] at hle
            exact ⟨v, hle, rfl⟩
          · rintro ⟨v, hvle, rfl⟩
            rw [hlift_e]; exact hvle
        rw [hfilt, Finset.card_image_of_injective _ e.injective]
        exact hv.2 r (Finset.mem_range.mpr (by omega))
      · have hmle : m ≤ r + 6 := by omega
        exact ((Finset.card_filter_le _ _).trans (by simp)).trans hmle
    · ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ S
      · rw [hlift_S c' u hu]; simp [hu]
      · have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (he_range ▸ huR)
        rw [hlift_e]
        have hlt := hv.1 v
        exact ⟨fun h => by omega, fun h => (hu h).elim⟩
  · intro c₁ _ c₂ _ heq
    ext v
    have h := congrFun heq (e v)
    rw [hlift_e, hlift_e] at h
    exact congrArg Fin.val h
  · intro c hc
    obtain ⟨hc1, hfib⟩ := Finset.mem_filter.mp hc
    have hv := (Finset.mem_filter.mp hc1).2
    let c' : Fin (m - t) → Fin 20 := fun v => c (e v)
    refine ⟨c', ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩
      · intro v
        have hne : (c (e v)).val ≠ s := by
          intro heqs
          have hmemS : e v ∈ S := by
            rw [← hfib]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqs⟩
          exact (Finset.mem_sdiff.mp (he_mem v)).2 hmemS
        have hlt : (c (e v)).val < s + 1 := hv.1 (e v)
        change (c (e v)).val < s
        omega
      · intro r hr
        have hr' := Finset.mem_range.mp hr
        have hsub : (Finset.univ.filter (fun v : Fin (m - t) => (c' v).val ≤ r)).image e ⊆
            Finset.univ.filter (fun u : Fin m => (c u).val ≤ r) := by
          intro u hu
          obtain ⟨v, hv', rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv').2⟩
        have hcard := (Finset.card_image_of_injective _ e.injective).symm.le.trans (Finset.card_le_card hsub)
        exact hcard.trans (hv.2 r (Finset.mem_range.mpr (by omega)))
    · ext u
      by_cases hu : u ∈ R
      · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (he_range ▸ hu)
        rw [hlift_e]
      · have huS : u ∈ S := by
          by_contra hn; exact hu (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hn⟩)
        rw [hlift_S c' u huS]
        rw [← hfib] at huS
        exact (Finset.mem_filter.mp huS).2.symm
  · intro c' _
    have hdisj : Disjoint S R := disjoint_sdiff_self_right
    have hunion : S ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ S)
    rw [← hunion, Finset.prod_union hdisj]
    have hprodS : (∏ u ∈ S, wQ (lift c' u)) = (wQ ⟨s, hs⟩) ^ t := by
      calc (∏ u ∈ S, wQ (lift c' u)) = ∏ _u ∈ S, wQ ⟨s, hs⟩ :=
             Finset.prod_congr rfl fun u hu => by rw [hlift_S c' u hu]
           _ = (wQ ⟨s, hs⟩) ^ S.card := Finset.prod_const _
           _ = _ := by rw [hS]
    have hprodR : (∏ u ∈ R, wQ (lift c' u)) = ∏ v : Fin (m - t), wQ (c' v) := by
      rw [← he_range, Finset.prod_image (fun x _ y _ h => e.injective h)]
      exact Finset.prod_congr rfl fun v _ => by rw [hlift_e]
    rw [hprodS, hprodR]

lemma dpSum_succ {s : ℕ} (hs : s < 20) (m : ℕ) :
    dpSum (s + 1) m =
      if s < 19 ∧ s + 6 < m then 0
      else ∑ t ∈ Finset.range (m + 1), (Nat.choose m t : ℚ) * (wQ ⟨s, hs⟩) ^ t * dpSum s (m - t) := by
  by_cases hlim : s < 19 ∧ s + 6 < m
  · rw [ite_eq_left hlim]
    exact dpSum_succ_zero_of_gt hlim.1 hlim.2
  · rw [ite_eq_right hlim]
    let A := (Finset.univ : Finset (Fin m → Fin 20)).filter (dpValid (s + 1) m)
    let key : (Fin m → Fin 20) → Finset (Fin m) := fun c => Finset.univ.filter (fun u => (c u).val = s)
    change ∑ c ∈ A, ∏ u : Fin m, wQ (c u) = _
    have hpart : ∑ c ∈ A, ∏ u : Fin m, wQ (c u) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          ∑ c ∈ A.filter (fun c => key c = S), ∏ u : Fin m, wQ (c u) := by
      rw [Finset.sum_fiberwise_of_maps_to]
      intro c _
      exact Finset.mem_powerset.mpr (Finset.subset_univ _)
    rw [hpart]
    have hpow : (Finset.univ : Finset (Fin m)).powerset =
        (Finset.range (m + 1)).biUnion (fun t => (Finset.univ : Finset (Fin m)).powersetCard t) := by
      ext S
      simp only [Finset.mem_powerset, Finset.subset_univ, true_iff, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, true_and]
      refine ⟨S.card, Nat.lt_succ_of_le ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)), rfl⟩
    rw [hpow, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun t _ => ?_
      have hconst : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard t,
          (∑ c ∈ A.filter (fun c => key c = S), ∏ u : Fin m, wQ (c u)) =
            (wQ ⟨s, hs⟩) ^ t * dpSum s (m - t) := fun S hS =>
        dpSum_fiber hs hlim S (Finset.mem_powersetCard.mp hS).2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-! ### Fast pure-`ℕ` upper-bound certification for `bad25Q 49 < 499 / 1000` -/

def Dscale : ℕ := 10 ^ 24
def Wscale : ℕ := 10 ^ 6

def wNum : ℕ → ℕ
  | 0 => 55456
  | 1 => 44445
  | 2 => 36364
  | 3 => 30304
  | 4 => 25642
  | 5 => 21979
  | 6 => 19048
  | 7 => 16667
  | 8 => 14706
  | 9 => 13072
  | 10 => 11696
  | 11 => 10527
  | 12 => 9524
  | 13 => 8659
  | 14 => 7906
  | 15 => 7247
  | 16 => 6667
  | 17 => 6154
  | 18 => 5699
  | _ => 648249

lemma wQ_le_wNum (i : Fin 20) : wQ i ≤ (wNum i.val : ℚ) / (Wscale : ℚ) := by
  fin_cases i <;> norm_num [wQ, thetaQ, wNum, Wscale]

def stepPow (w a : ℕ) : ℕ := (a * w + 999999) / Wscale

def powHi (w : ℕ) : ℕ → ℕ
  | 0 => Dscale
  | t + 1 => stepPow w (powHi w t)

lemma nat_le_ceil_div_mul (a b : ℕ) (hb : 0 < b) : a ≤ ((a + (b - 1)) / b) * b := by
  have h1 := Nat.div_add_mod (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm] at h1
  omega

lemma wQ_pow_le_powHi (i : Fin 20) (t : ℕ) :
    (wQ i) ^ t ≤ (powHi (wNum i.val) t : ℚ) / (Dscale : ℚ) := by
  have hD : (0 : ℚ) < (Dscale : ℚ) := by unfold Dscale; norm_num
  have hW : (0 : ℚ) < (Wscale : ℚ) := by unfold Wscale; norm_num
  induction t with
  | zero =>
    simp [powHi, div_self hD.ne']
  | succ t ih =>
    rw [pow_succ]
    have hstep : ((powHi (wNum i.val) t * wNum i.val : ℕ) : ℚ) ≤
        ((powHi (wNum i.val) (t + 1) : ℕ) : ℚ) * (Wscale : ℚ) := by
      have h9 : Wscale - 1 = 999999 := by unfold Wscale; decide
      have hnat := nat_le_ceil_div_mul (powHi (wNum i.val) t * wNum i.val) Wscale (by unfold Wscale; positivity)
      rw [h9] at hnat
      change ((powHi (wNum i.val) t * wNum i.val : ℕ) : ℚ) ≤
        ((((powHi (wNum i.val) t * wNum i.val + 999999) / Wscale : ℕ) : ℚ)) * (Wscale : ℚ)
      exact_mod_cast hnat
    calc (wQ i) ^ t * wQ i
        ≤ ((powHi (wNum i.val) t : ℚ) / (Dscale : ℚ)) * ((wNum i.val : ℚ) / (Wscale : ℚ)) :=
          mul_le_mul ih (wQ_le_wNum i) (wQ_nonneg i) (by positivity)
      _ = ((powHi (wNum i.val) t * wNum i.val : ℕ) : ℚ) / ((Dscale : ℚ) * (Wscale : ℚ)) := by
          push_cast; ring
      _ ≤ (((powHi (wNum i.val) (t + 1) : ℕ) : ℚ) * (Wscale : ℚ)) / ((Dscale : ℚ) * (Wscale : ℚ)) :=
          div_le_div_of_nonneg_right hstep (by positivity)
      _ = (powHi (wNum i.val) (t + 1) : ℚ) / (Dscale : ℚ) := by
          rw [mul_div_mul_right _ _ hW.ne']

/-- Linear O(t) binomial coefficient generator via `c_{t+1} = c_t * (m - t) / (t + 1)` (no DAG blowup). -/
def chooseIter (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, cur => cur
  | k + 1, t, cur => chooseIter m k (t + 1) (cur * (m - t) / (t + 1))

lemma chooseIter_eq (m k t : ℕ) :
    chooseIter m k t (Nat.choose m t) = Nat.choose m (t + k) := by
  induction k generalizing t with
  | zero => simp [chooseIter]
  | succ k ih =>
    rw [chooseIter]
    have hstep : Nat.choose m t * (m - t) / (t + 1) = Nat.choose m (t + 1) := by
      have h := Nat.choose_succ_right_eq m t
      rw [← h, Nat.mul_div_cancel _ (Nat.succ_pos t)]
    rw [hstep, ih (t + 1)]
    congr 1; omega

def chooseRowAux (m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, t, cur => cur :: chooseRowAux m k (t + 1) (cur * (m - t) / (t + 1))

def chooseRow (m : ℕ) : List ℕ := chooseRowAux m (m + 1) 0 1

lemma chooseRowAux_length (m k t cur : ℕ) : (chooseRowAux m k t cur).length = k := by
  induction k generalizing t cur with
  | zero => rfl
  | succ k ih => simp [chooseRowAux, ih]

lemma chooseRow_length (m : ℕ) : (chooseRow m).length = m + 1 :=
  chooseRowAux_length m (m + 1) 0 1

lemma chooseRowAux_getD (m k t cur i : ℕ) (hi : i < k) :
    (chooseRowAux m k t cur).getD i 0 = chooseIter m i t cur := by
  induction k generalizing t cur i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      simp only [chooseRowAux, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have h := ih (t + 1) (cur * (m - t) / (t + 1)) j (by omega)
      simp only [List.getD_eq_getElem?_getD] at h
      exact h

lemma chooseRow_getD (m i : ℕ) (hi : i < m + 1) : (chooseRow m).getD i 0 = Nat.choose m i := by
  rw [chooseRow, chooseRowAux_getD m (m + 1) 0 1 i hi]
  simpa using chooseIter_eq m i 0

/-- Generic linear single-traversal iteration (parametric in `f` so kernel never unfolds `Nat.div`). -/
def iterFn (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | t + 1, a => iterFn f t (f a)

lemma iterFn_succ_right (f : ℕ → ℕ) (t a : ℕ) :
    iterFn f (t + 1) a = f (iterFn f t a) := by
  induction t generalizing a with
  | zero => rfl
  | succ k ih => exact ih (f a)

def iterRowAux (f : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, cur => cur :: iterRowAux f n (f cur)

lemma iterRowAux_length (f : ℕ → ℕ) (n a : ℕ) : (iterRowAux f n a).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih => simp [iterRowAux, ih]

lemma iterRowAux_getD (f : ℕ → ℕ) (n t a : ℕ) (ht : t < n) :
    (iterRowAux f n a).getD t 0 = iterFn f t a := by
  induction n generalizing t a with
  | zero => omega
  | succ k ih =>
    cases t with
    | zero => rfl
    | succ j =>
      simp only [iterRowAux, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      have h := ih j (f a) (by omega)
      simp only [List.getD_eq_getElem?_getD] at h
      exact h

lemma iterFn_stepPow_eq_powHi (w t : ℕ) : iterFn (stepPow w) t Dscale = powHi w t := by
  induction t with
  | zero => rfl
  | succ k ih => rw [iterFn_succ_right, ih]; rfl

def powRow (w n : ℕ) : List ℕ := iterRowAux (stepPow w) n Dscale

lemma powRow_length (w n : ℕ) : (powRow w n).length = n := iterRowAux_length (stepPow w) n Dscale

lemma powRow_getD (w n t : ℕ) (ht : t < n) : (powRow w n).getD t 0 = powHi w t := by
  rw [powRow, iterRowAux_getD (stepPow w) n t Dscale ht, iterFn_stepPow_eq_powHi]

/-- Linear single-pass convolution sum (evaluates `ch` and `pws` strictly once). -/
def dot2 (prev : List ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, rem => a * b * prev.getD rem 0 + dot2 prev as bs (rem - 1)
  | _, _, _ => 0

lemma dot2_eq_sum (prev ch pws : List ℕ) (m : ℕ) (hch : ch.length = m + 1) (hpws : m + 1 ≤ pws.length) :
    dot2 prev ch pws m = ∑ t ∈ Finset.range (m + 1), ch.getD t 0 * pws.getD t 0 * prev.getD (m - t) 0 := by
  induction m generalizing ch pws with
  | zero =>
    cases ch with
    | nil => simp at hch
    | cons a as =>
      cases as with
      | cons _ _ => simp at hch
      | nil =>
        cases pws with
        | nil => simp at hpws
        | cons b bs => simp [dot2]
  | succ k ih =>
    cases ch with
    | nil => simp at hch
    | cons a as =>
      cases pws with
      | nil => simp at hpws
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hch hpws
        rw [dot2, Nat.add_sub_cancel, ih as bs hch (Nat.le_of_succ_le_succ hpws)]
        conv_rhs => rw [Finset.sum_range_succ', add_comm]
        refine congrArg₂ (· + ·) (by simp) ?_
        refine Finset.sum_congr rfl fun t _ => ?_
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, Nat.succ_sub_succ_eq_sub]

def dpCert : ℕ → List ℕ
  | 0 => [1000000000000000000000000]
  | 1 => [1000000000000000000000000, 55456000000000000000000, 3075367936000000000000, 170547604258816000000, 9457887941776900096, 524496633699179772, 29086485318421714]
  | 2 => [1000000000000000000000000, 99901000000000000000000, 9980209801000000000000, 997032939329701000000, 99604587671976459601, 9950597913018120292, 994074682108423237, 97696034687495196]
  | 3 => [1000000000000000000000000, 136265000000000000000000, 18568150225000000000000, 2530188990409625000000, 344776202778167550625, 46980929271567001289, 6401856327190077434, 870735932294737509, 108480309204821938]
  | 4 => [1000000000000000000000000, 166569000000000000000000, 27745231761000000000000, 4621495509198009000000, 769797885471603161121, 128224463985119466949, 21358220741537364495, 3556004450567318876, 581807415983129154, 79621873919035563]
  | 5 => [1000000000000000000000000, 192211000000000000000000, 36945068521000000000000, 7101248565489931000000, 1364938088021385127441, 262356114836678456736, 50427731188872802854, 9691151619414611921, 1851943727140701768, 336488522892459930, 47173166903521723]
  | 6 => [1000000000000000000000000, 214190000000000000000000, 45877356100000000000000, 9826470903059000000000, 2104731802726207210000, 450812504825926322316, 96559530408665158985, 20680472798102172016, 4418500083860871073, 925001906799903577, 176580777719814868, 24470304946853913]
  | 7 => [1000000000000000000000000, 233238000000000000000000, 54399964644000000000000, 12688138953637272000000, 2959356153268450046736, 690234310476026752008, 160988870106807527595, 37547109065841755737, 8746147165882136812, 2016836957790092145, 445044297505172584, 85987190217650138, 11561836974335896]
  | 8 => [1000000000000000000000000, 249905000000000000000000, 62452509025000000000000, 15607194267892625000000, 3900315883517706450625, 974708440870492430551, 243584512915740410868, 60871374680078288997, 15200607241562776421, 3774096200439421526, 914228897177668218, 206134774813105221, 39349120048047443, 5084791840600517]
  | 9 => [1000000000000000000000000, 264611000000000000000000, 70018981321000000000000, 18527792666331131000000, 4902657745230546905041, 1297297168623200247098, 343279101086553640598, 90833813197484227014, 24024006448619106642, 6331047551769324757, 1642981168188082994, 407915967239434508, 91803637186498278, 17057090174824844, 2108407584304659]
  | 10 => [1000000000000000000000000, 277683000000000000000000, 77107848489000000000000, 21411538691970987000000, 5945620298602579583121, 1650997681376860106389, 458453989157770644938, 127303266051167407623, 35338185533711968201, 9785621696093964386, 2681890172209061112, 713457455556001974, 177807851546972791, 39289104901408706, 7042426244726923, 831070108692360]
  | 11 => [1000000000000000000000000, 289379000000000000000000, 83740205641000000000000, 24232656968186939000000, 7012422040796968220881, 2029247677743785866801, 587221663737819010367, 169928004810656509030, 49161696749744550391, 14198063745842379033, 4070290399911053793, 1142287433512430738, 305951655978816571, 75305789942620672, 16159538065702386, 2780488518840333, 313127355597869]
  | 12 => [1000000000000000000000000, 299906000000000000000000, 89943608836000000000000, 26974627951569416000000, 8089852770443377274896, 2426195384972591505017, 727630553125590027924, 218219155645553384547, 65433215876836567628, 19594508021795576484, 5835450681700284852, 1710339635479783740, 483980858206103860, 128540540663273860, 30882272025261790, 6391634866509767, 1053068278334179, 113227414649292]
  | 13 => [1000000000000000000000000, 309430000000000000000000, 95746924900000000000000, 29626970971807000000000, 9167473627806240010000, 2836691364652084846308, 877757408964294614016, 271602862035691864050, 84029947846679353047, 25971160954583480835, 7992645136594753113, 2429385738820595044, 718391458213206660, 202127961344390915, 52605388433757145, 12238616966642518, 2433252534533241, 383485417510452, 39401999965795]
  | 14 => [1000000000000000000000000, 318089000000000000000000, 101180611921000000000000, 32184439665338969000000, 10237516228708007310241, 3256441299673501337322, 1035838156571844366912, 329487110365651584465, 104794001926085837728, 33302750109527330613, 10547238936574475978, 3307303017539453465, 1014330380874017765, 298796870830912346, 82631890807969813, 20894646966223020, 4683534008691762, 892623597278965, 134565197273165, 13228921795824]
  | 15 => [1000000000000000000000000, 325995000000000000000000, 106272740025000000000000, 34644381884449875000000, 11293895272421237000625, 3681753389332961156034, 1200233196155598672088, 391268407760614570749, 127539231797147613464, 41545306764184522096, 13495324467903578063, 4348025792514137718, 1375443058023672545, 420760052275668988, 122111662746900518, 32901693183990055, 8036776849415342, 1730467635894241, 315879680330698, 45574001591754, 4292186653739]
  | 16 => [1000000000000000000000000, 333242000000000000000000, 111050230564000000000000, 37006600933608488000000, 12332153708317559758096, 4109591566067160248924, 1369488512659352615702, 456369477915498166009, 152069082941844340759, 50643244013823444060, 16826117746479922396, 5552215003937772958, 1804002214591425458, 569707852549302775, 172016051597961598, 48751525406862987, 12718356889928349, 2990137908640433, 617516013936670, 107955198593881, 14918874600084, 1347860137389]
  | 17 => [1000000000000000000000000, 339909000000000000000000, 115538128281000000000000, 39272449645866429000000, 13349059086676812014961, 4537465325093228495211, 1542325301187114204610, 524248637781080983825, 178184360323820918563, 60533243322584162053, 20523482378720934893, 6917740629002015846, 2301018449569829812, 746812391733815565, 233121919192761395, 68871797691091839, 18937652202344586, 4763824501487903, 1075740075765635, 212958344448154, 35671187568454, 4726683819214, 410195544580]
  | 18 => [1000000000000000000000000, 346063000000000000000000, 119759599969000000000000, 41444366444072047000000, 14342361784734904800961, 4963360746310715360153, 1717635509950525089714, 594408484459878745775, 205690243976249328520, 71147942862062238858, 24567501524839016516, 8440251296380220477, 2866412900760410388, 952765594677984144, 306011777503783122, 93619116229988895, 26882244750593913, 7139397170427405, 1727350239667787, 374275932315465, 71029964373203, 11408242072655, 1451105080124, 121124150538]
  | 19 => [1000000000000000000000000, 351762000000000000000000, 123736504644000000000000, 43525800346582728000000, 15310722581514633566736, 5385730396718750532722, 1894495295810581124927, 666409841224791819324, 234405054839313491230, 82420377698937899411, 28936437498358356048, 10113950313358969985, 3499294904045995455, 1187867302809439000, 391096446702356700, 123281718733130107, 36715959470428873, 10198372175079669, 2608486587267094, 606192833481720, 126002312850035, 22935565681773, 3535571223166, 432228559464, 34748904201]
  | _ => []
def dpCertFinal49 : ℕ := 498469797639196422447611

def checkStepRow (s : ℕ) : Bool :=
  let prev := dpCert s
  let cur := dpCert (s + 1)
  let pws := powRow (wNum s) (s + 7)
  (List.range (s + 7)).all fun m =>
    decide (dot2 prev (chooseRow m) pws m ≤ cur.getD m 0 * Dscale)

def checkFinal49 : Bool :=
  decide (dot2 (dpCert 19) (chooseRow 49) (powRow (wNum 19) 50) 49 ≤ dpCertFinal49 * Dscale)

lemma checkStepRow_all : (List.range 19).all checkStepRow = true := by decide

lemma checkFinal49_ok : checkFinal49 = true := by decide

lemma dpCertFinal49_lt : dpCertFinal49 * 1000 < 499 * Dscale := by decide

lemma checkStepRow_spec {s m : ℕ} (hs : s < 19) (hm : m < s + 7) :
    (∑ t ∈ Finset.range (m + 1), Nat.choose m t * powHi (wNum s) t * (dpCert s).getD (m - t) 0) ≤
      (dpCert (s + 1)).getD m 0 * Dscale := by
  have hall := List.all_eq_true.mp checkStepRow_all s (List.mem_range.mpr hs)
  have hmok := List.all_eq_true.mp hall m (List.mem_range.mpr hm)
  have hdec := of_decide_eq_true hmok
  rw [dot2_eq_sum (dpCert s) (chooseRow m) (powRow (wNum s) (s + 7)) m
    (chooseRow_length m) (by rw [powRow_length]; omega)] at hdec
  refine le_trans (le_of_eq ?_) hdec
  refine Finset.sum_congr rfl fun t ht => ?_
  have htm : t < m + 1 := Finset.mem_range.mp ht
  have ht' : t < s + 7 := by omega
  rw [chooseRow_getD m t htm, powRow_getD (wNum s) (s + 7) t ht']

lemma checkFinal49_spec :
    (∑ t ∈ Finset.range 50, Nat.choose 49 t * powHi (wNum 19) t * (dpCert 19).getD (49 - t) 0) ≤
      dpCertFinal49 * Dscale := by
  have hdec := of_decide_eq_true checkFinal49_ok
  rw [dot2_eq_sum (dpCert 19) (chooseRow 49) (powRow (wNum 19) 50) 49
    (chooseRow_length 49) (by rw [powRow_length])] at hdec
  refine le_trans (le_of_eq ?_) hdec
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t < 50 := Finset.mem_range.mp ht
  rw [chooseRow_getD 49 t ht', powRow_getD (wNum 19) 50 t ht']

lemma dpSum_le_dpCert (s : ℕ) (hs : s ≤ 19) :
    ∀ m : ℕ, dpSum s m ≤ ((dpCert s).getD m 0 : ℚ) / (Dscale : ℚ) := by
  have hD : (0 : ℚ) < (Dscale : ℚ) := by unfold Dscale; norm_num
  induction s with
  | zero =>
    intro m
    cases m with
    | zero =>
      rw [dpSum_zero_zero]
      change (1 : ℚ) ≤ (Dscale : ℚ) / (Dscale : ℚ)
      rw [div_self hD.ne']
    | succ k =>
      rw [dpSum_zero_succ]; positivity
  | succ s ih =>
    have hs19 : s < 19 := by omega
    have hs20 : s < 20 := by omega
    have hih := ih (by omega)
    intro m
    rw [dpSum_succ hs20 m]
    by_cases hm : s + 6 < m
    · rw [ite_eq_left ⟨hs19, hm⟩]; positivity
    · rw [ite_eq_right (fun h => hm h.2)]
      have hmlt : m < s + 7 := by omega
      let tot := ∑ t ∈ Finset.range (m + 1),
        Nat.choose m t * powHi (wNum s) t * (dpCert s).getD (m - t) 0
      have htot_eq : (tot : ℚ) = ∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℚ) * (powHi (wNum s) t : ℚ) * ((dpCert s).getD (m - t) 0 : ℚ) := by
        dsimp [tot]; push_cast; rfl
      have hsum : (∑ t ∈ Finset.range (m + 1),
          (Nat.choose m t : ℚ) * (wQ ⟨s, hs20⟩) ^ t * dpSum s (m - t)) ≤
          (tot : ℚ) / ((Dscale : ℚ) * (Dscale : ℚ)) := by
        rw [htot_eq, Finset.sum_div]
        refine Finset.sum_le_sum fun t _ => ?_
        have hdp_nn : 0 ≤ dpSum s (m - t) :=
          Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun _ _ => wQ_nonneg _
        have h1 : (wQ ⟨s, hs20⟩) ^ t * dpSum s (m - t) ≤
            ((powHi (wNum s) t : ℚ) / (Dscale : ℚ)) * (((dpCert s).getD (m - t) 0 : ℚ) / (Dscale : ℚ)) :=
          mul_le_mul (wQ_pow_le_powHi ⟨s, hs20⟩ t) (hih (m - t)) hdp_nn (by positivity)
        calc (Nat.choose m t : ℚ) * (wQ ⟨s, hs20⟩) ^ t * dpSum s (m - t)
            = (Nat.choose m t : ℚ) * ((wQ ⟨s, hs20⟩) ^ t * dpSum s (m - t)) := by ring
          _ ≤ (Nat.choose m t : ℚ) *
                (((powHi (wNum s) t : ℚ) / (Dscale : ℚ)) * (((dpCert s).getD (m - t) 0 : ℚ) / (Dscale : ℚ))) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
          _ = (Nat.choose m t : ℚ) * (powHi (wNum s) t : ℚ) * ((dpCert s).getD (m - t) 0 : ℚ) /
                ((Dscale : ℚ) * (Dscale : ℚ)) := by ring
      have hcert : (tot : ℚ) ≤ (((dpCert (s + 1)).getD m 0 : ℕ) : ℚ) * (Dscale : ℚ) := by
        exact_mod_cast checkStepRow_spec hs19 hmlt
      calc (∑ t ∈ Finset.range (m + 1),
              (Nat.choose m t : ℚ) * (wQ ⟨s, hs20⟩) ^ t * dpSum s (m - t))
          ≤ (tot : ℚ) / ((Dscale : ℚ) * (Dscale : ℚ)) := hsum
        _ ≤ (((dpCert (s + 1)).getD m 0 : ℚ) * (Dscale : ℚ)) / ((Dscale : ℚ) * (Dscale : ℚ)) :=
            div_le_div_of_nonneg_right hcert (by positivity)
        _ = ((dpCert (s + 1)).getD m 0 : ℚ) / (Dscale : ℚ) := by
            rw [mul_div_mul_right _ _ hD.ne']

theorem bad25Q_49_lt : bad25Q 49 < 499 / 1000 := by
  have hD : (0 : ℚ) < (Dscale : ℚ) := by unfold Dscale; norm_num
  have h1 : dpSum 20 49 ≤ (dpCertFinal49 : ℚ) / (Dscale : ℚ) := by
    rw [dpSum_succ (by decide : 19 < 20) 49, ite_eq_right (by decide : ¬ (19 < 19 ∧ 19 + 6 < 49))]
    let tot := ∑ t ∈ Finset.range 50,
      Nat.choose 49 t * powHi (wNum 19) t * (dpCert 19).getD (49 - t) 0
    have htot_eq : (tot : ℚ) = ∑ t ∈ Finset.range 50,
        (Nat.choose 49 t : ℚ) * (powHi (wNum 19) t : ℚ) * ((dpCert 19).getD (49 - t) 0 : ℚ) := by
      dsimp [tot]; push_cast; rfl
    have hsum : (∑ t ∈ Finset.range 50,
        (Nat.choose 49 t : ℚ) * (wQ ⟨19, by decide⟩) ^ t * dpSum 19 (49 - t)) ≤
        (tot : ℚ) / ((Dscale : ℚ) * (Dscale : ℚ)) := by
      rw [htot_eq, Finset.sum_div]
      refine Finset.sum_le_sum fun t _ => ?_
      have hdp_nn : 0 ≤ dpSum 19 (49 - t) :=
        Finset.sum_nonneg fun c _ => Finset.prod_nonneg fun _ _ => wQ_nonneg _
      have h1' : (wQ ⟨19, by decide⟩) ^ t * dpSum 19 (49 - t) ≤
          ((powHi (wNum 19) t : ℚ) / (Dscale : ℚ)) * (((dpCert 19).getD (49 - t) 0 : ℚ) / (Dscale : ℚ)) :=
        mul_le_mul (wQ_pow_le_powHi ⟨19, by decide⟩ t) (dpSum_le_dpCert 19 le_rfl (49 - t)) hdp_nn (by positivity)
      calc (Nat.choose 49 t : ℚ) * (wQ ⟨19, by decide⟩) ^ t * dpSum 19 (49 - t)
          = (Nat.choose 49 t : ℚ) * ((wQ ⟨19, by decide⟩) ^ t * dpSum 19 (49 - t)) := by ring
        _ ≤ (Nat.choose 49 t : ℚ) *
              (((powHi (wNum 19) t : ℚ) / (Dscale : ℚ)) * (((dpCert 19).getD (49 - t) 0 : ℚ) / (Dscale : ℚ))) :=
            mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
        _ = (Nat.choose 49 t : ℚ) * (powHi (wNum 19) t : ℚ) * ((dpCert 19).getD (49 - t) 0 : ℚ) /
              ((Dscale : ℚ) * (Dscale : ℚ)) := by ring
    have hcert : (tot : ℚ) ≤ (dpCertFinal49 : ℚ) * (Dscale : ℚ) := by
      exact_mod_cast checkFinal49_spec
    calc (∑ t ∈ Finset.range 50,
            (Nat.choose 49 t : ℚ) * (wQ ⟨19, by decide⟩) ^ t * dpSum 19 (49 - t))
        ≤ (tot : ℚ) / ((Dscale : ℚ) * (Dscale : ℚ)) := hsum
      _ ≤ ((dpCertFinal49 : ℚ) * (Dscale : ℚ)) / ((Dscale : ℚ) * (Dscale : ℚ)) :=
          div_le_div_of_nonneg_right hcert (by positivity)
      _ = (dpCertFinal49 : ℚ) / (Dscale : ℚ) := by rw [mul_div_mul_right _ _ hD.ne']
  rw [dpSum_20] at h1
  have h2 : (dpCertFinal49 : ℚ) * 1000 < 499 * (Dscale : ℚ) := by
    exact_mod_cast dpCertFinal49_lt
  have h3 : (dpCertFinal49 : ℚ) / (Dscale : ℚ) < 499 / 1000 := by
    rw [div_lt_div_iff₀ hD (by norm_num : (0 : ℚ) < 1000)]
    linarith
  exact h1.trans_lt h3

theorem beta25Q_49_gt : (501 / 1000 : ℚ) < beta25Q 49 := by
  have hsum := beta25Q_add_bad25Q 49
  have hbad := bad25Q_49_lt
  linarith

theorem beta25_49_gt : (501 / 1000 : ℝ) < beta25 49 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr beta25Q_49_gt
  simpa [beta25] using h

theorem beta25_ge_of_ge_50 {j : ℕ} (hj : 50 ≤ j) : (501 / 1000 : ℝ) < beta25 (j - 1) :=
  beta25_49_gt.trans_le (beta25_mono (by omega))

end KcOmegaHalfJ50.Beta25
