import Mathlib
import Conjectures.Erdos.P1101.Core
import Conjectures.Erdos.P1101.PrimeSlots
import Conjectures.Erdos.P1101.SlotAvoidBounds

namespace Conjectures.Erdos.P1101

open Filter
open scoped Topology Classical

abbrev SlotElem (i : ℕ) := {p : ℕ // p ∈ slotPool i}

abbrev SlotSeq := (i : ℕ) → SlotElem i

def seqVal (u : SlotSeq) (i : ℕ) : ℕ := (u i).val

private theorem chosen (u : SlotSeq) (i : ℕ) : seqVal u i ∈ slotPool i := (u i).property

private theorem start_gt (u : SlotSeq) : 1 < seqVal u 0 := slotChoice_one_lt_zero (chosen u)

private theorem growing (u : SlotSeq) : StrictMono (seqVal u) := slotChoice_strictMono (chosen u)

private theorem val_pos (u : SlotSeq) (i : ℕ) : 0 < seqVal u i :=
  (mem_slotPool_prime (chosen u i)).pos

private theorem inv_le (u : SlotSeq) (i : ℕ) :
    (1 : ℝ) / seqVal u i ≤ 1 / (slotBase i : ℝ) :=
  one_div_le_one_div_of_le (by unfold slotBase; positivity)
    (by exact_mod_cast (mem_slotPool_bounds (chosen u i)).1)

private theorem inv_le_one (u : SlotSeq) (i : ℕ) : (1 : ℝ) / seqVal u i ≤ 1 := by
  have hi : (1 : ℝ) ≤ seqVal u i := by exact_mod_cast val_pos u i
  exact div_le_self (by norm_num) hi

private noncomputable def preD (u : SlotSeq) (s : ℕ) : ℝ :=
  ∏ i ∈ Finset.range s, (1 - (1 : ℝ) / seqVal u i)

private theorem preD_half (u : SlotSeq) (s : ℕ) : 1 / 2 ≤ preD u s := by
  have hsum : ∑ i ∈ Finset.range s, (1 : ℝ) / seqVal u i < 1 / 2 := by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => inv_le u i) ?_
    exact lt_of_le_of_lt (summable_inv_slotBase.sum_le_tsum _ (fun _ _ => by positivity))
      tsum_inv_slotBase_lt_half
  refine le_trans ?_ (one_sub_sum_le_prod_sub (Finset.range s)
    (fun i => (1 : ℝ) / seqVal u i) (fun _ _ => by positivity) (fun i _ => inv_le_one u i))
  linarith

private theorem preD_pos (u : SlotSeq) (s : ℕ) : 0 < preD u s :=
  lt_of_lt_of_le (by norm_num) (preD_half u s)

private theorem preD_anti (u : SlotSeq) : Antitone (preD u) := by
  apply antitone_nat_of_succ_le
  intro s
  have h : 0 < preD u s := preD_pos u s
  unfold preD at h ⊢
  rw [Finset.prod_range_succ]
  exact mul_le_of_le_one_right h.le (sub_le_self _ (by positivity))

private theorem preD_one (u : SlotSeq) (s : ℕ) : preD u s ≤ 1 := by
  exact (preD_anti u (Nat.zero_le s)).trans (by simp [preD])

private theorem preD_limit (u : SlotSeq) : Tendsto (preD u) atTop (𝓝 (densityProd (seqVal u))) :=
  (multipliable_density (start_gt u) (growing u) (slotChoice_summable (chosen u))).hasProd.tendsto_prod_nat

private theorem density_half (u : SlotSeq) : 1 / 2 ≤ densityProd (seqVal u) :=
  ge_of_tendsto (preD_limit u) (Eventually.of_forall (preD_half u))

private theorem density_le (u : SlotSeq) (s : ℕ) : densityProd (seqVal u) ≤ preD u s :=
  le_of_tendsto (preD_limit u) ((eventually_ge_atTop s).mono fun _ h => preD_anti u h)

private noncomputable def rate (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private theorem rate_pos (m : ℕ) : 0 < rate m := by unfold rate; positivity

private theorem rate_one (m : ℕ) : rate m ≤ 1 :=
  div_le_self (by norm_num) (by simp)

private theorem tail_exists (m : ℕ) :
    ∃ s : ℕ, ∑' i : ℕ, (1 : ℝ) / slotBase (i + s) ≤ rate m / 60 := by
  have h := tendsto_sum_nat_add (fun i => (1 : ℝ) / slotBase i)
  exact (h.eventually (ge_mem_nhds (div_pos (rate_pos m) (by norm_num : (0 : ℝ) < 60)))).exists

noncomputable def s_param (m : ℕ) := (tail_exists m).choose

private theorem tail_bound (u : SlotSeq) (m N : ℕ) (hs : s_param m ≤ N) :
    ∑ i ∈ Finset.Ico (s_param m) N, (1 : ℝ) / seqVal u i ≤ rate m / 60 := by
  let s := s_param m
  let weight (i : ℕ) := (1 : ℝ) / slotBase i
  have ht : Summable (fun i => weight (i + s)) := (summable_nat_add_iff s).mpr summable_inv_slotBase
  have he : ∑ i ∈ Finset.Ico s N, weight i = ∑ i ∈ Finset.range (N - s), weight (i + s) := by
    apply add_left_cancel (a := ∑ i ∈ Finset.range s, weight i)
    rw [Finset.sum_range_add_sum_Ico weight hs]
    simp_rw [show ∀ i, i + s = s + i from fun i => Nat.add_comm i s]
    rw [← Finset.sum_range_add, Nat.add_sub_of_le hs]
  refine le_trans (Finset.sum_le_sum fun i _ => inv_le u i) ?_
  change ∑ i ∈ Finset.Ico s N, weight i ≤ _
  rw [he]
  exact (ht.sum_le_tsum _ (fun _ _ => by unfold weight; positivity)).trans (tail_exists m).choose_spec

private theorem density_ratio (u : SlotSeq) (m : ℕ) :
    1 - rate m / 60 ≤ densityProd (seqVal u) / preD u (s_param m) := by
  rw [le_div_iff₀ (preD_pos u _), mul_comm]
  refine ge_of_tendsto (preD_limit u) ?_
  filter_upwards [eventually_ge_atTop (s_param m)] with N hN
  have hp := one_sub_sum_le_prod_sub (Finset.Ico (s_param m) N)
    (fun i => (1 : ℝ) / seqVal u i) (fun _ _ => by positivity) (fun i _ => inv_le_one u i)
  have hl := (sub_le_sub_left (tail_bound u m N hN) 1).trans hp
  have hmul := mul_le_mul_of_nonneg_left hl (preD_pos u (s_param m)).le
  unfold preD at hmul ⊢
  rw [Finset.prod_range_mul_prod_Ico _ hN] at hmul
  exact hmul

private noncomputable def quota (m t : ℕ) := t + t / (4 * (m + 1)) + 1

private noncomputable def price (t R : ℕ) : ℝ :=
  (Jstop t : ℝ) ^ R * (2 * (Hexp t : ℝ) ^ 2) ^ R /
    (∏ i ∈ Finset.range R, (slotBase i : ℝ))

private noncomputable def prefixCap (m : ℕ) := ∏ i ∈ Finset.range (s_param m), slotUpper i

private structure Ready (m t : ℕ) : Prop where
  index : m + 3 ≤ t
  four : 4 ≤ t
  cut : s_param m ≤ Nsplit t
  small : (Nsplit t : ℝ) ≤ rate m * t / 10
  period : 1 + (prefixCap m : ℝ) ≤ rate m * t / 10
  stop : Nsplit t ≤ Jstop t
  large : 3 * t < Xcap t
  decay : (Xcap t : ℝ) * price t (quota m t) ≤ (1 / 2 : ℝ) ^ t

private theorem quota_le (m t : ℕ) (ht : 4 ≤ t) : quota m t ≤ 2 * t := by
  have hdiv := Nat.mul_div_le t (4 * (m + 1))
  have hle := Nat.mul_le_mul_right (t / (4 * (m + 1))) (show 4 ≤ 4 * (m + 1) by omega)
  unfold quota
  omega

private theorem split_le_stop (t : ℕ) : Nsplit t ≤ Jstop t := by
  have hsum : ∑ _i ∈ Finset.range (t + 1), 1 ≤ ∑ i ∈ Finset.range (t + 1), (slotLevel i + 1) :=
    Finset.sum_le_sum fun _ _ => Nat.succ_pos _
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hsum
  have hle : t ≤ Hexp t := by unfold Hexp; omega
  exact (Nat.sqrt_le_self t).trans (hle.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))

private theorem cap_large (t : ℕ) (ht : 4 ≤ t) : 3 * t < Xcap t := by
  have hb := three_mul_t_lt_slotBase_of_Nsplit_le t t (by omega) (Nat.sqrt_le_self t)
  have hp : 0 < ∏ i ∈ Finset.range t, slotUpper i :=
    Finset.prod_pos fun _ _ => by unfold slotUpper slotBase; positivity
  unfold Xcap
  rw [Finset.prod_range_succ]
  exact hb.trans_le ((show slotBase t ≤ slotUpper t by unfold slotUpper; omega).trans
    (Nat.le_mul_of_pos_left _ hp))

private theorem ready_exists (m : ℕ) : ∃ T : ℕ, ∀ t ≥ T, Ready m t := by
  obtain ⟨T, hT, h4, hd⟩ := exists_threshold_two_pow_neg m
  obtain ⟨B, hB⟩ := exists_nat_gt (10 / rate m)
  let A := s_param m + prefixCap m + 1 + B
  refine ⟨max T (A * A), fun t ht => ?_⟩
  obtain ⟨htT, htA⟩ := max_le_iff.mp ht
  have hA : A ≤ Nsplit t := Nat.le_sqrt.mpr htA
  have ht4 := h4.trans htT
  have small : (Nsplit t : ℝ) ≤ rate m * t / 10 := by
    have hB' : (B : ℝ) ≤ Nsplit t := by exact_mod_cast (show B ≤ Nsplit t by unfold A at hA; omega)
    have hk := (div_lt_iff₀ (rate_pos m)).mp (hB.trans_le hB')
    have hs : (Nsplit t : ℝ) * Nsplit t ≤ t := by exact_mod_cast Nat.sqrt_le t
    linarith only [mul_le_mul_of_nonneg_left hs (rate_pos m).le,
      mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (Nsplit t) : (0 : ℝ) ≤ _)]
  refine ⟨hT.trans htT, ht4, ?_, small, le_trans ?_ small, split_le_stop t, cap_large t ht4,
    hd t htT _ le_rfl (quota_le m t ht4)⟩
  · unfold A at hA; omega
  · exact_mod_cast (show 1 + prefixCap m ≤ Nsplit t by unfold A at hA; omega)

noncomputable def T_param (m : ℕ) := (ready_exists m).choose

private theorem ready {m t : ℕ} (ht : T_param m ≤ t) : Ready m t :=
  (ready_exists m).choose_spec t ht

noncomputable def windowLen (u : SlotSeq) (m t : ℕ) :=
  ⌊(1 + rate m / 2) * t / preD u (s_param m)⌋₊

private theorem window_le (u : SlotSeq) (m t : ℕ) : windowLen u m t ≤ 3 * t := by
  have hr := rate_pos m
  have hp := preD_pos u (s_param m)
  have hreal : (windowLen u m t : ℝ) ≤ 3 * (t : ℝ) := by
    unfold windowLen
    refine (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hp).mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right (rate_one m) (Nat.cast_nonneg t),
      mul_le_mul_of_nonneg_right (preD_half u (s_param m)) (Nat.cast_nonneg t)]
  exact_mod_cast hreal

private noncomputable def leftIn (u : SlotSeq) (y L s : ℕ) :=
  (Finset.Ioc y (y + L)).filter fun z => ∀ i < s, ¬ seqVal u i ∣ z

noncomputable def prefixSurvivors (u : SlotSeq) (m t y : ℕ) :=
  leftIn u y (windowLen u m t) (Nsplit t)

private theorem multiples_le (y L p : ℕ) (hp : 0 < p) :
    (((Finset.Ioc y (y + L)).filter (fun z => p ∣ z)).card : ℝ) ≤ (L : ℝ) / p + 1 := by
  have hnat : ((Finset.Ioc y (y + L)).filter (fun z => p ∣ z)).card * p ≤ L + p := by
    let S := (Finset.Ioc y (y + L)).filter fun z => p ∣ z
    by_cases he : S.Nonempty
    · have hlo := Finset.mem_Ioc.mp (Finset.mem_filter.mp (S.min'_mem he)).1
      have hhi := Finset.mem_Ioc.mp (Finset.mem_filter.mp (S.max'_mem he)).1
      have hdiv : ∀ z ∈ S, z / p * p = z := fun z hz => Nat.div_mul_cancel (Finset.mem_filter.mp hz).2
      have hcard : S.card ≤ (Finset.Icc (S.min' he / p) (S.max' he / p)).card := by
        apply Finset.card_le_card_of_injOn (fun z => z / p)
        · intro z hz
          exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (S.min'_le _ hz), Nat.div_le_div_right (S.le_max' _ hz)⟩
        · intro a ha b hb hab
          exact (hdiv a ha).symm.trans ((congrArg (fun k => k * p) hab).trans (hdiv b hb))
      rw [Nat.card_Icc] at hcard
      have hc' := Nat.mul_le_mul_right p (show S.card + S.min' he / p ≤ S.max' he / p + 1 by
        have : 0 < S.card := Finset.card_pos.mpr he
        omega)
      rw [Nat.add_mul, Nat.add_mul, one_mul, hdiv _ (S.min'_mem he), hdiv _ (S.max'_mem he)] at hc'
      change S.card * p ≤ _
      omega
    · change S.card * p ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  rw [← sub_le_iff_le_add, le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p), sub_mul, one_mul,
    sub_le_iff_le_add]
  exact_mod_cast hnat

private theorem loss_le (u : SlotSeq) (m t y L : ℕ) (ht : T_param m ≤ t) (hl : L ≤ 3 * t) :
    ((leftIn u y L (s_param m)).card : ℝ) ≤
      (leftIn u y L (Nsplit t)).card + 3 * rate m * t / 20 := by
  let S := Finset.Ico (s_param m) (Nsplit t)
  let hits (i : ℕ) := (Finset.Ioc y (y + L)).filter fun z => seqVal u i ∣ z
  have hsub : leftIn u y L (s_param m) ⊆ leftIn u y L (Nsplit t) ∪ S.biUnion hits := by
    intro z hz
    obtain ⟨hwin, hsmall⟩ := Finset.mem_filter.mp hz
    apply Finset.mem_union.mpr
    by_cases h : ∀ i < Nsplit t, ¬ seqVal u i ∣ z
    · exact Or.inl (Finset.mem_filter.mpr ⟨hwin, h⟩)
    push Not at h
    obtain ⟨i, hi, hd⟩ := h
    exact Or.inr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_Ico.mpr
      ⟨le_of_not_gt fun hlt => hsmall i hlt hd, hi⟩, Finset.mem_filter.mpr ⟨hwin, hd⟩⟩)
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le (s := S) (t := hits)) _))
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ S, (3 * (t : ℝ) * (1 / (seqVal u i : ℝ)) + 1) := by
      refine Finset.sum_le_sum fun i _ => le_trans (multiples_le y L _ (val_pos u i)) ?_
      rw [← mul_div_assoc, mul_one]
      exact add_le_add_left (div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)) _
    _ = 3 * (t : ℝ) * (∑ i ∈ S, (1 : ℝ) / seqVal u i) + S.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ 3 * (t : ℝ) * (rate m / 60) + rate m * t / 10 := by
      have hcard : S.card ≤ Nsplit t := by unfold S; rw [Nat.card_Ico]; omega
      exact add_le_add (mul_le_mul_of_nonneg_left (tail_bound u m _ (ready ht).cut) (by positivity))
        ((Nat.cast_le.mpr hcard).trans (ready ht).small)
    _ = _ := by ring

private theorem initial_count (u : SlotSeq) (m t y : ℕ) (ht : T_param m ≤ t) :
    (1 + rate m / 2) * t - rate m * t / 10 <
      ((leftIn u y (windowLen u m t) (s_param m)).card : ℝ) := by
  let s := s_param m
  have hb : prefixProd (seqVal u) s ≤ prefixCap m :=
    Finset.prod_le_prod fun i _ => (mem_slotPool_bounds (chosen u i)).2.le
  have hper : (1 + (prefixProd (seqVal u) s : ℝ)) * preD u s ≤ rate m * t / 10 := by
    refine (mul_le_of_le_one_right (by positivity) (preD_one u s)).trans ?_
    exact (add_le_add_right (Nat.cast_le.mpr hb) 1).trans (ready ht).period
  have hf : (1 + rate m / 2) * t < ((windowLen u m t : ℝ) + 1) * preD u s :=
    (div_lt_iff₀ (preD_pos u s)).mp (Nat.lt_floor_add_one _)
  have hcount : ((windowLen u m t : ℝ) - prefixProd (seqVal u) s) * preD u s ≤
      ((leftIn u y (windowLen u m t) s).card : ℝ) :=
    interval_prefix_survivors_lower (start_gt u) (growing u) (slotChoice_coprime (chosen u)) s y _
  change _ < ((leftIn u y (windowLen u m t) s).card : ℝ)
  linarith only [hf, hper, hcount]

theorem card_prefixSurvivors_ge (u : SlotSeq) (m t y : ℕ) (ht : T_param m ≤ t) :
    t + t / (4 * (m + 1)) + 1 ≤ (prefixSurvivors u m t y).card := by
  have hq : (↑(t / (4 * (m + 1))) : ℝ) ≤ rate m * t / 4 := by
    have hd : (↑(t / (4 * (m + 1))) : ℝ) * (4 * ((m : ℝ) + 1)) ≤ t := by
      exact_mod_cast Nat.div_mul_le_self t (4 * (m + 1))
    unfold rate
    rw [div_mul_eq_mul_div, one_mul, div_div, mul_comm ((m : ℝ) + 1), le_div_iff₀ (by positivity)]
    exact hd
  apply Nat.succ_le_of_lt
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_add]
  unfold prefixSurvivors
  linarith only [hq, initial_count u m t y ht, loss_le u m t y _ ht (window_le u m t)]

def GoodPair (m t : ℕ) : Set SlotSeq :=
  {u | ∀ y : ℕ, 1 ≤ y → y < Xcap t → ∃ z ∈ Finset.Ioc y (y + windowLen u m t),
    ∀ i < Jstop t, ¬ seqVal u i ∣ z}

private noncomputable def extend {K : ℕ} (v : FinChoices K) : SlotSeq := fun i =>
  if h : i < K then v ⟨i, h⟩ else ⟨(slotPool_nonempty i).choose, (slotPool_nonempty i).choose_spec⟩

private theorem extend_apply {K : ℕ} (v : FinChoices K) (i : ℕ) (hi : i < K) :
    extend v i = v ⟨i, hi⟩ := by simp [extend, hi]

private def front (N : ℕ) (u : SlotSeq) : FinChoices N := fun i => u i.val

private theorem front_agree (N : ℕ) (u : SlotSeq) (i : ℕ) (hi : i < N) :
    extend (front N u) i = u i := extend_apply _ _ hi

private theorem len_agree {m t : ℕ} (ht : T_param m ≤ t) {u v : SlotSeq}
    (he : ∀ i < Nsplit t, u i = v i) : windowLen u m t = windowLen v m t := by
  have hd : preD u (s_param m) = preD v (s_param m) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    exact congrArg (fun a : SlotElem i => (1 : ℝ) - 1 / (a.val : ℝ))
      (he i ((Finset.mem_range.mp hi).trans_le (ready ht).cut))
  unfold windowLen
  rw [hd]

private theorem pair_transfer {m t : ℕ} (ht : T_param m ≤ t) {u v : SlotSeq}
    (he : ∀ i < Jstop t, u i = v i) (hu : u ∈ GoodPair m t) : v ∈ GoodPair m t := by
  intro y hy hyx
  obtain ⟨z, hz, hs⟩ := hu y hy hyx
  rw [len_agree ht (u := u) (v := v) (fun i hi => he i (hi.trans_le (ready ht).stop))] at hz
  refine ⟨z, hz, fun i hi => ?_⟩
  unfold seqVal
  rw [← he i hi]
  exact hs i hi

theorem isClosed_goodPair (m t : ℕ) (ht : T_param m ≤ t) : IsClosed (GoodPair m t) := by
  let B : Set (FinChoices (Jstop t)) := {v | extend v ∈ GoodPair m t}
  have he : GoodPair m t = front (Jstop t) ⁻¹' B := by
    ext u
    let v := extend (front (Jstop t) u)
    change u ∈ GoodPair m t ↔ v ∈ GoodPair m t
    have hagree : ∀ i < Jstop t, v i = u i := front_agree (Jstop t) u
    exact ⟨pair_transfer ht (u := u) (v := v) (fun i hi => (hagree i hi).symm),
      pair_transfer ht (u := v) (v := u) hagree⟩
  rw [he]
  exact (isClosed_discrete B).preimage (continuous_pi fun i => continuous_apply i.val)

noncomputable def BadFin (K m t : ℕ) : Finset (FinChoices K) :=
  Finset.univ.filter fun v => extend v ∉ GoodPair m t

private abbrev Chunk (N J : ℕ) := (k : Fin (J - N)) → SlotElem (N + k.val)

private def chunk (N J : ℕ) (u : SlotSeq) : Chunk N J := fun k => u (N + k.val)

private noncomputable def failures (m t : ℕ) (p : FinChoices (Nsplit t)) (y : ℕ) :
    Finset (Chunk (Nsplit t) (Jstop t)) :=
  Finset.univ.filter (SuffixCovers (Nsplit t) (Jstop t) (prefixSurvivors (extend p) m t y))

private theorem failures_bound (m t : ℕ) (ht : T_param m ≤ t) (p : FinChoices (Nsplit t))
    (y : ℕ) (hy : y < Xcap t) :
    ((failures m t p y).card : ℝ) ≤ price t (quota m t) * Fintype.card (Chunk (Nsplit t) (Jstop t)) := by
  let S := prefixSurvivors (extend p) m t y
  let Z := (S.sort.take (quota m t)).toFinset
  have hsub : Z ⊆ S := by
    intro z hz
    exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have hcard : Z.card = quota m t := by
    have hq : quota m t ≤ S.card := card_prefixSurvivors_ge _ _ _ _ ht
    unfold Z
    rw [List.toFinset_card_of_nodup (S.sort_nodup (· ≤ ·)).take, List.length_take,
      Finset.length_sort, min_eq_left hq]
  have hw (z : ℕ) (hz : z ∈ Z) : y < z ∧ z ≤ y + 3 * t := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp (hsub hz)).1
    exact ⟨hlo, hhi.trans (Nat.add_le_add_left (window_le (extend p) m t) _)⟩
  have hp (z : ℕ) (hz : z ∈ Z) : 0 < z ∧ z < 2 * Xcap t := by
    have := hw z hz
    have := (ready ht).large
    omega
  have hdiam : ∀ a ∈ Z, ∀ b ∈ Z, a ≤ b → b - a ≤ 3 * t := by
    intro a ha b hb _
    have := hw a ha
    have := hw b hb
    omega
  have hbound := suffix_covers_card_bound t (ready ht).four Z hp hdiam
  change ((Finset.univ.filter (SuffixCovers (Nsplit t) (Jstop t) Z)).card : ℝ) ≤
    price t Z.card * (Fintype.card (Chunk (Nsplit t) (Jstop t)) : ℝ) at hbound
  rw [hcard] at hbound
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hbound
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => (Finset.mem_filter.mp hw).2 z (hsub hz)⟩

private noncomputable def badSuffix (m t : ℕ) (p : FinChoices (Nsplit t)) :=
  (Finset.range (Xcap t)).biUnion (failures m t p)

private theorem badSuffix_bound (m t : ℕ) (ht : T_param m ≤ t) (p : FinChoices (Nsplit t)) :
    ((badSuffix m t p).card : ℝ) ≤ (1 / 2 : ℝ) ^ t * Fintype.card (Chunk (Nsplit t) (Jstop t)) := by
  calc
    _ ≤ (↑(∑ y ∈ Finset.range (Xcap t), (failures m t p y).card) : ℝ) :=
      Nat.cast_le.mpr Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ Finset.range (Xcap t), price t (quota m t) *
        (Fintype.card (Chunk (Nsplit t) (Jstop t)) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun y hy => failures_bound m t ht p y (Finset.mem_range.mp hy)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ready ht).decay (by positivity)

private theorem bad_witness (m t : ℕ) (ht : T_param m ≤ t) (u : SlotSeq) (hu : u ∉ GoodPair m t) :
    chunk (Nsplit t) (Jstop t) u ∈ badSuffix m t (front (Nsplit t) u) := by
  change ¬ (∀ y : ℕ, 1 ≤ y → y < Xcap t → ∃ z ∈ Finset.Ioc y (y + windowLen u m t),
    ∀ i < Jstop t, ¬ seqVal u i ∣ z) at hu
  push Not at hu
  obtain ⟨y, _, hy, hall⟩ := hu
  refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_range.mpr hy,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro z hz
  obtain ⟨hw, hpre⟩ := Finset.mem_filter.mp hz
  rw [len_agree ht (front_agree _ u)] at hw
  obtain ⟨i, hi, hd⟩ := hall z hw
  have hn : Nsplit t ≤ i := by
    by_contra! hlt
    apply hpre i hlt
    unfold seqVal
    rw [front_agree _ _ _ hlt]
    exact hd
  refine ⟨⟨i - Nsplit t, by omega⟩, ?_⟩
  change (u (Nsplit t + (i - Nsplit t))).val ∣ z
  rw [Nat.add_sub_of_le hn]
  exact hd

private theorem split_size (N J : ℕ) (h : N ≤ J) :
    Fintype.card (FinChoices J) = Fintype.card (FinChoices N) * Fintype.card (Chunk N J) := by
  let size (i : ℕ) := Fintype.card (SlotElem i)
  unfold FinChoices Chunk
  rw [Fintype.card_pi, Fintype.card_pi, Fintype.card_pi]
  change (∏ i : Fin J, size i.val) = (∏ i : Fin N, size i.val) * ∏ k : Fin (J - N), size (N + k.val)
  rw [Fin.prod_univ_eq_prod_range size, Fin.prod_univ_eq_prod_range size,
    Fin.prod_univ_eq_prod_range (fun i => size (N + i)), ← Finset.prod_range_add, Nat.add_sub_of_le h]

private theorem chunk_eq {N J : ℕ} {u v : SlotSeq} (he : chunk N J u = chunk N J v)
    (i : ℕ) (hn : N ≤ i) (hi : i < J) : u i = v i := by
  have hh : u (N + (i - N)) = v (N + (i - N)) := congrFun he ⟨i - N, by omega⟩
  rwa [Nat.add_sub_of_le hn] at hh

private noncomputable def splitView (N J K : ℕ) (v : FinChoices K) : FinChoices N × Chunk N J × Chunk J K :=
  (front N (extend v), chunk N J (extend v), chunk J K (extend v))

private theorem split_inj (N J K : ℕ) : Function.Injective (splitView N J K) := by
  intro v w he
  have ha : front N (extend v) = front N (extend w) := congrArg Prod.fst he
  have hb : chunk N J (extend v) = chunk N J (extend w) := congrArg (fun a => a.2.1) he
  have hc : chunk J K (extend v) = chunk J K (extend w) := congrArg (fun a => a.2.2) he
  funext i
  have hi : extend v i.val = extend w i.val := by
    by_cases hn : i.val < N
    · exact congrFun ha ⟨i.val, hn⟩
    by_cases hj : i.val < J
    · exact chunk_eq hb _ (le_of_not_gt hn) hj
    exact chunk_eq hc _ (le_of_not_gt hj) i.isLt
  simpa only [extend_apply _ _ i.isLt] using hi

theorem bad_fraction_goodPair_le (K m t : ℕ) (ht : T_param m ≤ t) (hk : Jstop t ≤ K) :
    ((BadFin K m t).card : ℝ) ≤ (1 / 2 : ℝ) ^ t * Fintype.card (FinChoices K) := by
  let N := Nsplit t
  let J := Jstop t
  let piece (p : FinChoices N) := ({p} : Finset (FinChoices N)) ×ˢ
    (badSuffix m t p ×ˢ (Finset.univ : Finset (Chunk J K)))
  have hc : (BadFin K m t).card ≤ ∑ p : FinChoices N, (piece p).card := by
    refine le_trans (Finset.card_le_card_of_injOn (splitView N J K) ?_ (split_inj N J K).injOn)
      Finset.card_biUnion_le
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨front N (extend v), Finset.mem_univ _,
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_product.mpr
        ⟨bad_witness m t ht _ (Finset.mem_filter.mp hv).2, Finset.mem_univ _⟩⟩⟩
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _p : FinChoices N, (1 / 2 : ℝ) ^ t * Fintype.card (Chunk N J) * Fintype.card (Chunk J K) := by
      refine Finset.sum_le_sum fun p _ => ?_
      unfold piece
      rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
        Finset.card_univ, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (badSuffix_bound m t ht p) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, split_size J K hk,
        split_size N J (ready ht).stop, Nat.cast_mul, Nat.cast_mul]
      ring

private theorem geometric_rectangle (n : ℕ) :
    ∑ p ∈ Finset.range n ×ˢ Finset.range n, (1 / 2 : ℝ) ^ (p.1 + 3 + p.2) ≤ 1 / 2 := by
  let r : ℝ := 1 / 2
  have h0 : 0 ≤ r := by norm_num [r]
  have h1 : r < 1 := by norm_num [r]
  have hg : ∑ i ∈ Finset.range n, r ^ i ≤ 2 := by
    refine ((summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _ => by positivity)).trans ?_
    rw [tsum_geometric_of_lt_one h0 h1]
    norm_num [r]
  rw [Finset.sum_product]
  change ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, r ^ (i + 3 + j) ≤ 1 / 2
  simp_rw [pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
  calc
    _ ≤ 2 * r ^ 3 * 2 := by gcongr
    _ = _ := by norm_num [r]

private theorem total_weight (F : Finset (ℕ × ℕ)) (hf : ∀ p ∈ F, T_param p.1 ≤ p.2) :
    ∑ p ∈ F, (1 / 2 : ℝ) ^ p.2 ≤ 1 / 2 := by
  let shift (p : ℕ × ℕ) := (p.1, p.2 - (p.1 + 3))
  let n := F.sup Prod.snd + 1
  have hs (p : ℕ × ℕ) (hp : p ∈ F) : (shift p).1 + 3 + (shift p).2 = p.2 :=
    Nat.add_sub_of_le (ready (hf p hp)).index
  have hinj : Set.InjOn shift F := by
    intro p hp q hq he
    have heq : (shift p).1 = (shift q).1 := congrArg Prod.fst he
    exact Prod.ext heq ((hs p hp).symm.trans (by rw [he, hs q hq]))
  have hsub : F.image shift ⊆ Finset.range n ×ˢ Finset.range n := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqn : q.2 ≤ F.sup Prod.snd := Finset.le_sup (f := Prod.snd) hq
    have hq3 := (ready (hf q hq)).index
    simp only [shift, n, Finset.mem_product, Finset.mem_range]
    omega
  refine le_trans ?_ (geometric_rectangle n)
  calc
    _ = ∑ p ∈ F.image shift, (1 / 2 : ℝ) ^ (p.1 + 3 + p.2) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun p hp => by rw [hs p hp]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

private theorem finite_good (F : Finset (ℕ × ℕ)) (hf : ∀ p ∈ F, T_param p.1 ≤ p.2) :
    ∃ u : SlotSeq, ∀ p ∈ F, u ∈ GoodPair p.1 p.2 := by
  let K := F.sup (fun p => Jstop p.2)
  let bad (p : ℕ × ℕ) := BadFin K p.1 p.2
  let cnt : ℝ := Fintype.card (FinChoices K)
  have hpos : 0 < cnt := by
    let _ := finChoices_nonempty K
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hlt : ((F.biUnion bad).card : ℝ) < cnt := by
    calc
      _ ≤ (↑(∑ p ∈ F, (bad p).card) : ℝ) := Nat.cast_le.mpr Finset.card_biUnion_le
      _ ≤ ∑ p ∈ F, (1 / 2 : ℝ) ^ p.2 * cnt := by
        rw [Nat.cast_sum]
        exact Finset.sum_le_sum fun p hp => bad_fraction_goodPair_le K p.1 p.2 (hf p hp)
          (Finset.le_sup (f := fun q => Jstop q.2) hp)
      _ ≤ 1 / 2 * cnt := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (total_weight F hf) hpos.le
      _ < cnt := by linarith
  have hnot : ¬ (Finset.univ : Finset (FinChoices K)) ⊆ F.biUnion bad := by
    intro h
    have hc := Finset.card_le_card h
    rw [Finset.card_univ] at hc
    exact hlt.not_ge (Nat.cast_le.mpr hc)
  obtain ⟨v, _, hv⟩ := Finset.not_subset.mp hnot
  refine ⟨extend v, fun p hp => ?_⟩
  by_contra hbad
  exact hv (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)

private theorem all_good : ∃ u : SlotSeq, ∀ m t, T_param m ≤ t → u ∈ GoodPair m t := by
  let valid (F : Finset (ℕ × ℕ)) := F.filter (fun p => T_param p.1 ≤ p.2)
  let family (F : Finset (ℕ × ℕ)) : Set SlotSeq := ⋂ p ∈ valid F, GoodPair p.1 p.2
  have hm : Antitone family := by
    intro F G hFG u hu
    simp only [family, Set.mem_iInter] at hu ⊢
    exact fun p hp => hu p (Finset.filter_subset_filter _ hFG hp)
  have hd : Directed (· ⊇ ·) family := fun F G =>
    ⟨F ∪ G, hm Finset.subset_union_left, hm Finset.subset_union_right⟩
  have hn (F : Finset (ℕ × ℕ)) : (family F).Nonempty := by
    obtain ⟨u, hu⟩ := finite_good (valid F) (fun _ hp => (Finset.mem_filter.mp hp).2)
    exact ⟨u, Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr (hu p)⟩
  have hc (F : Finset (ℕ × ℕ)) : IsClosed (family F) :=
    isClosed_iInter fun p => isClosed_iInter fun hp =>
      isClosed_goodPair p.1 p.2 (Finset.mem_filter.mp hp).2
  have : ∀ i, CompactSpace (SlotElem i) := fun _ => inferInstance
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    family hd hn (fun F => (hc F).isCompact) hc
  refine ⟨u, fun m t ht => ?_⟩
  have hu' := Set.mem_iInter.mp hu {(m, t)}
  exact Set.mem_iInter.mp (Set.mem_iInter.mp hu' (m, t))
    (Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, ht⟩)

private theorem length_lt (u : SlotSeq) (m t : ℕ) (ht : T_param m ≤ t) (ε : ℝ)
    (he : rate m < ε) :
    (windowLen u m t : ℝ) < (1 + ε) * t * (densityProd (seqVal u))⁻¹ := by
  have hd : 0 < densityProd (seqVal u) := lt_of_lt_of_le (by norm_num) (density_half u)
  have hp := preD_pos u (s_param m)
  have hr := rate_pos m
  have ht4 := (ready ht).four
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hmul : (1 + rate m / 2) * (t : ℝ) < (1 + ε) * t :=
    mul_lt_mul_of_pos_right (by linarith) htpos
  unfold windowLen
  rw [← div_eq_mul_inv]
  exact lt_of_le_of_lt (Nat.floor_le (by positivity))
    (lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity) hd (density_le u _))
      (div_lt_div_of_pos_right hmul hd))

private theorem good_of_pairs (u : SlotSeq) (hu : ∀ m t, T_param m ≤ t → u ∈ GoodPair m t) :
    GoodSeq (seqVal u) := by
  refine good_of_uncovered_windows (start_gt u) (growing u) (slotChoice_coprime (chosen u))
    (slotChoice_summable (chosen u)) ?_
  intro ε he
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hr : rate m < ε := by
    unfold rate
    rw [div_lt_iff₀ (by positivity)]
    linarith only [he, (div_lt_iff₀ he).mp hm]
  refine ⟨T_param m, windowLen u m, fun t ht => length_lt u m t ht ε hr, ?_⟩
  intro t ht y hy hyx
  have hcap : y < Xcap t := hyx.trans_le (slotChoice_prod_le_Xcap (chosen u) t)
  obtain ⟨z, hz, havoid⟩ := hu m t ht y hy hcap
  obtain ⟨hzy, hzl⟩ := Finset.mem_Ioc.mp hz
  refine ⟨z - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro i
  rw [Nat.add_sub_of_le hzy.le]
  rcases lt_or_ge i (Jstop t) with hi | hi
  · exact havoid i hi
  · have hbig := (two_mul_Xcap_lt_slotBase_of_Jstop_le t i hi).trans_le
      (mem_slotPool_bounds (chosen u i)).1
    have hlarge := (ready ht).large
    have hw := window_le u m t
    exact fun hd => (show z < seqVal u i by omega).not_ge (Nat.le_of_dvd (by omega) hd)

theorem part2_exists_subexp_good : ∃ u : ℕ → ℕ, GoodSeq u ∧
    Tendsto (fun n : ℕ => Real.log (u n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := all_good
  exact ⟨seqVal u, good_of_pairs u hu, slotChoice_log_div_tendsto_zero (chosen u)⟩

end Conjectures.Erdos.P1101
