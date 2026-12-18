import Conjectures.Erdos.P124.Part08
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPGSum
open Finset

variable {D : Finset ℕ} {w : epgWeight} {q L C A : ℝ}

noncomputable def epgFactor (A C L q : ℝ) (N : ℕ) :=
  A^4 * C^2 * L^(N+1) * q^2 * (1 - L⁻¹)⁻¹

lemma epg_factor_pos (hw : epgRegular D w A) (hr : epgRates D w q L C)
    (N : ℕ) : 0 < epgFactor A C L q N := by
  have ha := hw.Apos
  have hc := hr.Cpos
  have hl := hr.Lpos
  have hq := hr.qpos
  have hinv := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr.lo)
  unfold epgFactor
  positivity

lemma epg_factor_sum (hr : epgRates D w q L C)
    (N m j : ℕ) :
    ∑ i ∈ Ico (m-N) j, A^2 * epgLoss A C L q m i ≤ epgFactor A C L q N * q^m := by
  have hl := hr.Lpos
  have hq := hr.qpos
  have hinv := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr.lo)
  have hg (n : ℕ) : (∑ i ∈ range n, (L⁻¹)^i) ≤ (1-L⁻¹)⁻¹ := by
    rw [← one_div (1-L⁻¹),le_div_iff₀ hinv,geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  rw [sum_Ico_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (j-(m-N)), (A^4 * C^2 * L^(N+1) * q^2 * q^m) * (L⁻¹)^i := by
      apply sum_le_sum
      intro i _
      unfold epgLoss
      rw [inv_pow,← div_eq_mul_inv,← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := pow_le_pow_right₀ hr.lo.le
        (show m+2+i ≤ N+1+(m-N+i+1) by omega)
      rw [pow_add L,pow_add L (N+1)] at hh
      calc
        _ = (A^4 * C^2 * q^2 * q^m) * (L^(m+2) * L^i) := by rw [mul_pow]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity :
            0 ≤ A^4 * C^2 * q^2 * q^m)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (hg _)
        (by positivity : 0 ≤ A^4 * C^2 * L^(N+1) * q^2 * q^m)).trans_eq
        (by unfold epgFactor; ring)

lemma epg_forward (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgRates D w q L C) {d m N : ℕ}
    (hN : 2 * D.card ≤ 2^N) (hm : 2^m ≤ d) (hm' : d < 2^(m+1))
    (j : ℕ) {t : ℤ} (ht : 2 * (d:ℤ) ≤ t) :
    epgM w (epgCut D j) t ≤
      epgFactor A C L q N * q^m * epgM w (epgCut D j) (t-d) := by
  apply (epg_cross_cover hd hw hm hN j ht).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (epg_factor_sum hr N m j)
    (epg_nonneg hw.nonneg _ _))
  rw [sum_mul]
  exact sum_le_sum fun i hi => epg_mark_global hd hs hw hr hm' (mem_Ico.mp hi).2 t

lemma epg_backward (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgRates D w q L C) {d m N : ℕ}
    (hN : 2 * D.card ≤ 2^N) (hm : 2^m ≤ d) (hm' : d < 2^(m+1))
    (j : ℕ) {t : ℤ} (ht : t + 2 * (d:ℤ) ≤ epWeight (epgCut D j)) :
    epgM w (epgCut D j) t ≤
      A^2 * epgFactor A C L q N * q^m * epgM w (epgCut D j) (t+d) := by
  have h := epg_forward hd hs hw hr hN hm hm' j
    (t:=(epWeight (epgCut D j):ℤ)-t) (by omega)
  have h' := epg_flip hw j ((epWeight (epgCut D j):ℤ)-t-d)
  rw [show (epWeight (epgCut D j):ℤ) - (epWeight (epgCut D j) - t - d) = t + d
      by omega] at h'
  have ha := hw.Apos
  have hp := epg_factor_pos hw hr N
  have hq := hr.qpos
  apply (epg_flip hw j t).trans
  apply (mul_le_mul_of_nonneg_left h ha.le).trans
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ epgFactor A C L q N * q^m))
    ha.le).trans_eq (by ring)

end EPGSum

section EPGHarnack
open Finset

variable {D : Finset ℕ} {w : epgWeight} {q L C A : ℝ}

lemma epg_pos_of_rates (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hr : epgRates D w q L C) {n : ℕ} (hn : 0 < n) :
    0 < epgR w D ∅ n := by
  let i := Nat.log 2 n + 2
  have ha := Nat.pow_log_le_self 2 hn.ne'
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hc : 2*n < 2^i ∧ 2^i ≤ 4*n := by
    unfold i
    rw [pow_succ,pow_succ]
    rw [Nat.succ_eq_add_one,pow_succ] at hb
    omega
  have hci : (2:ℤ)^i = ((2^i:ℕ):ℤ) := by simp
  have hd' := epg_cut_low hd hs i
  have hm := hr.lower i n (by omega) (by omega)
  rw [epg_stable_empty hd (by omega : (n:ℤ) < 2^i)] at hm
  exact pos_of_mul_pos_right ((pow_pos hr.Lpos i).trans_le hm) hr.Cpos.le

lemma epg_ratio_local (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgRates D w q L C) {d N : ℕ}
    (hN : 2 * D.card ≤ 2^N) (hd' : 0 < d) {n : ℕ} (hn : d ≤ n)
    (s : ℤ) (hs' : s.natAbs = d) :
    epgR w D ∅ (n+s) ≤ A^2 * epgFactor A C L q N * q^(Nat.log 2 d) * epgR w D ∅ n := by
  subst d
  let j := n + 3*s.natAbs + 2
  have hj : n + 3*s.natAbs + 2 < 2^j := Nat.lt_two_pow_self
  have hji : (2:ℤ)^j = ((2^j:ℕ):ℤ) := by simp
  have h1 := epg_cut_low hd hs j
  rw [← epg_stable_empty hd (by omega : (n:ℤ)+s < 2^j),
      ← epg_stable_empty hd (by omega : (n:ℤ) < 2^j)]
  have hm := Nat.pow_log_le_self 2 hd'.ne'
  have hm' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.natAbs
  by_cases h : s < 0
  · have hh := epg_backward hd hs hw hr hN hm hm' j (t:=n+s) (by omega)
    rw [show (n:ℤ) + s + s.natAbs = n by omega] at hh
    exact hh
  · have hh := epg_forward hd hs hw hr hN hm hm' j (t:=n+s) (by omega)
    rw [show (n:ℤ) + s - s.natAbs = n by omega] at hh
    apply hh.trans
    have hp := epg_factor_pos hw hr N
    have hq := hr.qpos
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hp.le (one_le_pow₀ hw.one))
        (by positivity)) (epg_nonneg hw.nonneg _ _)

def epgHarnack (D : Finset ℕ) (w : epgWeight) :=
  ∀ q : ℝ, 1 < q → ∃ B : ℝ, 1 ≤ B ∧ ∀ (m n : ℕ) (s : ℤ), s.natAbs < 2^m →
    s.natAbs ≤ n → epgR w D ∅ (n+s) ≤ B * q^m * epgR w D ∅ n

theorem epg_harnack (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgMatching D w) : epgHarnack D w := by
  intro q hq
  obtain ⟨L,C,h⟩ := hr q hq
  let N := 2 * D.card
  let B := max 1 (A^2 * epgFactor A C L q N)
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro m n s hm hn
  have hp := epg_nonneg hw.nonneg (epCoins D 0 ((n:ℤ).toNat+1) \ ∅) (n:ℤ)
  change 0 ≤ epgR w D ∅ n at hp
  by_cases h0 : s = 0
  · rw [h0,add_zero]
    exact le_mul_of_one_le_left hp (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hq.le))
  · have ha : 0 < s.natAbs := by omega
    apply (epg_ratio_local hd hs hw h (show 2 * D.card ≤ 2^N from Nat.lt_two_pow_self.le)
      ha hn s rfl).trans
    have hq₀ := zero_lt_one.trans hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
      (pow_le_pow_right₀ hq.le (Nat.log_lt_of_lt_pow ha.ne' hm).le)
      (by positivity) (zero_le_one.trans hB)) hp

end EPGHarnack

section EPGBlocks
open Finset
open scoped Pointwise

abbrev epgBlocks := ℕ → Finset epLabel
abbrev epgFunc := ℕ → ℤ → ℝ

structure epgProduct (D : Finset ℕ) (w : epgWeight) (G : epgBlocks) : Prop where
  start : G 0 = ∅
  mono : Monotone G
  all : ∀ i, ∀ p ∈ G i, p.1 ∈ D
  full : ∀ p : epLabel, p.1 ∈ D → ∃ i, p ∈ G i
  split : ∀ j U V, U ⊆ G j → Disjoint V (G j) → w (U ∪ V) = w U * w V

def epgSubpower (f : ℤ → ℝ) :=
  ∀ q : ℝ, 1 < q → ∃ B, 1 ≤ B ∧ ∀ (m : ℕ) (s : ℤ), s.natAbs < 2^m → f s ≤ B * q^m

structure epgProfile (w : epgWeight) (G : epgBlocks) (f : epgFunc) : Prop where
  nonneg : ∀ i s, 0 ≤ f i s
  norm : f 0 0 = 1
  growth : ∀ i, epgSubpower (f i)
  convolve : ∀ i j, i ≤ j → ∀ s,
    f i s = ∑ U ∈ (G j \ G i).powerset, w U * f j (s - epWeight U)

variable {D : Finset ℕ} {w : epgWeight} {G : epgBlocks} {A : ℝ}

lemma epg_convolve (hd : ∀ d ∈ D, 3 ≤ d) (hg : epgProduct D w G)
    {i j : ℕ} (h : i ≤ j) (t : ℤ) :
    epgR w D (G i) t =
      ∑ U ∈ (G j \ G i).powerset, w U * epgR w D (G j) (t - epWeight U) := by
  let E := epCoins D 0 (t.toNat + 1) ∪ G j
  have he : ∀ p ∈ E, p.1 ∈ D := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact ((ep_mem hd).mp hp).1
    · exact hg.all _ _ hp
  have hx : epCoins D 0 (t.toNat+1) ⊆ E := subset_union_left
  have hy : G j ⊆ E := subset_union_right
  have hdiff : E \ G j ⊆ E \ G i :=
    sdiff_subset_sdiff (Subset.refl _) (hg.mono h)
  have heq : (E \ G i) \ (E \ G j) = G j \ G i := by
    ext p
    have hh : p ∈ G j → p ∈ E := fun hp => hy hp
    simp only [mem_sdiff]
    tauto
  rw [← epg_stable hd he hx,epg_sum_split hdiff,heq]
  apply sum_congr rfl
  intro U hu
  have hu' := (mem_powerset.mp hu).trans sdiff_subset
  have hv : epCoins D 0 ((t - (epWeight U:ℤ)).toNat + 1) ⊆ E :=
    (ep_mono D 0 (by omega : (t - (epWeight U:ℤ)).toNat + 1 ≤ t.toNat+1)).trans hx
  rw [← epg_stable hd he hv,epgM,mul_sum]
  apply sum_congr rfl
  intro V hV
  have hd' : Disjoint V (G j) :=
    disjoint_left.mpr fun _ hp => (mem_sdiff.mp ((epg_mem.mp hV).1 hp)).2
  rw [union_comm,hg.split j U V hu' hd']

lemma epg_in_block (hg : epgProduct D w G) (k : ℕ) :
    ∃ i, ∀ p : epLabel, p.1 ∈ D → p.2 < k → p ∈ G i := by
  let E := D ×ˢ range k
  have hs : ∀ p ∈ E, ∃ i, p ∈ G i := fun p hp => hg.full p (mem_product.mp hp).1
  choose! f hf using hs
  refine ⟨E.sup f,fun p hp hk => ?_⟩
  have hm : p ∈ E := mem_product.mpr ⟨hp,mem_range.mpr hk⟩
  exact hg.mono (le_sup (f:=f) hm) (hf p hm)

lemma epg_block_zero (hd : ∀ d ∈ D, 3 ≤ d) {i k n : ℕ}
    (hi : ∀ p : epLabel, p.1 ∈ D → p.2 < k → p ∈ G i)
    (hn : n ∉ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k) (w : epgWeight) :
    epgR w D (G i) n = 0 := by
  unfold epgR epgM
  apply sum_eq_zero
  intro U hu
  exfalso
  obtain ⟨hu₁,hu₂⟩ := epg_mem.mp hu
  apply hn
  apply (ep_relation hd (Nat.lt_succ_self n)).mp
  refine ⟨U,?_,by omega⟩
  intro p hp
  obtain ⟨hc,hn'⟩ := mem_sdiff.mp (hu₁ hp)
  obtain ⟨hd',_,hv⟩ := (ep_mem hd).mp hc
  exact (ep_mem hd).mpr ⟨hd',le_of_not_gt fun h => hn' (hi p hd' h),by simpa using hv⟩

lemma epg_r_bound (hw : epgRegular D w A) (B : Finset epLabel) (t : ℤ) :
    epgR w D B t ≤ epgR w D ∅ t := by
  unfold epgR
  rw [sdiff_empty]
  exact epg_mono hw.nonneg sdiff_subset t

lemma epgProfile.nonzero {f : epgFunc} (hp : epgProfile w G f)
    (i : ℕ) : ∃ t, 0 < f i t := by
  by_contra! h
  have he := hp.convolve 0 i (Nat.zero_le i) 0
  have h0 (t : ℤ) : f i t = 0 := le_antisymm (h t) (hp.nonneg _ _)
  simp [hp.norm,h0] at he

end EPGBlocks

section EPGTangent
open Finset Filter Topology
open scoped Pointwise

variable {D : Finset ℕ} {w : epgWeight} {G : epgBlocks} {A : ℝ}

noncomputable def epgX (w : epgWeight) (D : Finset ℕ) (G : epgBlocks) (n : ℕ) :
    epgFunc := fun i s => epgR w D (G i) (n+s) / epgR w D ∅ n

lemma epg_x_nonneg (hw : epgRegular D w A)
    (G : epgBlocks) (n i : ℕ) (s : ℤ) : 0 ≤ epgX w D G n i s :=
  div_nonneg (epg_nonneg hw.nonneg _ _) (epg_nonneg hw.nonneg _ _)

lemma epg_x_ctrl (hw : epgRegular D w A) (hh : epgHarnack D w) (G : epgBlocks)
    {q : ℝ} (hq : 1 < q) :
    ∃ B, 1 ≤ B ∧ ∀ (m : ℕ) (s : ℤ), s.natAbs < 2^m →
      ∀ᶠ n in atTop, ∀ i, epgX w D G n i s ≤ B * q^m := by
  obtain ⟨B,hB,h⟩ := hh q hq
  refine ⟨B,hB,fun m s hs => ?_⟩
  filter_upwards [eventually_ge_atTop s.natAbs] with n hn
  intro i
  have hp := zero_lt_one.trans hq
  have hb := zero_lt_one.trans_le hB
  have hnn : 0 ≤ epgR w D ∅ n := epg_nonneg hw.nonneg _ _
  rcases hnn.eq_or_lt with he|he
  · simp [epgX,← he]
    positivity
  · apply (div_le_iff₀ he).mpr
    exact (epg_r_bound hw _ _).trans (h m n s hs hn)

lemma epg_x_compact (hw : epgRegular D w A) (hh : epgHarnack D w)
    (G : epgBlocks) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (f : epgFunc) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ i s, 0 ≤ f i s) ∧
      ∀ i s, Tendsto (fun j => epgX w D G (n (φ j)) i s) atTop (𝓝 (f i s)) := by
  obtain ⟨B,hB,h⟩ := epg_x_ctrl hw hh G (by norm_num : (1:ℝ) < 2)
  let Y : ℕ → epgFunc := fun j i s => min (epgX w D G (n j) i s) (B * 2^s.natAbs)
  let S : Set epgFunc := {f | ∀ i s, f i s ∈ Set.Icc (0:ℝ) (B * 2^s.natAbs)}
  have hc : IsCompact S := isCompact_pi_infinite fun i => isCompact_pi_infinite fun s =>
    isCompact_Icc
  have hm (j) : Y j ∈ S := by
    have hb := zero_lt_one.trans_le hB
    exact fun i s => ⟨le_min (epg_x_nonneg hw _ _ _ _) (by positivity),min_le_right _ _⟩
  obtain ⟨f,hf,φ,hφ,ht⟩ := hc.tendsto_subseq hm
  refine ⟨f,φ,hφ,fun i s => (hf i s).1,fun i s => ?_⟩
  apply (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) s).congr'
  filter_upwards [(hn.comp hφ.tendsto_atTop).eventually
    (h s.natAbs s Nat.lt_two_pow_self)] with j hj
  exact min_eq_left (hj i)

lemma epg_x_consistent (hd : ∀ d ∈ D, 3 ≤ d) (hg : epgProduct D w G)
    {i j : ℕ} (h : i ≤ j) (s : ℤ) (n : ℕ) :
    epgX w D G n i s =
      ∑ U ∈ (G j \ G i).powerset, w U * epgX w D G n j (s - epWeight U) := by
  unfold epgX
  rw [epg_convolve hd hg h,Finset.sum_div]
  apply sum_congr rfl
  intro U _
  rw [← add_sub_assoc,mul_div_assoc]

lemma epg_x_profile (hd : ∀ d ∈ D, 3 ≤ d)
    (hw : epgRegular D w A) (hh : epgHarnack D w) (hg : epgProduct D w G)
    (hp : ∀ n : ℕ, 0 < n → 0 < epgR w D ∅ n)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {f : epgFunc} (hf : ∀ i s, 0 ≤ f i s)
    (ht : ∀ i s, Tendsto (fun j => epgX w D G (n j) i s) atTop (𝓝 (f i s))) :
    epgProfile w G f := by
  refine ⟨hf,?_,?_,?_⟩
  · apply tendsto_nhds_unique (ht 0 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    dsimp [epgX]
    rw [add_zero,hg.start,div_self (hp _ hj).ne']
  · intro i q hq
    obtain ⟨B,hB,h⟩ := epg_x_ctrl hw hh G hq
    refine ⟨B,hB,?_⟩
    intro m s hs
    exact le_of_tendsto (ht i s) ((hn.eventually (h m s hs)).mono fun _ hj => hj i)
  · intro i j hij s
    apply tendsto_nhds_unique (ht i s)
    apply (tendsto_finsetSum _ (fun U _ =>
      (ht j (s - epWeight U)).const_mul (w U))).congr'
    exact Eventually.of_forall fun x => (epg_x_consistent hd hg hij s (n x)).symm

end EPGTangent

section EPGSuffices
open Finset Filter Topology
open scoped Pointwise

variable {D : Finset ℕ} {w : epgWeight} {G : epgBlocks} {A : ℝ}

theorem epg_obstruction (hd : ∀ d ∈ D, 3 ≤ d)
    (hw : epgRegular D w A) (hh : epgHarnack D w) (hg : epgProduct D w G)
    (hp : ∀ n : ℕ, 0 < n → 0 < epgR w D ∅ n)
    {k : ℕ} (h : ¬ ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k) :
    ∃ (f : epgFunc) (i : ℕ), epgProfile w G f ∧ f i 0 = 0 ∧ ∃ t, 0 < f i t := by
  obtain ⟨i,hi⟩ := epg_in_block hg k
  obtain ⟨n,hn,hn'⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨f,φ,hφ,hf,ht⟩ := epg_x_compact hw hh G hn.tendsto_atTop
  have hh' := epg_x_profile hd hw hh hg hp (hn.tendsto_atTop.comp hφ.tendsto_atTop) hf ht
  refine ⟨f,i,hh',?_,hh'.nonzero i⟩
  apply tendsto_nhds_unique (ht i 0)
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun j => by
    dsimp [epgX]
    rw [add_zero,epg_block_zero hd hi (hn' (φ j)),zero_div]

theorem ep_suffices_deconvolution (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hw : epgRegular D w A) (hr : epgMatching D w) (hg : epgProduct D w G)
    (hu : ∀ (f : epgFunc), epgProfile w G f → ∀ i, (∃ t, 0 < f i t) → 0 < f i 0)
    (k : ℕ) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨L,C,h₂⟩ := hr 2 (by norm_num)
  by_contra h
  obtain ⟨f,i,hf,hi,ht⟩ := epg_obstruction hd hw (epg_harnack hd hs hw hr) hg
    (fun _ hn => epg_pos_of_rates hd hs h₂ hn) h
  exact (hu f hf i ht).ne' hi

end EPGSuffices

section EPPolynomialGap

lemma eb_second_term {c B x s z : ℝ} {n : ℕ}
    (hc : 1 ≤ c) (hB : 1 ≤ B) (hx : 0 < x) (hxn : B^n ≤ x^2)
    (hs : s-z^13 ≤ 1/x^11) :
    x * B^(4*n) * (s-z^13) ≤ c^(6*n) / B^n := by
  calc
    _ ≤ x * B^(4*n) * (1/x^11) := by gcongr
    _ = B^(4*n) / (x^2)^5 := by field_simp
    _ ≤ B^(4*n) / (B^n)^5 := by gcongr
    _ = 1 / B^n := by
      rw [← pow_mul, show n*5 = 4*n + n by omega, pow_add]
      field_simp
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right (one_le_pow₀ hc) (by positivity)

lemma eb_scale_bound {e : ℕ} (he : 585 = e) {c B x s z : ℝ} {n : ℕ} (hn : 0 < n)
    (hc : 1 ≤ c) (hB : 1 ≤ B) (hbig : (2:ℝ)^e * c^6 < B)
    (hx : 0 < x) (hxn : x ≤ B^n) (hnx : B^n ≤ x^2)
    (hz : 1 ≤ z) (hz' : z-1 ≤ c/B) (hs : s-z^13 ≤ 1/x^11) :
    x * B^(4*n) * (2^(584*n) * ((z-1)^(6*n) + (s-z^13))) < 1 := by
  have h₁ := ep_first_term hc hB hx hxn hz hz'
  have h₂ := eb_second_term hc hB hx hnx hs
  have hsmall : (2:ℝ)^(584*n) * 2 * c^(6*n) < B^n := by
    calc
      _ = (2:ℝ)^(584*n+1) * c^(6*n) := by rw [pow_succ]
      _ ≤ (2:ℝ)^(e*n) * c^(6*n) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) (by rw [← he]; omega)
      _ = ((2:ℝ)^e * c^6)^n := by rw [mul_pow, pow_mul, pow_mul c]
      _ < _ := pow_lt_pow_left₀ hbig (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (zero_le_one.trans hc) _)) hn.ne'
  calc
    _ = 2^(584*n) * (x * B^(4*n) * (z-1)^(6*n) + x * B^(4*n) * (s-z^13)) := by ring
    _ ≤ 2^(584*n) * (c^(6*n) / B^n + c^(6*n) / B^n) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (pow_nonneg zero_le_two _)
    _ = 2^(584*n) * 2 * c^(6*n) / B^n := by ring
    _ < 1 := (div_lt_one (by positivity)).mpr hsmall

lemma eb_ratio_estimates {A B c c' x y : ℝ} (hc : 1 ≤ c) (hB : c ≤ B)
    (hc' : 0 < c') (hc'x : c' ≤ B*x^2) (hBx : B ≤ x)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (ha : A = B+c) (he : A*x^13 = B*y^13+c') :
    1 < A/B ∧ A/B ≤ 2 ∧ 1 ≤ y/x ∧ (y/x)^13 ≤ A/B ∧ y/x - 1 ≤ c/B ∧
      A/B-(y/x)^13 ≤ 1/x^11 := by
  have hc0 : 0 < c := by linarith
  have hB' : 0 < B := hc0.trans_le hB
  have hx' : 0 < x := by linarith
  have hxy : x ≤ y := by
    by_contra! h
    have ht := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hy (by decide : (13:ℕ) ≠ 0)) hB'
    have h₀ : c' ≤ c * x^13 := by
      calc
        _ ≤ B*x^2 := hc'x
        _ ≤ x*x^2 := by gcongr
        _ = 1*x^3 := by ring
        _ ≤ _ := mul_le_mul hc (pow_le_pow_right₀ hx (by decide)) (by positivity) hc0.le
    rw [ha, add_mul] at he
    linarith
  have hz : 1 ≤ y/x := (one_le_div hx').mpr hxy
  have hr : A/B - (y/x)^13 = (c'/B)/x^13 := by
    rw [div_pow]
    field_simp
    linarith
  have hne : (y/x)^13 ≤ A/B := sub_nonneg.mp (hr.symm ▸ (by positivity : 0 ≤ (c'/B)/x^13))
  refine ⟨(one_lt_div hB').mpr (by linarith), (div_le_iff₀ hB').mpr (by linarith),
    hz, hne, ?_, ?_⟩
  · have hh := (le_self_pow₀ hz (by decide : (13:ℕ) ≠ 0)).trans hne
    rw [ha, add_div, div_self hB'.ne'] at hh
    linarith
  · rw [hr]
    calc
      _ ≤ ((B*x^2)/B)/x^13 := by gcongr
      _ = 1/x^11 := by field_simp

open Filter

lemma eb_no_second {A B c c' x y : ℕ} (hc : 1 ≤ c) (hB : 2 ≤ B) (hBc : c ≤ B)
    (hbig : 2^585 * c^6 < B) (hx : B < x) (ha : A = B+c)
    (hc' : 1 ≤ c') (hc'8 : c'^8 ≤ A*x^13)
    (he : A*x^13 = B*y^13+c') : False := by
  have hA : A ≤ B^8 := by
    calc
      _ ≤ B * 2 := by omega
      _ ≤ B * B := Nat.mul_le_mul_left _ hB
      _ = B^2 := (pow_two B).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  have hc'x : c' ≤ B*x^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (Nat.zero_le _)
    rw [mul_pow,← pow_mul]
    exact hc'8.trans (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨n,hn,h₁,h₂⟩ := ep_power_scale hB hx
  obtain ⟨hs,hs',hz,hzs,hz',hh⟩ := eb_ratio_estimates
    (A:=(A:ℝ)) (B:=(B:ℝ)) (c:=(c:ℝ)) (c':=(c':ℝ)) (x:=(x:ℝ)) (y:=(y:ℝ))
    (by exact_mod_cast hc) (by exact_mod_cast hBc)
    (by exact_mod_cast (show 0 < c' by omega)) (by exact_mod_cast hc'x)
    (by exact_mod_cast hx.le) (by exact_mod_cast (show 1 ≤ x by omega))
    (by positivity) (by exact_mod_cast ha) (by exact_mod_cast he)
  obtain ⟨a,b,hab,ha',hb',hv⟩ := ep_siegel hn
  obtain ⟨j,hj,hj'⟩ := epDet_nonvanishing hn hab hv (z:=(y:ℝ)/x) hs
  have hx0 : 0 < x := by omega
  have hB0 : 0 < B := by omega
  have hlow := ep_integer_bound a b j A y hB0 hx0 hj'
  have hupp := ep_mix_bound hn ha' hb' hv hj hz hzs hs'
  generalize he585 : (585:ℕ) = e at hbig
  have hlt := eb_scale_bound he585 (c:=(c:ℝ)) (B:=(B:ℝ)) (x:=(x:ℝ)) hn
    (by exact_mod_cast hc) (by exact_mod_cast (show 1 ≤ B by omega))
    (by exact_mod_cast hbig) (by positivity) (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    hz hz' hh
  exact hlt.not_ge (hlow.trans (mul_le_mul_of_nonneg_left hupp (by positivity)))

lemma eb_cut {A B c C : ℕ} (hC : 2 ≤ C) (h : C+2 ≤ c)
    (ha : A = B+c) (hc : c^8 ≤ A) : C*c^6 + c + 1 ≤ A ∧ c ≤ B ∧ 2 ≤ B := by
  have hh : c ≤ c^6 := by
    simpa using Nat.pow_le_pow_right (show 0 < c by omega) (show 1 ≤ 6 by decide)
  have h' : (C+2)*c^6 ≤ c^8 := by
    calc
      _ ≤ c*c^6 := Nat.mul_le_mul_right _ h
      _ = c^7 := (pow_succ' c 6).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  rw [add_mul] at h'
  omega

lemma eb_class {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (r s : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, i % 13 = r → j % 13 = s → N ≤ a^i →
      b^j < a^i → a^i < (a^i - b^j)^8 := by
  let C := 2^585
  have hC : 2 ≤ C := by
    exact (pow_one (2:ℕ)).symm.le.trans (Nat.pow_le_pow_right (by decide) (show 1 ≤ 585 by decide))
  have hd := ep_bound_directed ha hb (C+1)
  by_cases h : ∃ m l c : ℕ, m % 13 = r ∧ l % 13 = s ∧ C+2 ≤ c ∧
      a^m = b^l+c ∧ c^8 ≤ a^m
  · obtain ⟨m,l,c,hm,hl,hc,he,hc8⟩ := h
    obtain ⟨hbig,hBc,hB⟩ := eb_cut hC hc he hc8
    filter_upwards [hd, eventually_gt_atTop (a^m * (b^l)^13 + 2*a^m)] with N hN hN'
    intro i j hi hj hle hlt
    by_contra! hbad
    have hc' : C+2 ≤ a^i-b^j := hN i j hle hlt
    obtain ⟨_,hBc',_⟩ := eb_cut hC hc' (show a^i = b^j+(a^i-b^j) by omega) hbad
    obtain ⟨x,hx⟩ := ep_pow_split ha (show a^m ≤ a^i by omega) (hi.trans hm.symm)
    obtain ⟨y,hy⟩ := ep_pow_split hb (show b^l ≤ b^j by omega) (hj.trans hl.symm)
    have hxl : b^l < x := by
      by_contra! hxn
      have hh := Nat.mul_le_mul_left (a^m) (Nat.pow_le_pow_left hxn 13)
      omega
    refine eb_no_second (A:=a^m) (B:=b^l) (c:=c) (c':=a^i-b^j) (y:=y)
      (by omega) hB hBc ?_ hxl he (by omega) ?_ ?_
    · change C*c^6 < b^l
      omega
    · rwa [← hx]
    · omega
  · filter_upwards [hd] with N hN
    intro i j hi hj hle hlt
    by_contra! hbad
    exact h ⟨i,j,a^i-b^j,hi,hj,hN i j hle hlt,by omega,hbad⟩

lemma eb_directed {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∀ᶠ N : ℕ in atTop, ∀ i j : ℕ, N ≤ a^i → b^j < a^i → a^i < (a^i - b^j)^8 := by
  have hh : ∀ᶠ N : ℕ in atTop, ∀ r s : Fin 13, ∀ i j : ℕ,
      i % 13 = r.val → j % 13 = s.val → N ≤ a^i → b^j < a^i → a^i < (a^i-b^j)^8 :=
    eventually_all.mpr fun r => eventually_all.mpr fun s => eb_class ha hb r.val s.val
  filter_upwards [hh] with N hN
  intro i j hle hlt
  exact hN ⟨i % 13,by omega⟩ ⟨j % 13,by omega⟩ i j rfl rfl hle hlt

theorem ep_power_gap {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ N : ℕ, ∀ i j : ℕ, N ≤ a^i → a^i ≠ b^j → a^i < (Nat.dist (a^i) (b^j))^8 := by
  obtain ⟨N,h₁,h₂⟩ := ((eb_directed ha hb).and (eb_directed hb ha)).exists
  refine ⟨N, ?_⟩
  intro i j hle hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Nat.dist_eq_sub_of_le hlt.le]
    exact hlt.trans (h₂ j i (hle.trans hlt.le) hlt)
  · rw [Nat.dist_eq_sub_of_le_right hgt.le]
    exact h₁ i j hle hgt

end EPPolynomialGap

section EPTExtra
open Finset

def etRoot (z b : ℕ) : Prop :=
  2 ≤ b ∧ (∃ i : ℕ, b^i = z) ∧ ∀ c : ℕ, 2 ≤ c → (∃ i : ℕ, c^i = z) → b ≤ c

lemma et_root {z : ℕ} (hz : 1 < z) : ∃ b, etRoot z b := by
  classical
  have h : ∃ b : ℕ, 2 ≤ b ∧ ∃ i : ℕ, b^i = z := ⟨z,hz,1,pow_one z⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun _ hc he => Nat.find_min' h ⟨hc,he⟩⟩

lemma et_root_eq {z b d : ℕ} (hz : 1 < z) (hb : etRoot z b) (hd : 2 ≤ d)
    (he : ∃ j : ℕ, d^j = z) : ∃ i : ℕ, 1 ≤ i ∧ d = b^i := by
  obtain ⟨i,hi⟩ := hb.2.1
  obtain ⟨j,hj⟩ := he
  have hi' : i ≠ 0 := by intro h; rw [h,pow_zero] at hi; omega
  obtain ⟨c,hc,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hi') (hi.trans hj.symm)
  have hc0 : c^(j/i.gcd j*i) = z := by rw [pow_mul,← hc,hi]
  have hc1 : j/i.gcd j*i ≠ 0 := by intro h; rw [h,pow_zero] at hc0; omega
  have hc2 : 2 ≤ c := (Nat.one_lt_pow_iff hc1).mp (hc0.symm ▸ hz)
  have hbc := hb.2.2 c hc2 ⟨_,hc0⟩
  have hcb : c ≤ b := by
    rw [hc]
    exact Nat.le_self_pow (by intro h; simp [h] at hc1) _
  have hdc : i/i.gcd j ≠ 0 := by intro h; rw [h,pow_zero] at hc'; omega
  exact ⟨_,Nat.pos_of_ne_zero hdc,by rwa [Nat.le_antisymm hcb hbc] at hc'⟩

lemma et_root_not_power {z b c t : ℕ} (hb : etRoot z b) (hc : 2 ≤ c) (ht : 2 ≤ t)
    (he : b = c^t) : False := by
  obtain ⟨i,hi⟩ := hb.2.1
  have hcb := hb.2.2 c hc ⟨t*i, by rw [pow_mul,← he,hi]⟩
  have hlt : c^1 < c^t := Nat.pow_lt_pow_right hc ht
  rw [pow_one,← he] at hlt
  omega

def etWeight (d : ℕ) : ℚ := (d - 1 : ℚ)⁻¹

def etCap (b a : ℕ) : ℕ → ℚ
  | 0 => (b:ℚ) / (((b:ℚ)-1)*((a:ℚ)-1))
  | n+1 => etWeight a + etCap b (b*a) n

lemma et_cap_nonneg (b a n : ℕ) (hb : 2 ≤ b) (ha : 2 ≤ a) : 0 ≤ etCap b a n := by
  have h : (2:ℚ) ≤ b := by exact_mod_cast hb
  induction n generalizing a with
  | zero =>
    have h' : (2:ℚ) ≤ a := by exact_mod_cast ha
    rw [etCap]
    exact div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
  | succ i ih =>
    have h' : (2:ℚ) ≤ a := by exact_mod_cast ha
    rw [etCap,etWeight]
    exact add_nonneg (inv_nonneg.mpr (by linarith)) (ih _ (by nlinarith))

lemma et_cap_step (b a n : ℕ) (hb : 2 ≤ b) (ha : 2 ≤ a) :
    etWeight a + etCap b (b*a) (n-1) ≤ etCap b a n := by
  cases n with
  | zero =>
    simp only [Nat.zero_sub,etWeight,etCap,Nat.cast_mul]
    have h : (2:ℚ) ≤ b := by exact_mod_cast hb
    have h' : (2:ℚ) ≤ a := by exact_mod_cast ha
    have h₁ : (0:ℚ) < b-1 := by linarith
    have h₂ : (0:ℚ) < a-1 := by linarith
    have h₃ : (0:ℚ) < (b:ℚ)*a-1 := by nlinarith
    have h₄ : (0:ℚ) < (a:ℚ)*b-1 := by nlinarith
    field_simp
    nlinarith
  | succ n => rw [Nat.add_sub_cancel]; exact le_rfl

lemma et_weight_anti {a d : ℕ} (ha : 2 ≤ a) (h : a ≤ d) : etWeight d ≤ etWeight a := by
  have h' : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hh : (a:ℚ) ≤ d := by exact_mod_cast h
  exact (inv_le_inv₀ (by linarith) (by linarith)).mpr (by linarith)

lemma et_cap_sum {b a n : ℕ} (D : Finset ℕ) (hb : 2 ≤ b) (ha : 2 ≤ a)
    (hd : ∀ d ∈ D, a ≤ d)
    (hs : ∀ d ∈ D, ∀ e ∈ D, d < e → b*d ≤ e) :
    ∑ d ∈ D, etWeight d ≤ etCap b a n := by
  induction D using Finset.induction_on_min generalizing a n with
  | empty => rw [sum_empty]; exact et_cap_nonneg b a n hb ha
  | insert d D hlt ih =>
    have hmem : d ∈ insert d D := mem_insert_self _ _
    have had := hd _ hmem
    have hg : ∀ e ∈ D, b*a ≤ e := fun e he =>
      (Nat.mul_le_mul_left _ had).trans (hs _ hmem e (mem_insert_of_mem he) (hlt e he))
    have hg' : ∀ e ∈ D, ∀ x ∈ D, e < x → b*e ≤ x :=
      fun e he x hx => hs e (mem_insert_of_mem he) x (mem_insert_of_mem hx)
    have hba : 2 ≤ b*a := by nlinarith
    rw [sum_insert (show d ∉ D by intro h; exact (hlt d h).false)]
    exact (add_le_add (et_weight_anti ha had) (ih hba hg hg')).trans (et_cap_step b a n hb ha)

noncomputable def etW (D : Finset ℕ) (z : ℕ) : ℚ := by
  classical
  exact ∑ d ∈ D.filter (fun d => ∃ j : ℕ, d^j = z), etWeight d

lemma etW_cap {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z b a : ℕ}
    (hz : 1 < z) (hb : etRoot z b) (ha : 2 ≤ a) (hab : a ≤ b) (n : ℕ)
    (m : ℕ) (hm : 2 ≤ m)
    (hmin : ∀ d ∈ D, (∃ j : ℕ, d^j = z) → m ≤ d) :
    etW D z ≤ etCap a m n := by
  classical
  apply et_cap_sum _ ha hm
  · intro d h
    obtain ⟨hd',he⟩ := mem_filter.mp h
    exact hmin d hd' he
  intro d hd' e he' hde
  obtain ⟨hd',hdz⟩ := mem_filter.mp hd'
  obtain ⟨he',hez⟩ := mem_filter.mp he'
  obtain ⟨i,_,rfl⟩ := et_root_eq hz hb (by have := hd _ hd'; omega) hdz
  obtain ⟨j,_,rfl⟩ := et_root_eq hz hb (by have := hd _ he'; omega) hez
  have hij := (Nat.pow_lt_pow_iff_right hb.1).mp hde
  refine (Nat.mul_le_mul_right _ hab).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) hij

lemma et_weight_pos {d : ℕ} (hd : 3 ≤ d) : 0 < etWeight d := by
  have hh : (3:ℚ) ≤ d := by exact_mod_cast hd
  exact inv_pos.mpr (by linarith)

lemma et_root_bound {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z b : ℕ}
    (hz : 1 < z) (hb : etRoot z b) {a : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (n : ℕ) :
    etW D z ≤ etCap a a n :=
  etW_cap hd hz hb ha hab n a ha (fun d h he => hab.trans (hb.2.2 d (by have := hd _ h; omega) he))

lemma etW_ge_five {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z b : ℕ}
    (hz : 1 < z) (hb : etRoot z b) (hb5 : 5 ≤ b) :
    etW D z ≤ 303/1000 := by
  exact (et_root_bound hd hz hb (a := 5) (by decide) hb5 3).trans
    (by norm_num [etCap,etWeight])

lemma etW_two {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z : ℕ}
    (hz : 1 < z) (hb : etRoot z 2) : etW D z ≤ 607/1000 := by
  have hmin : ∀ d ∈ D, (∃ j : ℕ, d^j=z) → 4 ≤ d := by
    intro d h he
    have := hd _ h
    obtain ⟨i,hi,hi'⟩ := et_root_eq hz hb (by omega) he
    have hi2 : 2 ≤ i := by
      by_contra! h
      rw [show i=1 by omega,pow_one] at hi'
      omega
    rw [hi']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hi2
  exact (etW_cap hd hz hb (a:=2) (by decide) le_rfl 4 4 (by decide) hmin).trans
    (by norm_num [etCap,etWeight])

lemma etW_max {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z : ℕ} (hz : 1 < z) :
    etW D z ≤ 683/1000 := by
  obtain ⟨b,hb⟩ := et_root hz
  rcases Nat.eq_or_lt_of_le hb.1 with h|h
  · subst b
    exact (etW_two hd hz hb).trans (by norm_num)
  exact (et_root_bound hd hz hb (a := 3) (by decide) h 3).trans
    (by norm_num [etCap,etWeight])

lemma etW_subset {D S : Finset ℕ} {z : ℕ} (hs : ∀ d ∈ S, 3 ≤ d)
    (h : ∀ d ∈ D, (∃ j : ℕ, d^j=z) → d ∈ S) :
    etW D z ≤ ∑ d ∈ S, etWeight d := by
  classical
  unfold etW
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd => h d (mem_filter.mp hd).1 (mem_filter.mp hd).2)
    (fun d hd _ => (et_weight_pos (hs _ hd)).le)

lemma etW_simple {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z : ℕ}
    (hz : 3 ≤ z) (h : ∀ d j : ℕ, 3 ≤ d → 2 ≤ j → d^j ≠ z) :
    etW D z ≤ etWeight z := by
  rw [← sum_singleton etWeight z]
  apply etW_subset (by simpa)
  rintro d hmem ⟨j,hj⟩
  have hh : j < 2 := lt_of_not_ge (fun hle => h d j (hd d hmem) hle hj)
  interval_cases j
  · rw [pow_zero] at hj
    omega
  · rw [pow_one] at hj
    exact mem_singleton.mpr hj

def etCost (D : Finset ℕ) (y : ℕ) : ℚ :=
  ∑ d ∈ D, ((epNext d 0 y : ℚ) - y)*etWeight d

lemma et_cost {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ}
    (hy : ∑ a ∈ epCoins D 0 y, epValue a ≤ y) : etCost D y ≤ 1 := by
  have h := ep_sum_exact D 0 y hd
  simp only [pow_zero, one_mul, ← hs,mul_one] at h
  have h' : (↑(∑ a ∈ epCoins D 0 y, epValue a) : ℚ) ≤ y := by exact_mod_cast hy
  unfold etCost etWeight
  linarith

open scoped Classical in
lemma et_charge (d y r : ℕ) (hd : 3 ≤ d) :
    (r:ℚ)*etWeight d ≤ ((epNext d 0 y:ℚ)-y)*etWeight d +
      ∑ u ∈ range r, ((r:ℚ)-u)*(if ∃ j : ℕ, d^j=y+u then etWeight d else 0) := by
  have hw := (et_weight_pos hd).le
  have hnn : ∀ u ∈ range r,
      0 ≤ ((r:ℚ)-u)*(if ∃ j : ℕ, d^j=y+u then etWeight d else 0) := by
    intro u hu
    have h : (u:ℚ) ≤ r := by exact_mod_cast (mem_range.mp hu).le
    exact mul_nonneg (by linarith) (by split <;> simp [hw])
  by_cases h : y+r ≤ epNext d 0 y
  · have hh : (y:ℚ)+r ≤ epNext d 0 y := by exact_mod_cast h
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) hw) (sum_nonneg hnn)
  have he := ep_le_next hd 0 y
  let u := epNext d 0 y-y
  have hu : u ∈ range r := mem_range.mpr (by unfold u; omega)
  have hq : epNext d 0 y = y+u := by unfold u; omega
  have hh := single_le_sum hnn hu
  rw [ite_eq_left (show ∃ j : ℕ, d^j=y+u from ⟨_,hq⟩)] at hh
  rw [hq,Nat.cast_add]
  linarith

lemma et_mass {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1) (r : ℕ) :
    (r:ℚ) ≤ 1 + ∑ u ∈ range r, ((r:ℚ)-u)*etW D (y+u) := by
  classical
  have h := sum_le_sum (s:=D) (fun d h => et_charge d y r (hd d h))
  rw [← mul_sum, ← (show 1 = ∑ d ∈ D, etWeight d from hs),mul_one,sum_add_distrib] at h
  unfold etCost at hy
  refine h.trans (add_le_add hy ?_)
  rw [sum_comm]
  apply le_of_eq
  apply sum_congr rfl
  intro u _
  rw [etW,sum_filter,mul_sum]

lemma et_high_factors {a b p n : ℕ} (hp : Nat.Prime p) (ha : p < a)
    (h : a*b = p^n) : p^2 ∣ a := by
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p^n from ⟨b,h.symm⟩)
  have he : 2 ≤ i := by
    by_contra! hle
    have := Nat.pow_le_pow_right hp.pos (show i ≤ 1 by omega)
    rw [pow_one,← hi] at this
    omega
  rw [hi]
  exact pow_dvd_pow _ he

lemma et_no_square {p n t : ℕ} (hp : Nat.Prime p) (hl : (p+1)^2 ≤ p^n)
    (he : t^2 = p^n+1) : False := by
  have ht : p+1 < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hh : (t-1)*(t+1) = p^n := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ t by omega)
    rw [Nat.add_sub_cancel_left]
    nlinarith
  have hd := et_high_factors hp (show p < t-1 by omega) hh
  have hd' := et_high_factors hp (show p < t+1 by omega) ((mul_comm _ _).trans hh)
  have hdiv := Nat.dvd_sub hd' hd
  rw [show t+1-(t-1) = 2 by omega] at hdiv
  have hle := Nat.le_of_dvd (show 0 < 2 by decide) hdiv
  have := Nat.pow_le_pow_left hp.two_le 2
  omega

lemma et_plus_two {d j m : ℕ} (hd : 3 ≤ d) (hj : 2 ≤ j) (hm : 5 ≤ m)
    (he : d^j = 2^m+1) : False := by
  by_cases h : 2 ∣ j
  · obtain ⟨r,hr⟩ := h
    rw [hr,mul_comm,pow_mul] at he
    exact et_no_square Nat.prime_two
      ((show (2+1)^2 ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) hm)) he
  have hg := geom_sum_mul_add (d-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d),he] at hg
  have hdiv : (∑ i ∈ range j, d^i) ∣ 2^m := ⟨d-1,(Nat.add_right_cancel hg).symm⟩
  have hd2 : d ≡ 1 [MOD 2] := by
    have hh : ¬2 ∣ d := by
      intro hx
      have hy := hx.trans (dvd_pow_self d (by omega : j ≠ 0))
      rw [he] at hy
      have := dvd_pow_self 2 (by omega : m ≠ 0)
      omega
    unfold Nat.ModEq
    omega
  have hcon : (∑ i ∈ range j, d^i) ≡ ∑ _ ∈ range j, 1 [MOD 2] :=
    Nat.ModEq.sum fun i _ => by simpa using hd2.pow i
  simp only [sum_const,card_range,smul_eq_mul,mul_one] at hcon
  obtain ⟨u,_,hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hne : u ≠ 0 := by
    have ht : 1 ∈ range j := mem_range.mpr hj
    have hle := single_le_sum (f:=fun i => d^i) (fun _ _ => Nat.zero_le _) ht
    intro hz
    rw [pow_one,hu,hz,pow_zero] at hle
    omega
  exact h ((hcon.dvd_iff dvd_rfl).mp (hu.symm ▸ dvd_pow_self _ hne))

lemma et_cycle {p a k t : ℕ} (hk : 0 < k)
    (h : a^(t+k) ≡ a^t [MOD p]) {n : ℕ} (hn : t ≤ n) :
    ∃ r : ℕ, t ≤ r ∧ r < t+k ∧ a^n ≡ a^r [MOD p] := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hlt : n < t+k
    · exact ⟨n,hn,hlt,Nat.ModEq.refl _⟩
    obtain ⟨r,hr,hk',he⟩ := ih (n-k) (by omega) (by omega)
    refine ⟨_,hr,hk',Nat.ModEq.trans ?_ he⟩
    have hh := h.mul_right (a^(n-(t+k)))
    rwa [← pow_add,← pow_add,show t+k+(n-(t+k))=n by omega,
      show t+(n-(t+k))=n-k by omega] at hh

lemma et_plus_three {d j m : ℕ} (_hd : 3 ≤ d) (hj : 2 ≤ j) (hm : 5 ≤ m)
    (he : d^j = 3^m+1) : False := by
  rcases Nat.eq_or_lt_of_le hj with hj'|hj'
  · subst j
    exact et_no_square Nat.prime_three
      ((show (3+1)^2 ≤ 3^5 by decide).trans (Nat.pow_le_pow_right (by decide) hm)) he
  have heven : 2 ∣ d := by
    apply Nat.prime_two.dvd_of_dvd_pow (n:=j)
    rw [he]
    obtain ⟨r,hr,hr',hh⟩ := et_cycle (a:=3) (k:=1) (p:=2) (t:=0) (by decide)
      (by decide) (Nat.zero_le m)
    rw [show r=0 by omega,pow_zero] at hh
    unfold Nat.ModEq at hh
    omega
  have hd8 : 8 ∣ d^j := (pow_dvd_pow_of_dvd heven 3).trans (pow_dvd_pow d hj')
  rw [he] at hd8
  obtain ⟨r,hr,hr',hh⟩ := et_cycle (a:=3) (k:=2) (p:=8) (t:=0) (by decide)
    (by decide) (Nat.zero_le m)
  unfold Nat.ModEq at hh
  interval_cases r <;> norm_num at hh <;> omega

lemma et_shift_prime {d j m p : ℕ} (hp : Nat.Prime p) (hm : 2 ≤ m)
    (hj : 2 ≤ j) (he : d^j = p^m+p) : False := by
  have hp0 : 0 < p := hp.pos
  have hd : p ∣ d := by
    apply hp.dvd_of_dvd_pow (n:=j)
    rw [he]
    exact dvd_add (dvd_pow_self p (by omega)) dvd_rfl
  have hd2 := (pow_dvd_pow_of_dvd hd 2).trans (pow_dvd_pow d hj)
  rw [he] at hd2
  have hdiv := (Nat.dvd_add_right (pow_dvd_pow p hm)).mp hd2
  have hle := Nat.le_of_dvd hp0 hdiv
  have := Nat.pow_lt_pow_right hp.one_lt (show 1 < 2 by decide)
  rw [pow_one] at this
  omega

lemma et_five_three {n m : ℕ} (hm : 2 ≤ m) (he : 5^n = 3^m+2) : False := by
  obtain ⟨i,_,hi,hi'⟩ := et_cycle (a:=5) (k:=6) (p:=504) (t:=0)
    (by decide) (by decide) (Nat.zero_le n)
  obtain ⟨j,hj,hj',hj''⟩ := et_cycle (a:=3) (k:=6) (p:=504) (t:=2)
    (by decide) (by decide) hm
  have bad : ∀ i : Fin 6, ∀ j : Fin 8, 2 ≤ j.val →
      ¬ (5^i.val ≡ 3^j.val+2 [MOD 504]) := by decide
  apply bad ⟨i,hi⟩ ⟨j,hj'⟩ hj
  rw [he] at hi'
  exact hi'.symm.trans (hj''.add_right 2)

lemma et_three_extra {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {m : ℕ} (hm : 5 ≤ m) :
    etW D (3^m+2) ≤ 110/1000 := by
  have hm' : 3 ≤ 3^m := Nat.le_self_pow (by omega) _
  obtain ⟨b,hb⟩ := et_root (show 1 < 3^m+2 by omega)
  have hlarge : 11 ≤ b := by
    by_contra! h
    obtain ⟨n,hn⟩ := hb.2.1
    have hc : ∀ b : Fin 11, b.val^(1+2) ≡ b.val^1 [MOD 6] := by decide
    have ht : 1 ≤ n := by
      by_contra! he
      rw [show n=0 by omega,pow_zero] at hn
      omega
    obtain ⟨r,hr,hr',hh⟩ := et_cycle (by decide : 0 < 2) (hc ⟨b,h⟩) ht
    obtain ⟨u,hu,hu',hv⟩ := et_cycle (a:=3) (k:=1) (t:=1) (p:=6)
      (by decide) (by decide) (show 1 ≤ m by omega)
    rw [show u=1 by omega,pow_one] at hv
    have h5 : ∀ b : Fin 11, ∀ i : Fin 3, 1 ≤ i.val → b.val^i.val ≡ 5 [MOD 6] → b.val = 5 :=
      by decide
    change b^n ≡ b^r [MOD 6] at hh
    rw [hn] at hh
    have hb5 : b=5 := h5 ⟨b,h⟩ ⟨r,hr'⟩ hr (hh.symm.trans (hv.add_right 2))
    subst b
    exact et_five_three (by omega) hn
  exact (et_root_bound hd (by omega : 1 < 3^m+2) hb (a:=11) (by decide) hlarge 2).trans
    (by norm_num [etCap,etWeight])

lemma et_next_impossible {p b n m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 3)
    (hb : 5 ≤ b) (hb' : b ≤ 7) (hy : 10 ≤ b^n) (he : b^n+1=p^m) : False := by
  have hex : ∃ r : ℕ, r < 8 ∧ b^n ≡ b^r [MOD 48] := by
    by_cases h : n < 4
    · exact ⟨n,by omega,Nat.ModEq.refl _⟩
    have hc : ∀ b : Fin 8, b.val^(4+4) ≡ b.val^4 [MOD 48] := by decide
    obtain ⟨r,_,hr',hh⟩ := et_cycle (by decide : 0 < 4)
      (hc ⟨b,by omega⟩) (by omega : 4 ≤ n)
    exact ⟨r,hr',hh⟩
  have hex' : ∃ r : ℕ, r < 8 ∧ 10 ≤ p^r ∧ p^m ≡ p^r [MOD 48] := by
    by_cases h : m < 4
    · exact ⟨m,by omega,by omega,Nat.ModEq.refl _⟩
    have hc : ∀ b : Fin 4, b.val^(4+4) ≡ b.val^4 [MOD 48] := by decide
    obtain ⟨r,hr,hr',hh⟩ := et_cycle (by decide : 0 < 4)
      (hc ⟨p,by omega⟩) (by omega : 4 ≤ m)
    have hle : 2^4 ≤ p^r := (Nat.pow_le_pow_left hp 4).trans (Nat.pow_le_pow_right (by omega) hr)
    exact ⟨r,hr',by omega,hh⟩
  obtain ⟨i,hi,hi'⟩ := hex
  obtain ⟨j,hj,hj',hj''⟩ := hex'
  have hex2 : b^i+1 ≡ p^j [MOD 48] := by
    rw [← he] at hj''
    exact (hi'.symm.add_right 1).trans hj''
  have hcalc : ∀ i j : Fin 8, ∀ b : Fin 8, 5 ≤ b.val → ∀ p : Fin 4, 2 ≤ p.val →
      10 ≤ p.val^j.val → ¬ b.val^i.val+1 ≡ p.val^j.val [MOD 48] := by decide
  exact hcalc ⟨i,hi⟩ ⟨j,hj⟩ ⟨b,by omega⟩ hb ⟨p,by omega⟩ hp hj' hex2

lemma et_two_mass {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1) :
    2 ≤ 1+2*etW D y+etW D (y+1) := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith

lemma et_large_root {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1)
    (h10 : 10 ≤ y) {b : ℕ} (hb : etRoot y b) : b = 2 ∨ b = 3 := by
  have hb' := hb.1
  have hb4 : b ≠ 4 := fun h =>
    et_root_not_power hb (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) h
  by_contra! h
  have h5 : 5 ≤ b := by omega
  have hm := et_two_mass hd hs hy
  have h₁ := etW_ge_five hd (by omega) hb h5
  obtain ⟨p,hp⟩ := et_root (show 1 < y+1 by omega)
  have hp4 : p ≠ 4 := fun he =>
    et_root_not_power hp (by decide : 2 ≤ 2) (by decide : 2 ≤ 2) he
  have hp' : p ≤ 3 := by
    by_contra! hl
    have h₂ := etW_ge_five hd (by omega) hp (by omega)
    linarith
  have hb8 : b ≠ 8 := fun he =>
    et_root_not_power hb (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) he
  have hb7 : b ≤ 7 := by
    by_contra! hl
    have hW : etW D y ≤ 140/1000 :=
      (et_root_bound hd (by omega) hb (a:=9) (by decide) (by omega) 2).trans
        (by norm_num [etCap,etWeight])
    have h₂ := etW_max hd (show 1 < y+1 by omega)
    linarith
  obtain ⟨n,hn⟩ := hb.2.1
  obtain ⟨m,hm'⟩ := hp.2.1
  exact et_next_impossible hp.1 hp' h5 hb7 (hn.symm ▸ h10)
    ((congrArg (· + 1) hn).trans hm'.symm)

lemma et_large_two {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1)
    (hb : etRoot y 2) (h32 : 32 ≤ y) : False := by
  obtain ⟨m,hm⟩ := hb.2.1
  have hm5 : 5 ≤ m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2^5 ≤ 2^m by omega)
  have h₀ := etW_two hd (by omega) hb
  have h₁ : etW D (y+1) ≤ etWeight 33 := by
    refine (etW_simple hd (by omega) ?_).trans (et_weight_anti (by decide) (by omega))
    intro d j hd' hj he
    rw [← hm] at he
    exact et_plus_two hd' hj hm5 he
  have h₂ : etW D (y+2) ≤ etWeight 33 := by
    refine (etW_simple hd (by omega) ?_).trans (et_weight_anti (by decide) (by omega))
    intro d j _ hj he
    rw [← hm] at he
    exact et_shift_prime Nat.prime_two (by omega) hj he
  have hh := et_mass hd hs hy 3
  norm_num [sum_range_succ,etWeight] at h₁ h₂ hh
  linarith

lemma et_large_three {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1)
    (hb : etRoot y 3) (h243 : 243 ≤ y) : False := by
  obtain ⟨m,hm⟩ := hb.2.1
  have hm5 : 5 ≤ m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (show 3^5 ≤ 3^m by omega)
  have h₀ := etW_max hd (show 1 < y by omega)
  have h₁ : etW D (y+1) ≤ etWeight 244 := by
    refine (etW_simple hd (by omega) ?_).trans (et_weight_anti (by decide) (by omega))
    intro d j hd' hj he
    rw [← hm] at he
    exact et_plus_three hd' hj hm5 he
  have h₂ : etW D (y+2) ≤ 110/1000 := hm ▸ et_three_extra hd hm5
  have h₃ : etW D (y+3) ≤ etWeight 244 := by
    refine (etW_simple hd (by omega) ?_).trans (et_weight_anti (by decide) (by omega))
    intro d j _ hj he
    rw [← hm] at he
    exact et_shift_prime Nat.prime_three (by omega) hj he
  have hh := et_mass hd hs hy 4
  norm_num [sum_range_succ,etWeight] at h₁ h₃ hh
  linarith

lemma et_small {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1) :
    y ≤ 9 ∨ y = 16 ∨ y = 27 ∨ y = 81 := by
  by_cases h : y ≤ 9
  · exact Or.inl h
  obtain ⟨b,hb⟩ := et_root (show 1 < y by omega)
  obtain ⟨m,hm⟩ := hb.2.1
  rcases et_large_root hd hs hy (by omega) hb with hp|hp
  · subst b
    have h32 : y < 32 := lt_of_not_ge (et_large_two hd hs hy hb)
    have hm5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^m < 2^5 by omega)
    interval_cases m <;> norm_num at hm <;> omega
  · subst b
    have h243 : y < 243 := lt_of_not_ge (et_large_three hd hs hy hb)
    have hm5 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
      (show 3^m < 3^5 by omega)
    interval_cases m <;> norm_num at hm <;> omega

lemma et_little {D S : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {z : ℕ}
    (hz : 1 < z) (hz' : z ≤ 83) (hs : ∀ d ∈ S, 3 ≤ d)
    (hon : 3 ≤ z → z ∈ S)
    (hsmall : ∀ d : Fin 10, ∀ j : Fin 5, 3 ≤ d.val → 2 ≤ j.val →
      d.val^j.val = z → d.val ∈ S) :
    etW D z ≤ ∑ d ∈ S, etWeight d := by
  apply etW_subset hs
  rintro d hmem ⟨j,hj⟩
  have hd' := hd _ hmem
  have hj0 : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at hj
    omega
  rcases Nat.eq_or_lt_of_le hj0 with h|h
  · rw [← h,pow_one] at hj
    subst d
    exact hon hd'
  have h10 : d < 10 := by
    by_contra! he
    have hh : 10^2 ≤ d^j :=
      (Nat.pow_le_pow_left he 2).trans (Nat.pow_le_pow_right (by omega) h)
    omega
  have h5 : j < 5 := by
    by_contra! he
    have hh : 3^5 ≤ d^j :=
      (Nat.pow_le_pow_left hd' 5).trans (Nat.pow_le_pow_right (by omega) he)
    omega
  exact hsmall ⟨d,h10⟩ ⟨j,h5⟩ hd' h hj

section
variable {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
include hd

lemma et_little_2 : etW D 2 ≤ 0 := by
  exact (et_little (S:=∅) hd (by decide : 1 < 2) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_3 : etW D 3 ≤ 1/2 := by
  exact (et_little (S:={3}) hd (by decide : 1 < 3) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_4 : etW D 4 ≤ 1/3 := by
  exact (et_little (S:={4}) hd (by decide : 1 < 4) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_5 : etW D 5 ≤ 1/4 := by
  exact (et_little (S:={5}) hd (by decide : 1 < 5) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_6 : etW D 6 ≤ 1/5 := by
  exact (et_little (S:={6}) hd (by decide : 1 < 6) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_7 : etW D 7 ≤ 1/6 := by
  exact (et_little (S:={7}) hd (by decide : 1 < 7) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_8 : etW D 8 ≤ 1/7 := by
  exact (et_little (S:={8}) hd (by decide : 1 < 8) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_9 : etW D 9 ≤ 1/8+1/2 := by
  exact (et_little (S:={9,3}) hd (by decide : 1 < 9) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_10 : etW D 10 ≤ 1/9 := by
  exact (et_little (S:={10}) hd (by decide : 1 < 10) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_11 : etW D 11 ≤ 1/10 := by
  exact (et_little (S:={11}) hd (by decide : 1 < 11) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_12 : etW D 12 ≤ 1/11 := by
  exact (et_little (S:={12}) hd (by decide : 1 < 12) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_13 : etW D 13 ≤ 1/12 := by
  exact (et_little (S:={13}) hd (by decide : 1 < 13) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_14 : etW D 14 ≤ 1/13 := by
  exact (et_little (S:={14}) hd (by decide : 1 < 14) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_16 : etW D 16 ≤ 1/15+1/3 := by
  exact (et_little (S:={16,4}) hd (by decide : 1 < 16) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_17 : etW D 17 ≤ 1/16 := by
  exact (et_little (S:={17}) hd (by decide : 1 < 17) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_27 : etW D 27 ≤ 1/26+1/2 := by
  exact (et_little (S:={27,3}) hd (by decide : 1 < 27) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_28 : etW D 28 ≤ 1/27 := by
  exact (et_little (S:={28}) hd (by decide : 1 < 28) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_29 : etW D 29 ≤ 1/28 := by
  exact (et_little (S:={29}) hd (by decide : 1 < 29) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_81 : etW D 81 ≤ 1/80+1/8+1/2 := by
  exact (et_little (S:={81,9,3}) hd (by decide : 1 < 81) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_82 : etW D 82 ≤ 1/81 := by
  exact (et_little (S:={82}) hd (by decide : 1 < 82) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

lemma et_little_83 : etW D 83 ≤ 1/82 := by
  exact (et_little (S:={83}) hd (by decide : 1 < 83) (by decide) (by decide)
    (by decide) (by decide)).trans (by norm_num [etWeight])

end

lemma et_reject_2 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 2 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_2 hd,et_little_3 hd]

lemma et_reject_4 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 4 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_4 hd,et_little_5 hd]

lemma et_reject_5 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 5 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_5 hd,et_little_6 hd]

lemma et_reject_6 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 6 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_6 hd,et_little_7 hd]

lemma et_reject_7 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 7 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_7 hd,et_little_8 hd]

lemma et_reject_8 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 8 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_8 hd,et_little_9 hd]

lemma et_reject_16 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 16 ≤ 1) : False := by
  have hh := et_mass hd hs hy 2
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_16 hd,et_little_17 hd]

lemma et_reject_27 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 27 ≤ 1) : False := by
  have hh := et_mass hd hs hy 3
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_27 hd,et_little_28 hd,et_little_29 hd]

lemma et_reject_81 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 81 ≤ 1) : False := by
  have hh := et_mass hd hs hy 3
  norm_num [sum_range_succ] at hh
  linarith only [hh,et_little_81 hd,et_little_82 hd,et_little_83 hd]

lemma et_cases {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) {y : ℕ} (hy : etCost D y ≤ 1)
    (hy' : 1 < y) : y = 3 ∨ y = 9 := by
  have hh := et_small hd hs hy
  by_contra! h
  have hx : y=2 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 ∨ y=8 ∨ y=16 ∨ y=27 ∨ y=81 := by omega
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact et_reject_2 hd hs hy
  · exact et_reject_4 hd hs hy
  · exact et_reject_5 hd hs hy
  · exact et_reject_6 hd hs hy
  · exact et_reject_7 hd hs hy
  · exact et_reject_8 hd hs hy
  · exact et_reject_16 hd hs hy
  · exact et_reject_27 hd hs hy
  · exact et_reject_81 hd hs hy

lemma et_weight_le {D S : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (h : S ⊆ D) :
    ∑ d ∈ S, etWeight d ≤ 1 := by
  rw [hs]
  exact sum_le_sum_of_subset_of_nonneg h (fun d hd' _ => (et_weight_pos (hd _ hd')).le)

lemma et_inserted {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) {m z : ℕ} {a : ℚ}
    (hm : 3 ≤ m) (h : m ∉ D) (he : ∃ j : ℕ, m^j=z)
    (hw : ∀ {S : Finset ℕ}, (∀ d ∈ S, 3 ≤ d) → etW S z ≤ a) :
    etWeight m + etW D z ≤ a := by
  classical
  have hh : ∀ d ∈ insert m D, 3 ≤ d := by
    intro d h'
    rcases mem_insert.mp h' with rfl|h'
    · exact hm
    · exact hd _ h'
  have hu := hw hh
  unfold etW at hu ⊢
  rw [filter_insert,ite_eq_left he,sum_insert
    (show m ∉ D.filter (fun d => ∃ j : ℕ, d^j=z) from fun h' => h (mem_filter.mp h').1)] at hu
  exact hu

lemma et_confirm_9 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 9 ≤ 1) :
    False := by
  have hh := et_mass hd hs hy 5
  norm_num [sum_range_succ] at hh
  have hw9 := et_little_9 hd
  have hw10 := et_little_10 hd
  have hw11 := et_little_11 hd
  have hw12 := et_little_12 hd
  have hw13 := et_little_13 hd
  have h3 : 3 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 3) h ⟨2,by decide⟩ (fun h' => et_little_9 h'))
    norm_num [etWeight] at how
    linarith
  have h9 : 9 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 9) h ⟨1,by decide⟩ (fun h' => et_little_9 h'))
    norm_num [etWeight] at how
    linarith
  have h10 : 10 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 10) h ⟨1,by decide⟩ (fun h' => et_little_10 h'))
    norm_num [etWeight] at how
    linarith
  have h11 : 11 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 11) h ⟨1,by decide⟩ (fun h' => et_little_11 h'))
    norm_num [etWeight] at how
    linarith
  have h12 : 12 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 12) h ⟨1,by decide⟩ (fun h' => et_little_12 h'))
    norm_num [etWeight] at how
    linarith
  have hz13 : etW D 13 ≤ 0 := by
    have h : 13 ∉ D := by
      intro hx
      have hsum := et_weight_le hd hs (S:={13,3,9,10,11,12})
        (by simp [insert_subset_iff,singleton_subset_iff,hx,h3,h9,h10,h11,h12])
      norm_num [etWeight] at hsum
    have how := (et_inserted hd (by decide : 3 ≤ 13) h ⟨1,by decide⟩ (fun h' => et_little_13 h'))
    norm_num [etWeight] at how
    linarith
  have hz14 : etW D 14 ≤ 0 := by
    have h : 14 ∉ D := by
      intro hx
      have hsum := et_weight_le hd hs (S:={14,3,9,10,11,12})
        (by simp [insert_subset_iff,singleton_subset_iff,hx,h3,h9,h10,h11,h12])
      norm_num [etWeight] at hsum
    have how := (et_inserted hd (by decide : 3 ≤ 14) h ⟨1,by decide⟩ (fun h' => et_little_14 h'))
    norm_num [etWeight] at how
    linarith
  have hx := et_mass hd hs hy 6
  norm_num [sum_range_succ] at hx
  linarith

lemma et_confirm_3 {D : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hy : etCost D 3 ≤ 1) :
    D = {3,4,7} := by
  have hh := et_mass hd hs hy 3
  norm_num [sum_range_succ] at hh
  have hw3 := et_little_3 hd
  have hw4 := et_little_4 hd
  have hw5 := et_little_5 hd
  have h3 : 3 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 3) h ⟨1,by decide⟩ (fun h' => et_little_3 h'))
    norm_num [etWeight] at how
    linarith
  have h4 : 4 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 4) h ⟨1,by decide⟩ (fun h' => et_little_4 h'))
    norm_num [etWeight] at how
    linarith
  have hz5 : etW D 5 ≤ 0 := by
    have h : 5 ∉ D := by
      intro hx
      have hsum := et_weight_le hd hs (S:={5,3,4})
        (by simp [insert_subset_iff,singleton_subset_iff,hx,h3,h4])
      norm_num [etWeight] at hsum
    have how := (et_inserted hd (by decide : 3 ≤ 5) h ⟨1,by decide⟩ (fun h' => et_little_5 h'))
    norm_num [etWeight] at how
    linarith
  have hz6 : etW D 6 ≤ 0 := by
    have h : 6 ∉ D := by
      intro hx
      have hsum := et_weight_le hd hs (S:={6,3,4})
        (by simp [insert_subset_iff,singleton_subset_iff,hx,h3,h4])
      norm_num [etWeight] at hsum
    have how := (et_inserted hd (by decide : 3 ≤ 6) h ⟨1,by decide⟩ (fun h' => et_little_6 h'))
    norm_num [etWeight] at how
    linarith
  have hx := et_mass hd hs hy 5
  norm_num [sum_range_succ] at hx
  have h7 : 7 ∈ D := by
    by_contra h
    have how := (et_inserted hd (by decide : 3 ≤ 7) h ⟨1,by decide⟩ (fun h' => et_little_7 h'))
    norm_num [etWeight] at how
    linarith
  have hsub : ({3,4,7} : Finset ℕ) ⊆ D := by simp [insert_subset_iff,singleton_subset_iff,h3,h4,h7]
  refine Subset.antisymm ?_ hsub
  intro d hmem
  by_contra! h
  have hsum := et_weight_le hd hs (insert_subset hmem hsub)
  rw [sum_insert h] at hsum
  have he : ∑ d ∈ ({3,4,7} : Finset ℕ), etWeight d = 1 := by norm_num [etWeight]
  rw [he] at hsum
  linarith only [hsum,et_weight_pos (hd _ hmem)]

theorem ep_T_extra (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 = ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (y : ℕ) (hy : 1 < y) :
    (y+1 ≤ ∑ a ∈ epCoins D 0 y, epValue a) ∨ (y = 3 ∧ D = {3,4,7}) := by
  by_cases h : y+1 ≤ ∑ a ∈ epCoins D 0 y, epValue a
  · exact Or.inl h
  have hc : etCost D y ≤ 1 := et_cost hd hs (by omega)
  rcases et_cases hd hs hc hy with rfl|rfl
  · exact Or.inr ⟨rfl,et_confirm_3 hd hs hc⟩
  · exact (et_confirm_9 hd hs hc).elim

end EPTExtra

section EATorus
open Finset

lemma ea_visit {E : Type*} [NormedAddCommGroup E] [CompactSpace E] (v : E)
    (z : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ t : ℕ, ∃ j < R, ‖(t+j) • v - z • v‖ ≤ ε := by
  let f : ℕ → E := fun n => n • v
  have ht : TotallyBounded (Set.range f) :=
    TotallyBounded.subset (Set.subset_univ _) isCompact_univ.totallyBounded
  obtain ⟨s,hs,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded ht ε hε
  have hrep : ∀ x ∈ s, ∃ n : ℕ, f n = x := fun x h => hs h
  choose! g hg using hrep
  obtain ⟨R,hR⟩ := (hfin.image g).bddAbove
  refine ⟨R+z+1,by omega,?_⟩
  intro t
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hcover (Set.mem_range_self (t+R)))
  obtain ⟨hxs,hxt⟩ := Set.mem_iUnion.mp hx
  have hle : g x ≤ R := hR (Set.mem_image_of_mem g hxs)
  refine ⟨R-g x+z,by omega,?_⟩
  rw [← hg _ hxs,Metric.mem_ball,dist_eq_norm] at hxt
  rw [← Nat.add_assoc, add_smul,add_sub_cancel_right,
    show t+(R-g x)=t+R-g x by omega, sub_nsmul _ (by omega), ← sub_eq_add_neg]
  exact hxt.le

lemma ea_small {E : Type*} [NormedAddCommGroup E] [CompactSpace E] (v : E)
    {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, 0 < n ∧ ‖n • v‖ ≤ ε := by
  obtain ⟨_,_,h⟩ := ea_visit v 0 hε
  obtain ⟨j,_,hj⟩ := h 1
  rw [zero_smul,sub_zero] at hj
  exact ⟨_,by omega,hj⟩

lemma ea_int_cast (a : ℤ) : ((a:ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff 1).mpr ⟨a,by simp [zsmul_eq_mul]⟩

lemma ea_lift (v : UnitAddCircle) :
    ∃ x : ℝ, (x : UnitAddCircle) = v ∧ |x| = ‖v‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective v
  refine ⟨x - round x,?_,UnitAddCircle.norm_eq.symm⟩
  rw [AddCircle.coe_sub,ea_int_cast,sub_zero]

lemma ea_nsmul (v : UnitAddCircle) {k : ℕ} (h : (k:ℝ)*‖v‖ ≤ 1/2) :
    ‖k • v‖ = (k:ℝ)*‖v‖ := by
  obtain ⟨x,hx,hx'⟩ := ea_lift v
  have hp : |k • x| = (k:ℝ)*‖v‖ := by
    rw [nsmul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)),hx']
  have hh : ‖((k • x : ℝ) : UnitAddCircle)‖ = |k • x| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one,hp]; exact h)
  rwa [AddCircle.coe_nsmul,hx,hp] at hh

lemma ea_nsmul_pi {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle)
    {k : ℕ} (h : (k:ℝ)*‖v‖ ≤ 1/2) : ‖k • v‖ = (k:ℝ)*‖v‖ := by
  refine le_antisymm norm_nsmul_le ?_
  by_cases hk : k = 0
  · simp [hk]
  have hk' : (0:ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [mul_comm, ← le_div_iff₀ hk',pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [le_div_iff₀ hk',mul_comm, ← ea_nsmul (v i)
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hk'.le).trans h)]
  exact norm_le_pi_norm (k • v) i

lemma ea_tiny {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle)
    (hv : ∀ k : ℕ, 0 < k → k • v ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ t : ℕ, δ ≤ ‖t • v‖ ∧ ‖t • v‖ ≤ 2*δ := by
  obtain ⟨n,hn,hv'⟩ := ea_small v hδ
  have hpos : 0 < ‖n • v‖ := norm_pos_iff.mpr (hv n hn)
  obtain ⟨k,hk⟩ := exists_nat_gt (δ / ‖n • v‖)
  have he : ∃ k : ℕ, δ ≤ (k:ℝ)*‖n • v‖ := ⟨k,((div_lt_iff₀ hpos).mp hk).le⟩
  let j := Nat.find he
  have hj : δ ≤ (j:ℝ)*‖n • v‖ := Nat.find_spec he
  have hj0 : 1 ≤ j := by
    by_contra! h
    rw [show j=0 by omega,Nat.cast_zero,zero_mul] at hj
    linarith
  have hu : (j:ℝ)*‖n • v‖ ≤ 2*δ := by
    have hh := Nat.find_min he (show j-1 < j by omega)
    rw [Nat.cast_sub hj0,Nat.cast_one] at hh
    linarith
  refine ⟨j*n,?_⟩
  rw [mul_smul,ea_nsmul_pi _ (by linarith : (j:ℝ)*‖n • v‖ ≤ 1/2)]
  exact ⟨hj,hu⟩

end EATorus

section EARecord
open Finset

def EARecord (x : UnitAddCircle) (Q : ℕ) : Prop :=
  0 < Q ∧ ∀ m : ℕ, 0 < m → m < Q → ‖Q • x‖ < ‖m • x‖

lemma ea_record (x : UnitAddCircle) (hx : ∀ m : ℕ, 0 < m → m • x ≠ 0) (N : ℕ) :
    ∃ Q : ℕ, N < Q ∧ EARecord x Q := by
  let s := Icc 1 (N+1)
  have hs : s.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image s (fun m => ‖m • x‖) hs
  have hp := norm_pos_iff.mpr (hx _ (mem_Icc.mp hr).1)
  obtain ⟨n,hn,hn'⟩ := ea_small x (half_pos hp)
  have hh : ∃ q : ℕ, 0 < q ∧ ‖q • x‖ < ‖r • x‖ := ⟨n,hn,by linarith⟩
  let Q := Nat.find hh
  have hQ : 0 < Q ∧ ‖Q • x‖ < ‖r • x‖ := Nat.find_spec hh
  have hN : N < Q := by
    by_contra! h
    exact hQ.2.not_ge (hmin _ (mem_Icc.mpr ⟨hQ.1,by omega⟩))
  exact ⟨Q,hN,hQ.1,fun m hm hlt =>
    hQ.2.trans_le (le_of_not_gt (fun h => Nat.find_min hh hlt ⟨hm,h⟩))⟩

lemma ea_spacing {x : UnitAddCircle} {Q m : ℕ} (h : EARecord x Q)
    (hm : 0 < m) (hmQ : m < Q) : 1 ≤ 2*(Q:ℝ)*‖m • x‖ := by
  obtain ⟨α,rfl,_⟩ := ea_lift x
  have hr := h.2 m hm hmQ
  rw [← AddCircle.coe_nsmul,← AddCircle.coe_nsmul,nsmul_eq_mul,nsmul_eq_mul,
    UnitAddCircle.norm_eq,UnitAddCircle.norm_eq] at hr
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]
  let p := round ((m:ℝ)*α)
  let q := round ((Q:ℝ)*α)
  let u := (m:ℝ)*α-p
  let v := (Q:ℝ)*α-q
  change |v| < |u| at hr
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hmQ' : (m:ℝ) ≤ Q := by exact_mod_cast hmQ.le
  let z : ℤ := Q*p-m*q
  have he : (z:ℝ) = (m:ℝ)*v-Q*u := by
    unfold z u v
    push_cast
    ring
  have hlt : (m:ℝ)*|v| < (Q:ℝ)*|u| :=
    (mul_lt_mul_of_pos_left hr hm').trans_le (mul_le_mul_of_nonneg_right hmQ' (abs_nonneg _))
  have hz : z ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    have hh := congrArg abs (sub_eq_zero.mp he.symm)
    rw [abs_mul,abs_mul,abs_of_nonneg hm'.le,
      abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ))] at hh
    exact hlt.ne hh
  have h1 : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [he] at h1
  have h2 := h1.trans (abs_sub _ _)
  rw [abs_mul,abs_mul,abs_of_nonneg hm'.le,
    abs_of_nonneg (by positivity : 0 ≤ (Q:ℝ))] at h2
  change 1 ≤ 2*(Q:ℝ)*|u|
  linarith

lemma ea_span {S : Finset ℕ} (f : ℕ → ℝ) {r w : ℝ} (_hr : 0 < r)
    (hspan : ∀ i ∈ S, ∀ j ∈ S, f i - f j ≤ w)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r ≤ |f i - f j|) (hne : S.Nonempty) :
    ((S.card:ℝ)-1)*r ≤ w := by
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    obtain ⟨x,hx,hmin⟩ := exists_min_image S f hne
    by_cases h : (S.erase x).Nonempty
    · have hsp : ∀ i ∈ S.erase x, ∀ j ∈ S.erase x, f i - f j ≤ w-r := by
        intro i hi j hj
        have h₁ := hspan _ (mem_of_mem_erase hi) _ hx
        have h₂ := hsep _ (mem_of_mem_erase hj) _ hx (mem_erase.mp hj).1
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ (mem_of_mem_erase hj)))] at h₂
        linarith
      have hh := ih (S.erase x) (erase_ssubset hx) hsp
        (fun i hi j hj => hsep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)) h
      rw [card_erase_of_mem hx,Nat.cast_sub (card_pos.mpr hne),Nat.cast_one] at hh
      linarith
    have hs : S.card = 1 := by
      have hx' := card_erase_add_one hx
      rw [not_nonempty_iff_eq_empty.mp h,card_empty] at hx'
      omega
    rw [hs,Nat.cast_one,sub_self,zero_mul]
    simpa using hspan _ hx _ hx

end EARecord

section EABounds
open Finset

lemma ea_norm_cast (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le x 0

lemma ea_far_card {x : UnitAddCircle} {Q : ℕ} (h : EARecord x Q) {S : Finset ℕ}
    (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hs : ∀ i ∈ S, 0 < i+m ∧ i+m < Q ∧ ‖(i+m) • x‖ ≤ δ) :
    (S.card:ℝ) ≤ 6*Q*δ := by
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity
  choose g hg hn' using fun i : ℕ => ea_lift ((i+m) • x)
  let f (i : ℕ) := 2*(Q:ℝ)*g i
  have hh (i : ℕ) (hi : i ∈ S) : |g i| ≤ δ := (hn' _).trans_le (hs i hi).2.2
  have hsp : ∀ i ∈ S, ∀ j ∈ S, f i - f j ≤ 4*Q*δ := by
    intro i hi j hj
    have hu : g i - g j ≤ 2*δ := by
      have := abs_le.mp (hh i hi)
      have := abs_le.mp (hh j hj)
      linarith
    unfold f
    linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) Q)]
  have he (i : ℕ) (hi : i ∈ S) (j : ℕ) (hji : j < i) : 1 ≤ |f i - f j| := by
    have h₁ := ea_spacing h (show 0 < i-j by omega) (by have := hs i hi; omega)
    have h₂ : ‖(i-j) • x‖ ≤ |g i-g j| := by
      have h' := ea_norm_cast (g i-g j)
      rw [AddCircle.coe_sub,hg,hg] at h'
      rw [sub_nsmul x hji.le,←sub_eq_add_neg]
      simpa only [add_smul,add_sub_add_right_eq_sub] using h'
    unfold f
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(Q:ℝ))]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |f i - f j| := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · rw [abs_sub_comm]; exact he _ hj _ hlt
    · exact he _ hi _ hlt
  have h₁ := ea_span f (by norm_num : (0:ℝ)<1) hsp hsep hn
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hip,hiq,hix⟩ := hs i hi
  have h₂ := (ea_spacing h hip hiq).trans
    (mul_le_mul_of_nonneg_left hix (by positivity))
  linarith

lemma ea_difference {E : Type*} [NormedAddCommGroup E] (v : E)
    {i j : ℕ} (hij : j ≤ i) (n t m : ℕ) :
    ((n+i*t+m) • v) - ((n+j*t+m) • v) = (i-j) • (t • v) := by
  rw [sub_nsmul _ hij,← sub_eq_add_neg,← mul_smul,←mul_smul]
  simp only [add_smul,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]

lemma ea_local_card {ι : Type*} [Fintype ι] (v : ι → UnitAddCircle) {J t : ℕ}
    {S : Finset ℕ} (n m : ℕ) {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    (h₁ : ε ≤ 4*J*‖t • v‖) (h₂ : (J:ℝ)*‖t • v‖ ≤ 1/2)
    (hs : ∀ i ∈ S, i < J ∧ ‖(n+i*t+m) • v‖ ≤ δ) :
    (S.card:ℝ) ≤ 1+(8*J/ε)*δ := by
  by_cases hn : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity
  have hp : 0 < ‖t • v‖ := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*(J:ℝ)) h
    linarith
  let f (i : ℕ) := (i:ℝ)*‖t • v‖
  have hsp : ∀ i ∈ S, ∀ j ∈ S, f i - f j ≤ 2*δ := by
    intro i hi j hj
    rcases le_total i j with hij|hji
    · have hle : f i ≤ f j := mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hp.le
      linarith
    have hle : ((i-j:ℕ):ℝ)*‖t • v‖ ≤ 1/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le _ _).trans (hs _ hi).1.le)
        hp.le).trans h₂
    have hh := norm_sub_le ((n+i*t+m) • v) ((n+j*t+m) • v)
    rw [ea_difference v hji,ea_nsmul_pi _ hle,Nat.cast_sub hji] at hh
    unfold f
    linarith only [hh,(hs i hi).2,(hs j hj).2]
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ‖t • v‖ ≤ |f i - f j| := by
    intro i _ j _ hij
    unfold f
    rw [← sub_mul,abs_mul,abs_of_pos hp]
    have hle : (1:ℝ) ≤ |(i:ℝ)-j| := by
      rcases lt_or_gt_of_ne hij with h|h
      · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
        linarith [neg_le_abs ((i:ℝ)-j)]
      · have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
        linarith [le_abs_self ((i:ℝ)-j)]
    exact le_mul_of_one_le_left hp.le hle
  have hspan := ea_span f hp hsp hsep hn
  have hcard : (0:ℝ) ≤ S.card-1 := sub_nonneg.mpr (by exact_mod_cast card_pos.mpr hn)
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ hε]
  linarith only [mul_le_mul_of_nonneg_left h₁ hcard,
    mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg (α:=ℝ) J)]

end EABounds

section EACombi
open Finset

noncomputable def eaSet (S : Finset ℕ) (p : ℕ → Prop) : Finset ℕ := by
  classical
  exact S.filter p

lemma ea_mem {S : Finset ℕ} {p : ℕ → Prop} {n : ℕ} :
    n ∈ eaSet S p ↔ n ∈ S ∧ p n := by classical exact mem_filter

lemma ea_remove (S R : Finset ℕ) (g : ℕ → Prop) (b : ℕ → ℕ → Prop)
    (h : ∀ i ∈ S, ¬g i → ∃ m ∈ R, b i m) :
    (S.card:ℝ) ≤ ((eaSet S g).card:ℝ) + ∑ m ∈ R, ((eaSet S (fun i => b i m)).card:ℝ) := by
  classical
  have hs : S ⊆ eaSet S g ∪ R.biUnion (fun m => eaSet S (fun i => b i m)) := by
    intro i hi
    by_cases hg : g i
    · exact mem_union.mpr (Or.inl (ea_mem.mpr ⟨hi,hg⟩))
    obtain ⟨m,hm,hb⟩ := h _ hi hg
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨m,hm,ea_mem.mpr ⟨hi,hb⟩⟩))
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

lemma ea_transfer {S U : Finset ℕ} {J K : ℕ} (x : ℕ → ℕ) (p g : ℕ → Prop)
    (hJ : 0 < J) (hs : ∀ i ∈ S, ∀ j < J, i+x j ∈ U)
    (hg : ∀ i ∈ S, p i → J ≤ K*(eaSet (range J) (fun j => g (i+x j))).card) :
    (eaSet S p).card ≤ K*(eaSet U g).card := by
  classical
  have hc (j : ℕ) (hj : j ∈ range J) :
      (eaSet (eaSet S p) (fun i => g (i+x j))).card ≤ (eaSet U g).card := by
    apply card_le_card_of_injOn (fun i => i + x j)
    · intro i hi
      obtain ⟨hi,hg'⟩ := ea_mem.mp hi
      exact ea_mem.mpr ⟨hs i (ea_mem.mp hi).1 j (mem_range.mp hj),hg'⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have he :
      ∑ i ∈ eaSet S p, (eaSet (range J) (fun j => g (i+x j))).card =
      ∑ j ∈ range J, (eaSet (eaSet S p) (fun i => g (i+x j))).card := by
    simp only [eaSet,card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ hJ
  calc
    _ = ∑ _ ∈ eaSet S p, J := by simp
    _ ≤ ∑ i ∈ eaSet S p, K*(eaSet (range J) (fun j => g (i+x j))).card :=
      sum_le_sum (fun i hi => hg _ (ea_mem.mp hi).1 (ea_mem.mp hi).2)
    _ = K*(∑ j ∈ range J, (eaSet (eaSet S p) (fun i => g (i+x j))).card) := by
      rw [← mul_sum,he]
    _ ≤ K*(∑ _ ∈ range J, (eaSet U g).card) := Nat.mul_le_mul_left _ (sum_le_sum hc)
    _ = _ := by simp; ring

lemma ea_decay {a H B : ℕ} {C : ℝ} (ha : 2 ≤ a) (hc : 0 ≤ C) :
    (∑ m ∈ Ico H B, C/(a:ℝ)^m) ≤ 2*C/(a:ℝ)^H := by
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0:ℝ) < a := by linarith
  by_cases h : H ≤ B
  swap
  · rw [Ico_eq_empty_of_le (by omega : B ≤ H),sum_empty]
    positivity
  suffices hh : (∑ m ∈ Ico H B, C/(a:ℝ)^m)+2*C/(a:ℝ)^B ≤ 2*C/(a:ℝ)^H from
    (le_add_of_nonneg_right (by positivity)).trans hh
  induction B, h using Nat.le_induction with
  | base => simp
  | succ B h ih =>
    rw [sum_Ico_succ_top h,pow_succ]
    have hx : 2*C/((a:ℝ)^B*a) ≤ C/(a:ℝ)^B := by
      rw [div_mul_eq_div_div,div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ hp]
      linarith only [mul_le_mul_of_nonneg_left ha' hc]
    rw [mul_div_assoc 2 C ((a:ℝ)^B)] at ih
    linarith

end EACombi

section EALocal
open Finset
section
variable {ι : Type*} [Fintype ι]

def eaViable (v : ι → UnitAddCircle) (a : ℕ) (C ε : ℝ) (H z n : ℕ) : Prop :=
  ‖n • v-z • v‖ ≤ ε ∧ ∀ m : ℕ, H ≤ m → C/(a:ℝ)^m < ‖(n+m) • v‖

def eaShort (v : ι → UnitAddCircle) (a : ℕ) (C ε : ℝ) (H z B n : ℕ) : Prop :=
  ‖n • v-z • v‖ ≤ ε ∧ ∀ m ∈ Ico H B, C/(a:ℝ)^m < ‖(n+m) • v‖

lemma ea_moves (v : ι → UnitAddCircle) (hv : ∀ k : ℕ, 0 < k → k • v ≠ 0)
    {a H : ℕ} (ha : 2 ≤ a) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 64*C ≤ ε*(a:ℝ)^H) (z B : ℕ) :
    ∃ J t : ℕ, 0 < J ∧ ∀ n : ℕ, ‖n • v-z • v‖ ≤ ε/2 →
      J ≤ 2*(eaSet (range J) (fun j => eaShort v a C ε H z B (n+j*t))).card := by
  let J := 4*B+1
  have hJ : 0 < J := by unfold J; omega
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hJ' : (0:ℝ) < J := by linarith
  have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  let δ := ε/(4*J)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/4 := by unfold δ; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨t,ht₁,ht₂⟩ := ea_tiny v hv hδ hδ'
  have hu : ε ≤ 4*J*‖t • v‖ := by
    rw [mul_comm (4*(J:ℝ))]
    exact (div_le_iff₀ (by positivity)).mp ht₁
  have hu' : (J:ℝ)*‖t • v‖ ≤ ε/2 := by
    unfold δ at ht₂
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at ht₂
    linarith
  refine ⟨J,t,hJ,?_⟩
  intro n hn
  let g (j : ℕ) := eaShort v a C ε H z B (n+j*t)
  let bad (j m : ℕ) := ‖(n+j*t+m) • v‖ ≤ C/(a:ℝ)^m
  have hbad : ∀ i ∈ range J, ¬g i → ∃ m ∈ Ico H B, bad i m := by
    intro i hi hh
    by_contra! h
    apply hh
    refine ⟨?_,fun m hm => lt_of_not_ge (h m hm)⟩
    rw [add_smul,mul_smul,add_comm,add_sub_assoc]
    refine (norm_add_le _ _).trans ?_
    have hle : (i:ℝ)*‖t • v‖ ≤ ε/2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le)
        (norm_nonneg _)).trans hu'
    have hle' := (norm_nsmul_le (a:=t • v) (n:=i)).trans hle
    linarith
  have he := ea_remove (range J) (Ico H B) g bad hbad
  rw [card_range] at he
  have hx (m : ℕ) :
      ((eaSet (range J) (fun i => bad i m)).card:ℝ) ≤ 1+(8*J/ε)*(C/(a:ℝ)^m) := by
    refine ea_local_card v n m (by positivity) hε hu (by linarith) ?_
    intro i hi
    obtain ⟨hi,hb⟩ := ea_mem.mp hi
    exact ⟨mem_range.mp hi,hb⟩
  have hx' := sum_le_sum (s:=Ico H B) (fun m _ => hx m)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←mul_sum,Nat.card_Ico] at hx'
  have hB : ((B-H:ℕ):ℝ) ≤ J/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
    exact_mod_cast (show (B-H)*4 ≤ J by unfold J; omega)
  have hdec : (8*J/ε)*(∑ m ∈ Ico H B, C/(a:ℝ)^m) ≤ J/4 := by
    refine (mul_le_mul_of_nonneg_left (ea_decay ha hC) (by positivity)).trans ?_
    field_simp
    linarith only [ht]
  change J ≤ 2*(eaSet (range J) g).card
  have hh : (J:ℝ) ≤ 2*(eaSet (range J) g).card := by linarith
  exact_mod_cast hh

lemma ea_local (v : ι → UnitAddCircle) (hv : ∀ k : ℕ, 0 < k → k • v ≠ 0)
    {a H : ℕ} (ha : 2 ≤ a) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 64*C ≤ ε*(a:ℝ)^H) (z : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ B : ℕ, ∃ U : ℕ, ∀ t N : ℕ, U ≤ N →
      N ≤ K*(eaSet (Ico t (t+4*N)) (eaShort v a C ε H z B)).card := by
  obtain ⟨R,hR,hr⟩ := ea_visit v z (half_pos hε)
  refine ⟨R*2,by omega,?_⟩
  intro B
  obtain ⟨J,u,hJ,hmove⟩ := ea_moves v hv ha hC hε hε' ht z B
  refine ⟨R+J*u,?_⟩
  intro t N hN
  let p (n : ℕ) := ‖n • v-z • v‖ ≤ ε/2
  have hs : ∀ i ∈ Ico t (t+N), ∀ j < R, i+j ∈ Ico t (t+2*N) := by
    intro i hi j hj
    rw [mem_Ico] at hi ⊢
    omega
  have hg : ∀ i ∈ Ico t (t+N), True → R ≤ R*(eaSet (range R) (fun j => p (i+j))).card := by
    intro i _ _
    apply Nat.le_mul_of_pos_right
    obtain ⟨j,hj,h⟩ := hr i
    exact card_pos.mpr ⟨j,ea_mem.mpr ⟨mem_range.mpr hj,h⟩⟩
  have h₁ := ea_transfer (fun j => j) (fun _ => True) p hR hs hg
  have he : eaSet (Ico t (t+N)) (fun _ => True) = Ico t (t+N) := by ext; simp [ea_mem]
  rw [he,Nat.card_Ico,Nat.add_sub_cancel_left] at h₁
  have hs' : ∀ i ∈ Ico t (t+2*N), ∀ j < J, i+j*u ∈ Ico t (t+4*N) := by
    intro i hi j hj
    rw [mem_Ico] at hi ⊢
    have := Nat.mul_le_mul_right u hj.le
    omega
  have h₂ := ea_transfer (fun j => j*u) p (eaShort v a C ε H z B) hJ hs' (fun i _ => hmove i)
  rw [mul_assoc]
  exact h₁.trans (Nat.mul_le_mul_left _ h₂)

end
end EALocal

section EAFinal
open Finset Filter
section
variable {ι : Type*} [Fintype ι]

lemma ea_far {v : ι → UnitAddCircle} {d : ι} {Q N : ℕ} (hQ : EARecord (v d) Q)
    {a : ℕ} (ha : 2 ≤ a) {C ε : ℝ} (hC : 0 ≤ C)
    (hx : ∀ n : ℕ, N ≤ n → ∀ m : ℕ, ‖(n+m) • v‖ ≤ C/(a:ℝ)^m → n+m ≤ 16*n)
    (H z B : ℕ) {S : Finset ℕ}
    (hs : ∀ n ∈ S, 0 < n ∧ N ≤ n ∧ 16*n < Q) :
    ((eaSet S (eaShort v a C ε H z B)).card:ℝ) ≤
      ((eaSet S (eaViable v a C ε H z)).card:ℝ) + 6*Q*(2*C/(a:ℝ)^B) := by
  let T := eaSet S (eaShort v a C ε H z B)
  let bad (n m : ℕ) := ‖(n+m) • v‖ ≤ C/(a:ℝ)^m
  have hb : ∀ i ∈ T, ¬eaViable v a C ε H z i → ∃ m ∈ Ico B Q, bad i m := by
    intro i hi hg
    obtain ⟨hi,hg'⟩ := ea_mem.mp hi
    obtain ⟨_,hN,hq⟩ := hs i hi
    by_contra! h
    apply hg
    refine ⟨hg'.1,?_⟩
    intro m hm
    by_contra! hle
    have hu := hx i hN m hle
    have hlo : B ≤ m := le_of_not_gt (fun hm' => (hg'.2 m (mem_Ico.mpr ⟨hm,hm'⟩)).not_ge hle)
    exact h m (mem_Ico.mpr ⟨hlo,by omega⟩) hle
  have he := ea_remove T (Ico B Q) (eaViable v a C ε H z) bad hb
  have heq : eaSet T (eaViable v a C ε H z) = eaSet S (eaViable v a C ε H z) := by
    ext n
    rw [ea_mem,ea_mem,ea_mem]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1,fun m hm => h.2.2 m (mem_Ico.mp hm).1⟩,h.2⟩⟩
  rw [heq] at he
  refine he.trans (add_le_add le_rfl ?_)
  have ha' : 0 < a := by omega
  have hc (m : ℕ) :
      ((eaSet T (fun i => bad i m)).card:ℝ) ≤ 6*Q*(C/(a:ℝ)^m) := by
    refine ea_far_card hQ m (by positivity) ?_
    intro i hi
    obtain ⟨hi,hb'⟩ := ea_mem.mp hi
    obtain ⟨hp,hN,hq⟩ := hs _ (ea_mem.mp hi).1
    have hu := (hx _ hN _ hb').trans_lt hq
    exact ⟨by omega,hu,(norm_le_pi_norm ((i+m) • v) d).trans hb'⟩
  refine (sum_le_sum (s:=Ico B Q) (fun m _ => hc m)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (ea_decay ha hC) (by positivity)

lemma ea_retain {N K Q M a B s t : ℕ} {C : ℝ} (ha : 2 ≤ a) (hc : 0 ≤ C)
    (hQ : Q ≤ 2*M*N) (hB : 48*(K:ℝ)*M*C ≤ (a:ℝ)^B)
    (hs : N ≤ K*s) (ht : (s:ℝ) ≤ t + 6*Q*(2*C/(a:ℝ)^B)) :
    4*N ≤ 8*K*t := by
  have hh : (2:ℝ)*K*(6*Q*(2*C/(a:ℝ)^B)) ≤ N := by
    have ha' : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    rw [← mul_div_assoc,←mul_div_assoc,div_le_iff₀ (by positivity)]
    have hQ' : (Q:ℝ) ≤ 2*M*N := by exact_mod_cast hQ
    linarith only [mul_le_mul_of_nonneg_left hQ' (show 0 ≤ (K:ℝ)*C by positivity),
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α:=ℝ) N)]
  have hs' : (N:ℝ) ≤ K*s := by exact_mod_cast hs
  have h : (4:ℝ)*N ≤ 8*K*t := by
    linarith only [hh,hs',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) K)]
  exact_mod_cast h

theorem ep_sync_windows (v : ι → UnitAddCircle) (d : ι)
    (hd : ∀ k : ℕ, 0 < k → k • v d ≠ 0)
    {a H : ℕ} (ha : 2 ≤ a) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 64*C ≤ ε*(a:ℝ)^H) (z : ℕ)
    (hx : ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ‖(n+m) • v‖ ≤ C/(a:ℝ)^m → n+m ≤ 16*n) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ P J : ℕ, ∃ Q : ℕ, J ≤ Q ∧
      ∀ t : ℕ, Q ≤ t → t ≤ P*Q →
        Q ≤ K*(eaSet (Ico t (t+Q)) (eaViable v a C ε H z)).card := by
  have hv : ∀ k : ℕ, 0 < k → k • v ≠ 0 := by
    intro k hk he
    exact hd k hk (congrFun he d)
  obtain ⟨K,hK,hlocal⟩ := ea_local v hv ha hC hε hε' ht z
  obtain ⟨N₀,hx'⟩ := eventually_atTop.1 hx
  refine ⟨8*K,by omega,?_⟩
  intro P J
  let M := 64*(P+1)
  have hM : 0 < M := by unfold M; omega
  have ha' : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  obtain ⟨B,hB⟩ := pow_unbounded_of_one_lt (48*(K:ℝ)*M*C) ha'
  obtain ⟨U,hU⟩ := hlocal B
  obtain ⟨q,hq,hrec⟩ := ea_record (v d) hd ((J+U+N₀+1)*M)
  let N := q/M
  have hN : J+U+N₀+1 ≤ N := (Nat.le_div_iff_mul_le hM).mpr hq.le
  have hq' : M*N ≤ q := Nat.mul_div_le _ _
  have hq'' : q ≤ 2*M*N := by
    have hh : q < M*(N+1) := Nat.lt_mul_div_succ _ hM
    have hh' : M*(N+1) ≤ M*(N+N) := Nat.mul_le_mul_left _ (by omega)
    exact (hh.le.trans hh').trans (le_of_eq (by ring))
  refine ⟨4*N,by omega,?_⟩
  intro t ht' htp
  refine ea_retain ha hC hq'' hB.le (hU t N (by omega)) ?_
  refine ea_far hrec ha hC hx' H z B ?_
  intro n hn
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
  have hh : P*(4*N)+4*N = 4*(P+1)*N := by ring
  have hmn : M*N = 16*(4*(P+1)*N) := by unfold M; ring
  omega

end
end EAFinal

section EARatio
open Real Filter

noncomputable def eaRay (a d : ℕ) : UnitAddCircle := ↑(log a / log d)

noncomputable def eaRotation (D : Finset ℕ) (a : ℕ) (d : D) : UnitAddCircle := eaRay a d.val

lemma ea_log_dist {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) := by
  have hh := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne',le_sub_iff_add_le,le_div_iff₀ hx] at hh
  linarith

lemma ea_log_abs {x y Z : ℝ} (hx : 0 < x) (hy : 0 < y) (hx' : x ≤ Z) (hy' : y ≤ Z) :
    |x-y| ≤ Z*|log x-log y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (ea_log_dist hx hy).trans
      (mul_le_mul hx' (le_abs_self _) (sub_nonneg.mpr (log_le_log hy h)) (hx.trans_le hx').le)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm]
    exact (ea_log_dist hy hx).trans
      (mul_le_mul hy' (le_abs_self _) (sub_nonneg.mpr (log_le_log hx h)) (hy.trans_le hy').le)

lemma ea_round_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ round x := by
  by_contra! h
  have h' : (round x:ℝ) ≤ -1 := by exact_mod_cast (show round x ≤ -1 by omega)
  linarith [(abs_le.mp (abs_sub_round x)).2]

lemma ea_round_pow {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (r : ℕ) :
    ∃ j : ℕ, (d:ℝ)^j ≤ d*(a:ℝ)^r ∧
      |log ((a:ℝ)^r) - log ((d:ℝ)^j)| = log d * ‖r • eaRay a d‖ := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd0 := log_pos hd'
  let x := (r:ℝ)*(log a / log d)
  have hx : 0 ≤ x := mul_nonneg (by positivity) (div_nonneg (log_pos ha').le hd0.le)
  let j := (round x).toNat
  have hj : (j:ℝ) = round x := by exact_mod_cast Int.toNat_of_nonneg (ea_round_nonneg hx)
  have hlog : log ((a:ℝ)^r) - log ((d:ℝ)^j) = log d*(x-round x) := by
    rw [log_pow,log_pow,hj]
    unfold x
    field_simp
  refine ⟨j,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left (abs_le.mp (abs_sub_round x)).1 hd0.le
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
    linarith
  · rw [hlog,abs_mul,abs_of_pos hd0,eaRay,← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]

lemma ea_power_approx {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (r : ℕ) :
    ∃ j : ℕ, ((Nat.dist (a^r) (d^j):ℕ):ℝ) ≤
      d*(a:ℝ)^r * (log d * ‖r • eaRay a d‖) := by
  obtain ⟨j,hj,hlog⟩ := ea_round_pow ha hd r
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hle : (a:ℝ)^r ≤ d*(a:ℝ)^r := le_mul_of_one_le_left (by positivity) hd'.le
  have hh := ea_log_abs (by positivity) (by positivity) hle hj
  rw [hlog] at hh
  refine ⟨j,le_trans (le_of_eq ?_) hh⟩
  rcases le_total (a^r) (d^j) with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,Nat.cast_pow,Nat.cast_pow,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,Nat.cast_pow,Nat.cast_pow,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma ea_not_torsion {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) (r : ℕ) (hr : 0 < r) :
    r • eaRay a d ≠ 0 := by
  intro h
  obtain ⟨j,hj⟩ := ea_power_approx ha hd r
  rw [h,norm_zero,mul_zero,mul_zero] at hj
  have h0 : Nat.dist (a^r) (d^j) ≤ 0 := by exact_mod_cast hj
  unfold Nat.dist at h0
  exact hind r j hr (by omega)

lemma ea_escape {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hind : ∀ i j : ℕ, 0 < i → a^i ≠ d^j) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ‖(n+m) • eaRay a d‖ ≤ C/(a:ℝ)^m → n+m ≤ 16*n := by
  obtain ⟨N,hN⟩ := ep_power_gap ha hd
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd0 := log_pos hd'
  obtain ⟨B,hB⟩ := exists_nat_gt ((d:ℝ)*log d*C)
  filter_upwards [eventually_gt_atTop N, eventually_ge_atTop B] with n hn hn'
  intro m hm
  obtain ⟨j,hj⟩ := ea_power_approx ha hd (n+m)
  have hbase : n+m ≤ a^(n+m) := (n+m).lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _)
  have hgap := hN (n+m) j (by omega) (hind _ _ (by omega))
  have hdn : (d:ℝ)*log d*C ≤ (a:ℝ)^n := hB.le.trans
    (by exact_mod_cast hn'.trans (n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left ha _)))
  have he : ((Nat.dist (a^(n+m)) (d^j):ℕ):ℝ) ≤ (a:ℝ)^(n*2) := by
    refine hj.trans ?_
    calc
      _ ≤ (d:ℝ)*a^(n+m)*(log d*(C/(a:ℝ)^m)) := by gcongr
      _ = ((d:ℝ)*log d*C)*(a:ℝ)^n := by rw [pow_add]; field_simp
      _ ≤ (a:ℝ)^n*(a:ℝ)^n := mul_le_mul_of_nonneg_right hdn (by positivity)
      _ = _ := by rw [pow_mul,pow_two]
  have he' : Nat.dist (a^(n+m)) (d^j) ≤ a^(n*2) := by exact_mod_cast he
  have hh := hgap.trans_le (Nat.pow_le_pow_left he' 8)
  rw [← pow_mul] at hh
  have hlo := (Nat.pow_lt_pow_iff_right ha).mp hh
  omega

end EARatio

section EAPower
open Finset Filter Real

lemma ea_independent {D : Finset ℕ} (hg : D.gcd id = 1) {a : ℕ} (ha : 2 ≤ a) :
    ∃ d ∈ D, ∀ i j : ℕ, 0 < i → a^i ≠ d^j := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have he : ∃ d ∈ D, ¬p ∣ d := by
    by_contra! h
    have hh : p ∣ D.gcd id := Finset.dvd_gcd h
    rw [hg] at hh
    exact hp.not_dvd_one hh
  obtain ⟨d,h,hnd⟩ := he
  refine ⟨d,h,?_⟩
  intro i j hi he'
  have hv := hpa.trans (dvd_pow_self a hi.ne')
  rw [he'] at hv
  exact hnd (hp.dvd_of_dvd_pow hv)

theorem ep_power_windows (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hg : D.gcd id = 1)
    {a H : ℕ} (ha : 2 ≤ a) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε' : ε ≤ 1)
    (ht : 64*C ≤ ε*(a:ℝ)^H) (z : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ P J : ℕ, ∃ Q : ℕ, J ≤ Q ∧
      ∀ t : ℕ, Q ≤ t → t ≤ P*Q →
        Q ≤ K*(eaSet (Ico t (t+Q)) (eaViable (eaRotation D a) a C ε H z)).card := by
  obtain ⟨d,h,hind⟩ := ea_independent hg ha
  have hd' : 2 ≤ d := by have := hd _ h; omega
  refine ep_sync_windows (eaRotation D a) ⟨d,h⟩ ?_ ha hC hε hε' ht z ?_
  · change ∀ k : ℕ, 0 < k → k • eaRay a d ≠ 0
    exact ea_not_torsion ha hd' hind
  filter_upwards [ea_escape ha hd' hind C] with n hn
  intro m hm
  apply hn m
  change ‖((n+m) • eaRotation D a) ⟨d,h⟩‖ ≤ _
  exact (norm_le_pi_norm ((n+m) • eaRotation D a) ⟨d,h⟩).trans hm

lemma ea_ray_reverse {a d : ℕ} (_ha : 2 ≤ a) (hd : 2 ≤ d)
    (r j : ℕ) : log d * ‖r • eaRay a d‖ ≤ |log ((a:ℝ)^r)-log ((d:ℝ)^j)| := by
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd0 := log_pos hd'
  have he : log ((a:ℝ)^r)-log ((d:ℝ)^j) = log d*((r:ℝ)*(log a/log d)-j) := by
    rw [log_pow,log_pow]
    field_simp
  rw [he,abs_mul,abs_of_pos hd0,eaRay,← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]
  refine mul_le_mul_of_nonneg_left ?_ hd0.le
  simpa using round_le ((r:ℝ)*(log a/log d)) (j:ℤ)

lemma ea_log_dist_reverse {x y A K : ℝ} (hA : 0 < A)
    (hx : A ≤ x) (hy : A ≤ y) (hx' : x ≤ A+K) (hy' : y ≤ A+K) :
    A*|log x-log y| ≤ K := by
  have hx0 := hA.trans_le hx
  have hy0 := hA.trans_le hy
  rcases le_total y x with h|h
  · have hh := ea_log_dist hy0 hx0
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hy0 h))]
    refine (mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (log_le_log hy0 h))).trans ?_
    linarith
  · have hh := ea_log_dist hx0 hy0
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (log_le_log hx0 h))]
    refine (mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr (log_le_log hx0 h))).trans ?_
    linarith

lemma ea_pair_small {a d n m j x A : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) (hx : 0 < x)
    (hp : x ≤ a^(n+m)) (hp' : a^(n+m) ≤ x+A*a^n)
    (hq : x ≤ d^j) (hq' : d^j ≤ x+A*a^n) (hr : a^(n+m) ≤ a*x) :
    ‖(n+m) • eaRay a d‖ ≤ 2*A*a/(a:ℝ)^m := by
  have ha' : (1:ℝ) < a := by exact_mod_cast ha
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hd2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 ≤ 2*log d := by
    have hh := ea_log_dist (show (0:ℝ) < d by linarith) (show (0:ℝ) < 1 by norm_num)
    rw [log_one] at hh
    by_contra! h
    linarith only [hh,hd2,mul_lt_mul_of_pos_left h (show (0:ℝ) < d by linarith)]
  let r := ‖(n+m) • eaRay a d‖
  have he := ea_log_dist_reverse (x:=(a:ℝ)^(n+m)) (y:=(d:ℝ)^j)
    (A:=(x:ℝ)) (K:=(A:ℝ)*a^n) (by positivity)
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hp') (by exact_mod_cast hq')
  have hu : (x:ℝ)*(log d*r) ≤ A*(a:ℝ)^n :=
    (mul_le_mul_of_nonneg_left (ea_ray_reverse ha hd _ _) (by positivity)).trans he
  have hu' : (x:ℝ)*r ≤ 2*(A*(a:ℝ)^n) := by
    have h' := mul_le_mul_of_nonneg_right hlog (show 0 ≤ (x:ℝ)*r by unfold r; positivity)
    linarith
  have hr' : (a:ℝ)^(n+m) ≤ (a:ℝ)*x := by exact_mod_cast hr
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (a:ℝ)^n by positivity)
  have he' := mul_le_mul_of_nonneg_right hr' (show 0 ≤ r by unfold r; positivity)
  rw [pow_add] at he'
  change (a:ℝ)^n * (r*a^m) ≤ _
  linarith only [he',mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) a)]

end EAPower
