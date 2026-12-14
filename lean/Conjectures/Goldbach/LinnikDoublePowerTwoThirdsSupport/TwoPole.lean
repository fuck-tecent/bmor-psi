import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCoeff
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleRawScale
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleCRT

/- TwoPoleGeom -/
section

/-! Decomposing the mask into primitive fractions of H times the frequency.
Moving a full period to start at minus the largest radius places every
interval in one real period, including the interval about zero.
The final integration argument adapts the #2753 team's LongGeom,
in BlueLinnikSubpowerTripleVariance, with a denominator-dependent radius. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory
noncomputable section

private def width (H N : ℕ) : ℝ := H / Real.sqrt N

private def shifted (N : ℕ) : Set ℝ := Set.Ico (-(1 / Real.sqrt N)) (1 - 1 / Real.sqrt N)

private def arc (H N d a : ℕ) : Set ℝ :=
  {x | |(H : ℝ)*d*x - a| ≤ width H N}

private def group (H N d : ℕ) : Set ℝ := ⋃ a ∈ nums H d, arc H N d a

private def near (H N d : ℕ) : Set ℝ :=
  {x | distZ (((H*d : ℕ) : ℝ)*x) ≤ (H : ℝ) / Real.sqrt N}

private def thin (H N : ℕ) : Prop := 0 < N ∧ 2 * width H N * cutoff N < 1

private theorem eventually_thin (H : ℕ) : ∀ᶠ N : ℕ in atTop, thin H N := by
  have hδ : 0 < (1 / 2 : ℝ) - expo := by norm_num [expo]
  have hlim := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop (2 * (H : ℝ))),
    eventually_gt_atTop (0 : ℕ)] with N h hN
  change 2 * (H : ℝ) < (N : ℝ) ^ ((1 / 2 : ℝ) - expo) at h
  have hn : (0 : ℝ) < N := by positivity
  have hr : (cutoff N : ℝ) ≤ (N : ℝ)^expo := Nat.floor_le (by positivity)
  rw [Real.rpow_sub hn, ← Real.sqrt_eq_rpow, lt_div_iff₀ (by positivity)] at h
  refine ⟨hN, ?_⟩
  rw [width, ← mul_div_assoc, div_mul_eq_mul_div, div_lt_one (by positivity)]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_lt h

private theorem scale_lt {H N d e : ℕ} (ht : thin H N)
    (hd : d ≤ cutoff N) (he : e ≤ cutoff N) :
    width H N * d + width H N * e < 1 := by
  have hw : 0 ≤ width H N := by unfold width; positivity
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hw)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hw)) ?_
  rw [← two_mul, ← mul_assoc]
  exact ht.2

private theorem scale_both {H N d : ℕ} (ht : thin H N) (hd : d ∈ Icc 1 (cutoff N)) :
    width H N ≤ (H : ℝ)*d*(1 / Real.sqrt N) ∧
    width H N + (H : ℝ)*d*(1 / Real.sqrt N) < 1 := by
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  have hm := scale_lt ht (hd1.trans hd2) hd2
  rw [Nat.cast_one, mul_one] at hm
  rw [show (H : ℝ)*d*(1 / Real.sqrt N) = width H N * d by unfold width; ring]
  exact ⟨le_mul_of_one_le_right (by unfold width; positivity) (Nat.one_le_cast.mpr hd1), hm⟩

private theorem arc_in_period {H N d a : ℕ} (hH : 0 < H) (ht : thin H N)
    (hd : d ∈ Icc 1 (cutoff N)) (ha : a ∈ nums H d) : arc H N d a ⊆ shifted N := by
  intro x hx
  have hpos : 0 < (H : ℝ)*d :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (mem_Icc.mp hd).1)
  have hal : (a : ℝ) + 1 ≤ H * (d : ℝ) := by
    exact_mod_cast (show a+1 ≤ H*d from mem_range.mp (mem_filter.mp ha).1)
  obtain ⟨hl, hu⟩ := scale_both ht hd
  change |(H : ℝ)*d*x - a| ≤ width H N at hx
  obtain ⟨ha1, ha2⟩ := abs_le.mp hx
  refine ⟨(mul_le_mul_iff_right₀ hpos).mp ?_, (mul_lt_mul_iff_right₀ hpos).mp ?_⟩
  · linarith only [ha1, hl, Nat.cast_nonneg (α := ℝ) a]
  · linarith only [ha2, hu, hal]

private theorem arc_in_near {H N d a : ℕ} : arc H N d a ⊆ near H N d := by
  intro x hx
  change distZ (((H*d : ℕ) : ℝ)*x) ≤ width H N
  rw [distZ, UnitAddCircle.norm_eq, Nat.cast_mul]
  refine (round_le _ (a : ℤ)).trans ?_
  rw [Int.cast_natCast]
  exact hx

private theorem near_num {H N d : ℕ} {x : ℝ} (hH : 0 < H) (ht : thin H N)
    (hd : d ∈ Icc 1 (cutoff N)) (hx : x ∈ shifted N) (hn : x ∈ near H N d) :
    ∃ a < H*d, x ∈ arc H N d a := by
  have hpos : 0 < (H : ℝ)*d :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (mem_Icc.mp hd).1)
  obtain ⟨hl, hu⟩ := scale_both ht hd
  have hlow := mul_le_mul_of_nonneg_left hx.1 hpos.le
  have hhigh := mul_lt_mul_of_pos_left hx.2 hpos
  change distZ (((H*d : ℕ) : ℝ)*x) ≤ width H N at hn
  rw [distZ, UnitAddCircle.norm_eq, Nat.cast_mul] at hn
  set a : ℤ := round ((H : ℝ)*d*x)
  obtain ⟨ha1, ha2⟩ := abs_le.mp hn
  have h0 : (-1 : ℝ) < a := by linarith only [hu, ha2, hlow]
  have h1 : (a : ℝ) < H * (d : ℝ) := by linarith only [hl, ha1, hhigh]
  have hlo : (-1 : ℤ) < a := by exact_mod_cast h0
  have hhi : a < (H : ℤ)*d := by exact_mod_cast h1
  have ha : 0 ≤ a := by omega
  refine ⟨a.toNat, ?_, ?_⟩
  · zify
    rw [Int.toNat_of_nonneg ha]
    exact hhi
  · change |(H : ℝ)*d*x - (a.toNat : ℝ)| ≤ width H N
    rw [← Int.cast_natCast a.toNat, Int.toNat_of_nonneg ha]
    exact hn

private theorem reduce_num {H N d a : ℕ} {x : ℝ} (hd : d ∈ Icc 1 (cutoff N))
    (ha : a < H*d) (hx : x ∈ arc H N d a) :
    ∃ e ∈ Icc 1 (cutoff N), ∃ b ∈ nums H e, x ∈ arc H N e b := by
  obtain ⟨hd1, hd2⟩ := mem_Icc.mp hd
  let g := a.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hd1
  have hgd : d/g*g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hga : a/g*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hp : 0 < d/g := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right _ _)) hg
  have hlt : a/g < H*(d/g) := by
    rw [Nat.div_lt_iff_lt_mul hg, mul_assoc, hgd]
    exact ha
  refine ⟨d/g, mem_Icc.mpr ⟨hp, (Nat.div_le_self _ _).trans hd2⟩, a/g,
    mem_filter.mpr ⟨mem_range.mpr hlt, Nat.coprime_div_gcd_div_gcd hg⟩, ?_⟩
  have hge : 1 ≤ (g : ℝ) := Nat.one_le_cast.mpr hg
  change |(H : ℝ) * (d/g : ℕ)*x - (a/g : ℕ)| ≤ width H N
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) hge)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g), ← abs_mul]
  have he : ((H : ℝ) * (d/g : ℕ)*x - (a/g : ℕ)) * g = (H : ℝ)*d*x - a := by
    rw [sub_mul, mul_right_comm _ x, mul_assoc (H : ℝ),
      ← Nat.cast_mul (d/g) g, ← Nat.cast_mul (a/g) g, hgd, hga]
  rw [he]
  exact hx

private theorem disjoint_arc {H N d a e b : ℕ} (ht : thin H N)
    (hd : d ∈ Icc 1 (cutoff N)) (ha : a ∈ nums H d)
    (he : e ∈ Icc 1 (cutoff N)) (hb : b ∈ nums H e)
    (hne : (d,a) ≠ (e,b)) : Disjoint (arc H N d a) (arc H N e b) := by
  rw [Set.disjoint_left]
  intro x hx hy
  change |(H : ℝ)*d*x - a| ≤ width H N at hx
  change |(H : ℝ)*e*x - b| ≤ width H N at hy
  have hlt : |(a : ℝ)*e - b*d| < 1 := by
    rw [show (a : ℝ)*e - b*d =
      ((H : ℝ)*e*x - b)*d - ((H : ℝ)*d*x - a)*e by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    exact (add_le_add (mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg d))
      (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg e))).trans_lt
      (scale_lt ht (mem_Icc.mp hd).2 (mem_Icc.mp he).2)
  have hmul : a*e = b*d := by
    have hl : |(a : ℤ)*e - b*d| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at hl
    omega
  have hde : d ∣ e := (mem_filter.mp ha).2.symm.dvd_of_dvd_mul_left
    (hmul.symm ▸ dvd_mul_left d b)
  have hed : e ∣ d := (mem_filter.mp hb).2.symm.dvd_of_dvd_mul_left
    (hmul ▸ dvd_mul_left e a)
  have h : d = e := Nat.dvd_antisymm hde hed
  subst e
  have hab := Nat.eq_of_mul_eq_mul_right (show 0 < d from (mem_Icc.mp hd).1) hmul
  exact hne (by rw [hab])

private theorem arc_eq (N : ℕ) {H d : ℕ} (hH : 0 < H) (hd : 0 < d) (a : ℕ) :
    arc H N d a = Set.Icc (center H d a - radius N d) (center H d a + radius N d) := by
  have hm : 0 < (H : ℝ)*d := by positivity
  have hc : ((H : ℝ)*d) * center H d a = a := by
    rw [center, Nat.cast_mul, mul_div_cancel₀ _ hm.ne']
  have hr : ((H : ℝ)*d) * radius N d = width H N := by
    rw [radius, width, mul_assoc (H : ℝ), one_div, mul_inv,
      ← mul_assoc (d : ℝ), mul_inv_cancel₀ (by positivity), one_mul, div_eq_mul_inv]
  ext x
  change |(H : ℝ)*d*x - a| ≤ width H N ↔ _
  rw [Set.mem_Icc, abs_le]
  constructor
  · rintro ⟨h,h'⟩
    constructor <;> apply (mul_le_mul_iff_right₀ hm).mp <;>
      simp only [mul_sub, mul_add, hc, hr] <;> linarith
  · rintro ⟨h,h'⟩
    have h1 := mul_le_mul_of_nonneg_left h hm.le
    have h2 := mul_le_mul_of_nonneg_left h' hm.le
    rw [mul_sub, hc, hr] at h1
    rw [mul_add, hc, hr] at h2
    constructor <;> linarith

private theorem arc_integral (N : ℕ) {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    (a : ℕ) (f : ℝ → ℝ) :
    (∫ x in arc H N d a, f x) = ∫ u in window N d, f (center H d a + u) := by
  have hr : 0 ≤ radius N d := by unfold radius; positivity
  rw [arc_eq N hH hd, window, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show -radius N d ≤ radius N d by linarith),
    intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg,
    intervalIntegral.integral_of_le (by linarith)]

private theorem group_measurable {H N d : ℕ} (hH : 0 < H) (hd : 0 < d) :
    MeasurableSet (group H N d) := by
  refine MeasurableSet.biUnion (nums H d).countable_toSet fun a _ => ?_
  rw [arc_eq N hH hd]
  exact measurableSet_Icc

private theorem group_integral {H N d : ℕ} (hH : 0 < H) (ht : thin H N)
    (hd : d ∈ Icc 1 (cutoff N)) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in group H N d, f x) =
      ∑ a ∈ nums H d, ∫ u in window N d, f (center H d a + u) := by
  have hd' : 0 < d := (mem_Icc.mp hd).1
  unfold group
  rw [integral_biUnion_finset]
  · exact sum_congr rfl fun a _ => arc_integral N hH hd' a f
  · intro a _
    rw [arc_eq N hH hd']
    exact measurableSet_Icc
  · intro a ha b hb hab
    exact disjoint_arc ht hd ha hd hb (fun h => hab (congrArg Prod.snd h))
  · intro a _
    rw [arc_eq N hH hd']
    exact hf.integrableOn_Icc

private theorem near_measurable (H N d : ℕ) : MeasurableSet (near H N d) := by
  have h : Continuous fun x : ℝ => ((H*d : ℕ) : ℝ)*x := continuous_const.mul continuous_id
  exact (isClosed_le (((AddCircle.continuous_mk' (1 : ℝ)).comp h).norm)
    continuous_const).measurableSet

private theorem near_periodic (H N d : ℕ) (x : ℝ) :
    x + 1 ∈ near H N d ↔ x ∈ near H N d := by
  have hz : ((H*d : ℕ) : ℝ)*(x+1) =
      ((H*d : ℕ) : ℝ)*x + (H*d) • (1 : ℝ) := by rw [mul_add, nsmul_eq_mul]
  simp only [near, Set.mem_ofPred_eq, distZ, hz, AddCircle.coe_add,
    AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero, add_zero]

private theorem shift_period (N : ℕ) {S : Set ℝ} (hs : MeasurableSet S)
    (hS : ∀ x : ℝ, x + 1 ∈ S ↔ x ∈ S) {f : ℝ → ℝ} (hp : Function.Periodic f 1) :
    (∫ x in line ∩ S, f x) = ∫ x in shifted N ∩ S, f x := by
  classical
  have hper : Function.Periodic (S.indicator f) 1 := by
    intro x
    exact if_congr (hS x) (hp x) rfl
  have ht := hper.intervalIntegral_add_eq 0 (-(1 / Real.sqrt N))
  rw [zero_add, neg_add_eq_sub, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by linarith)] at ht
  rw [← setIntegral_indicator hs, ← setIntegral_indicator hs,
    shifted, integral_Ico_eq_integral_Ioc]
  exact ht

private theorem mem_group {H N d : ℕ} {x : ℝ} :
    x ∈ group H N d ↔ ∃ a ∈ nums H d, x ∈ arc H N d a := by
  simp only [group, Set.mem_iUnion, exists_prop]

private theorem group_subset {H N d : ℕ} (hH : 0 < H) (ht : thin H N)
    (hd : d ∈ Icc 1 (cutoff N)) :
    group H N d ⊆ shifted N ∩ near H N d := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := mem_group.mp hx
  exact ⟨arc_in_period hH ht hd ha hax, arc_in_near hax⟩

theorem one_integral {H : ℕ} (hH : 0 < H) :
    ∀ᶠ N : ℕ in atTop, ∀ d ∈ Icc 1 (cutoff N), ∀ f : ℝ → ℝ,
      Continuous f → Function.Periodic f 1 → (∀ x, 0 ≤ f x) →
      (∑ a ∈ nums H d, ∫ u in window N d, f (center H d a + u)) ≤
      ∫ x in {x | x ∈ line ∧ distZ (((H*d : ℕ) : ℝ)*x) ≤ H / Real.sqrt N}, f x := by
  filter_upwards [eventually_thin H] with N ht d hd f hf hp hpos
  change _ ≤ ∫ x in line ∩ near H N d, f x
  rw [← group_integral hH ht hd f hf,
    shift_period N (near_measurable H N d) (near_periodic H N d) hp]
  exact setIntegral_mono_set (hf.integrableOn_Icc.mono_set (fun _ hx => Set.Ico_subset_Icc_self hx.1))
    (Eventually.of_forall hpos) (Eventually.of_forall fun _ hx => group_subset hH ht hd hx)

private def cover (H N : ℕ) : Set ℝ := ⋃ d ∈ Icc 1 (cutoff N), near H N d

private theorem mem_cover {H N : ℕ} {x : ℝ} :
    x ∈ cover H N ↔ ∃ d ∈ Icc 1 (cutoff N), x ∈ near H N d := by
  simp only [cover, Set.mem_iUnion, exists_prop]

private theorem major_eq (H N : ℕ) : major H N = line ∩ cover H N := by
  ext x
  have h : ¬ far H N x ↔ x ∈ cover H N := by
    rw [mem_cover]
    unfold far
    push Not
    simp only [near, Set.mem_ofPred_eq, Nat.cast_mul]
  change x ∈ line ∧ ¬(x ∈ line ∧ far H N x) ↔ x ∈ line ∧ x ∈ cover H N
  rw [← h]
  tauto

private theorem cover_eq {H N : ℕ} (hH : 0 < H) (ht : thin H N) :
    shifted N ∩ cover H N = ⋃ d ∈ Icc 1 (cutoff N), group H N d := by
  ext x
  simp only [Set.mem_inter_iff, mem_cover, Set.mem_iUnion, exists_prop, mem_group]
  constructor
  · rintro ⟨hx, d, hd, hn⟩
    obtain ⟨a, ha, hax⟩ := near_num hH ht hd hx hn
    exact reduce_num hd ha hax
  · rintro ⟨d, hd, a, ha, hax⟩
    exact ⟨arc_in_period hH ht hd ha hax, d, hd, arc_in_near hax⟩

theorem major_integral {H : ℕ} (hH : 0 < H) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
      (∫ t in major H N, f t) =
        ∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d,
          ∫ u in window N d, f (center H d a + u) := by
  filter_upwards [eventually_thin H] with N ht f hf hp
  have hm : MeasurableSet (cover H N) :=
    MeasurableSet.biUnion (Icc 1 (cutoff N)).countable_toSet fun _ _ =>
      near_measurable H N _
  have hper (x : ℝ) : x + 1 ∈ cover H N ↔ x ∈ cover H N := by
    simp only [mem_cover, near_periodic]
  rw [major_eq, shift_period N hm hper hp, cover_eq hH ht, integral_biUnion_finset]
  · exact sum_congr rfl fun d hd => group_integral hH ht hd f hf
  · exact fun _ hd => group_measurable hH (mem_Icc.mp hd).1
  · intro d hd e he hde
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := mem_group.mp hx
    obtain ⟨b, hb, hby⟩ := mem_group.mp hy
    exact Set.disjoint_left.mp (disjoint_arc ht hd ha he hb
      (fun eq => hde (congrArg Prod.fst eq))) hax hby
  · intro d hd
    exact hf.integrableOn_Icc.mono_set fun _ hx =>
      Set.Ico_subset_Icc_self (group_subset hH ht hd hx).1

end
end Lin2.Pole

end

/- TwoPoleRaw -/
section

/-! Summed square error for the common-denominator poles, uniformly in
the shifts belonging to the weight of period H. -/

namespace Lin2.Pole
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance

theorem raw_error {H : ℕ} (hH : 0 < H) : ∀ᶠ N : ℕ in atTop, ∀ j ∈ range H,
    (∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, ∫ u in window N d,
      ‖SΛ N (center H d a + (j:ℝ)/H + u) -
        coeff (H*d) (center H d a + (j:ℝ)/H) * kernel N u‖^2) ≤
      (N:ℝ) / Real.log N ^ 10 := by
  obtain ⟨C,hC,hstep⟩ := step_integral
  let B := 2 * C * H + 256 * (H:ℝ)^3
  have hB : 0 < B := by unfold B; positivity
  have hlim : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := by
    simpa only [Function.comp_def, Real.sqrt_eq_rpow] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [raw_scale hB, one_integral hH, eventually_gt_atTop (0:ℕ),
    hlim.eventually_ge_atTop (32 * (H:ℝ))] with N hc ho hN hn j _
  change 32 * (H:ℝ) ≤ Real.sqrt N at hn
  have hcut : (cutoff N:ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact (Nat.floor_le (by positivity : (0:ℝ) ≤ (N:ℝ)^expo)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by unfold expo; norm_num))
  calc
    _ ≤ ∑ _d ∈ Icc 1 (cutoff N), B * Real.sqrt N * logScale N ^ 5 := by
      refine sum_le_sum fun d hd => ?_
      have hdp : 0 < d := (mem_Icc.mp hd).1
      have hd' : (d:ℝ) ≤ Real.sqrt N :=
        le_trans (by exact_mod_cast (mem_Icc.mp hd).2) hcut
      let f : ℝ → ℝ := fun x => ‖E N (H*d) (x+(j:ℝ)/H)‖ ^ 2
      have hf : Continuous f :=
        ((continuous_sharpSum N (errorCoeff (H*d))).comp
          (continuous_id.add continuous_const)).norm.pow 2
      have hp : Function.Periodic f 1 := by
        intro x
        unfold f E
        rw [add_right_comm x 1, GBLin.LongArc.sharp_periodic]
      exact denominator_error hH hdp hN (by linarith [Nat.cast_nonneg (α:=ℝ) H]) hd' j
        ((ho d hd f hf hp (fun _ => sq_nonneg _)).trans (hstep N H d j hH hdp hN hn hd'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact hc

end Lin2.Pole

end

/- TwoPoleMass -/
section

/-! A logarithmic bound for the squared weights of all unreduced centers.
The totient bound follows the argument of kronos-00 in SteppedVariance as
adapted in the #2753 team's BlueLinnikSubpowerTripleVariance.ArcSteps. -/

namespace Lin2.Pole
open Finset Filter LinnikK3Outside.SteppedVariance

private theorem ratio_le {N d : ℕ} (hL : 1 ≤ Real.log N) (hd : 0 < d) (hdN : d ≤ N) :
    (d:ℝ) / (d.totient:ℝ) ≤ 3 * Real.log N := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have he : Real.log d / Real.log 2 ≤ 2 * Real.log d := by
    rw [div_le_iff₀ (by linarith only [h2])]
    linarith only [mul_le_mul_of_nonneg_right h2 (Real.log_natCast_nonneg d)]
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hd : (0:ℝ) < d)
    (Nat.cast_le.mpr hdN)
  exact (totient_ratio_le d hd).trans (by linarith only [he, hlog, hL])

theorem weight_mass (H : ℕ) : ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ Icc 1 (cutoff N), ∑ _a ∈ nums H d, (1/(d.totient:ℝ))^2) ≤
      20 * H * Real.log N ^ 3 := by
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, hlim.eventually_ge_atTop 1] with N hN hL
  change 1 ≤ Real.log (N:ℝ) at hL
  have h0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have hR : cutoff N ≤ N := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN : (1:ℝ) ≤ N)
      (show expo ≤ 1 by norm_num [expo])).trans_eq (Real.rpow_one _))
  have hs : Icc 1 (cutoff N) ⊆ Icc 1 N := Icc_subset_Icc_right hR
  have hh : (∑ d ∈ Icc 1 N, (d:ℝ)⁻¹) ≤ 2 * Real.log N := by
    refine le_trans ?_ (show 1 + Real.log N ≤ 2 * Real.log N by linarith only [hL])
    simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
  calc
    _ ≤ ∑ d ∈ Icc 1 (cutoff N), (H:ℝ) * (3 * Real.log N)^2 * (d:ℝ)⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd0, hdN⟩ := mem_Icc.mp (hs hd)
      have hd' : 0 < d := hd0
      have hc : ((nums H d).card:ℝ) ≤ (H:ℝ)*d := by
        exact_mod_cast (card_filter_le (range (H*d)) (fun a => a.Coprime d)).trans_eq (card_range _)
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (H:ℝ)*d * (1/(d.totient:ℝ))^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = (H:ℝ) * ((d:ℝ) / d.totient)^2 * (d:ℝ)⁻¹ := by
          have hφ := Nat.totient_pos.mpr hd'
          field_simp
        _ ≤ _ := by gcongr; exact ratio_le hL hd' hdN
    _ ≤ ∑ d ∈ Icc 1 N, (H:ℝ) * (3 * Real.log N)^2 * (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ (H:ℝ) * (3 * Real.log N)^2 * (2 * Real.log N) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by linarith only [show 0 ≤ (H:ℝ) * Real.log N ^ 3 by positivity]

theorem coeff_mass {H : ℕ} (hH : 0 < H) : ∀ᶠ N : ℕ in atTop, ∀ j : ℕ,
    (∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d,
      ‖coeff (H*d) (center H d a + (j:ℝ)/H)‖^2) ≤ 20 * H * Real.log N ^ 3 := by
  filter_upwards [weight_mass H] with N h j
  refine le_trans ?_ h
  refine sum_le_sum fun d hd => sum_le_sum fun a ha => ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (coeff_le hH (mem_Icc.mp hd).1 ha j) 2

end Lin2.Pole

end

/- TwoPoleScore -/
section

/-! Summing the charges over the disjoint major arcs. Each translate
contributes its own square error only once. -/

namespace Lin2
open Finset Filter MeasureTheory LinnikK3Outside.SteppedVariance
noncomputable section
namespace Pole

private theorem sum_err {H : ℕ} (hH : 0 < H) : ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, ∑ j ∈ range H, err H N d a j) ≤
      H * ((N:ℝ) / Real.log N ^ 10) := by
  filter_upwards [raw_error hH] with N h
  calc
    _ = ∑ d ∈ Icc 1 (cutoff N), ∑ j ∈ range H, ∑ a ∈ nums H d, err H N d a j :=
      sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _j ∈ range H, ((N:ℝ) / Real.log N ^ 10) := by
      rw [sum_comm]
      exact sum_le_sum h
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

private theorem sum_weight (H : ℕ) (W : ℕ → ℝ) : ∀ᶠ N : ℕ in atTop,
    (∑ d ∈ Icc 1 (cutoff N), ∑ _a ∈ nums H d, weight H W d ^ 2) ≤
      80 * H * budget H W ^ 2 * Real.log N ^ 3 := by
  filter_upwards [weight_mass H] with N h
  calc
    _ = (budget H W * 2)^2 * (∑ d ∈ Icc 1 (cutoff N), ∑ _a ∈ nums H d,
        (1/(d.totient:ℝ))^2) := by
      simp only [mul_sum, weight, ← mul_assoc, mul_pow]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

private theorem sum_charge {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (b : Bool) : ∀ᶠ N : ℕ in atTop,
    |∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, charge H N W b d a| ≤
      (1+Real.log N ^ 5) * (4 * H * budget H W ^ 2) * (H * ((N:ℝ) / Real.log N ^ 10)) +
      16386 * (80 * H * budget H W ^ 2 * Real.log N ^ 3) * ((N:ℝ) / Real.log N ^ 5) := by
  filter_upwards [charge_bound hH hw b, sum_err hH, sum_weight H W] with N hc hr ht
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  let A := (1 + Real.log N ^ 5) * (4 * H * budget H W ^ 2)
  let D := (N:ℝ) / Real.log N ^ 5
  calc
    _ ≤ ∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d,
        (A * (∑ j ∈ range H, err H N d a j) + 16386 * weight H W d ^ 2 * D) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hc d hd))
    _ = A * (∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, ∑ j ∈ range H, err H N d a j) +
        16386 * (∑ d ∈ Icc 1 (cutoff N), ∑ _a ∈ nums H d, weight H W d ^ 2) * D := by
      simp only [sum_add_distrib, mul_sum, sum_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hr (by unfold A; positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
        (by unfold D; positivity))

private theorem pay (h w n z ε : ℝ) (hh : 0 ≤ h) (hn : 0 ≤ n) (hz : 1 ≤ z)
    (he : 0 < ε) (he' : (8*h^2*w^2+16386*(80*h*w^2))/ε ≤ z) :
    (1+z^5) * (4*h*w^2) * (h * (n / z^10)) +
      16386 * (80*h*w^2*z^3) * (n / z^5) ≤ ε*n := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  calc
    _ ≤ (2*z^5) * (4*h*w^2) * (h * (n / z^10)) +
        16386 * (80*h*w^2*z^3) * (n / z^5) := by
      gcongr
      linarith only [one_le_pow₀ hz (n := 5)]
    _ = 8*h^2*w^2 * (n / z^5) + 16386*(80*h*w^2) * (n / z^2) := by
      field_simp
      ring
    _ ≤ 8*h^2*w^2 * (n / z) + 16386*(80*h*w^2) * (n / z) := by
      gcongr
      · exact le_self_pow₀ hz (by decide)
      · exact le_self_pow₀ hz (by decide)
    _ ≤ _ := by
      rw [← add_mul]
      exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp he')
        (by positivity : 0 ≤ n / z)).trans_eq (by field_simp)

private theorem charge_small {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (b : Bool) (ε : ℝ) (he : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    |∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, charge H N W b d a| ≤ ε*N := by
  let D := (8*(H:ℝ)^2*budget H W^2+16386*(80*H*budget H W^2))/ε
  have hlim := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [sum_charge hH hw b,hlim.eventually_ge_atTop 1,hlim.eventually_ge_atTop D]
    with N h h1 h2
  exact h.trans (pay _ _ _ _ _ (by positivity) (by positivity) h1 he h2)

private theorem charge_eq {H : ℕ} (hH : 0 < H) (W : ℕ → ℝ) (b : Bool) :
    ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Icc 1 (cutoff N), ∑ a ∈ nums H d, charge H N W b d a) =
        2 * (N:ℝ) * (energy N (major H N)
          (fun x => mult b (len N) x * wave W N (len N) (proxy N) x) - score H N W b) := by
  filter_upwards [major_integral hH,eventually_gt_atTop (0:ℕ)] with N hi hn
  have hh := hi (fun x => ‖twice N W b x‖^2) ((twice_cont N W b).norm.pow 2)
    (fun x => by simp only [twice_periodic N W b x])
  have ht (x : ℝ) : ‖twice N W b x‖^2 =
      4 * ‖mult b (len N) x * wave W N (len N) (proxy N) x‖^2 := by
    rw [twice, norm_mul, mul_pow, Complex.norm_ofNat]
    norm_num
  simp only [charge, sum_sub_distrib, ← sum_mul, ← hh]
  simp only [ht, integral_const_mul]
  unfold energy score
  field_simp
  ring

end Pole

theorem pole_score {H : ℕ} (hH : 0 < H) {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (b : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |energy N (major H N) (fun x => Pole.mult b (len N) x * wave W N (len N) (proxy N) x)
        - Pole.score H N W b| ≤ ε := by
  filter_upwards [Pole.charge_small hH hw b (2*ε) (by positivity), Pole.charge_eq hH W b,
    eventually_gt_atTop (0:ℕ)] with N hs heq hn
  rw [heq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2*N)] at hs
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*N)).mp
  exact hs.trans_eq (by ring)

end
end Lin2

end

/- TwoPole -/
section

/-! Major-arc energy of the proxy and its signed translate, with the
finite wheel left in physical coordinates. -/

namespace Lin2
open Filter MeasureTheory
noncomputable section

theorem pole_wheel_all {H : ℕ} [NeZero H] {W : ℕ → ℝ}
    (hw : Function.Periodic W H) (b : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |energy N (major H N) (fun x => Pole.mult b (len N) x * wave W N (len N) (proxy N) x)
        - Pole.wheel H N W b| ≤ ε := by
  filter_upwards [pole_score (NeZero.pos H) hw b ε he] with N h
  rwa [Pole.score_eq_wheel_all] at h

theorem pole_wheel {H : ℕ} [NeZero H] (hH : Squarefree H) {W : ℕ → ℝ}
    (hw : Function.Periodic W H) (b : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |energy N (major H N) (fun x => Pole.mult b (len N) x * wave W N (len N) (proxy N) x)
        - Pole.wheel H N W b| ≤ ε := by
  filter_upwards [pole_score (NeZero.pos H) hw b ε he] with N h
  rwa [Pole.score_eq_wheel hH] at h

theorem pole_wave {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |energy N (major H N) (wave W N (len N) (proxy N)) - Pole.wheel H N W false| ≤ ε := by
  simpa only [Pole.mult, Bool.false_eq_true, ite_false, one_mul] using
    pole_wheel_all hw false ε he

theorem pole_tilt {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hw : Function.Periodic W H)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      |energy N (major H N) (fun x => tilt (1/50) (len N) x * wave W N (len N) (proxy N) x)
        - Pole.wheel H N W true| ≤ ε :=
  pole_wheel_all hw true ε he

end
end Lin2

end
