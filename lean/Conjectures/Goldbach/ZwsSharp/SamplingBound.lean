import Conjectures.Goldbach.ZwsSharp.PrimeLaw
import Conjectures.Goldbach.ZwsSharp.SamplingAE
import Conjectures.Goldbach.ZwsSharp.SamplingDraw
import Conjectures.Goldbach.ZwsSharp.SamplingTracks

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: SamplingStep, SamplingLimit, SamplingBound. Grouped and scoped for this proof. -/
/- SamplingStep.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open Finset Real Filter Wave
open scoped Classical Topology

variable {d : ℕ → ℕ} {z u t : ℝ}

theorem Scale.budget_limit (h : Scale d z) :
    Tendsto (fun N => budget N (d N)/log N) atTop (𝓝 z) := by
  simpa only [budget,rpow_one,mul_one] using h.cdf 1 one_pos

theorem Scale.options_nonempty (h : Scale d z) :
    ∀ᶠ N : ℕ in atTop, (options N (d N)).Nonempty := by
  filter_upwards [h.budget_limit.eventually (lt_mem_nhds h.pos)] with N hn
  by_contra he
  have hh := not_nonempty_iff_eq_empty.mp he
  change 0 < (∑ p ∈ options N (d N), bias p) / log N at hn
  simp [hh] at hn

theorem Scale.next_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, nextPrime N (d N) u ∈ options N (d N) := by
  filter_upwards [h.options_nonempty] with N hn
  exact ((positive_bias N (d N)).chosen hn ⟨hu.1,hu.2.le⟩).1

theorem Scale.final_mem (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ N : ℕ in atTop, finalPrime N (d N) u ∈ lastPrimes N (d N) := by
  filter_upwards [h.last.eventually (lt_mem_nhds (inv_pos.mpr h.pos))] with N hn
  have hs : (lastPrimes N (d N)).Nonempty := by
    by_contra he
    have hh := not_nonempty_iff_eq_empty.mp he
    simp [lastWeight,hh] at hn
  exact ((positive_last N (d N)).chosen hs ⟨hu.1,hu.2.le⟩).1

theorem Scale.dist_limit (h : Scale d z) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => distFn (options N (d N)) bias ⌊(height N (d N))^t⌋₊)
      atTop (𝓝 t) := by
  have hv := (h.cdf t ht.1).div h.budget_limit h.pos.ne'
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at hv
  refine hv.congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1),eventually_gt_atTop 1]
    with N hn hN
  let X := height N (d N)
  have hX : 1 < X := hn
  have hp : X^t ≤ X :=
    (rpow_le_rpow_of_exponent_le hX.le ht.2.le).trans_eq (rpow_one _)
  have he : (options N (d N)).filter (· ≤ ⌊X^t⌋₊) = primesTo N (d N) (X^t) := by
    ext p
    simp only [options,mem_filter,primesTo_eq,Nat.mem_primesLE]
    exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans (Nat.floor_mono hp),h.1.2⟩,h.2⟩,h.1.1⟩⟩
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  change (accum N (d N) (X^t)/log N) / (budget N (d N)/log N) =
    distFn (options N (d N)) bias ⌊X^t⌋₊
  rw [distFn,he,div_div_div_cancel_right₀ hl.ne']
  rfl

theorem Scale.next_fraction (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => log (nextPrime N (d N) u)/log (height N (d N))) atTop (𝓝 u) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (max_lt ha hu.1)
    have hs₀ := (max_lt_iff.mp hs).2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hs₀,hs'.trans hu.2⟩).eventually (gt_mem_nhds hs')] with N hn hx hh
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : X^s < (nextPrime N (d N) u:ℝ) := by
      rw [← Nat.floor_lt (by positivity)]
      exact lt_of_not_ge (mt ((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mp hh.not_ge)
    refine (max_lt_iff.mp hs).1.trans ((lt_div_iff₀ (log_pos hv)).mpr ?_)
    rw [← log_rpow hX]
    exact log_lt_log (by positivity) hp
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := exists_between (lt_min ha hu.2)
    have hs₁ := (lt_min_iff.mp hs').2
    filter_upwards [h.options_nonempty,h.height_top.eventually (eventually_gt_atTop 1),
      (h.dist_limit ⟨hu.1.trans hs,hs₁⟩).eventually (lt_mem_nhds hs),h.next_mem hu]
      with N hn hx hh hm
    let X := height N (d N)
    have hv : 1 < X := hx
    have hX : 0 < X := one_pos.trans hv
    have hp : (nextPrime N (d N) u:ℝ) ≤ X^s :=
      (Nat.le_floor_iff (by positivity)).mp
        (((positive_bias N (d N)).picked_le hn ⟨hu.1,hu.2.le⟩).mpr hh.le)
    have hp₀ : 0 < (nextPrime N (d N) u:ℝ) := by
      exact_mod_cast (positive_bias N (d N)).index _ hm
    refine lt_of_le_of_lt ((div_le_iff₀ (log_pos hv)).mpr ?_) (lt_min_iff.mp hs').1
    rw [← log_rpow hX]
    exact log_le_log hp₀ hp

theorem Scale.next_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (nextPrime N (d N) u)) atTop (𝓝 (z*u)) := by
  refine (h.limit.mul (h.next_fraction hu)).congr' ?_
  filter_upwards [h.height_top.eventually (eventually_gt_atTop 1)] with N hn
  have hl := log_pos hn
  rw [len,width]
  field_simp

theorem Scale.final_tends (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun N => len N (finalPrime N (d N) u)) atTop (𝓝 z) := by
  have ht : Tendsto (fun N : ℕ => log 4/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat_top
  refine tendsto_near h.limit ht ?_
  filter_upwards [h.valid,h.final_mem hu] with N hn hp
  let q := finalPrime N (d N) u
  let X := height N (d N)
  have hN : 0 < N := hn.1.trans hn.2
  have hd : 0 < (d N:ℝ) := by exact_mod_cast hn.1
  have hx : 0 < X := by unfold X height; positivity
  obtain ⟨_,hq,_,ha,hb⟩ := mem_filter.mp hp
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hs : (q:ℝ) ≤ X := by
    rw [show X = (N:ℝ)/d N from rfl,le_div_iff₀ hd,mul_comm]
    exact_mod_cast (show d N*q ≤ N by unfold q; omega)
  have hl : X ≤ 4*q := by
    rw [show X = (N:ℝ)/d N from rfl,div_le_iff₀ hd,mul_assoc,mul_comm (q:ℝ)]
    exact_mod_cast ha
  have h₁ := log_le_log hx hl
  rw [log_mul (by norm_num) hq₀.ne'] at h₁
  change |log X/log N - log q/log N| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr (log_le_log hq₀ hs))]
  exact div_le_div_of_nonneg_right (by linarith only [h₁]) (log_natCast_nonneg _)

theorem Scale.next (h : Scale d z) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    Scale (fun N => d N * nextPrime N (d N) u) (z-z*u) where
  pos := sub_pos.mpr (mul_lt_of_lt_one_right h.pos hu.2)
  valid := by
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    exact ⟨Nat.mul_pos hn.1 ((positive_bias _ _).index _ hm),option_size hn.1 hm⟩
  limit := by
    refine (h.limit.sub (h.next_tends hu)).congr' ?_
    filter_upwards [h.valid,h.next_mem hu] with N hn hm
    have hd : 0 < d N := hn.1
    have hN : 0 < N := hd.trans_le hn.2
    have hp := (positive_bias _ _).index _ hm
    have hv : 0 < height N (d N) := by unfold height; positivity
    rw [width,len,width,← sub_div,← log_div hv.ne' (by positivity)]
    unfold height
    rw [Nat.cast_mul,div_div]

end SpectralChen.Sampling
end
end


/- SamplingLimit.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma initial : Scale (fun _ => 1) 1 where
  pos := zero_lt_one
  valid := (eventually_ge_atTop 1).mono (fun _ h => ⟨le_rfl,h⟩)
  limit := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    simp [width,height,hl.ne']

def Interior (n : ℕ) (r : Stream) := ∀ i : ℕ, i ≤ n → r i ∈ Set.Ioo (0:ℝ) 1

variable {d : ℕ → ℕ} {z : ℝ} {n : ℕ} {r : Stream}

lemma Interior.first (hr : Interior n r) : r 0 ∈ Set.Ioo (0:ℝ) 1 := hr 0 (Nat.zero_le _)

lemma Interior.tail (hr : Interior (n+1) r) : Interior n (rest r) :=
  fun i hi => hr (i+1) (Nat.succ_le_succ hi)

lemma Interior.clip (hr : Interior n r) : Shape.clip (r 0) = r 0 :=
  (congrArg (fun t : ℝ => min t 1) (max_eq_left hr.first.1.le)).trans
    (min_eq_left hr.first.2.le)

theorem Scale.good (h : Scale d z) (hr : Interior n r) :
    ∀ᶠ N : ℕ in atTop, Good n N (d N) r := by
  induction n generalizing d z r with
  | zero => exact h.final_mem hr.first
  | succ n ih =>
    filter_upwards [h.next_mem hr.first,ih (h.next hr.first) hr.tail] with N hp ht
    exact ⟨hp,ht⟩

theorem Scale.tracks (h : Scale d z) (hr : Interior n r) :
    Tracks (fun N => marks n N (d N) r) (lengths n r z) := by
  induction n generalizing d z r with
  | zero => exact Tracks.cons (h.final_tends hr.first) .nil
  | succ n ih =>
    rw [lengths,hr.clip]
    exact Tracks.cons (h.next_tends hr.first) (ih (h.next hr.first) hr.tail)

theorem Scale.total (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => Wave.len N (draws n N (d N) r).prod) atTop (𝓝 z) := by
  have ht := (h.tracks hr).sum
  rw [lengths_sum] at ht
  exact ht.congr' ((h.good hr).mono (fun _ hv => hv.log_length))

theorem Scale.score_limit (h : Scale d z) (hr : Interior n r) :
    Tendsto (fun N => score n N (d N) r) atTop (𝓝 (residual n r z)⁻¹) := by
  induction n generalizing d z r with
  | zero =>
    refine h.last.congr' ?_
    filter_upwards [h.final_mem hr.first] with N hp
    rw [score,ite_eq_right ((positive_last _ _).index _ hp).ne']
  | succ n ih =>
    have hq := h.budget_limit.div (h.total hr) h.pos.ne'
    have hl := hq.mul (ih (h.next hr.first) hr.tail)
    rw [div_self h.pos.ne',one_mul] at hl
    rw [Shape.residual,hr.clip]
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with N hN
    have hv := (log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)).ne'
    let S := score n N (d N*nextPrime N (d N) (r 0)) (rest r)
    let L := log (draws (n+1) N (d N) r).prod
    change budget N (d N) / log N / (L / log N) * S = budget N (d N) * S / L
    rw [div_div_div_cancel_right₀ hv]
    ring

def observation (F : Form) (j n N : ℕ) (r : Stream) :=
  readout n N 1 (sample j F N) r

theorem path_limit {F : Form} (hf : Stable F) {j : ℕ} (hj : n ≤ j) :
    ∀ᵐ r ∂cube (n+1), Tendsto (fun N => observation F j n N r)
      atTop (𝓝 (layerFunction F j n r)) := by
  filter_upwards [ae_paths n j] with r hr
  obtain ⟨hi,hn,ha⟩ := hr
  have hi' : Interior n r := hi
  have hm := initial.tracks hi'
  have ht := (initial.score_limit hi').mul (hm.test hf (fun N => marks_nonneg n N 1 r))
  simp only [layerFunction, compactSet, Set.mem_ofPred_eq,hn,hj,true_and,liftShape]
  split
  · next yes =>
    refine ht.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_left (hcut.mpr yes)]
  · next no =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [initial.good hi',hm.good ha] with N hg hcut
    rw [observation,readout,hg.sample_eq hf hj,ite_eq_right (mt hcut.mp no),mul_zero]

end SpectralChen.Sampling
end
end


/- SamplingBound.lean -/
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Real Shape ShapeBox
open scoped Topology Classical

lemma budget_nonneg (N d : ℕ) : 0 ≤ budget N d :=
  Finset.sum_nonneg fun p hp => ((positive_bias N d).weight p hp).le

lemma budget_bound : ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → budget N d ≤ 2*log N := by
  filter_upwards [initial.budget_limit.eventually (gt_mem_nhds
    (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop 1] with N ht hn
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
  intro d hd
  refine le_trans (show budget N d ≤ budget N 1 from ?_) ((div_lt_iff₀ hl).mp ht).le
  have hs : options N d ⊆ options N 1 := by
    intro p hp
    have hv := option_size hd hp
    obtain ⟨hpr,hpc,_⟩ := option_mem.mp hp
    have h₁ := (Nat.coprime_mul_iff_right.mp hpc).1
    refine option_mem.mpr ⟨hpr,by simpa only [mul_one] using h₁,?_⟩
    simpa [height] using (Nat.cast_le (α:=ℝ)).mpr ((Nat.le_mul_of_pos_left p hd).trans hv)
  exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ =>
    ((positive_bias N 1).weight p hp).le)

theorem path_bound {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ N →
      ∀ r : Stream, Good n N d r → (∀ x ∈ marks n N d r, δ ≤ x) →
        |score n N d r| ≤ B := by
  induction n with
  | zero =>
    obtain ⟨B,hB⟩ := last_weight_bound δ hδ
    refine ⟨max B 0,le_max_right _ _,?_⟩
    filter_upwards [hB,eventually_gt_atTop 1] with N hh hN
    intro d hd hd' r hg hp
    let q := finalPrime N d (r 0)
    have hq : q ∈ lastPrimes N d := hg
    have hv := (positive_last N d).index _ hq
    have hx : (q:ℝ) ≤ height N d := by
      rw [height,le_div_iff₀ (by positivity : (0:ℝ) < d),mul_comm]
      have h := (Finset.mem_filter.mp hq).2.2.2.2
      exact_mod_cast (show d*q ≤ N by omega)
    have ht : δ ≤ width N d := by
      have hu : δ ≤ Wave.len N q := hp _ (by simp [marks,draws,q])
      exact hu.trans (div_le_div_of_nonneg_right (log_le_log (by positivity) hx)
        (log_natCast_nonneg _))
    have hL := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have hf : 0 ≤ lastWeight N d := by unfold lastWeight; positivity
    rw [score,ite_eq_right hv.ne',abs_of_nonneg hf]
    exact (hh d hd hd' ht).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨(2/δ)*B,by positivity,?_⟩
    filter_upwards [hb,budget_bound,eventually_gt_atTop 1] with N hh hv hN
    intro d hd _ r hg hp
    let p := nextPrime N d (r 0)
    obtain ⟨ht,hu⟩ := (show p ∈ options N d ∧ Good n N (d*p) (rest r) from hg)
    obtain ⟨h₁,h₂⟩ := (show δ ≤ Wave.len N p ∧
        ∀ x ∈ marks n N (d*p) (rest r), δ ≤ x from List.forall_mem_cons.mp hp)
    have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    have h₃ := (positive_bias N d).index p ht
    have h₄ := hh (d*p) (Nat.mul_pos hd h₃) (option_size hd ht) (rest r) hu h₂
    let m := (draws (n+1) N d r).prod
    have hm : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg.factor.1).1).1
    have hpm : p ∣ m := by
      unfold m
      rw [draws,List.prod_cons]
      exact dvd_mul_right p _
    have hlog : δ*log N ≤ log m :=
      ((le_div_iff₀ hl).mp h₁).trans (log_le_log (by exact_mod_cast h₃)
        (Nat.cast_le.mpr (Nat.le_of_dvd hm hpm)))
    have hc : budget N d / log m ≤ 2/δ :=
      (div_le_div₀ (by positivity) (hv d hd) (mul_pos hδ hl) hlog).trans_eq
        (by field_simp)
    rw [score,abs_div,abs_mul,abs_of_nonneg (budget_nonneg N d),
      abs_of_nonneg (log_natCast_nonneg _),mul_div_right_comm]
    exact mul_le_mul hc h₄ (abs_nonneg _) (by positivity)

theorem observations_bounded {F : Form} (hf : Stable F) (j n : ℕ) (hj : n ≤ j) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, ∀ r, ‖observation F j n N r‖ ≤ B := by
  obtain ⟨C,hC⟩ := hf.bound (n+1)
  have hc : 0 ≤ C := zero_le_one.trans hC.pos
  obtain ⟨D,hD,hb⟩ := path_bound (show (0:ℝ) < 1/(j+2:ℝ) by positivity) n
  refine ⟨D*C,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with N he hN
  intro r
  rw [observation,readout,Real.norm_eq_abs]
  by_cases hs : score n N 1 r = 0
  · rw [hs,zero_mul,abs_zero]
    positivity
  have hg := good_of_score hs
  rw [hg.sample_eq hf hj]
  split
  · next h =>
    rw [abs_mul]
    exact mul_le_mul (he 1 Nat.one_pos hN r hg h)
      (hC.size _ (by
        have hh := (Finset.mem_filter.mp hg.factor.1).2.2.1
        rw [marks,List.length_map,← hg.factor.2.length_eq,hh]) (marks_nonneg _ _ _ _))
      (abs_nonneg _) hD
  · rw [mul_zero,abs_zero]
    positivity

end SpectralChen.Sampling
end
end
