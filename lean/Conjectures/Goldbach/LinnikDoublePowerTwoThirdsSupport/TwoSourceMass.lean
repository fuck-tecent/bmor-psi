import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoCellVolumeOne
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagCost
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoTagAggregateBounds
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleExpand
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRosserPrimes
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoMassSquare
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoSourceError
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoRamTail
import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPoleEnergy

/- TwoCellVolume -/
section

/-! Ordered prime tuples in a coarse cell. The discarded product range
is estimated using all subboxes, with a vanishing product threshold. -/
namespace Lin2.Tag.Row
open Finset Filter
open scoped Topology Classical
noncomputable section

theorem low_cell {R : Row} (hR : R.Valid) {d : ℕ} (x : Fin (d+1) → ℕ) (u : ℝ) :
    Tendsto (fun N : ℕ =>
      (((R.cell N x u).filter fun p => ¬ R.highProduct N p).card:ℝ) * Real.log N / N)
      atTop (𝓝 0) := by
  let b := (univ : Finset (Fin d → Fin Q))
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^R.fineWidth) atTop atTop :=
    (tendsto_rpow_atTop (fineWidth_pos hR)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ =>
      (1+(1:ℝ))^(d+1) * (1 / (N:ℝ)^R.fineWidth * R.K * (b.card:ℝ) /
        (Q:ℝ)^d * R.volumeFactor x)) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_div, mul_zero] using
      (((((ht.const_div_atTop (1:ℝ)).mul_const (R.K:ℝ)).mul_const (b.card:ℝ)).div_const
        ((Q:ℝ)^d)).mul_const (R.volumeFactor x)).const_mul ((1+(1:ℝ))^(d+1))
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun N => div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  filter_upwards [volume_many hR x (zero_lt_one : (0:ℝ) < 1), eventually_gt_atTop (0:ℕ)]
    with N hv hN
  apply hv b _ (by positivity)
  intro p hp
  obtain ⟨h,hp'⟩ := mem_filter.mp hp
  refine ⟨mem_cell.mpr ⟨(mem_cell.mp h).1, ?_⟩,mem_univ _⟩
  apply (lt_of_not_ge hp').le.trans_eq
  rw [Real.rpow_sub (by positivity), Real.rpow_one, one_div, div_eq_inv_mul]

private theorem volume_bound {R : Row} (hR : R.Valid) {d : ℕ} (x : Fin (d+1) → ℕ)
    (b : Finset (Fin d → Fin Q)) {u : ℝ} (hu : 1 < u)
    (hb : ∀ N : ℕ, 2 ≤ N → u ≤ (N:ℝ)^R.fineWidth →
      ∀ p ∈ R.cell N x u, R.highProduct N p → R.fineBox N x p ∈ b)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((R.cell N x u).card:ℝ) * Real.log N / N ≤
      u * R.K * (b.card:ℝ) / (Q:ℝ)^d * R.volumeFactor x + ε := by
  let v := u * R.K * (b.card:ℝ) / (Q:ℝ)^d * R.volumeFactor x
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^R.fineWidth) atTop atTop :=
    (tendsto_rpow_atTop (fineWidth_pos hR)).comp tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun t : ℝ => (1+t)^(d+1)*v) (𝓝[>] 0) (𝓝 v) := by
    have hc : Continuous (fun t : ℝ => (1+t)^(d+1)*v) := by fun_prop
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa only [add_zero, one_pow, one_mul] using (hc.tendsto (0:ℝ))
  have h2 : 0 < ε/2 := by positivity
  obtain ⟨δ,hd,hd'⟩ := (eventually_mem_nhdsWithin.and
    (hf.eventually_le_const (lt_add_of_pos_right _ h2))).exists
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually_ge_atTop u,
      (low_cell hR x u).eventually_le_const h2, volume_many hR x (show 0 < δ from hd)]
    with N hN hu' hlow hmain
  have hh := hmain b u (zero_lt_one.trans hu).le
    ((R.cell N x u).filter fun p => R.highProduct N p) (fun p hp =>
      ⟨(mem_filter.mp hp).1,hb N hN hu' p (mem_filter.mp hp).1 (mem_filter.mp hp).2⟩)
  rw [← card_filter_add_card_filter_not (fun p => R.highProduct N p), Nat.cast_add, add_mul, add_div]
  exact (add_le_add (hh.trans hd') hlow).trans_eq (by unfold v; ring)

theorem cell_volume {R : Row} (hR : R.Valid) {h : ℕ} (hh : 2 ≤ h) (x : Fin h → ℕ)
    {m : ℕ} (hm : R.K = h*R.A + (∑ i, x i) + m) {u : ℝ} (hu : 1 < u)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((R.cell N x u).card : ℝ) * Real.log N / N ≤
      u * R.K * (boxCount h m : ℝ) / (Q:ℝ)^(h-1) *
        ((∏ i, (R.w (x i) : ℝ)) / (B:ℝ)^h) + ε := by
  cases h with
  | zero => omega
  | succ d =>
    have heq : boxCount (d+1) m = (subboxes d m).card := boxCount_eq hh m
    simp only [heq, Nat.add_sub_cancel]
    exact volume_bound hR x (subboxes d m) hu
      (fun _ hN hu' _ hp hhi => subbox_mem hR hN hu' hp hhi hm) he

theorem cell_negligible {R : Row} (hR : R.Valid) {h : ℕ} (hh : 2 ≤ h) (x : Fin h → ℕ)
    (hm : R.K < h*R.A + (∑ i, x i) ∨ h*R.A + (∑ i, x i) + h < R.K)
    {u : ℝ} (hu : 1 < u) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((R.cell N x u).card : ℝ) * Real.log N / N ≤ ε := by
  cases h with
  | zero => omega
  | succ d =>
    have hv := volume_bound hR x ∅ hu (fun _ hN hu' _ hp hhi =>
      (subbox_absurd hR hN hu' hp hhi hm).elim) he
    simpa only [card_empty, Nat.cast_zero, mul_zero, zero_div, zero_mul, zero_add] using hv

end
end Lin2.Tag.Row

end

/- TwoTagAggregate -/
section

/-! Squared-error bounds in a residue class, uniformly in a nonzero shift
when a second roughness condition is imposed. -/

open Finset Filter
open scoped Classical
namespace Lin2.Tag.Row

theorem Aggregate.volumes {R : Row} (hR : R.Valid) : Aggregate.Volumes R := by
  intro δ hd
  have hu : 1 < 1 + δ := lt_add_of_pos_right _ hd
  refine (eventually_all_finset (Icc 2 R.H)).mpr fun h hh => eventually_all.mpr fun x => ?_
  have hh' := (mem_Icc.mp hh).1
  let j : Fin h → ℕ := fun i => (x i).val
  by_cases hb : R.K < h * R.A + (∑ i, j i) ∨ h * R.A + (∑ i, j i) + h < R.K
  · filter_upwards [cell_negligible hR hh' j hb hu hd] with N hN
    rw [costWeight, ite_eq_left hb, mul_zero, zero_add]
    refine le_trans (le_of_eq ?_) hN
    dsimp [j]; ring
  · let m := R.K - (h * R.A + (∑ i, j i))
    have hm : R.K = h * R.A + (∑ i, j i) + m :=
      (Nat.add_sub_of_le (le_of_not_gt fun he => hb (Or.inl he))).symm
    filter_upwards [cell_volume hR hh' j hm hu hd] with N hN
    rw [costWeight, ite_eq_right hb]
    refine le_trans (le_of_eq ?_) (hN.trans_eq ?_)
    · dsimp [j]; ring
    · dsimp [m,j]; ring

theorem aggregate_one {R : Row} (hR : R.Valid) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a →
      Real.log N / N *
        (∑ n ∈ R.orderSet N (fun n => (n : ZMod H) = a),
          ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
        R.cost / (H.totient : ℝ) + ε :=
  Aggregate.one hR (Aggregate.volumes hR) hH he

theorem aggregate_two {R : Row} (hR : R.Valid) {H : ℕ} [NeZero H] (hH : 2 ∣ H)
    {s ε : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ a : ZMod H, IsUnit a → ∀ Δ : ℤ, Δ ≠ 0 →
      let B := H * Δ.natAbs
      Real.log N / N * (Real.log N / 2) *
        (∑ n ∈ R.orderSet N (fun n => (n : ZMod H) = a ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^R.alpha → ¬ (q : ℤ) ∣ (n : ℤ) + Δ),
          ((if n.Prime then (1 : ℝ) else 0) - R.g N n)^2) ≤
        (R.cost * Rosser.cost R.alpha s + ε) * ((B : ℝ) / B.totient) / (2 * H.totient) + ε :=
  Aggregate.two hR (Aggregate.volumes hR) hH hl hs he

end Lin2.Tag.Row

end

/- TwoSourceGood -/
section

/-! The prime and residual sources meet the same pair of counting conditions.
For the prime source it suffices to enlarge its support to all primes in
the count. The smaller support retains the roughness hypothesis. -/

open Finset Filter
open scoped Classical

namespace Lin2.Source

private theorem pure_count {N : ℕ} (U : ℕ → Prop) [DecidablePred U] :
    (∑ n ∈ (pure.S N).filter U, pure.u N n ^ 2) ≤ ((N.primesLE.filter U).card : ℝ) := by
  simp only [pure, one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
  exact card_le_card (fun _ hp => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)

theorem pure_good : pure.Good 1 4 := by
  refine ⟨by norm_num [pure], Eventually.of_forall ?_, ?_⟩
  · intro N n hn
    obtain ⟨hn,hle⟩ := mem_filter.mp hn
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp hn
    refine ⟨mem_Icc.mpr ⟨hp.one_le, hu⟩,fun p hpr hlt hd => ?_⟩
    have he := (Nat.prime_dvd_prime_iff_eq hpr hp).mp hd
    subst p
    exact (not_lt_of_ge hle) hlt
  intro H _ hH ε he
  have hc : Rosser.cost (1/6) 3 = 4 := by norm_num [Rosser.cost, Rosser.price]
  filter_upwards [Rosser.prime_one (H := H) he, Rosser.prime_two (α := 1/6) (s := 3)
    hH (by norm_num) (by norm_num) le_rfl (by norm_num) he] with N h₁ h₂
  intro a ha
  have hlog := Real.log_natCast_nonneg N
  constructor
  · exact (mul_le_mul_of_nonneg_left (pure_count (fun n : ℕ => (n : ZMod H) = a))
      (by positivity)).trans (h₁ a ha)
  · intro Δ hΔ
    rw [hc] at h₂
    exact (mul_le_mul_of_nonneg_left (pure_count (fun n : ℕ => (n : ZMod H) = a ∧
      ∀ q : ℕ, q.Prime → (q : ℝ) < (N : ℝ)^(1/6 : ℝ) → ¬ (q : ℤ) ∣ (n : ℤ) + Δ))
      (by positivity)).trans (h₂ a ha Δ hΔ)

private theorem rem_filter (R : Tag.Row) (N : ℕ) (U : ℕ → Prop) [DecidablePred U] :
    ((rem R).S N).filter U = R.orderSet N U := by
  ext n
  simp [rem, Tag.Row.orderSet, and_assoc]

private theorem mem_order {R : Tag.Row} {N n : ℕ} {U : ℕ → Prop}
    (hn : n ∈ R.orderSet N U) :
    n ∈ Icc 2 N ∧ ∀ p ∈ n.primeFactors, (N : ℝ)^R.alpha ≤ p := by
  obtain ⟨h,_,hr,_⟩ := mem_filter.mp hn
  exact ⟨h,hr⟩

theorem rem_good {R : Tag.Row} (hR : R.Valid) {s : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) :
    (rem R).Good R.cost (R.cost * Rosser.cost R.alpha s) := by
  refine ⟨Tag.Row.alpha_pos hR, Eventually.of_forall ?_, ?_⟩
  · intro N n hn
    obtain ⟨hn,hr⟩ := mem_order (R := R) (U := fun _ => True) hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
    refine ⟨mem_Icc.mpr ⟨by omega,hhi⟩,fun p hp hlt hd => ?_⟩
    exact (not_lt_of_ge (hr p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))) hlt
  intro H _ hH ε he
  filter_upwards [Tag.Row.aggregate_one hR hH he, Tag.Row.aggregate_two hR hH hl hs he]
    with N h₁ h₂
  intro a ha
  constructor
  · rw [rem_filter]
    exact h₁ a ha
  · intro Δ hΔ
    rw [rem_filter]
    exact h₂ a ha Δ hΔ

end Lin2.Source

end

/- TwoSourceMass -/
section

/-! Transfer the physical-space square estimate to the prime input and
the residual. First choose the perturbation parameter, then the small
primes to be included in the wheel. The input error tends to zero and
may be absorbed after these choices. -/
namespace Lin2.Source
open Finset Filter LinnikK3Outside.SteppedVariance
open scoped Topology
noncomputable section

private theorem diag_bounds {H : ℕ} [NeZero H] {W : ℕ → ℝ} (hw : Wheel.Fits H W)
    (L : ℕ) : 0 ≤ Wheel.diag H W L ∧ Wheel.diag H W L ≤ 2 := by
  have hm (n : ℕ) : 0 ≤ model H n := by unfold model; split <;> positivity
  constructor
  · unfold Wheel.diag Wheel.one
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hm _)))
  · refine (mul_le_mul_of_nonneg_left
      (sum_le_sum (s := Icc 1 L) fun i _ => hw.2.2.2.2.1 i)
      (inv_nonneg.mpr (Nat.cast_nonneg L))).trans ?_
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    by_cases hL : L = 0
    · norm_num [hL]
    · rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hL)]
      norm_num

private theorem choose {e c ε : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D J U v : ℝ, 0 ≤ D → D ≤ 2 → J ≤ 2 → U ≤ δ → v ≤ factor + δ →
      (1+δ) * ((e+δ) * v * D + (c+δ) * (J+U)) ≤
        c*J + e*factor*D + ε/2 := by
  let f (δ : ℝ) := (1+δ) * ((e+δ) * (factor+δ) * 2 + (c+δ) * (2+δ))
  have ht : ContinuousAt f 0 := by unfold f; fun_prop
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ f δ ≤ f 0 + ε/2 := by
    filter_upwards [eventually_mem_nhdsWithin,
      (ht.tendsto.eventually_le_const (by linarith : f 0 < f 0 + ε/2)).filter_mono
        nhdsWithin_le_nhds] with δ hδ h
    exact ⟨hδ,h⟩
  obtain ⟨δ,hδ,hu⟩ := h.exists
  refine ⟨δ,hδ,?_⟩
  intro D J U v hD hD' hJ hU hv
  have hz : 0 ≤ factor := by
    unfold factor
    exact div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hx : 0 ≤ (1+δ)*(e+δ)*(factor+δ) - e*factor := by
    rw [sub_nonneg]
    calc
      _ ≤ (e+δ)*(factor+δ) := by gcongr <;> linarith
      _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
  have hy : 0 ≤ (1+δ)*(c+δ)-c := by nlinarith
  have hd := mul_le_mul_of_nonneg_left hD' hx
  have hj := mul_le_mul_of_nonneg_left hJ hy
  have ht := mul_le_mul_of_nonneg_left hU (show 0 ≤ (1+δ)*(c+δ) by positivity)
  have hl := mul_le_mul_of_nonneg_left hv (show 0 ≤ (1+δ)*(e+δ)*D by positivity)
  unfold f at hu
  linarith only [hd,hj,ht,hl,hu]

private theorem perturb {N L : ℕ} {W f g : ℕ → ℝ} {δ C : ℝ}
    (hδ : 0 < δ) (hw : ∀ n, |W n| ≤ C) (hfg : Small N (fun n => f n - g n)) :
    mass N (pad N L) (weighted W L f) ≤
      (1+δ) * mass N (pad N L) (weighted W L g) +
      (1+δ⁻¹) * (C^2 * mass N N (fun n => f n - g n)) := by
  have young (x y : ℝ) : x^2 ≤ (1+δ)*y^2 + (1+δ⁻¹)*(x-y)^2 := by
    field_simp
    nlinarith only [sq_nonneg (δ*y-(x-y))]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mass_weighted_le hfg W hw L) (by positivity)))
  unfold mass mean
  rw [mul_left_comm (1+δ), mul_left_comm (1+δ⁻¹), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  have hsub : weighted W L (fun k => f k - g k) n = weighted W L f n - weighted W L g n := by
    unfold weighted P
    rw [sum_sub_distrib, mul_sub, mul_sub]
  rw [hsub]
  exact young _ _

private theorem small_diff {F : Source} {N : ℕ} {f : ℕ → ℝ} (hs : Small N f)
    (hF : ∀ n ∈ F.S N, n ∈ Icc 1 N) :
    Small N (fun n => f n - F.base N n) := by
  constructor
  · have h : 0 ∉ F.S N := fun h => by simpa using hF 0 h
    simp [base,hs.1,h]
  intro n hn
  have h : n ∉ F.S N := fun h => hn.not_ge (mem_Icc.mp (hF n h)).2
  simp [base,hs.2 n hn,h]

private theorem good_mass {F : Source} {e c : ℝ} (hF : F.Good e c) (he : 0 ≤ e)
    (hc : 0 ≤ c) {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {f : ℕ → ℕ → ℝ}
    (hs : ∀ N, Small N (f N))
    (herr : Tendsto (fun N : ℕ => mass N N (fun n => f N n - F.base N n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Uniform W (fun H [NeZero H] N => mass N (pad N (len N)) (weighted W (len N) (f N)) ≤
      c * Wheel.joint H W (len N) + e * factor * Wheel.diag H W (len N) + ε) := by
  obtain ⟨C,hC⟩ := hW
  obtain ⟨δ,hδ,hu⟩ := choose he hc hε
  obtain ⟨Y,_,hy⟩ := Wheel.product_tail C hδ
  refine ⟨Y,?_⟩
  intro H _ hw hf
  have ht := len_grows.eventually (hy H hw.2.1 hw.2.2.1 hf W hC)
  have hj := len_grows.eventually (hw.2.2.2.2.2 0.5 (by norm_num))
  have hr := ((herr.const_mul (C^2)).const_mul (1+δ⁻¹)).eventually_le_const
    (show (1+δ⁻¹) * (C^2 * 0) < ε/2 by linarith)
  filter_upwards [ht, hj, hr, square hF he hc hw hδ, hF.2.1,
    len_scale.eventually_le_const (show factor < factor + δ by linarith)] with N ht hj hr hb hF' hv
  have hd := diag_bounds hw (len N)
  have hbound := hu _ _ _ _ hd.1 hd.2 (hj.trans (by norm_num)) ht hv
  have hsm := small_diff (F := F) (hs N) (fun n hn => (hF' n hn).1)
  refine (perturb hδ hC hsm).trans ?_
  refine (add_le_add ((mul_le_mul_of_nonneg_left (hb (len N))
    (show 0 ≤ 1 + δ by positivity)).trans hbound) hr).trans_eq ?_
  ring

theorem prime_mass {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H [NeZero H] N =>
      mass N (pad N (len N)) (weighted W (len N) (prime N)) ≤
        4 * Wheel.joint H W (len N) + Lin2.factor * Wheel.diag H W (len N) + ε) := by
  simpa only [one_mul] using
    good_mass pure_good (by norm_num) (by norm_num) hW small_prime pure_error he

theorem residual_mass {W : ℕ → ℝ} (hW : ∃ C, ∀ n, |W n| ≤ C) {R : Tag.Row}
    (hR : R.Valid) {s : ℝ} (hl : 3 ≤ s) (hs : s ≤ 4) {ε : ℝ} (he : 0 < ε) :
    Uniform W (fun H [NeZero H] N =>
      mass N (pad N (len N)) (weighted W (len N) (R.residual N)) ≤
        R.cost * (Rosser.cost R.alpha s * Wheel.joint H W (len N) +
          Lin2.factor * Wheel.diag H W (len N)) + ε) := by
  have hc : 0 ≤ Rosser.cost R.alpha s :=
    mul_nonneg (le_max_of_le_left (by norm_num)) (Rosser.price_pos hl).le
  simpa only [mul_add, ← mul_assoc] using good_mass (rem_good hR hl hs)
    R.cost_nonneg (mul_nonneg R.cost_nonneg hc) hW R.residual_small (rem_error hR) he

end
end Lin2.Source

end
