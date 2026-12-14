import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior022
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior024
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior025
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior028
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior029
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Offers
section
section

namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

 def Bound (v : Place K) (T : X → K) (a : ℝ) : Prop :=
  match v with
  | .inf w => archEu w T ≤ exp a
  | .fin w => ∀ x, w.abv (T x) ≤ exp a

variable {v : Place K} {T U : X → K} {a b : ℝ}

theorem Bound.mono (h : Bound v T a) (hle : a ≤ b) : Bound v T b := by
  have he := exp_le_exp.mpr hle
  cases v with
  | inf => exact le_trans h he
  | fin => exact fun x => (h x).trans he

theorem ga_inf (w : InfinitePlace K) (c : ℝ) : Gauge.arch (.inf w : Place K) c = c :=
  arch_eq (Place.isInf_inf w) c

theorem ga_fin (w : FinPlace K) (c : ℝ) : Gauge.arch (.fin w : Place K) c = 0 :=
  arch_eq_zero (Place.not_isInf_fin w) c

theorem Bound.neg (h : Bound v T a) : Bound v (-T) a := by
  cases v <;> simpa [Bound] using h

variable [Finite X]

theorem Bound.add (h : Bound v T a) (h' : Bound v U a) :
    Bound v (T + U) (a + Gauge.arch v 1) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact fun x => (v.isNonarchimedean ..).trans (max_le (h x) (h' x))
  | inf w =>
    have hh : archEu w (T + U) ≤ archEu w T + archEu w U := by
      simpa [add_comm] using archEu_sum_le w Finset.univ (fun b : Bool => cond b T U)
    rw [ga_inf]
    refine hh.trans ((add_le_add h h').trans ?_)
    rw [exp_add, ← mul_two]
    gcongr
    exact (one_add_one_eq_two.symm.le.trans (add_one_le_exp _))

theorem Bound.smul (h : Bound v T a) {c : K} (hc : v.abv c ≤ exp b) :
    Bound v (c • T) (b + a) := by
  cases v with
  | fin v =>
    intro x
    rw [Pi.smul_apply, smul_eq_mul, map_mul, exp_add]
    exact mul_le_mul hc (h x) (v.abv.nonneg _) (exp_pos _).le
  | inf w =>
    simp only [Bound, archEu_smul, exp_add]
    exact mul_le_mul hc h (archEu_nonneg ..) (exp_pos _).le

theorem Bound.pow (h : Bound v T a) (n : ℕ) :
    Bound v (tpow T n) (n * a) := by
  cases v with
  | fin v =>
    intro x
    rw [tpow_apply, map_prod]
    calc
      _ ≤ ∏ _ : Fin n, exp a :=
        Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => h _)
      _ = _ := by simp [exp_nat_mul]
  | inf w =>
    simp only [Bound, archEu_tpow, exp_nat_mul]
    exact pow_le_pow_left₀ (archEu_nonneg ..) h _

omit [Finite X] in

theorem bound_inf (T : X → K) (r : InfinitePlace K → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Bound (.inf w) T (r w + C) := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun w => archEu w T - r w).bddAbove
  refine ⟨max c 0, le_max_right .., fun w => le_trans ?_ (add_one_le_exp _)⟩
  linarith only [hc (Set.mem_range_self w), le_max_left c 0]

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X}
variable {h g θ : ℝ}

omit [NumberField K] in
section

theorem toll_nonneg (H : ColdPrice K) (hs : s.Nonempty) : 0 ≤ toll s :=
  mul_nonneg (H.width_nonneg _ hs) (log_nonneg (by norm_num))

theorem fee_smul (H : ColdPrice K) (L : Layout Plane X) {c : K} (hc : c ≠ 0) (T : X → K) :
    H.val L (c • T) = H.val L T := by
  rw [H.val_smul, trivAV_eq_one hc, logBot_one, zero_add]

theorem fee_smul_le (H : ColdPrice K) (L : Layout Plane X) (c : K) (T : X → K) :
    H.val L (c • T) ≤ H.val L T := by
  rcases eq_or_ne c 0 with rfl | h
  · simp
  · exact (fee_smul _ _ h T).le

theorem fee_sub (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hT : H.val L T ≤ ↑h) (hU : H.val L U ≤ ↑h) :
    H.val L (T - U) ≤ ↑(h + toll s) := by
  rw [sub_eq_add_neg, ← neg_one_smul K U, WithBot.coe_add]
  exact (H.val_add_le hs hL ..).trans (add_le_add (max_le hT ((fee_smul_le ..).trans hU)) le_rfl)

theorem fee_pow (hp : H.val L T = ↑h) (n : ℕ) :
    H.val (L.pow n) (tpow T n) = ↑((n : ℝ) * h) := by
  rw [H.val_tpow, hp, ← WithBot.coe_nsmul, nsmul_eq_mul]

end

noncomputable def cut (T U : X → K) (n : ℕ) (θ : ℝ) : (Fin n → X) → K :=
  high (T - U) U n θ

omit [NumberField K] in

theorem cut_fee (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hp : H.val L T ≤ ↑h) (hc : H.val L U ≤ ↑(h - g))
    (hθ : 0 < θ) (hg : 2 * toll s + 1 ≤ θ * g) (n : ℕ) :
    H.val (L.pow n) (cut T U n θ) ≤ ↑((n : ℝ) * h - n) := by
  have hb := toll_nonneg H hs
  have hgg : 0 ≤ g := nonneg_of_mul_nonneg_right (by linarith only [hg, hb]) hθ
  have hU : H.val L U ≤ ↑h := hc.trans (WithBot.coe_le_coe.mpr (sub_le_self _ hgg))
  refine (val_high n θ hs hL hgg (fee_sub hs hL hp hU)
    (hc.trans (WithBot.coe_le_coe.mpr ?_))).trans (WithBot.coe_le_coe.mpr ?_)
  · linarith only [hb]
  · linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)]

 noncomputable def blend (v : Place K) (θ a b : ℝ) : ℝ :=
  (1 - θ) * a + θ * b + Gauge.arch v 2

theorem cut_bound (hE : Bound v (T - U) a) (hT : Bound v T b)
    (hab : a ≤ b) (hθ : θ ≤ 1) (n : ℕ) :
    Bound v (tpow T n - cut T U n θ) (n * blend v θ a b) := by
  have hU : Bound v U (a + (b - a + Gauge.arch v 1)) := by
    rw [show a + _ = b + Gauge.arch v 1 by ring]
    simpa using hT.add (hE.neg.mono hab)
  have he := tpow_split (T - U) U n θ
  rw [sub_add_cancel] at he
  rw [he, cut, add_sub_cancel_right]
  cases v with
  | fin v =>
    rw [ga_fin, add_zero] at hU
    rw [blend, ga_fin, add_zero, show (1 - θ) * a + θ * b = a + θ * (b - a) by ring]
    exact fin_low n θ v (sub_nonneg.mpr hab) hE hU
  | inf w =>
    rw [ga_inf] at hU
    rw [blend, ga_inf]
    refine (arch_low n θ w (by linarith only [hab] : 0 ≤ b - a + 1) hE hU).trans ?_
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [hθ, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

omit [NumberField K] in

theorem fee_lower (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hp : H.val L T = ↑h) (hc : H.val L U ≤ ↑(h - g)) (hg : toll s < g) :
    ↑(h - toll s) ≤ H.val L (T - U) := by
  have ha : ↑(h - toll s) ≤ max (H.val L (T - U)) (H.val L U) := by
    have h' := H.val_add_le hs hL (T - U) U
    rw [sub_add_cancel, hp] at h'
    apply WithBot.le_of_add_le_add_right (z := ↑(toll s)) (by simp)
    rw [← WithBot.coe_add, sub_add_cancel]
    exact h'
  exact (le_max_iff.mp ha).resolve_right
    (hc.trans_lt (WithBot.coe_lt_coe.mpr (sub_lt_sub_left hg h))).not_ge

end OAI.NumberTheory.ABC.HeightPrice
end
end

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Patched
section
namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

structure Patched (H : ColdPrice K) (L : Layout Plane X)
    (T : X → K) (h g : ℝ) (a : Place K → ℝ) (F A : X → K) : Prop where
  fee : H.val L T = ↑h
  fcheap : H.val L F ≤ ↑(h - g)
  acheap : H.val L A ≤ ↑(h - g)
  fin (v : FinPlace K) : Bound (.fin v) (T - F) (a (.fin v))
  inf (w : InfinitePlace K) : Bound (.inf w) (T - A) (a (.inf w))

variable {H : ColdPrice K} {s : Finset Plane} {L : Layout Plane X} {T F A : X → K}
  {h g θ μ : ℝ} {a b : Place K → ℝ}

private theorem Patched.amplify (p : Patched H L T h g a F A)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v) (n : ℕ) :
    Patched H (L.pow n) (tpow T n) (n * h) n
      (fun v => n * blend v θ (a v) (b v)) (cut T F n θ) (cut T A n θ) where
  fee := fee_pow p.fee n
  fcheap := cut_fee hs hL p.fee.le p.fcheap hθ.1 hg n
  acheap := cut_fee hs hL p.fee.le p.acheap hθ.1 hg n
  fin v := cut_bound (p.fin v) (hb _) (hab _) hθ.2.le n
  inf w := cut_bound (p.inf w) (hb _) (hab _) hθ.2.le n

private theorem Patched.endgame (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * (g - 2 * toll s))
    {D : ℝ} (hD : 0 ≤ D)
    (hover : ∀ w, Bound (.inf w) (T - F) (a (.inf w) + D))
    (ha : HasMean a μ)
    (hμ : μ + (θ * D + 3) < -Price.Height.cost K) : False := by
  have ht : toll s < g := by
    have h0 := toll_nonneg H hs
    have := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hg) hθ.1.le
    linarith only [this, h0]
  have hl := fee_lower hs hL p.fee p.fcheap ht
  have hnz : T - F ≠ 0 := fun he => by simp [he] at hl

  let extra := θ * D + 3
  obtain ⟨c, hc, hi, hw⟩ := rescale hnz (ha.add (hasMean_arch extra)) hμ (by
    intro v x
    rw [ga_fin, add_zero]
    exact p.fin v x)
  let U := c • (T - F)
  let Y := c • (A - F)
  have hu : U ≠ 0 := smul_ne_zero hc hnz
  have hu' : h - toll s ≤ H.real L U := by
    apply WithBot.coe_le_coe.mp
    rw [← H.val_eq_real L hu, show U = c • (T - F) from rfl, fee_smul H L hc]
    exact hl
  have hy : H.val L Y ≤ ↑(H.real L U - (g - 2 * toll s)) := by
    rw [show Y = c • (A - F) from rfl, fee_smul H L hc]
    exact (fee_sub hs hL p.acheap p.fcheap).trans (WithBot.coe_le_coe.mpr (by linarith only [hu']))
  apply ho L hu hi
  intro n
  refine ⟨tpow U n - cut U Y n θ, cut U Y n θ, (sub_add_cancel ..).symm, fun w => ?_, ?_⟩
  · have hc' : (Place.inf w).abv c ≤ exp (-(a (.inf w) + extra)) := by
      simpa only [ga_inf, Place.abv_inf, InfinitePlace.coe_apply] using hw w
    have hU : Bound (.inf w) U (D - extra) :=
      ((hover w).smul hc').mono (by linarith only)
    have hE : Bound (.inf w) (U - Y) (-extra) := by
      rw [show U - Y = c • (T - A) by
        unfold U Y
        rw [← smul_sub, sub_sub_sub_cancel_right]]
      exact ((p.inf w).smul hc').mono (by linarith only)
    exact (cut_bound hE hU (by linarith only [hD]) hθ.2.le n).mono
      (le_of_eq (by rw [blend, ga_inf]; dsimp only [extra]; ring))
  · rw [mul_sub, mul_one]
    exact cut_fee hs hL (H.val_eq_real L hu).le hy hθ.1 hg n

open Filter Topology

theorem small (hμ : μ < 0) (D : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, μ + θ * D < 0 := by
  have hc : Continuous (fun t => μ + t * D) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ + t * D < 0 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and h1).exists

theorem large (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < n * θ :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hθ).eventually_gt_atTop _

theorem Patched.obstruction (p : Patched H L T h g a F A) (ho : ArchOnly H)
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hθ : θ ∈ Set.Ioo 0 1) (hg : 2 * toll s + 1 ≤ θ * g)
    (hb : ∀ v, Bound v T (b v)) (hab : ∀ v, a v ≤ b v)
    (ha : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) : False := by
  obtain ⟨D, hD, hF⟩ := bound_inf (T - F) (fun w => a (.inf w))
  obtain ⟨θ', hθ', hμ'⟩ := small hμ D
  obtain ⟨n, hn, hg'⟩ := ((large (neg_pos.mpr hμ') (Price.Height.cost K + 3)).and
    (large hθ'.1 (2 * toll s + 1 + θ' * (2 * toll s)))).exists
  refine (p.amplify hs hL hθ hg hb hab n).endgame ho hs ((L.supp_pow n).trans hL)
    hθ' (by linarith only [hg']) (mul_nonneg (Nat.cast_nonneg n) hD)
    (fun w => ?_) (ha.const_mul n) (by linarith only [hn])

  exact (cut_bound (hF w) ((hb _).mono (le_add_of_nonneg_right hD))
    (by gcongr; exact hab _) hθ.2.le n).mono (le_of_eq (by unfold blend; ring))

end OAI.NumberTheory.ABC.HeightPrice
end

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Glue
section
namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

private theorem approx_inf (z : InfinitePlace K → K) {ε : InfinitePlace K → ℝ}
    (hε : ∀ w, 0 < ε w) : ∃ c : K, ∀ w, w (c - z w) ≤ ε w := by
  have hi : Function.Injective (.inf : InfinitePlace K → Place K) := @Place.inf.inj K _
  obtain ⟨c, hc⟩ := Place.weak_approx hi Set.finite_univ (fun w => algebraMap K _ (z w))
    (fun w _ => hε w)
  refine ⟨c, fun w => ?_⟩
  have h := (hc w trivial).le
  rw [← map_sub, Place.norm_algebraMap, Place.abv_inf] at h
  exact h

variable [Finite X] {T : X → K}

private theorem glue_inf {r : InfinitePlace K → ℝ} {Y : InfinitePlace K → X → K}
    (h : ∀ w, Bound (.inf w) (T - Y w) (r w)) :
    ∃ d : InfinitePlace K → K, ∀ w, Bound (.inf w) (T - ∑ i, d i • Y i) (r w + 1) := by
  classical
  let S w := ∑ i, archEu w (Y i)
  have hS w : 0 ≤ S w := Finset.sum_nonneg (fun _ _ => archEu_nonneg ..)
  let ε w := exp (r w) / (S w + 1)
  have hε w : 0 < ε w := div_pos (exp_pos _) (by linarith only [hS w])
  let δ (i w : InfinitePlace K) : K := if w = i then 1 else 0
  choose d hd using fun i => approx_inf (δ i) hε
  refine ⟨d, fun w => ?_⟩
  have herr : Bound (.inf w) (∑ i, (d i - δ i w) • Y i) (r w) := calc
    _ ≤ _ := archEu_sum_le w ..
    _ ≤ ε w * S w := by
      simp only [S, Finset.mul_sum, archEu_smul]
      exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hd i w) (archEu_nonneg ..))
    _ ≤ ε w * (S w + 1) := by nlinarith only [hε w]
    _ = exp (r w) := div_mul_cancel₀ _ (by linarith only [hS w])
  have hh : (∑ i, δ i w • Y i) = Y w := by simp [δ, ite_smul]
  simp only [sub_smul, Finset.sum_sub_distrib, hh] at herr
  simpa [ga_inf] using (h w).add herr.neg

variable {s : Finset Plane} {H : ColdPrice K} {L : Layout Plane X}

omit [NumberField K] in
private theorem combination (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {ι : Type} [Fintype ι] {h g c : ℝ} {Y : ι → X → K}
    (hc : Flat.width s * log (Fintype.card ι) ≤ c)
    (hy : ∀ i, H.val L (Y i) ≤ ↑(h - g)) (d : ι → K) :
    H.val L (∑ i, d i • Y i) ≤ ↑(h - (g - c)) := by
  refine (H.val_sum_le hs hL (fun i => (fee_smul_le ..).trans (hy i))).trans ?_
  rw [← WithBot.coe_add, WithBot.coe_le_coe]
  linarith only [hc]

noncomputable def overhead (s : Finset Plane) (S : Finset (FinPlace K)) : ℝ :=
  max (Flat.width s * log (Fintype.card S))
      (Flat.width s * log (Fintype.card (InfinitePlace K)))

theorem patch (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (S : Finset (FinPlace K)) (hi : ∀ x, IsIntegral ℤ (T x))
    {h g : ℝ} (hp : H.val L T = ↑h)
    {a : Place K → ℝ} (ha : ∀ v ∉ S, a (.fin v) = 0)
    (hz : ∀ v, ∃ Y, H.val L Y ≤ ↑(h - g) ∧ Bound v (T - Y) (a v)) :
    ∃ F A, Patched H L T h (g - overhead s S) (fun v => a v + Gauge.arch v 1) F A := by
  choose Y hy hy' using hz
  obtain ⟨d, hd⟩ := glue (r := fun v => a (.fin v)) ha hi
    (Z := fun i : S => Y (.fin i.val)) (fun i => hy' (.fin i.val))
  obtain ⟨e, he⟩ := glue_inf (Y := fun w => Y (.inf w)) (fun w => hy' (.inf w))
  refine ⟨_, _, ⟨hp,
    combination hs hL (le_max_left ..) (fun i : S => hy (.fin i.val)) d,
    combination hs hL (le_max_right ..) (fun w => hy (.inf w)) e,
    fun v => ?_, fun w => ?_⟩⟩
  · rw [ga_fin, add_zero]
    exact hd v
  · rw [ga_inf]
    exact he w

end OAI.NumberTheory.ABC.HeightPrice
end

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Height
section
namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

open Filter

variable [Finite X] {T : X → K}

theorem blend_mean {a b : Place K → ℝ} {A B : ℝ}
    (ha : HasMean a A) (hb : HasMean b B) (θ : ℝ) :
    HasMean (fun v => blend v θ (a v) (b v)) ((1 - θ) * A + θ * B + 2) :=
  ((ha.const_mul _).add (hb.const_mul _)).add (hasMean_arch _)

omit [Finite X] in
private theorem exists_bound {a : Place K → ℝ} (ha : Light a)
    (hi : ∀ x, IsIntegral ℤ (T x)) :
    ∃ b : Place K → ℝ, Light b ∧ (∀ v, Bound v T (b v)) ∧ (∀ v, a v ≤ b v) := by
  obtain ⟨C, hc, ht⟩ := bound_inf T (fun w => |a (.inf w)|)
  refine ⟨fun v => |a v| + Gauge.arch v C, ha.abs.add (light_arch C), ?_, ?_⟩
  · rintro (w | v) <;> dsimp only
    · rw [ga_inf]
      exact ht w
    · rw [ga_fin, add_zero]
      intro x
      exact ((FinPlace.isIntegral_iff _).mp (hi x) v).trans
        (one_le_exp_iff.mpr (abs_nonneg _))
  · intro v
    refine (le_abs_self _).trans (le_add_of_nonneg_right ?_)
    rcases v with w | v
    · rwa [ga_inf]
    · rw [ga_fin]

theorem height {H : ColdPrice K} (ho : ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    {h : ℝ} (hp : H.val L T = ↑h)
    {a : Place K → ℝ} {μ δ : ℝ} (ha : HasMean a μ) (hμ : μ < 0) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ¬ ∀ v, ∃ Y,
      H.val (L.pow n) Y ≤ ↑((n : ℝ) * h - n * δ) ∧
      Bound v (tpow T n - Y) (n * a v) := by
  obtain ⟨b, hb, ht, hab⟩ := exists_bound ha.1 hi
  obtain ⟨θ, hθ, hneg⟩ := small hμ (mean b - μ)
  have hf := eventually_cofinite.mp (Place.eventually_iff_fin.mp
    (light_iff_eventually.mp ha.1))
  let S := hf.toFinset

  filter_upwards [large (neg_pos.mpr hneg) 3,
    large (mul_pos hθ.1 hδ) (2 * toll s + 1 + θ * overhead s S)]
    with n hn hg
  intro hlocal
  have hi' : ∀ x, IsIntegral ℤ (tpow T n x) := fun x =>
    IsIntegral.prod _ (fun i _ => hi (x i))
  have ha' : ∀ v ∉ S, n * a (.fin v) = 0 := by
    intro v hv
    rw [show a (.fin v) = 0 by simpa [S] using hv, mul_zero]
  have hL' := (L.supp_pow n).trans hL
  obtain ⟨F, A, p⟩ := patch hs hL' S hi' (fee_pow hp n)
    (a := fun v => n * a v) ha' hlocal

  have hm := blend_mean ((ha.const_mul n).add (hasMean_arch 1))
    ((hb.hasMean.const_mul n).add (hasMean_arch 1)) θ
  refine p.obstruction ho hs hL' hθ (by linarith only [hg]) (fun v => ?_) (fun v => ?_) hm
    (by linarith only [hn])
  · exact ((ht v).pow n).mono (le_add_of_nonneg_right (by unfold Gauge.arch; split <;> norm_num))
  · gcongr
    exact hab _

end OAI.NumberTheory.ABC.HeightPrice
end

-- OpenAI math · OAI.NumberTheory.ABC.HeightPrice.Menu
section
namespace OAI.NumberTheory.ABC.HeightPrice

open Real NumberField
open OAI.NumberTheory.Transcendence Tensor Arith Gauge
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K X : Type} [Field K] [NumberField K]

variable [Finite X]

private theorem bound_entries {v : Place K} {T : X → K} {a e : ℝ}
    (h : ∀ x, v.abv (T x) ≤ exp a)
    (he : 0 ≤ e) (hcard : log (Nat.card X) ≤ e) :
    Bound v T (a + Gauge.arch v e) := by
  cases v with
  | fin v =>
    rw [ga_fin, add_zero]
    exact h
  | inf w =>
    rw [ga_inf]
    have hN : (Nat.card X : ℝ) ≤ (exp e) ^ 2 := by
      rw [← exp_nat_mul]
      exact le_trans (le_exp_log _) (exp_le_exp.mpr (by push_cast; linarith))
    let := Fintype.ofFinite X
    rw [Bound, archEu, finsum_eq_sum_of_fintype]
    refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
    rw [add_comm, exp_add, mul_pow]
    calc
      _ ≤ ∑ _x : X, (exp a) ^ 2 := Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (w.val.nonneg _) (by
          simpa only [InfinitePlace.coe_apply, Place.abv_inf] using h x) _
      _ = Nat.card X * (exp a) ^ 2 := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (sq_nonneg _)

private theorem gap_test {H : ColdPrice K} (ho : ArchOnly H)
    {s : Finset Plane} {L : Layout Plane X} {T : X → K}
    {p g θ : ℝ} {a b : Place K → ℝ} {μ : ℝ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v, Bound v T (b v))
    (hy : ∀ v, ∃ Y, H.val L Y ≤ ↑p ∧ Bound v (T - Y) (a v))
    (hθ : θ ∈ Set.Ioc 0 1)
    (hg : 2 * toll s + 1 ≤ θ * g)
    (hm : HasMean (fun v => blend v θ (a v) (b v)) μ) (hμ : μ < 0) :
    H.val L T ≤ ↑(p + g) := by
  by_contra! hc
  have hT : T ≠ 0 := fun he => by simp [he] at hc
  have hp := H.val_eq_real L hT
  rw [hp, WithBot.coe_lt_coe] at hc

  obtain ⟨n, hn⟩ := (height ho hs hL hi hp hm hμ (zero_lt_one' ℝ)).exists
  apply hn
  intro v
  rw [mul_one]
  rcases le_total (a v) (b v) with hv | hv
  · obtain ⟨Y, hcheap, hsmall⟩ := hy v
    refine ⟨cut T Y n θ, cut_fee hs hL hp.le ?_ hθ.1 hg n,
      cut_bound hsmall (hb v) hv hθ.2 n⟩
    exact hcheap.trans (WithBot.coe_le_coe.mpr (by linarith only [hc]))
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero]
    refine ((hb v).pow n).mono (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    unfold blend
    have hc' : 0 ≤ Gauge.arch v 2 := by unfold Gauge.arch; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hθ.2), hc']

theorem menu {H : ColdPrice K} (ho : ArchOnly H) : Menu H := by
  intro X _ s L T ζ h p a hs hL hz hz' hh hcard ha hmean hT hy
  have he : 0 ≤ ζ * h / 8 := by linarith only [hh]

  refine gap_test ho hs hL (fun x => ?_) (fun v => bound_entries (hT v) he hcard)
    (fun v => ?_) ?_ ?_
    (blend_mean (ha.hasMean.add (hasMean_arch (ζ * h / 8)))
      ((hasMean_arch (10 * h)).add (hasMean_arch (ζ * h / 8))) (ζ / 100)) ?_
  · exact (FinPlace.isIntegral_iff _).mpr fun v => by simpa [ga_fin] using hT (.fin v) x
  · obtain ⟨Y, hy₁, hy₂⟩ := hy v
    exact ⟨Y, hy₁, bound_entries hy₂ he hcard⟩
  · constructor <;> linarith only [hz, hz']
  · rw [show ζ / 100 * ((Flat.width s + 1) * 300 / ζ) = 3 * (Flat.width s + 1) by
      field_simp; ring]
    have hw := H.width_nonneg s hs
    unfold toll
    linarith only [mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hw, hw]
  · linarith only [mul_le_mul_of_nonneg_left hmean (by linarith only [hz'] : 0 ≤ 1 - ζ / 100),
      mul_le_mul_of_nonneg_right hz' (by linarith only [hh] : 0 ≤ ζ * h), hh]

end OAI.NumberTheory.ABC.HeightPrice
end

-- OpenAI math · OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height.Spec
section
section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter

def ColdPrice.height
    {K : Type} [Field K] [NumberField K] (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → K},
    T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
    ∀ (s : Finset (FinPlace K)) (a : s → ℝ) {δ : ℝ}, 0 < δ →
    (∃ᶠ n : ℕ in atTop,
      ∀ v : s, ∃ Z, H.val (L.pow n) Z ≤ ↑((n : ℝ) * (H.real L T - δ)) ∧
        ∀ x, v.val.abv ((tpow T n - Z) x) ≤ Real.exp (n * a v)) →
    0 ≤ (∑ v : s, v.val.place.weight * a v) + Price.arch T

def ColdPrice.tpUpper {K : Subfield ℂ} (H : ColdPrice K) : Prop :=
  ∀ {X : Type} [Finite X] {L : Layout Plane X} {T : X → K} {p : ℝ},
    TP L (K.subtype ∘ T) p → H.val L T ≤ ↑(p * Real.log 2)

def Price.HeightInput : Prop :=
  ∀ (K : Subfield ℂ) [NumberField K], Complex.I ∈ K →
    ∃ H : ColdPrice K, H.height ∧ H.tpUpper

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Price.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

theorem bits_nonneg (X : Type) : 0 ≤ bits X := by
  unfold bits
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem bits_eq (X : Type) [Fintype X] :
    bits X = Real.logb 2 (Fintype.card X) := by rw [bits, Nat.card_eq_fintype_card]

theorem bits_le_iff (X : Type) [Fintype X] [Nonempty X] (r : ℝ) :
    bits X ≤ r ↔ (Fintype.card X : ℝ) ≤ (2 : ℝ)^r := by
  rw [bits_eq, Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem rpow_bits (X : Type) [Fintype X] [Nonempty X] :
    (2 : ℝ)^(bits X) = Fintype.card X := by
  rw [bits_eq, Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

@[simp] theorem bits_bool : bits Bool = 1 := by norm_num [bits_eq]

theorem bits_fun (X Y : Type) [Finite X] :
    bits (X → Y) = Nat.card X * bits Y := by
  rw [bits,bits,Nat.card_fun,Nat.cast_pow,Real.logb_pow]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

def empty (S : Type) : Wires S where
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  alphabet := fun _ => Unit

def single (s t : S) (X : Type) [Finite X] [Nonempty X] : Wires S where
  E := Unit
  src := fun _ => s
  dst := fun _ => t
  alphabet := fun _ => X
  finA := fun _ => Fintype.ofFinite X

def append (V W : Wires S) : Wires S where
  E := V.E ⊕ W.E
  src := Sum.elim V.src W.src
  dst := Sum.elim V.dst W.dst
  alphabet := Sum.elim V.alphabet W.alphabet
  finA := Sum.rec V.finA W.finA
  nonempty := Sum.rec V.nonempty W.nonempty

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

def join (V W : Wires S) (p : V.Index × W.Index) : (V.append W).Index :=
  Sum.rec p.1 p.2

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.res [Finite X] (h : Supply L T p) (hr : L.Res T M U) :
    Supply M U p := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw,e.trans hr⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero]; positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

theorem res [Finite X] (h : ShortSupply L T p r) (hr : L.Res T M U) :
    ShortSupply M U p r := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at hr
  obtain ⟨f,hf,e⟩ := hr
  obtain ⟨I,inst,W,hI,hw,he⟩ := h
  refine ⟨I,inst,fun i y => ∑ x, W i x * f (x,y), hI,
    fun i => (hw i).res (Layout.res_kernel (W i) hf), ?_⟩
  funext y
  simp only [e,he,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem Wires.tp (W : Wires S) : TP W.layout (W.tensor ℂ) W.cost := W.supply.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem res [Finite X] (h : TP L T p) (hr : L.Res T M U) : TP M U p := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.res (hr.tpow n)

theorem pull [Finite X] (h : TP L T p) {f : Y → X} (hf : M.Local L f) :
    TP M (fun y => T (f y)) p := h.res (Layout.res_pull T hf)

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

theorem send [Finite X] [Finite Y] {s t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) {g : X → Y} (hg : L.At s g) :
    TP L (fun x => V (x, g x)) (p + dist s t * bits Y) := by
  let := Fintype.ofFinite Y
  have hf : (L.prod (Layout.atom t Y)).Local (Layout.wire s t Y)
      (fun u => (g u.1,u.2)) :=
    (hg.local_atom.comp (L.local_fst _)).prod (L.local_snd _)
  refine (h.mul ((tp_wire s t Y).pull hf)).contract.congr (fun x => ?_)
  classical
  simp [wire]

theorem move [Finite X] [Finite Y] {t : S} {V : X × Y → ℂ}
    (h : TP (L.prod (Layout.atom t Y)) V p) (s : S) :
    TP (L.prod (Layout.atom s Y)) V (p + dist s t * bits Y) := by
  let M := L.prod (Layout.atom s Y)
  have hf : (M.prod (Layout.atom t Y)).Local (L.prod (Layout.atom t Y))
      (fun u => (u.1.1,u.2)) := fun _ _ _ h => ⟨h.1.1,h.2⟩
  have hg : M.At s Prod.snd := fun _ _ h => h.2 rfl
  exact (h.pull hf).send hg

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Price.Power
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

def Rate (L : Layout S X) (T : X → ℂ) (p r : ℝ) : Prop :=
  ∃ c : ℝ, ∀ n : ℕ, ShortSupply (L.pow n) (tpow T n) (p*n+c) (r*n+c)

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Price.Sums
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

def wordType (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Nat.card {j // f j = i}, Nat.lt_succ_of_le (by
    simpa using Nat.card_le_card_of_injective
      (fun j : {j // f j = i} => j.val) Subtype.val_injective)⟩

theorem perm_of_wordType_eq {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, g (e j) = f j := by
  classical
  have hc (i : I) : Fintype.card {j // f j = i} = Fintype.card {j // g j = i} := by
    simp only [← Nat.card_eq_fintype_card]
    exact congrArg Fin.val (congrFun h i)
  exact ⟨_, Equiv.ofFiberEquiv_map (fun i => Fintype.equivOfCardEq (hc i))⟩

open Filter in
theorem eventually_poly_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (↑(n+1 : ℕ) : ℝ)^k ≤ (2:ℝ)^(ε*n) := by
  let r := (2:ℝ)^ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  have hr0 : 0 < r := zero_lt_one.trans hr
  have he : ∀ᶠ m : ℕ in atTop, (m:ℝ)^k / r^m ≤ 1/r :=
    (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually
      (ge_mem_nhds (by positivity))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with n hn
  have h := (div_le_iff₀ (pow_pos hr0 (n+1))).mp hn
  rwa [pow_succ', ← mul_assoc, one_div, inv_mul_cancel₀ hr0.ne', one_mul,
       show r = (2:ℝ)^ε from rfl, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at h

open Filter in
theorem eventually_bits_types (I : Type) [Finite I] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, bits (I → Fin (n+1)) ≤ ε*n := by
  classical
  let := Fintype.ofFinite I
  filter_upwards [eventually_poly_le (Fintype.card I) hε] with n hn
  rw [bits_le_iff, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hn

theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in

theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

theorem TP.sum_sharp [Fintype I] {T : I → X → ℂ} {p : I → ℝ}
    (hw : Width L.supp w) (hw0 : 0 < w)
    (h : ∀ i, TP L (T i) (p i))
    (hq : ∑ i, (2:ℝ)^(p i/w) ≤ (2:ℝ)^(q/w)) :
    TP L (fun x => ∑ i, T i x) q := by
  refine tp_sum_length hw (fun i => q/w - p i/w) ?_ (fun i => (h i).mono ?_)
  · simp only [neg_sub, Real.rpow_sub (by norm_num : (0:ℝ)<2), ← Finset.sum_div]
    exact (div_le_one (by positivity)).mpr hq
  · exact le_of_eq (by field_simp; ring)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

theorem TP.neg {T : X → ℂ} (h : TP L T p) : TP L (-T) p := by
  simpa using h.smul (-1)

theorem TP.sub {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T - U) (max p q + w) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg hw

end OAI.NumberTheory.Transcendence.Tensor
end
end
end
