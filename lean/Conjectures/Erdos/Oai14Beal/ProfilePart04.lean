import Conjectures.Erdos.Oai14Beal.ABCPart01
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Profile/ZoomBasic.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

abbrev phys (i : Z.I) (f : ℝ → ℝ) (r : ℝ) : ℝ := f (Z.b i * r)

lemma radial (hf : Radial a f) (i : Z.I) : Radial a (phys Z i f) :=
  hf.dilate (Z.b_pos i)

abbrev frame (i : Z.I) (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    (Z.lab i).Screen I S :=
  (Z.lab i).raster I S a (phys Z i f)

lemma win :
    Z.win I S a f = Probe.pack Z.u (fun i => frame Z i I S a f) :=
  Z.win_def ..

lemma view {D : Cut} :
    Z.view D S a f =
      Probe.pack Z.u (fun i => (Z.lab i).layer D S a (phys Z i f)) := by
  rw [ScaledModel.view, win, ← Probe.pack_focus _ _ _ D.le]

abbrev ν (i : Z.I) (I : Sector) (S : Shape) : Measure ℝ :=
  (Z.lab i).μShape I S (Z.b i)

variable [Bose]

lemma ae_ν (i : Z.I) {p : ℝ → Prop} (h : ∀ᵐ r ∂logHaar, p r) :
    ∀ᵐ r ∂ν Z i I S, p r :=
  Measure.ae_sum_iff.mpr fun _ => ae_mono ((Z.lab i).bose.μ_le_logHaar _ _) h

lemma map (i : Z.I) :
    Measure.map (fun r => Z.b i * r) ((Z.lab i).μShape I S 1) = ν Z i I S := by
  unfold ν μShape
  rw [Measure.map_sum (by fun_prop)]
  congr 1; ext1
  rw [←(Z.lab i).bose.μ_mul _ _ (Z.b_pos i), div_mul_eq_mul_div, one_mul]

lemma integral_phys (i : Z.I) (f : ℝ → ℝ) :
    (∫ r, phys Z i f r ∂(Z.lab i).μShape I S 1) = ∫ r, f r ∂ν Z i I S := by
  rw [← map, (mul_me (Z.b_pos i)).integral_map]

lemma defect (i : Z.I) (hf : Radial a f) (hg : Radial a g) :
    (frame Z i I S a f).defect (frame Z i I S a g) =
      Asymptotic.const _ (cost (ν Z i I S) f g) := by
  unfold frame
  rw [raster_defect (radial Z hf i) (radial Z hg i)]
  exact congrArg _ (integral_phys Z i (fun r => max (f r - g r) 0))

lemma integrable_ν (hf : Integrable f logHaar) (i : Z.I) :
    Integrable f (ν Z i I S) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  rw [Measure.sum_fintype]
  exact integrable_finsetSum_measure.mpr fun _ _ =>
    hf.mono_measure ((Z.lab i).bose.μ_le_logHaar _ _)

lemma tendsto_ν (I : Sector) (S : Shape) (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂ν Z i I S) Z.u
      (𝓝 (Nat.card S.D * I.mass * ∫ r, f r ∂logHaar)) := by
  unfold ν μShape
  let := Fintype.ofFinite S.D
  simp_rw [Measure.sum_fintype, integral_finsetSum_measure
    (fun _ _ => hf.mono_measure ((Z.lab _).bose.μ_le_logHaar _ _))]
  rw [mul_assoc, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine tendsto_finsetSum _ fun d _ => ?_
  exact Bose.tends_μ _ _ (Z.tendsto_b.atTop_div_const (by exact_mod_cast S.pos d)) hf

lemma win_const : Z.win I S a (fun _ => a) = Probe.tap (up a) := by
  rw [win]
  simp only [frame, raster_const, Probe.pack_tap]

lemma win_mono_ae (hf : Radial a f) (hg : Radial b g)
    (hab : a ≤ b) (h : ∀ᵐ r ∂logHaar, f r ≤ g r) :
    Z.win I S a f ≤ Z.win I S b g := by
  rw [win, win]
  refine Probe.pack_mono (.of_forall fun i => raster_mono_ae (radial Z hf i) (radial Z hg i) hab ?_)
  have hi := ae_ν (I := I) (S := S) Z i h
  rw [← map] at hi
  exact ae_of_ae_map (by fun_prop) hi

lemma win_sup (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊔ Z.win I S a g = Z.win I S a (fun r => max (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_sup]
  exact Probe.pack_congr (.of_forall fun i => raster_sup (radial Z hf i) (radial Z hg i))

lemma win_inf (hf : Radial a f) (hg : Radial a g) :
    Z.win I S a f ⊓ Z.win I S a g = Z.win I S a (fun r => min (f r) (g r)) := by
  rw [win, win, win, ← Probe.pack_inf]
  exact Probe.pack_congr (.of_forall fun i => raster_inf (radial Z hf i) (radial Z hg i))

lemma win_raise (hf : Radial a f) (hab : a ≤ b) :
    Z.win I S a f ⊔ Probe.tap (up b) = Z.win I S b (fun r => max b (f r)) := by
  rw [← win_const Z, win, win, win, ← Probe.pack_sup]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [raster_const, raster_raise (radial Z hf i) hab]

lemma win_res (hf : Radial a f) (h : J ≤ I) :
    (Z.win I S a f).res J = Z.win J S a f := by
  rw [win, win, ← Probe.pack_res _ _ h]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.res (radial Z hf i) h)

lemma win_shift (hf : Radial a f) (t : ℝ) :
    (Z.win I S a f).shift (up t) = Z.win I S (a + t) (fun r => f r + t) := by
  rw [win, win, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => (Z.lab i).raster_laws.shift (radial Z hf i) _)

lemma tap_le_win (hf : Radial a f) : Probe.tap (up a) ≤ Z.win I S a f := by
  rw [← win_const Z]
  exact win_mono_ae Z (.const _) hf le_rfl (logHaar_ae_pos.mono fun _ hr => hf.le hr)

lemma view_shift {D : Cut} (hf : Radial a f) (t : ℝ) :
    (Z.view D S a f).shift (up t) = Z.view D S (a + t) (fun r => f r + t) := by
  rw [view, view, ← Probe.pack_shift]
  exact Probe.pack_congr (.of_forall fun i => layer_shift (radial Z hf i) _)

lemma win_cap_μ (hf : Radial a f) :
    (Z.win I S a f).cap (up a) =
      Asymptotic.mk Z.U (fun j => ∫ r, f r - a ∂ν Z j.1 I S) := by
  rw [← Probe.defect_tap_right (tap_le_win Z hf), ← win_const Z, win, win, Probe.defect_pack]
  simp_rw [defect Z _ hf (Radial.const _), cost_base _ hf, ← Asymptotic.mk_const]
  rw [Asymptotic.pack_mk]

lemma win_len_sub (hf : Radial a f) (hg : Radial a g)
    (hi : Integrable (fun r => f r - g r) logHaar) :
    (Z.win I S a f).len - (Z.win I S a g).len =
      Asymptotic.const Z.U (Nat.card S.D * I.mass * ∫ r, f r - g r ∂logHaar) := by
  have eq : (Z.win I S a f).cap (up a) - (Z.win I S a g).cap (up a) =
      (Z.win I S a f).len - (Z.win I S a g).len := sub_sub_sub_cancel_right ..
  rw [← eq, win_cap_μ Z hf, win_cap_μ Z hg, ← Asymptotic.mk_sub, Asymptotic.mk_eq_const]
  apply ((tendsto_ν Z I S hi).comp Z.tendsto_fst).congr
  intro j
  rw [Function.comp_apply, ← integral_sub (integrable_base _ hf) (integrable_base _ hg)]
  simp

lemma win_hinge {s : ℝ} (hs : 0 < s) :
    Z.win I S a (fun r => max a (b - s / r)) =
      Probe.pack Z.u (fun i => (Z.lab i).query I S (up a) (up b) (s / Z.b i)) := by
  simp_rw [Z.win_def, ← div_div]
  exact Probe.pack_congr (.of_forall fun i => raster_line (div_pos hs (Z.b_pos i)))

end OAI.NumberTheory.Beal.ScaledModel.Zooming

end
end
end

/- OAI/NumberTheory/Beal/Profile/ProductSeparation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

open scoped Pointwise
variable {I J K : Sector} {f g h : ℝ → ℝ} {r t u v : ℝ}

structure Pair (I J K : Sector) where
  site : Plane
  left : Demand
  right : Demand
  height : ℝ
  temp_left : ∀ x ∈ I, temp x site ≤ left.height
  temp_right : ∀ x ∈ J, temp x site ≤ right.height
  temp_lower : ∀ x ∈ K, height ≤ temp x site

def Pair.reaches (p : Pair I J K) (r t : ℝ) : Prop :=
  p.left.score + p.right.score < r * (p.height - t)

private lemma intersection
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r)
    (hi : r * K.lo ≤ u * I.hi + v * J.hi)
    (lo : u * I.lo + v * J.lo ≤ r * K.hi) :
    ∃ x ∈ I, ∃ y ∈ J, ∃ z ∈ K, u * x + v * y = r * z := by
  have hes : (((fun x => u * x) '' Icc I.lo I.hi + (fun x => v * x) '' Icc J.lo J.hi) ∩
      ((fun x => r * x) '' Icc K.lo K.hi)).Nonempty := by
    have hI := mul_le_mul_of_nonneg_left I.lt.le hu
    have hJ := mul_le_mul_of_nonneg_left J.lt.le hv
    have hK := mul_le_mul_of_nonneg_left K.lt.le hr
    rw [image_mul_left_Icc hu I.lt.le, image_mul_left_Icc hv J.lt.le, image_mul_left_Icc hr K.lt.le,
      Icc_add_Icc hI hJ, Icc_inter_Icc, nonempty_Icc]
    exact max_le (le_min (add_le_add hI hJ) lo) (le_min hi hK)
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, z, hz, e⟩ := hes
  exact ⟨_, hx, _, hy, _, hz, e.symm⟩

lemma separate (he : EnergyLe I J K f g h)
    (hr : 0 < r) (ht : t < h r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ p : Pair I J K, p.reaches r t ∧ p.left.eligible f u ∧ p.right.eligible g v := by
  by_contra hn
  let ok (S : Plane) (c a b : ℝ) :=
    (∀ x ∈ I, temp x S ≤ a) ∧ (∀ x ∈ J, temp x S ≤ b) ∧ (∀ x ∈ K, c ≤ temp x S)
  have hfail (S c a b) (h : ok S c a b) :
      r * (c - t) ≤ u * (a - f u) + v * (b - g v) := by
    by_contra! hx
    obtain ⟨d, hd, hd'⟩ := exists_between (lt_sub_iff_add_lt.mpr hx)
    obtain ⟨e, he, he'⟩ := exists_between (lt_sub_comm.mp hd')
    exact hn ⟨⟨S, ⟨a, d⟩, ⟨b, e⟩, c, h.1, h.2.1, h.2.2⟩, lt_sub_iff_add_lt'.mp he', hd, he⟩
  have test (S c a b) (h : ok S c a b) :
      r * c ≤ u * a + v * b := by
    by_contra! hx
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hx) (r * t - u * f u - v * g v)

    rw [nsmul_eq_mul] at hn
    have hm {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n)
    have hscale : ok ((n : ℝ) • S) (n * c) (n * a) (n * b) := by
      simp only [ok, temp_smul]
      exact ⟨fun x hx => hm (h.1 x hx), fun x hx => hm (h.2.1 x hx), fun x hx => hm (h.2.2 x hx)⟩
    linarith only [hn, hfail _ _ _ _ hscale]
  have hup (c) : ok (up c) c c c := by simp [ok]
  have hadd : u + v = r := by
    linarith only [test _ _ _ _ (hup 1), test _ _ _ _ (hup (-1))]
  let S : Plane := PiLp.single 2 0 1
  have hS (x) : temp x S = x := by simp [S, temp]
  have hpos : ok S K.lo I.hi J.hi := by
    simp only [ok, hS]
    exact ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.1⟩
  have hneg : ok (-S) (-K.hi) (-I.lo) (-J.lo) := by
    simp only [ok, temp_neg, hS, neg_le_neg_iff]
    exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.2⟩
  obtain ⟨x, hx, y, hy, z, hz, e⟩ := intersection hu hv hr.le (test _ _ _ _ hpos)
    (by linarith only [test _ _ _ _ hneg])
  linarith only [mul_lt_mul_of_pos_left ht hr, he x hx y hy z hz _ _ _ hu hv hr hadd e,
    hfail _ _ _ _ (hup 0)]

lemma Demand.eventual (d : Demand) (hf : LowerSemicontinuous f)
    (h : d.eligible f u) :
    ∀ᶠ x in 𝓝 u, 0 ≤ x → d.eligible f x := by
  have ht : Continuous (fun y : ℝ => u * (d.height - y)) := by fun_prop
  obtain ⟨y, hy, hy'⟩ := ((show ∀ᶠ y in 𝓝[<] (f u), y < f u from self_mem_nhdsWithin).and
    (((ht.tendsto _).eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds)).exists
  have ht : Continuous (fun x : ℝ => x * (d.height - y)) := by fun_prop
  filter_upwards [hf u y hy, (ht.tendsto _).eventually (gt_mem_nhds hy')] with x hx hx' h0
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_left hx.le _) h0) hx'

def Pair.vertical (I J K : Sector) (a b c : ℝ) : Pair I J K :=
  ⟨up a, ⟨a, b⟩, ⟨a, c⟩, a, by simp, by simp, by simp⟩

lemma low_eligible {a b w : ℝ} (hf : Radial w f) (ha : a ≤ w)
    (hu : 0 ≤ u) (hb : -u < b) :
    Demand.eligible ⟨a - 1, b⟩ f u := by
  change u * _ < b
  refine lt_of_le_of_lt ?_ hb
  rcases hu.eq_or_lt with rfl | hu
  · simp
  rw [← mul_neg_one]
  exact mul_le_mul_of_nonneg_left (by dsimp; linarith [hf.le hu]) hu.le

lemma finite_menu (he : EnergyLe I J K f g h)
    (hf : Radial u f) (hg : Radial v g)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hr : 0 < r) (ht : t < h r) :
    ∃ (s : Set ℝ) (D : Set (Pair I J K)), IsBand s ∧ s ∈ 𝓝 r ∧ D.Finite ∧
      (∀ p ∈ D, ∀ x ∈ s, p.reaches x t) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → ∃ p ∈ D, p.left.eligible f x ∧ p.right.eligible g y) := by
  let V (p : Pair I J K) := interior
      {x : ℝ × ℝ | 0 ≤ x.1 → 0 ≤ x.2 → p.left.eligible f x.1 ∧ p.right.eligible g x.2}
  let B := {p : Pair I J K | p.reaches r t}

  let a := min u v
  obtain ⟨M, hM⟩ := exists_gt (1 - r * (a - 1 - t))
  have hcov : Icc 0 M ×ˢ Icc 0 M ⊆ ⋃ p ∈ B, V p := by
    intro x hx
    obtain ⟨p, hp, h₁, h₂⟩ := separate he hr ht hx.1.1 hx.2.1
    refine mem_iUnion₂.mpr ⟨p, hp, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(continuous_fst.tendsto x).eventually (Demand.eventual _ hf' h₁),
      (continuous_snd.tendsto x).eventually (Demand.eventual _ hg' h₂)]
    exact fun _ h k hx hy => ⟨h hx, k hy⟩
  obtain ⟨D, hDB, hD, hcov⟩ := (isCompact_Icc.prod isCompact_Icc).elim_finite_subcover_image
    (fun _ _ => isOpen_interior) hcov
  let p := Pair.vertical I J K (a - 1) (-M) 1
  let q := Pair.vertical I J K (a - 1) 1 (-M)
  let E := insert p (insert q D)
  have hE : E.Finite := (hD.insert _).insert _
  have hEB : E ⊆ B :=
    insert_subset (show -M + 1 < r * (a - 1 - t) by linarith only [hM])
      (insert_subset (show 1 + -M < r * (a - 1 - t) by linarith only [hM]) hDB)
  have hreach : ∀ᶠ x in 𝓝 r, ∀ p ∈ E, p.reaches x t := by
    rw [hE.eventually_all]
    exact fun p hp => (tendsto_id.mul_const (p.height - t)).eventually (lt_mem_nhds (hEB hp))
  obtain ⟨l, d, hld, hs, hreach⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (inter_mem (Ioi_mem_nhds hr) hreach)
  have hl : 0 < l := (hreach (left_mem_Icc.mpr (hld.1.trans hld.2))).1
  refine ⟨_, _, isBand_Icc hl d, hs, hE, fun _ hp _ hx => (hreach hx).2 _ hp, ?_⟩
  intro x y hx hy
  rcases lt_or_ge M x with h | hx'
  · exact ⟨p, Or.inl rfl,
      low_eligible hf (min_le_left ..) hx (neg_lt_neg h),
      low_eligible hg (min_le_right ..) hy (neg_nonpos.mpr hy |>.trans_lt one_pos)⟩
  rcases lt_or_ge M y with h | hy'
  · exact ⟨q, Or.inr (Or.inl rfl),
      low_eligible hf (min_le_left ..) hx (neg_nonpos.mpr hx |>.trans_lt one_pos),
      low_eligible hg (min_le_right ..) hy (neg_lt_neg h)⟩
  obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (hcov (a := (x, y)) ⟨⟨hx, hx'⟩, hy, hy'⟩)
  exact ⟨z, Or.inr (Or.inr hz), interior_subset h hx hy⟩

end OAI.NumberTheory.Beal.LocalModel.H

end
end
end

/- OAI/NumberTheory/Beal/Profile/ProductFrobenius.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H

open Cone Profile ProbeCalculus G Filter MeasureTheory OAI.NumberTheory.ABC.Witt

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I : Sector} {a d : ℝ} {f : ℝ → ℝ} [Bose]
variable {Ω : World L.series}

omit [Bose] in
def Low (a d : ℝ) (f : ℝ → ℝ) : Prop := ∀ r, 0 < r → r * (f r - a) ≤ d

lemma has_low (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x} (hx : Ω.Has ((Probe.tap (up a) : L.Screen I Shape.id)) x) (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ x i w) :
    Ω.Has (L.raster I Shape.id a f) x := by
  have hl : ((L.raster I Shape.id a f)).pull (up a) (sc L .id c) ≤ ((Probe.tap (up a) : L.Screen I Shape.id)) := by
    rw [raster_pull hf le_rfl hc]
    exact raster_le_tap (radial_bend hf le_rfl hc.nonneg)
      (fun _ hr => max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀' hr).mpr (he _ hr))))
  refine (World.has_pull.mp ((hx.post_tap (fun i => Function.invFun (sc L .id c i))).mono hl)).2.congr ?_
  exact hd.mono fun _ hi => funext fun w => Function.invFun_eq ((hi w).imp fun _ h => h.symm)

lemma has_low_congr (hf : Radial a f) {c} (hc : Score L c d) (he : Low a d f)
    {x y} (hx : Ω.Has (L.raster I Shape.id a f) x) (hy : Ω.Has ((Probe.tap (up a) : L.Screen I Shape.id)) y)
    (hd : ∀ᶠ i in U B, ∀ w, L.red i c ∣ y i w - x i w) :
    Ω.Has (L.raster I Shape.id a f) y := by
  rw [← sub_add_cancel y x]
  exact (has_low hf hc he (hy.sub (hx.mono (tap_le_raster hf))) hd).add hx

variable {m n : ℕ}

local instance : Fact (Nat.Prime p) := ⟨p.prop⟩

omit [Bose] in
lemma μ_witt_succ :
    L.μShape I (W.shape p (n + 1)) 1 =
      L.μShape I (W.shape p n) 1 + L.μShape I .id (1 / ((p ^ n : ℕ) : ℝ)) := by
  rw [μShape_id]
  change Measure.sum (fun j : Fin (n + 1) => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) =
    Measure.sum (fun j : Fin n => L.μ I (1 / ((p ^ j.val : ℕ) : ℝ))) + _
  rw [Measure.sum_fintype, Measure.sum_fintype, Fin.sum_univ_castSucc]
  rfl

lemma integral_scale (hf : Radial a f) {b : ℝ} (hb : 0 < b) :
    ∫ r, f r - a ∂L.μShape I .id b =
      ∫ r, f (b * r) - a ∂L.μShape I .id 1 := by
  rw [μShape_id, μShape_id]
  have e := L.bose.μ_mul I 1 hb
  rw [one_mul] at e
  rw [e, integral_map (by fun_prop)]
  exact (hf.measurable.sub measurable_const).aestronglyMeasurable

lemma raster_pull_final (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).pull (up a) (fun _ => W.final) =
      L.raster I .id a (fun r => f (((p : ℝ) ^ n)⁻¹ * r)) := by
  have hp : 0 < p.val := p.prop.pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (raster_pull_unary (L := L) (I := I) (by positivity) one_pos hf (W.final_op p n)
      (W.reflects_final p n))

lemma raster_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (L.raster I (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      L.raster I (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (raster_pull_unary_le (L := L) (I := I) one_pos one_pos hf (W.trunc_op p h))

lemma raster_push_trunc_succ (hf : Radial a f) :
    (L.raster I (W.shape p (n + 1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      L.raster I (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_raster hf) (raster_pull_trunc_le hf _)
  have hp : 0 < p.val := p.prop.pos
  have ht : 0 < ((p : ℝ) ^ n)⁻¹ := by positivity
  rw [raster_pull_final hf, raster_cap hf, raster_cap hf, raster_cap (hf.dilate ht), μ_witt_succ,
    integral_add_measure (integrable_base _ hf) (integrable_base _ hf),
    Nat.cast_pow, one_div, integral_scale hf ht, map_add]

lemma has_trunc_lift (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (L.raster I (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ n h ih =>
    obtain ⟨z, hz, rfl⟩ := ih
    rw [← raster_push_trunc_succ hf,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨y, hy, rfl⟩

lemma has_base_lift (n : ℕ)
    (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I .id a f) x) :
    ∃ y, Ω.Has (L.raster I (W.shape p (n + 1)) a f) y ∧ (fun j ω => W.base (y j ω)) = x := by
  have hh : Ω.Has ((L.raster I (W.shape p 1) a f).pull (up a) (fun _ => W.final)) x := by
    rw [raster_pull_final hf]
    simpa only [pow_zero, inv_one, one_mul] using hx
  obtain ⟨y, hy, e⟩ := has_trunc_lift hf (World.has_pull.mp hh).2 (Nat.succ_pos n)
  refine ⟨y, hy, ?_⟩
  funext j ω
  exact congrArg W.base (congrFun (congrFun e j) ω)

lemma has_raster_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (L.raster I (W.shape p (n + 1)) a (fun r => f (((p ^ n : ℕ) : ℝ) * r))) x) :
    Ω.Has (L.raster I .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p.val := p.prop.pos
  have h := raster_pull_unary_le (L := L) (I := I) one_pos (by positivity) hf (W.ghost_op p n)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

omit [Bose] in
lemma score_p : Score L p.val (-Real.log (L.av p.val)) :=
  ⟨natCast_mem _ _, by rw [neg_neg, Real.exp_log L.av_p_pos]⟩

theorem has_raster_frob (hf : Radial a f) (he : Low a (-Real.log (L.av p.val)) f)
    (q : ℕ) (hq : ∃ n : ℕ, q = p.val ^ n)
    {x} (hx : Ω.Has (L.raster I .id a (fun r => f (q * r))) x) :
    Ω.Has (L.raster I Shape.id a f) (fun i w => x i w ^ q) := by
  obtain ⟨n, rfl⟩ := hq
  have ht : 0 < ((p ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos p.prop.pos n
  obtain ⟨y, hy, rfl⟩ := has_base_lift n (hf.dilate ht) hx
  refine has_low_congr hf score_p he (has_raster_ghost hf hy)
    ((hx.mono (tap_le_raster (hf.dilate ht))).post_tap (fun _ x => x ^ (p ^ n : ℕ))) ?_
  simp only [red_natCast]
  exact Eventually.of_forall fun _ _ => W.ghost_dvd _

end OAI.NumberTheory.Beal.LocalModel.H

end
end
end

/- OAI/NumberTheory/Beal/Profile/ZoomScale.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

lemma phys_dilate (i : Z.I) (d : ℝ) :
    phys Z i (fun r => f (d * r)) = fun r => phys Z i f (d * r) := by
  funext
  unfold phys
  rw [mul_left_comm]

lemma pull (T : Shape) (g : ∀ j, T.X (Z.R j) →+ S.X (Z.R j)) :
    (Z.win I S a f).pull (up a) g =
      Probe.pack Z.u (fun i => (frame Z i I S a f).pull (up a) (fun j => g (i, j))) := by
  rw [win, Probe.pack_pull]

variable [Bose] {T V : Shape} {m n : ℕ}

lemma win_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) ≤
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_mono (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary_le hm hn (radial Z hf i) g

lemma win_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T)
    (hm : 0 < m) (hn : 0 < n) (hg : g.Reflects) :
    (Z.win I T a f).pull (up a) (fun _ => g.f) =
      Z.win I S a (fun r => f ((n : ℝ) / m * r)) := by
  rw [pull, win]
  refine Probe.pack_congr (.of_forall fun i => ?_)
  unfold frame
  rw [phys_dilate]
  exact H.raster_pull_unary hm hn (radial Z hf i) g hg

lemma win_pull_bilin_le (hf : Radial a f) (g : Shape.Bilin S T V)
    (c : ∀ j, S.X (Z.R j)) :
    (Z.win I V a f).pull (up a) (fun j => g.f (c j)) ≤ Z.win I T a f := by
  rw [pull, win]
  exact Probe.pack_mono (.of_forall fun i => H.raster_pull_bilin_le (radial Z hf i) g _)

lemma pack_bend_le (hf : Radial a f) {k l : Z.I → ℝ}
    (hk : ∀ᶠ i in Z.u, 0 ≤ k i) (hl : ∀ᶠ i in Z.u, 0 ≤ l i)
    {d : ℝ} (ht : Tendsto k Z.u (𝓝 d)) (ht' : Tendsto l Z.u (𝓝 d)) :
    Probe.pack Z.u (fun i => frame Z i I S a (bend a (k i) f)) ≤
      Probe.pack Z.u (fun i => frame Z i I S a (bend a (l i) f)) := by
  obtain ⟨m, hm, hfm⟩ := hf.lower
  let g := (Ici m).indicator (fun r => r⁻¹)
  have hg : Integrable g logHaar :=
    (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hm)
  let e := fun i => |l i - k i| * ∫ r, g r ∂ν Z i I S
  have he : Tendsto e Z.u (𝓝 0) := by
    simpa using (ht'.sub ht).abs.mul (tendsto_ν Z I S hg)
  rw [← Probe.defect_le_zero, Probe.defect_pack]
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  rw [← eq]
  apply Asymptotic.pack_mono
  filter_upwards [hk, hl] with i hk hl
  have h₁ := radial_bend hf le_rfl hk
  have h₂ := radial_bend hf le_rfl hl
  unfold e
  rw [defect Z i h₁ h₂, Asymptotic.const_le, ← integral_const_mul]
  apply integral_le _ (cost_int _ h₁ h₂) ((integrable_ν Z hg i).const_mul _)
  intro r hr
  unfold g bend
  by_cases h : r ∈ Ici m
  · rw [indicator_of_mem h, ←div_eq_mul_inv]
    have nn : 0 ≤ |l i - k i| / r := by positivity
    apply max_le ((max_sub_max_le_max ..).trans _) nn
    rw [sub_self, sub_sub_sub_cancel_left, ← sub_div]
    exact max_le nn (div_le_div_of_nonneg_right (le_abs_self _) hr.le)
  · rw [indicator_of_notMem h, mul_zero, hfm r hr (not_le.mp h),
      max_eq_left (sub_le_self _ (div_nonneg hk hr.le))]
    exact max_le (sub_nonpos.mpr (le_max_left ..)) le_rfl

lemma frame_pull (hf : Radial a f) {i : Z.I} {c : Z.B} {k : ℝ}
    (hc : Score (Z.lab i) c k)
    {x : ∀ j, Z.R (i, j)} (hx : ∀ᶠ j in LocalModel.U Z.B, (Z.lab i).red j c = x j) :
    (frame Z i I S a f).pull (up a) (fun j => S.scale (x j)) =
      frame Z i I S a (bend a (Z.b i * k) f) := by
  have he : phys Z i (bend a (Z.b i * k) f) = bend a k (phys Z i f) := by
    funext r
    unfold phys bend
    rw [mul_div_mul_left _ _ (Z.b_pos i).ne']
  unfold frame
  rw [he, ← raster_pull (radial Z hf i) le_rfl hc]
  apply probe_ext
  intro W y
  rw [World.has_pull, World.has_pull, and_congr_right_iff]
  intro _
  exact ⟨fun h => h.congr (hx.mono fun j hj => by rw [sc, hj]),
    fun h => h.congr (hx.mono fun j hj => by rw [sc, hj])⟩

lemma win_pull_scale (hf : Radial a f) {c d} (hc : Z.Val c d) :
    (Z.win I S a f).pull (up a) (fun j => S.scale (c j)) =
      Z.win I S a (fun r => max a (f r - d / r)) := by
  have hd : ∀ᶠ _ in Z.u.toFilter, 0 ≤ d := Eventually.of_forall fun _ => hc.nonneg
  obtain ⟨x, hx, hc, ht⟩ := hc
  let k := fun i => -Real.log ((Z.lab i).av (x i))
  have hk : ∀ᶠ i in Z.u, Score (Z.lab i) (x i) (k i) := by
    filter_upwards [hx] with i hi
    exact ⟨hi.1, by rw [show -k i = _ from neg_neg _, Real.exp_log ((Z.lab i).av.pos hi.2)]⟩
  have hl : ∀ᶠ i in Z.u, 0 ≤ Z.b i * k i :=
    hk.mono fun i hi => mul_nonneg (Z.b_pos i).le hi.nonneg
  rw [pull, win]
  refine Eq.trans ?_ (le_antisymm
    (pack_bend_le Z hf hl hd ht tendsto_const_nhds)
    (pack_bend_le Z hf hd hl tendsto_const_nhds ht))
  apply Probe.pack_congr
  filter_upwards [hk, Z.eventually_iff.mp hc] with i hk hi using frame_pull Z hf hk hi

end OAI.NumberTheory.Beal.ScaledModel.Zooming

end
end
end

/- OAI/NumberTheory/Beal/Profile/ProductBinary.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable [Bose] {T V : Shape} {D : Cut} {W : World L.series}
variable {a b u v t : ℝ} {f g h : ℝ → ℝ} {s : Set ℝ}

abbrev scale (c : B) (x : Val W S) : Val W S := fun i w => sc L S c i (x i w)
abbrev product (β : Shape.Bilin S T V) (x : Val W S) (y : Val W T) : Val W V :=
  fun i w => β.f (x i w) (y i w)

variable (β : Shape.Bilin S T V)
variable {x : Val W S} {y : Val W T}

lemma input (hI : I ≤ J) {j : Plane} (ht : 0 ≤ t)
    (hu : ∀ r ∈ I, temp r j ≤ u)
    (hx : W.Has (q L I S b u t) x) :
    W.Has (L.query J S (up b) j t) x := by
  refine ((World.has_res hI).mp (hx.mono ?_)).2
  rw [L.bose.res_query ht hI]
  exact L.bose.query_mono ht le_rfl (by simpa)

lemma output (hs : IsBand s)
    {j : Plane} (hu : ∀ r ∈ D.J, u ≤ temp r j)
    (ht : 0 < t) {c : B} {k : ℝ} (hc : Score L c k)
    (he : ∀ r ∈ s, t - k ≤ r * (u - v))
    (hx : W.Has (L.query D.I S (up b) j t) x) :
    W.Has (L.layer D S b (rise b v s)) (scale c x) := by
  refine (World.has_pull (f := sc L S c) (a := up b) |>.mp (hx.mono ?_)).2
  have h := (hs.window_rise b v).toRadial
  rw [layer_pull h le_rfl hc, layer, Probe.focus_le_iff D.le (L.bose.tap_le_query ht.le),
    L.bose.res_query ht.le D.le]
  apply le_trans (b := q L D.J S b u t) _ (L.bose.query_mono ht.le le_rfl (by simpa))
  rw [← raster_line ht]
  apply raster_mono (radial_bend h le_rfl hc.nonneg) (radial_line ht)
  intro r hr
  have hlo := sub_le_self b (div_nonneg hc.nonneg hr.le)
  unfold bend line
  by_cases hrs : r ∈ s
  · rw [rise_of_mem _ _ hrs, ← max_sub_sub_right, ← max_assoc, max_eq_left hlo]
    apply max_le_max_left
    have := (div_le_iff₀' hr).mpr (he r hrs)
    rw [sub_div] at this
    linarith only [this]
  rw [rise_of_notMem _ _ hrs, max_eq_left hlo]
  exact le_max_left ..

lemma term (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (hs : IsBand s) (z : Pair I J D.J) (hz : ∀ r ∈ s, z.reaches r t)
    {c d : B} (hc : Score L c u) (hd : Score L d v)
    (hx : 0 < z.left.score + u ∧
      W.Has (q L I S b z.left.height (z.left.score + u)) x)
    (hy : 0 < z.right.score + v ∧
      W.Has (q L J T b z.right.height (z.right.score + v)) y) :
    W.Has (L.layer D V b (rise b t s)) (product β (scale c x) (scale d y)) := by
  have h := L.bose.has_query_bilin β hx.1.le hy.1.le
    (input hI hx.1.le z.temp_left hx.2)
    (input hJ hy.1.le z.temp_right hy.2)
  refine (output hs z.temp_lower (add_pos hx.1 hy.1) (hc.mul hd) ?_ h).congr ?_
  · intro r hr
    rw [add_add_add_comm, add_sub_cancel_right]
    exact (hz r hr).le
  · filter_upwards [L.eventually_mem_S hc.mem, L.eventually_mem_S hd.mem] with i hc hd
    funext w
    dsimp only [scale, sc, product]
    rw [β.scale_l, β.scale_r, L.red_mul hc hd, V.scale_mul_apply]

lemma local_term (hI : I ≤ D.I) (hJ : J ≤ D.I) (hf : Radial u f) (hg : Radial v g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y)
    (hs : IsBand s) {M : Set (Pair I J D.J)} (hM : M.Finite)
    (h : ∀ z ∈ M, ∀ r ∈ s, z.reaches r t)
    (hcov : ∀ x y, 0 ≤ x → 0 ≤ y → ∃ z ∈ M, z.left.eligible f x ∧ z.right.eligible g y) :
    ∀ᶠ b in atBot, W.Has (L.layer D V b (rise b t s)) (product β x y) := by
  have : Finite M := hM
  filter_upwards [localize hf (fun z : M => z.val.left) W I S,
    localize hg (fun z : M => z.val.right) W J T] with b h₁ h₂
  let P := L.layer D V b (rise b t s)
  refine h₁ (fun x => W.Has P (product β x y)) ?_ ?_ x hx
  · intro x z hx hz
    exact (hx.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro r hr c k hc x hx
  refine h₂ (fun y => W.Has P (product β (scale c x) y)) ?_ ?_ y hy
  · intro y z hy hz
    exact (hy.add hz).congr (Eventually.of_forall fun i => funext fun w => by simp [product])
  intro s hs' d l hd y hy
  obtain ⟨z, hz, h₁, h₂⟩ := hcov r s hr hs'
  exact term β hI hJ hs z (h z hz) hc hd (hx ⟨z, hz⟩ h₁) (hy ⟨z, hz⟩ h₂)

lemma tap_le (hf : Radial u f) (hu : a ≤ u) :
    Probe.tap (up a) ≤ L.raster I S u f :=
  (Probe.tap_mono (up_le hu)).trans (tap_le_raster hf)

lemma product_lsc (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    (hf' : LowerSemicontinuous f) (hg' : LowerSemicontinuous g)
    (hx : W.Has (L.raster I S u f) x) (hy : W.Has (L.raster J T v g) y) :
    W.Has (L.layer D V a h) (product β x y) := by
  have ht : W.Has (Probe.tap (up a) : L.Screen D.I V) (product β x y) := by
    obtain ⟨h₁, h₂⟩ := World.has_tap.mp (hx.mono (tap_le hf hu))
    obtain ⟨k₁, k₂⟩ := World.has_tap.mp (hy.mono (tap_le hg hv))
    exact World.has_tap.mpr ⟨(h₁.mono hI).map₂ (k₁.mono hJ) (fun _ x y => β.f x y),
      h₂.map₂ k₂ (fun _ x y => β.f x y)⟩
  refine World.has_of_approx ht.typed ?_
  intro ε hε
  let μ := L.μShape D.J V 1
  let p j := W.Has (L.layer D V a j) (product β x y)
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ h j ≤ ε by
    obtain ⟨j, hj, hj', hne⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [layer_defect hh hj, Asymptotic.const_le]
    exact hne
  refine approx_of_local μ hh p ?_ ?_ ?_ hε
  · unfold p; rw [layer_const]; exact ht
  · intro _ _ hi hj pi pj
    unfold p; rw [← layer_sup hi hj, World.has_sup]
    exact ⟨pi, pj⟩
  · intro r hr t _ ht'
    obtain ⟨s, M, hs, hs', hM, hz, hcov⟩ := finite_menu he hf hg hf' hg' hr ht'
    obtain ⟨b, hb, hb'⟩ := ((eventually_le_atBot a).and
      (local_term β hI hJ hf hg hx hy hs hM hz hcov)).exists
    have h := (hs.window_rise b t).toRadial
    refine ⟨_, h.raise hb, ?_, ?_⟩
    · unfold p; rw [← layer_raise h hb, World.has_sup]
      exact ⟨hb', ht⟩
    · filter_upwards [hs'] with x hx
      rw [rise_of_mem _ _ hx]
      exact (le_max_right ..).trans (le_max_right ..)

theorem read_product_le (hf : Radial u f) (hg : Radial v g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v) (hI : I ≤ D.I) (hJ : J ≤ D.I)
    (he : EnergyLe I J D.J f g h)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)} {y : ∀ i, X i → T.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i))
    (hy : ∀ᶠ i in U B, (A i).Typed J (y i))
    (hz : ∀ᶠ i in U B, (A i).Typed D.I (fun w => β.f (x i w) (y i w))) :
    ((L.layer D V a h).read (fun i w => β.f (x i w) (y i w)) : Read L.series A) ≤
      (L.raster I S u f).read x ⊔ (L.raster J T v g).read y := by
  rw [Read.le_iff_ub_zero]
  refine Read.ub_of_approx fun ε hε => ?_
  obtain ⟨f', h₁, k₁, l₁, n₁⟩ := exists_lsc (L.μShape I S 1) hf (half_pos hε)
  obtain ⟨g', h₂, k₂, l₂, n₂⟩ := exists_lsc (L.μShape J T 1) hg (half_pos hε)
  have ub := (Probe.read_ub hx (L.raster I S u f') (L.raster I S u f)).sup
    (Probe.read_ub hy (L.raster J T v g') (L.raster J T v g))
  refine (ub.mono ?_ le_rfl).weaken ?_
  · rw [Read.le_iff]
    intro W x
    rw [World.sees_sup, World.sees_read hx, World.sees_read hy, World.sees_read hz]
    rintro ⟨⟨a, hx⟩, _, hy⟩
    exact ⟨a, product_lsc β h₁ h₂ hh hu hv hI hJ (he.mono l₁ l₂ (fun _ _ => le_rfl)) k₁ k₂ hx hy⟩
  · rw [raster_defect h₁ hf, raster_defect h₂ hg, zero_add, ← map_add, Asymptotic.const_le]
    exact (add_le_add n₁ n₂).trans_eq (add_halves _)

end OAI.NumberTheory.Beal.LocalModel.H

end
end
end

/- OAI/NumberTheory/Beal/Profile/Saturation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.Saturation

open Cone Profile ProbeCalculus G H Filter Set MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {F : Type} [Finite F] {q : ℕ}

structure Labels (L : LocalModel B p) (q : ℕ) (l : F → B) : Prop where
  mem : ∀ x, l x ∈ L.O
  fixed : ∀ x, L.av (l x ^ q - l x) < 1
  sep : ∀ x y, x ≠ y → L.av (l x - l y) = 1

variable {l : F → B}

def code (L : LocalModel B p) (l : F → B) (i : ι B) (x : F) := L.red i (l x)

lemma Labels.sep_code (hl : Labels L q l) :
    ∀ᶠ i in U B, Pairwise (fun x y => L.av (L.lift i ((code L l) i x) - L.lift i ((code L l) i y)) = 1) := by
  filter_upwards [eventually_all.mpr fun x => L.eventually_mem_S (hl.mem x)] with i hi x y hxy
  let u := L.lift i ((code L l) i x) - L.lift i ((code L l) i y)
  let v := l x - l y
  have hu : L.av (u - v) < 1 := by
    apply lt_of_le_of_lt _ (L.threshold_lt i)
    apply (L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (L.lift_mem _))
      ((L.S i).sub_mem (hi x) (hi y))).mp
    rw [L.red_sub (L.lift_mem _) (L.lift_mem _), L.red_sub (hi x) (hi y), red_lift, red_lift]
    rfl
  have hv : L.av v = 1 := hl.sep x y hxy
  have h := hu.trans_eq hv.symm
  simpa only [sub_add_cancel, max_eq_right hu.le, hv] using L.ultra.add_eq_max_of_ne L.av.map_neg h.ne

lemma Labels.inj (hl : Labels L q l) :
    ∀ᶠ i in U B, Function.Injective ((code L l) i) := by
  filter_upwards [hl.sep_code] with i hi x y h
  by_contra hn
  simpa [h] using hi hn

structure Margin (L : LocalModel B p) (q : ℕ) (l : F → B) (k : ℝ) : Prop where
  pos : 0 < k
  low : k ≤ -Real.log (L.av p.val)
  dvd : ∃ c, Score L c k ∧
    (∀ᶠ i in U B, ∀ x (n : ℕ), L.red i c ∣ code L l i x - code L l i x ^ (q ^ n))

lemma Labels.margin (hl : Labels L q l) : ∃ k, Margin L q l k := by
  have ht : Tendsto (fun k : ℝ => Real.exp (-k)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun k => Real.exp (-k)) by fun_prop).tendsto 0
  have hp : 0 < -Real.log (L.av p.val) := neg_pos.mpr (Real.log_neg L.av_p_pos L.av_p_lt)
  have ha : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ x, L.av (l x ^ q - l x) < Real.exp (-k) :=
    eventually_all.mpr fun x => ht.eventually (lt_mem_nhds (hl.fixed x))
  obtain ⟨k, hk, hlow, ha⟩ :=
    ((show ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k from self_mem_nhdsWithin).and
      ((eventually_le_nhds hp).filter_mono nhdsWithin_le_nhds |>.and ha)).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  refine ⟨k, hk, hlow, c, hc, eventually_all.mpr fun x => ?_⟩
  let y := (l x ^ q - l x) / c
  have hy : y ∈ L.O := by
    apply L.mem_O_of_lt
    rw [show y = _ from rfl, map_div₀, hc.av]
    exact (div_lt_one (Real.exp_pos _)).mpr (ha x)
  have hc0 : c ≠ 0 := fun h => (Real.exp_pos (-k)).ne (by rw [← hc.av, h, map_zero])
  filter_upwards [L.eventually_mem_S hy, L.eventually_mem_S hc.mem, L.eventually_mem_S (hl.mem x)]
    with i hy hc hx n
  have h : L.red i c ∣ (code L l) i x - (code L l) i x ^ q := by
    rw [← dvd_neg, neg_sub]
    refine ⟨L.red i y, ?_⟩
    rw [code, ← L.red_pow hx, ← L.red_sub ((L.S i).pow_mem hx _) hx,
      ← L.red_mul hc hy, show y = _ from rfl, mul_div_cancel₀ _ hc0]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, ← sub_add_sub_cancel _ ((code L l) i x ^ q)]
    exact dvd_add h (dvd_trans ih (sub_dvd_pow_sub_pow ..))

variable [Bose] {I : Sector} {k A D a b t : ℝ} {s : Set ℝ}

def Cover (q : ℕ) (s : Set ℝ) (A : ℝ) : Prop :=
  ∀ r, A ≤ r → ∃ n : ℕ, r / (q : ℝ) ^ n ∈ s

omit [Bose] in
lemma radial (hs : IsBand s) : Radial a (rise a b s) :=
  (hs.window_rise a b).toRadial

omit [Finite F] in
lemma propagate
    (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A)
    (hab : a ≤ b) (hd : D * (b - a) ≤ k)
    {W : World L.series} {x : W.Val (fun _ => F)}
    (hx : W.Has ((L.raster I Shape.id) a (rise a b s)) (fun i w => (code L l) i (x i w))) :
    W.Has ((L.raster I Shape.id) a (rise a b (Icc A D))) (fun i w => (code L l) i (x i w)) := by
  refine World.has_of_approx hx.typed fun ε hε => ?_
  let p₀ j := W.Has ((L.raster I Shape.id) a j) (fun i w => (code L l) i (x i w))
  have hD := isBand_Icc hA D
  suffices ∃ j, Radial a j ∧ p₀ j ∧
      cost (L.μShape I .id 1) (rise a b (Icc A D)) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    exact ⟨_, hj', by rwa [raster_defect (radial hD) hj, Asymptotic.const_le]⟩
  obtain ⟨m, hm⟩ := hq
  let s' (n : ℕ) := Icc A D ∩ ((fun r => r / (q : ℝ) ^ n) ⁻¹' s)
  obtain ⟨c, hc, hdiv⟩ := hk.dvd
  refine approx_of_countable _ (radial hD) p₀ ?_ (fun n => rise a b (s' n)) ?_ ?_ hε
  · intro _ _ hf hg pf pg
    unfold p₀; rw [← raster_sup hf hg, World.has_sup]
    exact ⟨pf, pg⟩
  · intro n
    have hs' : IsBand (s' n) :=
      hD.subset inter_subset_left (hD.measurable.inter (hs.measurable.preimage (by fun_prop)))
    have hf : Radial a (rise a b (s' n)) := radial hs'
    have he : Low a k (rise a b (s' n)) := by
      intro r hr
      by_cases hr : r ∈ s' n
      · rw [rise_of_mem _ _ hr, max_eq_right hab]
        exact (mul_le_mul_of_nonneg_right hr.1.2 (sub_nonneg.mpr hab)).trans hd
      · rw [rise_of_notMem _ _ hr, sub_self, mul_zero]
        exact hk.pos.le
    refine ⟨hf, has_low_congr hf hc he
      (has_raster_frob hf (fun r hr => (he r hr).trans hk.low) (q ^ n)
       ⟨m * n, by rw [pow_mul, hm]⟩ (hx.mono ?_))
      (hx.mono (tap_le_raster (radial hs)))
      (hdiv.mono fun _ hi w => hi _ _)⟩
    rw [Nat.cast_pow]
    have hqn : 0 < (q : ℝ) ^ n := by
      rw [hm]
      exact_mod_cast pow_pos (pow_pos p.prop.pos m) n
    refine raster_mono (hf.dilate hqn) (radial hs) fun r hr => ?_
    by_cases h : (q : ℝ) ^ n * r ∈ s' n
    · have hm : r ∈ s := by simpa only [mem_preimage, mul_div_cancel_left₀ _ hqn.ne'] using h.2
      rw [rise_of_mem _ _ h, rise_of_mem _ _ hm]
    · rw [rise_of_notMem _ _ h]
      exact (radial hs).le hr
  · intro r _ t hat ht
    have hr : r ∈ Icc A D := by
      by_contra hn
      rw [rise_of_notMem _ _ hn] at ht
      exact hat.not_gt ht
    obtain ⟨n, hn⟩ := h r hr.1
    rw [rise_of_mem _ _ hr] at ht
    exact ⟨n, ht.le.trans_eq (rise_of_mem _ _ (show r ∈ s' n from ⟨hr, hn⟩)).symm⟩

omit [Bose] in
lemma line_cost (μ : Measure ℝ) [Spectrum μ]
    (hab : a < b) (hA : 0 < A) (hD : 0 < D) :
    cost μ (line a b ((b - a) * A)) (rise a b (Icc A D)) ≤ μ.real (Ici D) * (b - a) := by
  have hs := mul_pos (sub_pos.mpr hab) hA
  let u := (Ici D).indicator (fun _ => b - a)
  have hu : (∫ r, u r ∂μ) = μ.real (Ici D) * (b - a) := by
    dsimp [u]
    rw [integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
  have hint : Integrable u μ :=
    (integrable_indicator_iff measurableSet_Ici).mpr
      (integrableOn_const (Spectrum.tail _ hD).ne)
  have hf : Radial a (rise a b (Icc A D)) := radial (isBand_Icc hA _)
  rw [← hu]
  refine integral_le μ (cost_int μ (radial_line hs) hf) hint fun r hr => ?_
  have hle : line a b ((b - a) * A) r ≤ b :=
    max_le hab.le (sub_le_self _ (div_nonneg hs.le hr.le))
  unfold u
  by_cases h : r ∈ Ici D
  · rw [indicator_of_mem h]
    exact max_le (sub_le_sub hle (hf.le hr)) (sub_nonneg.mpr hab.le)
  rw [indicator_of_notMem h]
  apply max_le _ le_rfl
  rw [sub_nonpos]
  rcases le_total A r with hr' | hr'
  · rw [rise_of_mem _ _ (show r ∈ Icc A D from ⟨hr', (not_le.mp h).le⟩)]
    exact hle.trans (le_max_right ..)
  · apply le_trans _ (hf.le hr)
    exact max_le le_rfl (sub_le_comm.mpr ((le_div_iff₀ hr).mpr
      (mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr hab.le))))

variable [Nonempty F]

lemma read_propagate
    (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    ((L.raster I Shape.id) a (rise a b (Icc A D))).read (code L l) ≤ ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (a)) ⊔ ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) := by
  have hf : Radial 0 (rise 0 t s) := radial hs
  have hw : ∀ᶠ i in U B, (Env.atom I F).Typed I ((code L l) i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  rw [Read.le_iff]
  intro W x
  rw [World.sees_sup, World.sees_tap, World.sees_read hw, World.sees_read hw]
  rintro ⟨⟨hy, ht⟩, _, hx⟩
  have hle : (L.raster I Shape.id) a (rise a b s) ≤ (L.raster I Shape.id) 0 (rise 0 t s) ⊔ Probe.tap (up a) := by
    rw [raster_raise hf ha]
    refine raster_mono (radial hs) (hf.raise ha) fun r hr => ?_
    unfold rise
    split
    · exact max_le_max_left _ (hb.trans (le_max_right ..))
    · exact le_max_left ..
  exact ⟨hy, propagate hq hk hs hA h hab hd
    ((World.has_sup.mpr ⟨hx, World.has_tap.mpr ⟨hx.typed, ht.map (code L l)⟩⟩).mono hle)⟩

lemma step (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ t) (hd : D * (b - a) ≤ k) :
    ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (b)).UB (((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (a)) ⊔ ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F))))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * (b - a))) := by
  have hr := mul_pos (sub_pos.mpr hab) hA
  have hv : ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (b)).UB (((L.raster I Shape.id) a (line a b ((b - a) * A))).read (code L l)) ((Asymptotic.const (U B)) (((((Nat.card F : ℝ) - 1) * A)) * (b - a))) := by
    rw [mul_right_comm _ A, mul_assoc, raster_line hr]
    exact L.bose.ub_tap_read_ask (Eventually.of_forall fun _ => Env.typed_atom) hl.sep_code hr.le
  rw [add_mul, map_add]
  refine hv.trans (((Probe.read_ub (Eventually.of_forall fun _ => Env.typed_atom) _ _).mono le_rfl
    (read_propagate hq hk hs hA h ha hab.le hb hd)).weaken ?_)
  rw [raster_defect (radial_line hr) (radial (isBand_Icc hA _)), Asymptotic.const_le]
  exact line_cost _ hab hA hD

omit [Bose] in
lemma tap_nonpos (ha : a ≤ 0) (r : (Read L.series (fun _ => Env.atom I F))) : ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (a)) ≤ r := by
  rw [Read.le_iff]
  intro W x hx
  exact World.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simpa)⟩

lemma finite_bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D) (ht : 0 < t) :
    ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (t)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * t)) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos (D * t)
  rw [nsmul_eq_mul] at hn
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left ((mul_pos hD ht).trans hn) hk.pos.le
  let z := t / n
  have hz : 0 < z := div_pos ht hn0
  have hz' : D * z ≤ k := by
    rw [show z = _ from rfl, ← mul_div_assoc]
    exact (div_le_iff₀' hn0).mpr hn.le
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (m * z)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * (m * z))) by
    simpa only [e] using this n e.le
  intro m
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero]
    exact fun _ => Read.ub_zero (tap_nonpos le_rfl _)
  | succ m ih =>
    intro hb
    have hab : m * z < (m + 1 : ℕ) * z := by push_cast; gcongr; simp
    have hi := (ih (hab.le.trans hb)).sup_right ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F))))
    rw [sup_idem] at hi
    refine ((step hl hq hk hs hA h hD (by positivity) hab hb ?_).trans hi).weaken ?_
    · simpa [add_mul] using hz'
    · rw [← map_add, ← mul_add, sub_add_cancel]

theorem bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) :
    ((fun a => (Read.tap (up a) (fun _ => id) : (Read L.series (fun _ => Env.atom I F)))) (t)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) (((((Nat.card F : ℝ) - 1) * A)) * max 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht, mul_zero, map_zero]
    exact Read.ub_zero (tap_nonpos ht _)
  rw [max_eq_right ht.le]
  obtain ⟨k, hk⟩ := hl.margin
  refine Read.ub_of_approx fun ε hε => ?_
  have htend : Tendsto (fun D => Measure.real (L.μShape I Shape.id 1) (Ici D)) atTop (𝓝 0) := by
    have hm := tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h)
      ⟨1, (Spectrum.tail (μ := (L.μShape I Shape.id 1)) _ one_pos).ne⟩
    have e : (⋂ x : ℝ, Ici x) = ∅ := by ext; simp [exists_gt]
    rw [e, measure_empty] at hm
    simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hm
  obtain ⟨D, hD, hD'⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually (ge_mem_nhds (div_pos hε ht)))).exists
  refine (finite_bound hl hq hk hs hA h hD ht).weaken ?_
  rw [← map_add, Asymptotic.const_le, add_mul]
  exact add_le_add le_rfl ((le_div_iff₀ ht).mp hD')

end OAI.NumberTheory.Beal.LocalModel.Saturation

end
end
end

/- OAI/NumberTheory/Beal/Profile/ZoomApply.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}

variable {D : Cut} {h : ℝ → ℝ} {T V : Shape}
variable {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)} {x : ∀ j, X j → S.X (Z.R j)}

lemma read_win (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => ((frame Z i I S a f).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [win, Read.pack_read _ (Z.eventually_iff.mp hx)]

lemma read_view (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    ((Z.view D S a f).read x : Read Z.series A) =
      Read.pack Z.u (fun i => (((Z.lab i).layer D S a (phys Z i f)).read (fun j => x (i, j)) :
        Read _ (fun j => A (i, j)))) := by
  rw [view, Read.pack_read _ (Z.eventually_iff.mp hx)]

variable [Bose]

lemma interp_view {m t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    (hx : ∀ᶠ j in Z.U, (A j).Typed D.I (x j)) :
    Read.Interp t ((Z.view D S a f).read x : Read Z.series A)
      ((Z.view D S b g).read x) ((Z.view D S m h).read x) := by
  rw [read_view Z hx, read_view Z hx, read_view Z hx]
  exact Read.interp_pack ((Z.eventually_iff.mp hx).mono fun i hi =>
    interp_layer (radial Z hf i) (radial Z hg i) (radial Z hh i)
      (fun _ hr => hle _ (mul_pos (Z.b_pos i) hr)) hi)

variable {W : World Z.series}

lemma assign (hf : Radial a f) (ha : 0 ≤ a) {x : W.Val (fun j => S.X (Z.R j))}
    (hx : W.Has (Z.win I S a f) x) :
    W.Assigns (fun _ => Env.atom I _) x := by
  rw [World.assigns_atom, ← World.has_tap, ← up_zero]
  exact hx.mono ((Probe.tap_mono (up_le ha)).trans (tap_le_win Z hf))

section
variable {u v' : ℝ} (hf : Radial u f) (hg : Radial v' g) (hh : Radial a h)
    (hu : a ≤ u) (hv : a ≤ v') (hI : I ≤ D.I) (hJ : J ≤ D.I) (he : EnergyLe I J D.J f g h)
    (β : Shape.Bilin S T V)
include hf hg hh hu hv hI hJ he

lemma read_bilin {y : ∀ j, X j → T.X (Z.R j)}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j))
    (hy : ∀ᶠ j in Z.U, (A j).Typed J (y j))
    (hz : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f (x j w) (y j w))) :
    ((Z.view D V a h).read (fun j w => β.f (x j w) (y j w)) : Read Z.series A) ≤
      (Z.win I S u f).read x ⊔ (Z.win J T v' g).read y := by
  rw [read_view Z hz, read_win Z hx, read_win Z hy, ← Read.pack_sup]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy hz
  filter_upwards [hx, hy, hz] with i hx hy hz
  exact H.read_product_le β (radial Z hf i) (radial Z hg i) (radial Z hh i) hu hv hI hJ
    (he.dilate (Z.b_pos i)) hx hy hz

lemma has_bilin (ha : 0 ≤ a)
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  let A j := (Env.atom I (S.X (Z.R j))).prod (Env.atom J (T.X (Z.R j)))
  have h₁ : ∀ᶠ j in Z.U, (A j).Typed I Prod.fst :=
    Eventually.of_forall fun _ _ _ h => h.1 le_rfl
  have h₂ : ∀ᶠ j in Z.U, (A j).Typed J Prod.snd :=
    Eventually.of_forall fun _ _ _ h => h.2 le_rfl
  have h₃ : ∀ᶠ j in Z.U, (A j).Typed D.I (fun w => β.f w.1 w.2) :=
    Eventually.of_forall fun _ _ _ h => by dsimp only; rw [h.1 hI, h.2 hJ]
  have ht : W.Assigns A (fun j ω => (x j ω, y j ω)) :=
    World.assigns_prod.mpr ⟨assign Z hf (ha.trans hu) hx, assign Z hg (ha.trans hv) hy⟩
  have hr := Read.le_iff.mp (read_bilin Z hf hg hh hu hv hI hJ he β h₁ h₂ h₃)
    W (fun j ω => (x j ω, y j ω))
  rw [World.sees_sup, World.sees_read h₁, World.sees_read h₂, World.sees_read h₃] at hr
  exact (hr ⟨⟨ht, hx⟩, ht, hy⟩).2

lemma has_view_bilin_mixed
    {x : W.Val (fun j => S.X (Z.R j))} {y : W.Val (fun j => T.X (Z.R j))}
    (hx : W.Has (Z.win I S u f) x) (hy : W.Has (Z.win J T v' g) y) :
    W.Has (Z.view D V a h) (fun j ω => β.f (x j ω) (y j ω)) := by
  rw [← World.has_shift (a := up (-a))] at hx hy ⊢
  rw [win_shift Z hf] at hx
  rw [win_shift Z hg] at hy
  rw [view_shift Z hh]
  exact has_bilin Z (hf.shift _) (hg.shift _) (hh.shift _)
    (by gcongr) (by gcongr) hI hJ (he.add (.const _)) β (by simp) hx hy
end

omit [Bose] in
lemma low_phys (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val) (i : Z.I) :
    ∀ r, 0 < r → r * (phys Z i f r - a) ≤ -Real.log ((Z.lab i).av v.resPrime.val) := by
  intro r hr
  apply le_of_mul_le_mul_left _ (Z.b_pos i)
  unfold phys
  rw [← mul_assoc]
  refine (he _ (mul_pos (Z.b_pos i) hr)).trans ?_
  rw [← map_natCast Z.emb, Z.av_emb, Real.log_rpow, v.abv_resPrime]
  · rw [Real.log_inv, mul_neg (Z.t i), neg_neg, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))
    rcases lt_or_ge 0 κ with h|h
    · exact (Z.bt_eq h i).ge
    · exact h.trans (mul_pos (Z.b_pos i) (Z.t_pos i)).le
  · exact v.abv.pos (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero)

section
variable (hf : Radial a f) (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * Real.log v.resPrime.val)
    (q : ℕ) (hq : ∃ n : ℕ, q = v.resPrime.val ^ n)
include hf he hq

lemma read_frob
    {x : ∀ j, X j → Z.R j}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j)) :
    ((Z.win I .id a f).read (fun j w => x j w ^ q) : Read Z.series A) ≤
      (Z.win I .id a (fun r => f (q * r))).read x := by
  have hy : ∀ᶠ j in Z.U, (A j).Typed I (fun w => x j w ^ q) :=
    hx.mono fun _ hi => hi.post _
  rw [read_win (S := Shape.id) Z hx, read_win (S := Shape.id) Z hy]
  apply Read.pack_mono
  rw [Z.eventually_iff] at hx hy
  filter_upwards [hx, hy] with i hx hy
  unfold frame
  rw [phys_dilate, Read.le_iff]
  intro W x
  rw [World.sees_read hx, World.sees_read hy]
  rintro ⟨ha, hx⟩
  exact ⟨ha, H.has_raster_frob (radial Z hf i) (low_phys Z he i) q hq hx⟩

omit hf he [Bose] in
lemma pow_pos_real : (0 : ℝ) < q := by
  obtain ⟨n, rfl⟩ := hq
  exact_mod_cast pow_pos v.resPrime.prop.pos n

lemma has_frob (ha : 0 ≤ a)
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  have h₁ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I id :=
    Eventually.of_forall fun _ => Env.typed_atom
  have h₂ : ∀ᶠ j in Z.U, (Env.atom I (Z.R j)).Typed I (fun w => id w ^ q) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hr := Read.le_iff.mp (read_frob Z hf he q hq h₁) W x
  rw [World.sees_read h₁, World.sees_read h₂] at hr
  exact (hr ⟨assign Z (hf.dilate (pow_pos_real q hq)) ha hx, hx⟩).2

lemma has_win_frob
    {x : W.Val Z.R} (hx : W.Has (Z.win I .id a (fun r => f (q * r))) x) :
    W.Has (Z.win I .id a f) (fun j ω => x j ω ^ q) := by
  rw [← World.has_shift (a := up (-a))] at hx ⊢
  rw [win_shift Z (hf.dilate (pow_pos_real q hq))] at hx
  rw [win_shift Z hf]
  exact has_frob Z (hf.shift _) (by simpa [sub_eq_add_neg] using he) q hq (by simp) hx

end

end OAI.NumberTheory.Beal.ScaledModel.Zooming

end
end
end

/- OAI/NumberTheory/Beal/Profile/ZoomSaturation.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel.Zooming
open OAI.NumberTheory.Beal.LocalModel.G LocalModel Cone Profile ProbeCalculus MeasureTheory Filter Set
open OAI.NumberTheory.Transcendence.Arith
open scoped Topology ENNReal

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
variable {I J : Sector} {S : Shape} {a b : ℝ} {f g : ℝ → ℝ}
open Saturation

variable {F : Type} [Finite F] [Nonempty F] {s : Set ℝ} {q : ℕ} {t : ℝ}

lemma exists_covers (hs : IsBand s) (hq : (1 : ℝ) < q) (hc : Covers q s) :
    ∃ A > 0, ∀ i : Z.I, Cover q ((fun r => Z.b i * r) ⁻¹' s) (A / Z.b i) := by
  obtain ⟨A, hA, h⟩ := hc.finite_tail hq hs
  refine ⟨A, hA, fun i r hr => ?_⟩
  obtain ⟨_, hn⟩ := h (Z.b i * r)
  obtain ⟨n, _, hn⟩ := hn _ ⟨(div_le_iff₀' (Z.b_pos i)).mp hr, le_rfl⟩
  exact ⟨n, mem_preimage.mpr (by rwa [← mul_div_assoc])⟩

variable [Bose]
variable (hs : IsBand s) (hq : ∃ n : ℕ, 0 < n ∧ q = v.resPrime.val ^ n)
    (hc : Covers q s) (l : Z.I → F → Z.B)
    (hl : ∀ᶠ i in Z.u, Labels (Z.lab i) q (l i))
include hs hq hc hl

theorem read_sat :
    (Read.tap (up t) (fun _ => id) : Read Z.series (fun _ => Env.atom I F)) ≤
      (Z.win I .id 0 (rise 0 t s)).read (fun j x => Z.red j (l j.1 x)) := by
  have hq' : (1 : ℝ) < q := by
    obtain ⟨n, hn, rfl⟩ := hq
    exact_mod_cast one_lt_pow₀ v.resPrime.prop.one_lt hn.ne'
  obtain ⟨A, hA, h⟩ := exists_covers Z hs hq' hc
  let e := fun i => ((Nat.card F : ℝ) - 1) * (A / Z.b i) * max 0 t
  have he : Tendsto e Z.u (𝓝 0) := by
    have h₀ := tendsto_const_nhds.div_atTop Z.tendsto_b (a := A)
    simpa using (h₀.const_mul ((Nat.card F : ℝ) - 1)).mul_const (max 0 t)
  have eq : Asymptotic.pack Z.u (LocalModel.U Z.B) (fun i => Asymptotic.const _ (e i)) = 0 := by
    rw [Asymptotic.pack_const, Asymptotic.mk_eq_const.mpr he, map_zero, map_zero]
  let R := fun i => (Read.tap (up t) (fun _ => id) :
    Read (Z.lab i).series (fun _ => Env.atom I F))
  have hr : Read.pack Z.u R = Read.tap (up t) (fun _ => id) :=
    Read.pack_tap _ _ (fun _ _ => id)
  rw [read_win Z (Eventually.of_forall fun _ => Env.typed_atom), ← hr, Read.le_iff_ub_zero, ← eq]
  apply Read.ub_pack
  filter_upwards [hl] with i hi
  have hh := bound (I := I) (t := t) hi (hq.imp fun _ hn => hn.2)
    (hs.dilate (Z.b_pos i)) (div_pos hA (Z.b_pos i)) (h i)
  exact hh

theorem at_of_win
    {W : World Z.series} {x : W.Val (fun _ => F)}
    (hx : W.Has (Z.win I .id 0 (rise 0 t s))
      (fun j ω => Z.red j (l j.1 (x j ω)))) :
    W.At (up t) x := by
  obtain ⟨hy, hz⟩ := World.assigns_atom.mp (assign Z (hs.window_rise _ _).toRadial le_rfl hx)
  have hi : ∀ᶠ j in Z.U, ∀ w w', Z.red j (l j.1 (x j w)) = Z.red j (l j.1 (x j w')) →
      x j w = x j w' :=
    Z.eventually_iff.mpr (hl.mono fun _ h => h.inj.mono fun _ hi _ _ e => hi e)
  have hw := Read.le_iff.mp (read_sat (I := I) (t := t) Z hs hq hc l hl) W x
  rw [World.sees_tap, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
    World.assigns_atom] at hw
  exact (hw ⟨⟨hy.of_factors hi, hz.of_factors hi⟩, hx⟩).2

end OAI.NumberTheory.Beal.ScaledModel.Zooming

end
end
end

/- OAI/NumberTheory/Beal/Profile/Existence.lean -/
section
section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.ScaledModel.Zooming

theorem profiles [Bose] : Profiles where
  laws Z := {
    win_const := win_const Z
    win_mono_ae := win_mono_ae Z
    win_sup := win_sup Z
    win_inf := win_inf Z
    win_raise := win_raise Z
    win_res := win_res Z
    win_shift := win_shift Z
    win_len_sub := win_len_sub Z
    win_cap_μ := win_cap_μ Z
    win_hinge := win_hinge Z
    win_pull_scale := win_pull_scale Z
    win_pull_unary_le := win_pull_unary_le Z
    win_pull_unary := win_pull_unary Z
    win_pull_bilin_le := win_pull_bilin_le Z
    has_view_bilin_mixed hf hg hh hu hv hi hj he β _ _ _ hx hy :=
      has_view_bilin_mixed Z hf hg hh hu hv hi hj he β hx hy
    has_win_frob hf he q hq _ _ hx := has_win_frob Z hf he q hq hx
    at_of_win hs hq hc l hl _ _ _ hx := at_of_win Z hs hq hc l
      (hl.mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩) hx
    interp_view hf hg hh _ he _ _ _ _ _ hx := interp_view Z hf hg hh he hx
  }

end OAI.NumberTheory.Beal

end
end
