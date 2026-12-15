import Mathlib
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.B009
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Profile.ZoomBasic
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

-- OAI.NumberTheory.Beal.Profile.ProductTransfer
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h k s t : ℝ} {c : B} {f g : ℝ → ℝ}
variable [Bose]
namespace H
def transferred (k : ℝ) (f g : ℝ → ℝ) (r : ℝ) :=
  min (f r) (g r + k / r)
omit [Bose] in
lemma radial_transferred (hk : 0 ≤ k) (hf : Radial a f) (hg : Radial a g) :
    Radial a (transferred k f g) :=
  hf.of_le (hf.measurable.min (hg.measurable.add (measurable_const.div measurable_id')))
    (fun _ hr => le_min (hf.le hr) ((hg.le hr).trans (le_add_of_nonneg_right (div_nonneg hk hr.le))))
    (fun _ _ => min_le_left ..)
end H
open H
lemma raster_transfer (hf : Radial a f) (hg : Radial a g) (hc : Score L c k) :
    ((L.raster I S) a f).transfer (sc L S c) ((L.raster I S) a g) = (L.raster I S) a (transferred k f g) := by
  have h := radial_transferred hc.nonneg hf hg
  have hl : (L.raster I S) a (transferred k f g) ≤ (L.raster I S) a f :=
    raster_mono h hf (fun _ _ => min_le_left ..)
  symm
  apply Probe.eq_of_len
  · rw [Probe.le_transfer_iff _ _ _ (tap_le_raster hg), raster_pull h le_rfl hc]
    exact ⟨hl, raster_mono (radial_bend h le_rfl hc.nonneg) hg
      (fun _ hr => max_le (hg.le hr) (sub_le_iff_le_add.mpr (min_le_right ..)))⟩
  · rw [Probe.len_transfer _ _ (tap_le_raster hg), eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
      ← Probe.defect_of_ge hl,
      raster_pull hf le_rfl hc, raster_defect hf h, raster_defect (radial_bend hf le_rfl hc.nonneg) hg]
    refine congrArg _ <| cost_congr _ fun r hr => ?_
    unfold bend transferred
    have := hg.le hr
    grind
lemma eventual_transfer (hc : Score L c k) (hs : 0 < s)
    (hm : Measurable f) (hf : ∀ b, Radial b (bend b k f)) :
    ∀ᶠ b in atBot,
      ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (bend b k f)) ⊔ Probe.tap (up a) =
        (L.raster I S) a (line a h s ⊓ fun r => max a (f r)) := by
  have hd : Radial a (line a h s) := radial_line hs
  obtain ⟨l, hl, he⟩ := hd.lower
  filter_upwards [eventually_le_atBot a, eventually_le_atBot (a - k / l)] with b ha hb
  have he' : Radial b (line b h s) := radial_line hs
  have hr : Radial a (line a h s ⊓ fun r => max a (f r)) :=
    hd.of_le (hd.measurable.min (measurable_const.max hm))
      (fun _ hp => le_min (hd.le hp) (le_max_left ..)) (fun _ _ => min_le_left ..)
  have ht := radial_transferred hc.nonneg he' (hf b)
  rw [raster_transfer he' (hf b) hc, raster_raise ht ha]
  refine raster_congr (ht.raise ha) hr fun r hp => ?_
  simp only [Pi.inf_apply, transferred, line, bend]
  rw [← max_add_add_right, sub_add_cancel, sup_inf_left, ← max_assoc a b, max_eq_left ha]
  rcases lt_or_ge r l with hlt | hrl
  · have : max a (h - s / r) = a := he r hp hlt
    rw [this, min_eq_left (le_max_left ..), min_eq_left (le_max_left ..)]
  · have : b + k / r ≤ a := (add_le_add le_rfl (div_le_div_of_nonneg_left hc.nonneg hl hrl)).trans
      (le_sub_iff_add_le.mp hb)
    rw [← max_assoc, max_eq_left this]
lemma eventual_transfer_le (hf : Radial a f) (hc : Score L c k) (hk : 0 < k) (hs : 0 < s) :
    ∀ᶠ b in atBot, ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (bend b k f)) ≤ (L.raster I S) a f := by
  filter_upwards [eventual_transfer (I := I) (S := S) (a := a) (h := h)
    hc hs hf.measurable (fun _ => radial_bend_pos hf hk)] with b hb
  refine (le_sup_left.trans_eq hb).trans (raster_mono ?_ hf ?_)
  · exact (radial_line hs).inf (hf.raise le_rfl)
  · exact fun _ hr => (min_le_right ..).trans (max_le (hf.le hr) le_rfl)
lemma eventual_transfer_lines (hc : Score L c k) (hs : 0 < s) (ht : 0 < t + k) {j : ℝ} :
    ∀ᶠ b in atBot,
      ((L.raster I S) b (line b h s)).transfer (sc L S c) ((L.raster I S) b (line b j (t + k))) ⊔ Probe.tap (up a) =
        (L.raster I S) a (line a h s ⊓ line a j t) := by
  let f := fun r => j - t / r
  have he : ∀ b, bend b k f = line b j (t + k) := by
    intro b; funext r
    dsimp only [f, bend, line]
    rw [sub_sub, add_div]
  simpa only [he] using!
    eventual_transfer (I := I) (S := S) (a := a) (h := h) (f := f) hc hs (by fun_prop)
      (fun b => (he b).symm ▸ radial_line ht)
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.ProductUnary
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {T : Shape} {a d : ℝ} {f : ℝ → ℝ}
def re (d : ℝ) (f : ℝ → ℝ) (r : ℝ) := f (d * r)
lemma re_line (a b s d : ℝ) :
    re d (line a b s) = line a b (s / d) := by
  funext r
  unfold re line bend
  simp only [div_eq_mul_inv, mul_inv, mul_assoc]
variable (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i))
structure Law (I : Sector) (d : ℝ) (φ : ∀ i, S.X (L.R i) →+ T.X (L.R i)) : Prop where
  pos : 0 < d
  pull {a b s : ℝ} (hs : 0 < s) :
    (q L I T a b s).pull (up a) φ ≤ q L I S a b (s / d)
  homogeneous {k : ℝ} (hk : 0 < k) :
    ∃ c c', Score L c k ∧ Score L c' (k / d) ∧
      ∀ᶠ i in U B, ∀ x, φ i (sc L S c' i x) = sc L T c i (φ i x)
variable {φ}
variable [Bose]
namespace Law
variable (law : Law I d φ)
include law
lemma has_line {s b : ℝ} (hs : 0 < s) {W : World L.series} {x}
    (hx : W.Has ((L.raster I S) a (line a b (s / d))) x) :
    W.Has ((L.raster I T) a (line a b s)) (fun i w => φ i (x i w)) := by
  rw [raster_line hs]
  rw [raster_line (div_pos hs law.pos)] at hx
  exact (World.has_pull.mp (hx.mono (law.pull hs))).2
lemma tent_le {s b h : ℝ} (hs : 0 < s) :
    ((L.raster I T) a (line a b s ⊓ line a h (-s))).pull (up a) φ ≤
      (L.raster I S) a (re d (line a b s ⊓ line a h (-s))) := by
  change _ ≤ (L.raster I S) a (re d (line a b s) ⊓ re d (line a h (-s)))
  rw [re_line, re_line]
  obtain ⟨k, hk⟩ := exists_gt s
  obtain ⟨c, c', hc, hc', scale⟩ := law.homogeneous (hs.trans hk)
  have hk : 0 < -s + k := by linarith
  obtain ⟨e, h₁, h₂⟩ :=
    ((eventual_transfer_lines (I := I) (S := T) (a := a) (h := b) (j := h) hc hs hk).and
     (eventual_transfer_lines (I := I) (S := S) (a := a) (h := b) (j := h) (t := -s / d)
       hc' (div_pos hs law.pos) (by rw [← add_div]; exact div_pos hk law.pos))).exists
  rw [← h₁, ← h₂, ← add_div, Probe.le_iff]
  intro W x
  rw [World.has_pull, World.has_sup, World.has_sup,
    World.has_transfer, World.has_transfer, World.has_tap, World.has_tap]
  rintro ⟨⟨y, hy, hx⟩, ht⟩
  refine ⟨ht, ⟨_, law.has_line hk hy, (law.has_line hs hx).congr ?_⟩,
    ht.1.map _, ht.2.map _⟩
  filter_upwards [scale] with i hi
  funext w
  rw [map_sub, hi]
lemma lsc_le (hf : Radial a f) (hf' : LowerSemicontinuous f) :
    ((L.raster I T) a f).pull (up a) φ ≤ (L.raster I S) a (re d f) := by
  rw [Probe.le_iff]
  intro W x hx
  have hf₂ : Radial a (re d f) := hf.dilate law.pos
  have ht := hx.mono (tap_le_raster hf₂)
  rw [World.has_pull]
  refine ⟨ht, World.has_of_approx (hx.typed.map _) fun ε hε => ?_⟩
  let μ := L.μShape I T 1
  let p j := W.Has ((L.raster I T) a j) (fun i w => φ i (x i w))
  suffices ∃ j, Radial a j ∧ p j ∧ cost μ f j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    refine ⟨_, hj', ?_⟩
    rw [raster_defect hf hj, Asymptotic.const_le]
    exact hc
  refine approx_of_local μ hf p ?_ ?_ ?_ hε
  · unfold p; rw [raster_const, World.has_tap]
    exact ⟨hx.typed.map _, (World.has_tap.mp ht).2.map _⟩
  · intro _ _ hg hj pg pj
    unfold p; rw [← raster_sup hg hj, World.has_sup]
    exact ⟨pg, pj⟩
  · intro r hr t ha ht
    obtain ⟨_, ⟨_, _, _, hs, rfl⟩, hle, k⟩ := local_tent hf hf' hr ha ht
    exact ⟨_, radial_tent hs, (World.has_pull.mp (hx.mono
      ((law.tent_le hs).trans (raster_mono ((radial_tent hs).dilate law.pos) hf₂
         fun _ hr => hle _ (mul_pos law.pos hr))))).2, k⟩
lemma le (hf : Radial a f) :
    ((L.raster I T) a f).pull (up a) φ ≤ (L.raster I S) a (re d f) := by
  rw [← Probe.defect_eq_zero]
  refine le_antisymm (Asymptotic.le_of_forall_le_add_const fun ε hε => ?_) (Probe.defect_nonneg _ _)
  have hf' : Radial a (re d f) := hf.dilate law.pos
  obtain ⟨g, hg, hg', hle, hc⟩ := exists_lsc (L.μShape I S 1) hf' hε
  apply le_trans (Probe.defect_mono (P' := (L.raster I S) a g) ?_ le_rfl)
  · rw [raster_defect hg hf', zero_add, Asymptotic.const_le]
    exact hc
  have hd := inv_pos.mpr law.pos
  have he : re d (re d⁻¹ g) = g := funext fun _ => by unfold re; rw [inv_mul_cancel_left₀ law.pos.ne']
  rw [← he]
  have hg₂ : Radial a (re d⁻¹ g) := hg.dilate hd
  refine (Probe.pull_mono φ (raster_mono hf hg₂ ?_)).trans
    (law.lsc_le hg₂ (hg'.comp (continuous_const.mul continuous_id')))
  intro r hr
  simpa only [re, mul_inv_cancel_left₀ law.pos.ne'] using hle _ (mul_pos hd hr)
lemma piece {g h : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g) (hh : Radial a h)
    (ns : ∀ r, 0 < r → max (g r) (h r) = f r)
    (ni : ∀ r, 0 < r → min (g r) (h r) = a)
    (exact : (L.raster I S) a (re d f) ≤ ((L.raster I T) a f).pull (up a) φ) :
    (L.raster I S) a (re d g) ≤ ((L.raster I T) a g).pull (up a) φ := by
  have e : (L.raster I T) a f = (L.raster I T) a g ⊔ (L.raster I T) a h := by
    rw [raster_sup hg hh]
    exact (raster_congr (hg.sup hh) hf ns).symm
  rw [e, Probe.pull_sup] at exact
  have hg' : Radial a (re d g) := hg.dilate law.pos
  have hh' : Radial a (re d h) := hh.dilate law.pos
  have hl : (L.raster I S) a (re d g) ≤ (L.raster I S) a (re d f) :=
    raster_mono hg' (hf.dilate law.pos) (fun _ hr =>
      (le_max_left ..).trans_eq (ns _ (mul_pos law.pos hr)))
  have hu := (hl.trans exact).trans (sup_le_sup le_rfl (law.le hh))
  have hd : (L.raster I S) a (re d g) ⊓ (L.raster I S) a (re d h) = Probe.tap (up a) := by
    rw [raster_inf hg' hh', ← raster_const]
    exact raster_congr (hg'.inf hh') (.const _) (fun _ hr => ni _ (mul_pos law.pos hr))
  have he := Probe.modular ((L.raster I S) a (re d h)) (law.le hg)
  rw [inf_comm, hd, sup_eq_left.mpr (Probe.tap_le_pull _ _ _), inf_of_le_right hu] at he
  exact he.ge
omit law [Bose] in
lemma radial_piecewise {g : ℝ → ℝ} (hf : Radial a f) (hg : Radial a g)
    {s : Set ℝ} [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    Radial a (s.piecewise f g) := by
  apply (hf.sup hg).of_le (hf.measurable.piecewise hs hg.measurable)
  · intro r hr
    exact iteInduction (fun _ => hf.le hr) (fun _ => hg.le hr)
  · intro r hr
    simp only [Set.piecewise]
    split <;> simp
lemma eq (hf : Radial a f)
    (ex : ∀ b, (q L I T a b 1).pull (up a) φ = q L I S a b (1 / d)) :
    ((L.raster I T) a f).pull (up a) φ = (L.raster I S) a (re d f) := by
  classical
  let line' (b : ℚ) := line a b 1
  let s b := {r | line' b r ≤ f r}
  let g b := (s b).piecewise (line' b) (fun _ => a)
  apply le_antisymm (law.le hf)
  rw [← Probe.defect_le_zero]
  refine Asymptotic.le_of_forall_le_add_const fun ε hε => ?_
  let p j := (L.raster I S) a j ≤ ((L.raster I T) a f).pull (up a) φ
  have hf' : Radial a (re d f) := hf.dilate law.pos
  suffices ∃ j, Radial a j ∧ p j ∧ cost (L.μShape I S 1) (re d f) j ≤ ε by
    obtain ⟨j, hj, hj', hc⟩ := this
    apply le_trans (Probe.defect_mono le_rfl hj')
    rwa [raster_defect hf' hj, zero_add, Asymptotic.const_le]
  refine approx_of_countable _ hf' p ?_ (fun b => re d (g b)) ?_ ?_ hε
  · intro _ _ hi hj pi pj
    unfold p; rw [← raster_sup hi hj]
    exact sup_le pi pj
  · intro b
    have hl : Radial a (line' b) := radial_line one_pos
    have hs : MeasurableSet (s b) := measurableSet_le hl.measurable hf.measurable
    have hg : Radial a (g b) := radial_piecewise hl (.const _) hs
    have le : (L.raster I T) a (g b) ≤ (L.raster I T) a f := by
      refine raster_mono hg hf fun r hr => ?_
      simp only [g, Set.piecewise]
      split
      · exact ‹r ∈ s b›
      · exact hf.le hr
    have he : (L.raster I S) a (re d (line' b)) ≤ ((L.raster I T) a (line' b)).pull (up a) φ := by
      unfold line'
      rw [re_line, raster_line one_pos, raster_line (one_div_pos.mpr law.pos), ex]
    refine ⟨hg.dilate law.pos, (law.piece hl hg
      (radial_piecewise (.const _) hl hs) ?_ ?_ he).trans (Probe.pull_mono _ le)⟩
    all_goals
      intro r hr
      simp only [g, Set.piecewise]
      split <;> simp [hl.le hr]
  · intro r hr t _ ht
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (add_lt_add_left ht (1 / (d * r)))
    have hx : d * r ∈ s b :=
      max_le (hf.le (mul_pos law.pos hr)) (sub_le_iff_le_add.mpr hb'.le)
    refine ⟨b, ?_⟩
    unfold re g
    rw [piecewise_eq_of_mem _ _ _ hx]
    exact (le_sub_iff_add_le.mpr hb.le).trans (le_max_right ..)
end Law
variable {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
omit [Bose] in
lemma score_pow {c : B} {k : ℝ} (hc : Score L c k) (n : ℕ) :
    Score L (c ^ n) (n * k) :=
  ⟨L.O.pow_mem hc.mem _, by rw [map_pow, hc.av, ← Real.exp_nat_mul, mul_neg]⟩
omit [Bose] in
private lemma rescale (m n s : ℝ) : s / (n / m) = m * (s / n) := by
  rw [div_div_eq_mul_div, mul_comm s, mul_div_assoc]
include hm hn in
lemma unary_law (g : Shape.Unary m n S T) :
    Law (L := L) I ((n : ℝ) / m) (fun _ => g.f) where
  pos := by positivity
  pull {a b s} hs := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
      L.bose.pull_query_unary_le (I := I) (a := up a) (c := up b) g (div_pos hs hn).le
  homogeneous {k} hk := by
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc⟩ := exists_score L (div_pos hk hn)
    rw [rescale]
    refine ⟨c ^ n, _, ?_, score_pow hc m, ?_⟩
    · simpa only [mul_div_cancel₀ _ hn.ne'] using score_pow hc n
    · filter_upwards [L.eventually_mem_S hc.mem] with i hi x
      rw [sc, sc, L.red_pow hi, L.red_pow hi, g.f_scale]
include hm hn in
lemma raster_pull_unary_le (hf : Radial a f) (g : Shape.Unary m n S T) :
    ((L.raster I T) a f).pull (up a) (fun _ => g.f) ≤ (L.raster I S) a (fun r => f ((n : ℝ) / m * r)) :=
  (unary_law hm hn g).le hf
include hm hn in
lemma raster_pull_unary (hf : Radial a f) (g : Shape.Unary m n S T) (hg : g.Reflects) :
    ((L.raster I T) a f).pull (up a) (fun _ => g.f) = (L.raster I S) a (fun r => f ((n : ℝ) / m * r)) := by
  refine (unary_law hm hn g).eq hf fun b => ?_
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_div_cancel₀ _ hn.ne', rescale] using
    L.bose.pull_query_unary (I := I) (a := up a) (c := up b) hg (one_div_pos.mpr hn).le
lemma raster_pull_bilin_le {V : Shape} (hf : Radial a f) (g : Shape.Bilin V S T)
    (c : ∀ i, V.X (L.R i)) :
    ((L.raster I T) a f).pull (up a) (fun i => g.f (c i)) ≤ (L.raster I S) a f := by
  suffices Law I 1 (fun i => g.f (c i)) by
    simpa only [show re 1 f = f by funext r; simp [re]] using this.le hf
  refine ⟨one_pos, ?_, ?_⟩
  · intro a b s hs
    rw [div_one, Probe.le_iff]
    intro W x hx
    refine World.has_pull.mpr ⟨hx.mono (tap_le_q hs.le), ?_⟩
    simpa only [zero_add] using L.bose.has_query_bilin g le_rfl hs.le (W.has_const _ c) hx
  · intro k hk
    obtain ⟨_, h⟩ := exists_score L hk
    rw [div_one]
    exact ⟨_, _, h, h, Eventually.of_forall fun _ _ => g.scale_r ..⟩
end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

-- OAI.NumberTheory.Beal.Profile.ZoomScale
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

-- OAI.NumberTheory.Beal.Profile.RasterInterpolation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
open G
variable [Bose]
lemma interp_layer {D : Cut} {a b m : ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hf : Radial a f) (hg : Radial b g) (hh : Radial m h)
    (hle : ∀ r, 0 < r → h r ≤ (1 - t) * f r + t * g r)
    {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {x : ∀ i, X i → S.X (L.R i)}
    (hx : ∀ᶠ i in U B, (A i).Typed D.I (x i)) :
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) ((L.layer D S m h).read x) := by
  let p (P : L.Screen D.I S) :=
    Read.Interp t ((L.layer D S a f).read x : Read L.series A)
      ((L.layer D S b g).read x) (P.read x)
  have psup {P R} (hp : p P) (hr : p R) : p (P ⊔ R) := by
    unfold p at *
    rw [Probe.read_sup hx]
    simpa only [sup_idem] using hp.sup hr
  have fit {n j} (hj : Radial n j) (d : ℝ)
      (h₀ : ∀ r, 0 < r → j r ≤ f r + t * d)
      (h₁ : ∀ r, 0 < r → j r ≤ g r + (t - 1) * d) :
      p (L.layer D S n j) := by
    have e : (0 : Plane) = (1 - t) • Cone.up (-(t * d)) + t • Cone.up (-((t - 1) * d)) := by
      rw [← Cone.up_mul, ← Cone.up_mul, ← Cone.up_add, show (1 - t) * (-(t * d)) + t * (-((t - 1) * d)) = 0 by ring, Cone.up_zero]
    have h := Read.interp_read_shift hx (L.layer D S n j) e
    rw [Probe.shift_zero, layer_shift hj, layer_shift hj] at h
    exact h.mono
      (Probe.read_mono hx (layer_mono (hj.shift _) hf fun r hr => sub_le_iff_le_add.mpr (h₀ r hr)))
      (Probe.read_mono hx (layer_mono (hj.shift _) hg fun r hr => sub_le_iff_le_add.mpr (h₁ r hr)))
      le_rfl
  have tap : p (Probe.tap (up m)) := by
    obtain ⟨r, ea, eb, em, hr⟩ := (hf.near.and (hg.near.and (hh.near.and self_mem_nhdsWithin))).exists
    have hm := hle r hr
    rw [ea, eb, em] at hm
    rw [← layer_const (L := L) (D := D) (S := S)]
    exact fit (.const _) (b - a) (fun r hr => by linarith only [hf.le hr, hm])
      (fun r hr => by linarith only [hg.le hr, hm])
  let j (d r : ℝ) := min (h r) (min (f r + t * d) (g r + (t - 1) * d))
  let j' d r := max m (j d r)
  have hj (d : ℝ) : Radial m (j' d) ∧ p (L.layer D S m (j' d)) := by
    have hj : Radial (min m (min (a + t * d) (b + (t - 1) * d))) (j d) :=
      hh.inf₂ ((hf.shift _).inf₂ (hg.shift _))
    refine ⟨hj.raise (min_le_left ..), ?_⟩
    unfold j'
    rw [← layer_raise hj (min_le_left ..)]
    exact psup (fit hj d
      (fun _ _ => (min_le_right ..).trans (min_le_left ..))
      (fun _ _ => (min_le_right ..).trans (min_le_right ..))) tap
  have hcov (r) (hr : 0 < r) (y) (_ : m < y) (hy : y < h r) :
      ∃ d : ℚ, y ≤ j' d r := by
    have hs : IsOpen {d | y < j' d r} := isOpen_lt continuous_const (by unfold j' j; fun_prop)
    have hleft : y < f r + t * (g r - f r) := by linarith only [hy, hle r hr]
    have hright : y < g r + (t-1) * (g r - f r) := by linarith only [hy, hle r hr]
    obtain ⟨d, hd⟩ := Rat.denseRange_cast.exists_mem_open hs
      ⟨g r - f r, lt_max_of_lt_right <| lt_min hy (lt_min hleft hright)⟩
    exact ⟨d, le_of_lt hd⟩
  apply Read.interp_of_approx
  intro ε hε
  obtain ⟨j, hj, hp, he⟩ := approx_of_countable (L.μShape D.J S 1) hh
    (fun j => p (L.layer D S m j))
    (by
      intro f g hf hg p₁ p₂
      rw [← layer_sup hf hg]
      exact psup p₁ p₂)
    (fun d : ℚ => j' d) (fun d => hj d) hcov hε
  have he' : 0 ≤ Asymptotic.const (U B) ε := Asymptotic.const_nonneg.mpr hε.le
  refine ⟨_, _, _, hp, (Read.ub_refl _).weaken he', (Read.ub_refl _).weaken he',
    (Probe.read_ub hx ..).weaken ?_⟩
  rwa [layer_defect hh hj, Asymptotic.const_le]
end OAI.NumberTheory.Beal.LocalModel
end
end
end

-- OAI.NumberTheory.Beal.Profile.ProductLocalize
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.LocalModel.H
open OAI.NumberTheory.Beal.LocalModel.G Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a : ℝ} {f : ℝ → ℝ}
variable {D : Type} [Finite D]
private lemma common {α : Type*} (R : α → α → Prop) [IsTrans α R]
    (p : α → Prop) (hp : ∃ x, p x)
    (hdir : ∀ x y, p x → p y → ∃ z, p z ∧ R x z ∧ R y z)
    (x : D → α) (hx : ∀ i, p (x i)) :
    ∃ z, p z ∧ ∀ i, R (x i) z := by
  have : Nonempty {x // p x} := ⟨hp.choose, hp.choose_spec⟩
  have hd : Directed R (fun x : {x // p x} => x.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨z, hz, h⟩ := hdir x y hx hy
    exact ⟨⟨z, hz⟩, h⟩
  obtain ⟨z, hz⟩ := hd.finite_le (fun i => ⟨x i, hx i⟩)
  exact ⟨_, z.property, hz⟩
lemma lattice_rule (hf : Radial a f) (good : (ℝ → ℝ) → Prop)
    (mono : ∀ g, Radial a g → good g → (∀ r, 0 < r → g r ≤ f r) → good f)
    (inf : ∀ u v, Radial a u → Radial a v → good u → good v → good (u ⊓ v))
    (g : D → ℝ → ℝ) (hg : ∀ i, Radial a (g i))
    (h : ∀ r, 0 < r → ∀ j, Radial a j → (∀ i, g i r ≤ f r → g i ≤ j) → good j) :
    good f := by
  let sig (r : ℝ) := {i | g i r ≤ f r}
  have cover (d : Set D) (hd : d ∈ sig '' Ioi 0) :
      ∃ j, Radial a j ∧ good j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r := by
    let p j := Radial a j ∧ ∀ r, 0 < r → sig r = d → j r ≤ f r
    have hp : ∃ x, p x := ⟨_, .const _, fun _ hr _ => hf.le hr⟩
    have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≤ z ∧ y ≤ z := by
      rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
      exact ⟨x ⊔ y, ⟨hx.sup hy, fun r hr e => max_le (hx' r hr e) (hy' r hr e)⟩, le_sup_left, le_sup_right⟩
    obtain ⟨j, ⟨hj, hj'⟩, hij⟩ := common (· ≤ ·) p hp hdir (fun i : d => g i)
      (fun i => ⟨hg _, fun r _ e => show i.val ∈ sig r from e.symm ▸ i.property⟩)
    obtain ⟨r, hr, rfl⟩ := hd
    exact ⟨j, hj, h r hr j hj (fun i hi => hij ⟨i, hi⟩), hj'⟩
  choose j hj hc hle using fun d : sig '' Ioi 0 => cover d d.property
  let p v := Radial a v ∧ good v
  have hp : ∃ x, p x :=
    ⟨_, hj ⟨_, 1, mem_Ioi.mpr one_pos, rfl⟩, hc _⟩
  have hdir : ∀ x y, p x → p y → ∃ z, p z ∧ x ≥ z ∧ y ≥ z := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨x ⊓ y, ⟨hx.inf hy, inf x y hx hy hx' hy'⟩, inf_le_left, inf_le_right⟩
  obtain ⟨z, ⟨hz, hz'⟩, hzj⟩ := common (· ≥ ·) p hp hdir j (fun d => ⟨hj d, hc d⟩)
  exact mono z hz hz' fun r hr => (hzj ⟨_, r, hr, rfl⟩ r).trans (hle _ r hr rfl)
structure Demand where
  height : ℝ
  score : ℝ
def Demand.eligible (d : Demand) (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r * (d.height - f r) < d.score
abbrev Val (W : World L.series) (S : Shape) :=
  W.Val (fun i => S.X (L.R i))
def Ready (W : World L.series) (I : Sector) (S : Shape) (f : ℝ → ℝ)
    (d : D → Demand) (b r k : ℝ) (x : Val W S) : Prop :=
  ∀ j, (d j).eligible f r →
    0 < (d j).score + k ∧ W.Has (q L I S b (d j).height ((d j).score + k)) x
variable [Bose]
theorem localize (hf : Radial a f) (d : D → Demand)
    (W : World L.series) (I : Sector) (S : Shape) :
    ∀ᶠ b in atBot,
      ∀ (p : Val W S → Prop),
      (∀ x y, p x → p y → p (x + y)) →
      (∀ r, 0 ≤ r → ∀ c k, Score L c k → ∀ x, Ready W I S f d b r k x →
        p (fun i w => sc L S c i (x i w))) →
      ∀ x, W.Has (L.raster I S a f) x → p x := by
  have : ∀ᶠ k in (atTop : Filter ℝ), ∀ j, 0 < (d j).score + k := by
    rw [eventually_all]
    exact fun j => (eventually_gt_atTop (-(d j).score)).mono fun _ h => by linarith
  obtain ⟨k, hk, hk'⟩ := ((eventually_gt_atTop 0).and this).exists
  obtain ⟨c, hc⟩ := exists_score L hk
  obtain ⟨h, hh⟩ := Finite.exists_le (fun j => (d j).height)
  have : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, 0 < (d j).score → s ≤ (d j).score := by
    rw [eventually_all]
    exact fun j => eventually_imp_distrib_left.mpr fun h => ge_mem_nhds h
  obtain ⟨s, hs, hs'⟩ :=
    ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [eventual_transfer_le (I := I) (S := S) (h := h) hf hc hk hs]
    with b hb p add test x hx
  obtain ⟨y, hy, hy'⟩ := World.has_transfer.mp (hx.mono hb)
  let scale (z : Val W S) : Val W S := fun i w => sc L S c i (z i w)
  have hr : p (x - scale y) := by
    rw [raster_line hs] at hy'
    have rd : Ready W I S f d b 0 0 (x - scale y) := by
      intro j e
      have hj : 0 < (d j).score := by simpa [Demand.eligible] using e
      rw [add_zero]
      exact ⟨hj, hy'.mono (q_mono (hh _) hs.le (hs' _ hj))⟩
    simpa [sc] using! test 0 le_rfl 1 0 score_one _ rd
  let good g := ∀ z, W.Has (L.raster I S b g) z → p (scale z)
  suffices good (bend b k f) by
    simpa using add _ _ hr (this y hy)
  have hf' : Radial b (bend b k f) := radial_bend_pos hf hk
  refine lattice_rule hf' good ?_ ?_
    (fun j => line b (d j).height ((d j).score + k)) (fun j => radial_line (hk' j)) ?_
  · exact fun _ hg h hle z hz => h z (hz.mono (raster_mono hg hf' hle))
  · intro u v hu hv u' v' z hz
    rw [← raster_inf hu hv, World.has_inf] at hz
    obtain ⟨w, uw, vw⟩ := hz
    have he : scale (z - w) + scale w = scale z := by
      funext i x
      simp [scale]
    exact he ▸ add _ _ (v' _ vw) (u' _ uw)
  · intro r hr g hg h z hz
    apply test r hr.le c k hc z
    intro j hj
    refine ⟨hk' j, ?_⟩
    rw [← raster_line (hk' j)]
    apply hz.mono
    apply raster_mono (radial_line (hk' j)) hg
    intro x _
    apply h j _ x
    unfold line bend
    apply max_le_max_left
    unfold Demand.eligible at hj
    rw [add_div, ← sub_sub]
    exact sub_le_sub_right (sub_le_comm.mpr ((le_div_iff₀' hr).mpr hj.le)) _
end OAI.NumberTheory.Beal.LocalModel.H
end
end
end

-- OAI.NumberTheory.Beal.Profile.ProductSeparation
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

-- OAI.NumberTheory.Beal.Profile.ProductBinary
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

-- OAI.NumberTheory.Beal.Profile.ProductFrobenius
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

-- OAI.NumberTheory.Beal.Profile.ZoomApply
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

-- OAI.NumberTheory.Beal.Profile.Saturation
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
    ((L.raster I Shape.id) a (rise a b (Icc A D))).read (code L l) ≤ (Read.tap (up (a)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)) ⊔ ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) := by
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
    (Read.tap (up (b)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)).UB ((Read.tap (up (a)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)) ⊔ ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F))))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * (b - a))) := by
  have hr := mul_pos (sub_pos.mpr hab) hA
  have hv : (Read.tap (up (b)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)).UB (((L.raster I Shape.id) a (line a b ((b - a) * A))).read (code L l)) ((Asymptotic.const (U B)) (((((Nat.card F : ℝ) - 1) * A)) * (b - a))) := by
    rw [mul_right_comm _ A, mul_assoc, raster_line hr]
    exact L.bose.ub_tap_read_ask (Eventually.of_forall fun _ => Env.typed_atom) hl.sep_code hr.le
  rw [add_mul, map_add]
  refine hv.trans (((Probe.read_ub (Eventually.of_forall fun _ => Env.typed_atom) _ _).mono le_rfl
    (read_propagate hq hk hs hA h ha hab.le hb hd)).weaken ?_)
  rw [raster_defect (radial_line hr) (radial (isBand_Icc hA _)), Asymptotic.const_le]
  exact line_cost _ hab hA hD
omit [Bose] in
lemma tap_nonpos (ha : a ≤ 0) (r : (Read L.series (fun _ => Env.atom I F))) : (Read.tap (up (a)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)) ≤ r := by
  rw [Read.le_iff]
  intro W x hx
  exact World.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simpa)⟩
lemma finite_bound (hl : Labels L q l) (hq : ∃ m : ℕ, q = p.val ^ m) (hk : Margin L q l k)
    (hs : IsBand s) (hA : 0 < A) (h : Cover q s A) (hD : 0 < D) (ht : 0 < t) :
    (Read.tap (up (t)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * t)) := by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hk.pos (D * t)
  rw [nsmul_eq_mul] at hn
  have hn0 : (0 : ℝ) < n := pos_of_mul_pos_left ((mul_pos hD ht).trans hn) hk.pos.le
  let z := t / n
  have hz : 0 < z := div_pos ht hn0
  have hz' : D * z ≤ k := by
    rw [show z = _ from rfl, ← mul_div_assoc]
    exact (div_le_iff₀' hn0).mpr hn.le
  have e : n * z = t := mul_div_cancel₀ _ hn0.ne'
  suffices ∀ m : ℕ, m * z ≤ t → (Read.tap (up (m * z)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) ((((((Nat.card F : ℝ) - 1) * A)) + ((Measure.real (L.μShape I Shape.id 1) (Ici D)))) * (m * z))) by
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
    (Read.tap (up (t)) (fun _ => id) : Read L.series (fun _ => Env.atom I F)).UB ((Probe.read ((L.raster I Shape.id) 0 (rise 0 t s)) (code L l) : (Read L.series (fun _ => Env.atom I F)))) ((Asymptotic.const (U B)) (((((Nat.card F : ℝ) - 1) * A)) * max 0 t)) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [max_eq_left ht, mul_zero, map_zero]
    exact Read.ub_zero (tap_nonpos ht _)
  rw [max_eq_right ht.le]
  obtain ⟨k, hk⟩ := hl.margin
  refine Read.ub_of_approx fun ε hε => ?_
  have htend : Tendsto (fun D => Measure.real (L.μShape I Shape.id 1) (Ici D)) atTop (𝓝 0) := by
    have hm := tendsto_measure_iInter_atTop (fun _ => measurableSet_Ici.nullMeasurableSet)
      (fun _ _ h => Ici_subset_Ici.mpr h)
      ⟨1, (Spectrum.tail (μ := L.μShape I Shape.id 1) _ one_pos).ne⟩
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

-- OAI.NumberTheory.Beal.Profile.ZoomSaturation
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

-- OAI.NumberTheory.Beal.Profile.Existence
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

-- OAI.NumberTheory.Beal.Profile.Hinge
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] [Bose]
variable {I : Sector} {t s : ℝ}
lemma realizes_hinge (hs : 0 < s)
    {u : Z.I → Z.B} (hu : ∀ᶠ i in Z.u, (Z.lab i).av (u i) = Real.exp (-(s / Z.b i)))
    {X : Z.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}
    {x : ∀ j, X j → Z.B}
    (hx : ∀ᶠ j in Z.U, (A j).Typed I (x j) ∧ ∀ z, x j z ∈ (Z.lab j.1).S j.2) :
    ((Z.win I .id 0 (fun r => max 0 (t - s / r))).read (fun j z => Z.red j (x j z))
        : Read Z.series A).Realizes
      (fun j => (Leg.power (Z.series.lab j) (fun z => u j.1 * x j z)).atSite (up t)) := by
  rw [win_hinge hs]
  rw [← Read.pack_read
    (A := fun i k => A (i, k))
    (f := fun i k z => Z.red (i, k) (x (i, k) z))]
  · simp only [up_zero]
    refine Read.realizes_pack
      (b := fun i k => (Leg.power ((Z.lab i).series.lab k)
        (fun z => u i * x (i, k) z)).atSite (up t)) ?_
    filter_upwards [hu, Z.eventually_iff.mp hx] with i hu hx
    exact (Z.lab i).bose.realizes_read_ask hx hu (div_pos hs (Z.b_pos i)).le
  · filter_upwards [Z.eventually_iff.mp hx] with i hx
    filter_upwards [hx] with k hx
    intro z z' h
    exact congrArg _ (hx.1 h)
end OAI.NumberTheory.Beal.ScaledModel
end
end
end
