import Conjectures.Erdos.Oai14Beal.RatePart01
import Conjectures.Erdos.Oai14Beal.BosePart02
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CalibrationPart02
import Conjectures.Erdos.Oai14Beal.CalibrationPart03
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.DegreePart03
import Conjectures.Erdos.Oai14Beal.JetBoundsPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.SectorTapPart01
import Conjectures.Erdos.Oai14Beal.SegrePart01
import Conjectures.Erdos.Oai14Beal.WidthPart02
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Mathlib.NumberTheory.Bertrand

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Calibration/SweepPrime.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

open OAI.NumberTheory.Transcendence.Arith Filter

namespace Sweep

structure PrimeOK (g : Rate) (v : FinPlace K) : Prop where
  large : exp (2 * g.r 70000) ≤ v.resPrime.val
  small : ∀ (σ : K →+* ℂ) (z : ModO K (v.resPrime.val ^ 2)),
    ‖σ (ModO.rep (RingOfIntegers.basis K) z)‖ ≤ exp (g.r 490000)

variable {g : Rate} {v : FinPlace K}

theorem PrimeOK.hi (hp : PrimeOK g v) :
    exp (g.r 70000) ≤ exp (-(g.r 70000)) * v.resPrime.val := by
  have : exp (g.r 70000) = exp (-(g.r 70000)) * exp (2 * g.r 70000) := by
    rw [← exp_add]
    congr 1
    ring
  rw [this]
  gcongr
  exact hp.large

private theorem place_exists (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 1 ≤ x) :
    ∃ v : FinPlace K, x < v.resPrime.val ∧ (v.resPrime.val : ℝ) ≤ 2 * x := by
  obtain ⟨p, hp, p₁, p₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace K p := Classical.ofNonempty
  refine ⟨v, ?_⟩
  rw [hv]
  have h0 : 0 ≤ x := zero_le_one.trans hx
  refine ⟨(Nat.floor_lt h0).mp p₁, ?_⟩
  trans 2 * (⌊x⌋₊ : ℝ)
  · exact_mod_cast p₂
  · gcongr
    exact Nat.floor_le h0

private theorem scale_gap (g : Rate) : 6 * g.r 70000 ≤ g.r 490000 := by
  calc
    _ ≤ g.r 1 * g.r 70000 := by refine mul_le_mul_of_nonneg_right ?_ (g.r_pos 70000).le; exact (by norm_num : (6 : ℝ) ≤ 10^30).trans g.big.le
    _ = g.r (1 + 70000) := (g.r_add ..).symm
    _ ≤ _ := g.r_strictMono.monotone (by decide)

theorem prime_exists (K : Type) [Field K] [NumberField K] (N : ℕ) :
    ∀ᶠ g : Rate in atTop, ∃ v : FinPlace K, N < v.resPrime.val ∧ PrimeOK g v := by
  let C := ModO.repConstant (RingOfIntegers.basis K)
  have ht : Tendsto (fun g : Rate => exp (2 * g.r 70000)) atTop atTop :=
    tendsto_exp_atTop.comp ((Rate.tendsto_atTop (by norm_num)).const_mul_atTop (by norm_num))
  filter_upwards [ht.eventually (eventually_ge_atTop (N : ℝ)),
    ht.eventually (eventually_ge_atTop (4 * C))] with g hg hc
  obtain ⟨v, hv, hv'⟩ := place_exists K
    (show 1 ≤ exp (2 * g.r 70000) from one_le_exp_iff.mpr (mul_nonneg (by norm_num) (g.r_pos _).le))
  refine ⟨v, Nat.cast_lt.mp (hg.trans_lt hv), hv.le, fun σ z => ?_⟩
  have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
  calc
    _ ≤ C * ((v.resPrime.val ^ 2 : ℕ) : ℝ) := ModO.norm_rep_le ..
    _ ≤ C * (2 * exp (2 * g.r 70000)) ^ 2 := by
      rw [Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hv' _) (ModO.repConstant_nonneg _)
    _ = (4 * C) * exp (2 * g.r 70000) ^ 2 := by ring
    _ ≤ exp (2 * g.r 70000) * exp (2 * g.r 70000) ^ 2 :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = exp (6 * g.r 70000) := by rw [sq, ← exp_add, ← exp_add]; congr 1; ring
    _ ≤ exp (g.r 490000) := exp_le_exp.mpr (scale_gap g)

end Sweep
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperCollect.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper
open ProbeCalculus Cone

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : ι → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)}
  {J : Type*} {R : J → Read L A} {e : J → ℝ} {T : Read L A}

private theorem collect' {s : Finset J}
    (h : ∀ j ∈ s, (R j).UB T (Asymptotic.const u (e j))) :
    (s.sup R).UB T (Asymptotic.const u (s.sum e)) := by
  rw [map_sum]
  exact (Read.ub_finset_sup h).mono le_rfl (Finset.sup_le fun _ _ => le_rfl)

variable [Fintype J]

theorem collect (h : ∀ j, (R j).UB T (Asymptotic.const u (e j))) :
    (Finset.univ.sup R).UB T (Asymptotic.const u (∑ j, e j)) :=
  collect' (fun j _ => h j)

theorem collect_const {c : ℝ} (h : ∀ j, (R j).UB T (Asymptotic.const u c)) :
    (Finset.univ.sup R).UB T (Asymptotic.const u (Fintype.card J * c)) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using collect h

theorem last_rebate {b : ℝ} (j : J)
    (h : ∀ i, (R i).UB T (Asymptotic.const u (e i)))
    (h' : ∀ S, T ≤ S → (∀ i, i ≠ j → R i ≤ S) →
      (R j).UB S (Asymptotic.const u (e j - b))) :
    (Finset.univ.sup R).UB T (Asymptotic.const u ((∑ i, e i) - b)) := by
  classical
  let s := Finset.univ.erase j
  let S := T ⊔ s.sup R
  have h1 : S.UB T (Asymptotic.const u (s.sum e)) := by
    simpa only [S, sup_idem] using (collect' (s := s) (fun i _ => h i)).sup_left T
  have h2 : (R j ⊔ s.sup R).UB S (Asymptotic.const u (e j - b)) := by
    have k := h' S le_sup_left fun i hi =>
      le_sup_of_le_right (Finset.le_sup (by simp [s, hi]))
    exact (k.sup_right _).mono le_rfl (sup_le le_rfl le_sup_right)
  rw [show Finset.univ = insert j s by simp [s],
    Finset.sup_insert, Finset.sum_insert (by simp [s]), add_sub_right_comm, map_add]
  exact h2.trans h1

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepProtocol.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

structure Noise (K : Type) [Field K] where
  α : Type
  [fin : Finite α]
  [ne : Nonempty α]
  play : α → 𝓞 K

instance instNumberTheoryBealCalibrationSweepProtocolNoisefin : OAI.fieldType (@Noise.fin) := @Noise.fin
instance instNumberTheoryBealCalibrationSweepProtocolNoisene : OAI.fieldType (@Noise.ne) := @Noise.ne

variable [Fintype A] (s : SweepData K q A J) (n : Noise K)

abbrev noise : Env (Fin q × A → n.α) :=
  .pi fun _ => .atom s.P.angle.mid n.α

abbrev Assign := s.P.Assign × (Fin q × A → n.α)

abbrev context : Env (s.Assign n) :=
  s.P.env.prod (s.noise n)

def output (i : Fin q) (x : s.P.Assign) (a : A) : 𝓞 K :=
  s.P.out a i x

def Noise.vec (i : Fin q) (z : Fin q × A → n.α) (a : A) : 𝓞 K :=
  n.play (z (i, a))

def mix (i : Fin q) (y : s.Assign n) : A → 𝓞 K :=
  s.output i y.1 + n.vec i y.2

theorem noise_typed {Y : Type} (f : (Fin q × A → n.α) → Y) :
    (s.noise n).Typed s.P.angle.mid f :=
  fun _ _ h => congrArg f (funext fun ia => h ia le_rfl)

theorem context_typed {Y : Type} (f : s.Assign n → Y) :
    (s.context n).Typed s.P.angle.all f :=
  fun _ _ h => congrArg f (Prod.ext (s.P.typed id h.1)
    ((s.noise_typed n id).mono s.P.angle.mid_le h.2))

variable {ι : Type} {u : Ultrafilter ι} (L : Series u)

abbrev OnPacket := Read L (fun _ => s.P.env)

abbrev OnNoise := Read L (fun _ => s.noise n)

abbrev OnBoth := Read L (fun _ => s.context n)

def raw : s.OnPacket L :=
  Finset.univ.sup fun a => Finset.univ.sup fun i =>
    Read.tapMod s.P.angle.cut (s.h a) 0 (fun x => (s.B *ᵥ s.output i x) a)

def basal : s.OnPacket L :=
  Read.tap (up s.base) (fun _ => id)

def noiseTap (d : ℝ) : s.OnNoise n L :=
  Read.tap (up d) (fun _ => id)

def jointBasal : s.OnBoth n L :=
  Read.tap (up s.base) (fun _ => id)

def noisy : s.OnBoth n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a =>
    Read.tapMod s.P.angle.cut (s.depth a) 0 (fun y => (s.B *ᵥ s.mix n i y) a)

structure NoiseBound (c e : ℝ) : Prop where
  taps {W : World L} {y : W.Val (fun _ => s.Assign n)} (h : W.Sees (s.noisy n L) y)
      (i : Fin q) (a : A) :
    W.HasTapMod s.P.angle.cut (s.depth a) 0
      (fun k w => (s.B *ᵥ s.mix n i (y k w)) a)
  bound : (s.noisy n L).Bound (s.jointBasal n L) (Asymptotic.const u (s.entropy c e))

structure Tags where
  markers : s.OnPacket L
  N : ℕ
  [ne : NeZero N]
  probe : J → ℝ → Probe L s.P.angle.mid (fun _ => ModO K N)

instance instNumberTheoryBealCalibrationSweepProtocolTagsne : OAI.fieldType (@Tags.ne) := @Tags.ne

variable {s L} (t : s.Tags L)
variable [DecidableEq A] [Fintype J]

abbrev OnAtom (s : SweepData K q A J) (n : Noise K) (L : Series u) :=
  Read L (fun _ => Env.atom s.P.angle.mid n.α)

def atomTap (s : SweepData K q A J) (n : Noise K) (L : Series u) : s.OnAtom n L :=
  Read.tap (up s.base) (fun _ => id)

def Tags.single (H : ℝ) (a : A) : s.OnAtom n L :=
  (s.labels a).sup fun j =>
    (t.probe j H).read fun _ z => modO t.N (n.play z)

structure Tags.Valid (H : ℝ) : Prop where
  markers : t.markers.Bound (s.basal L) (Asymptotic.const u s.markerCost)
  supply {W : World L} {x : W.Val (fun _ => s.P.Assign)} (hx : W.Sees t.markers x)
      {a : A} {j : J} (ha : j ∈ s.labels a)
      {d : ℝ} (hd : d ∈ Set.Icc s.base H) (i : Fin q) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      (fun k w => s.output i (x k w) a)
  joint (a : A) :
    (s.atomTap n L ⊔ t.single n H a).cost =
      (s.atomTap n L).cost + Asymptotic.const u
        (s.P.angle.ω * ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base))
  defect (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j H).defect (t.probe j d) ≤
      Asymptotic.const u (s.P.angle.ω * (2 * (s.band j).len * (H - d)))
  ceil (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    t.probe j d ≤ Probe.tap (up d)
  stable (j : J) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    (t.probe j d).ScalarStable

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepDither.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {s : SweepData K q A J}
variable (n : Noise K) (t : s.Tags L)

namespace Tags

private def initial : s.OnBoth n L :=
  s.noisy n L ⊔ (t.markers ⊔ s.basal L).prod (s.noiseTap n L s.base)

private def encoded (d : A → J → ℝ) : s.OnNoise n L :=
  Finset.univ.sup fun i => Finset.univ.sup fun a => (s.labels a).sup fun j =>
    (t.probe j (d a j)).read fun _ z =>
      modO t.N (((s.reb j).C *ᵥ n.vec i z) a)

private def winnings (H : ℝ) : s.OnNoise n L :=
  Read.pi (fun p : Fin q × A => s.atomTap n L ⊔ t.single n H p.2)

variable {n t} {g : Rate} {c e H : ℝ}
variable {y : W.Val (fun _ => s.Assign n)} {z : W.Val (fun _ => Fin q × A → n.α)}

open ProbeCalculus.World

private theorem sees_encoded (d : A → J → ℝ)
    (hz : W.Assigns (fun _ => s.noise n) z) :
    W.Sees (t.encoded n d) z ↔ ∀ i a, ∀ j ∈ s.labels a,
      W.HasResidue (t.probe j (d a j)) (fun k w => ((s.reb j).C *ᵥ n.vec i (z k w)) a) := by
  have ht (f : (Fin q × A → n.α) → ModO K t.N) :
      ∀ᶠ _k : ι in u, (s.noise n).Typed s.P.angle.mid f :=
    .of_forall fun _ => s.noise_typed ..
  simp only [encoded, sees_finset_sup, hz, true_and, Finset.mem_univ,
    forall_true_left, sees_read (ht _), HasResidue]

omit [NumberField K] [DecidableEq A] in
private theorem hasTapMod_mulVec {cut : Cut} {d : ℝ}
    (M : Matrix A A (𝓞 K)) (v : W.Val (fun _ => A → 𝓞 K)) (a : A)
    (hv : ∀ b, M a b ≠ 0 → W.HasTapMod cut d 0 (fun k w => v k w b)) :
    W.HasTapMod cut d 0 (fun k w => (M *ᵥ v k w) a) := by
  refine hasTapMod_pointwise_sum (x := fun b k w => M a b * v k w b) fun b _ => ?_
  by_cases h : M a b = 0
  · simp only [h, zero_mul]
    exact hasTapMod_zero
  · exact (hv b h).mul_left _

private theorem tap_C (hs : s.Valid g) (hb : s.NoiseBound n L c e)
    (hy : W.Sees (s.noisy n L) y) (i : Fin q) (a : A) (j : J) (ha : j ∈ s.labels a) :
    W.HasTapMod s.P.angle.cut (s.level a j) 0
      (fun k w => ((s.reb j).C *ᵥ s.mix n i (y k w)) a) := by
  rw [← (hs.rebate j).factor]
  simp only [← mulVec_mulVec]
  refine hasTapMod_mulVec _ (fun k w => s.B *ᵥ s.mix n i (y k w)) a fun b h => ?_
  exact (hb.taps hy i b).mono (hs.level_le_depth a b j ha h)

private theorem tag_C (hs : s.Valid g) (ht : t.Valid n H)
    {x : W.Val (fun _ => s.P.Assign)} (hx : W.Sees t.markers x)
    (i : Fin q) (a : A) (j : J) (ha : j ∈ s.labels a) {d : ℝ} (hd : d ∈ Set.Icc s.base H) :
    W.HasResidue ((t.probe j d).focus s.P.angle.all 0)
      (fun k w => ((s.reb j).C *ᵥ s.output i (x k w)) a) := by
  refine hasResidue_mulVec ((ht.stable j hd).focus s.P.angle.mid_le)
    _ (fun k w => s.output i (x k w)) a fun b h => ?_
  exact ht.supply hx
    (s.mem_labels.mpr ((hs.rebate j).active_C a (s.mem_labels.mp ha) b h)) hd i

private theorem level_mem (hs : s.Valid g) (hH : g.r 12000 ≤ H)
    (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ∈ Set.Icc s.base H :=
  ⟨s.base_le_level .., (hs.level_le a j ha).trans hH⟩

private theorem overlap (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.encoded n s.level).right (fun _ => s.P.env) ≤ t.initial n := by
  refine Read.le_iff.mpr fun W y hy => ?_
  refine sees_right.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_prod, sees_sup] at hy
  have hz := hy.2.2.assigns
  refine (sees_encoded s.level hz).mpr fun i a j ha => ?_
  have hd := level_mem hs hH a j ha
  have hp := (tap_C hs hb hy.1 i a j ha).hasResidue_exact (ht.ceil j hd)
  simp only [mix, mulVec_add, Pi.add_apply] at hp
  have hw : W.Typed s.P.angle.mid (fun k w => ((s.reb j).C *ᵥ n.vec i (y k w).2) a) :=
    hz.typed (.of_forall fun _ => s.noise_typed n (fun z => ((s.reb j).C *ᵥ n.vec i z) a))
  refine (hasResidue_focus s.P.angle.mid_le hw).mp ?_
  have hm := tag_C hs ht hy.2.1.1 i a j ha hd
  rw [← add_sub_cancel_left (fun k w => ((s.reb j).C *ᵥ s.output i (y k w).1) a)
    (fun k w => ((s.reb j).C *ᵥ n.vec i (y k w).2) a)]
  exact hp.sub hm

private theorem decode (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    t.winnings n H ≤ s.noiseTap n L s.base ⊔ t.encoded n (fun _ _ => H) := by
  refine Read.le_iff.mpr fun W z hz => ?_
  have ha := hz.assigns
  rw [sees_sup, noiseTap, sees_tap, sees_encoded _ ha] at hz
  rw [winnings, sees_pi]
  rintro ⟨i, a⟩
  have hia := assigns_pi.mp ha (i, a)
  refine sees_sup.mpr ⟨sees_tap.mpr ⟨hia, hz.1.2.map (fun _ z => z (i, a))⟩,
    sees_finset_sup.mpr ⟨hia, fun j hj => ?_⟩⟩
  refine (sees_read (.of_forall fun _ => Env.typed_atom)).mpr ⟨hia, ?_⟩
  have hd : H ∈ Set.Icc s.base H := ⟨hs.base.2.trans hH, le_rfl⟩
  have h := hasResidue_mulVec (ht.stable j hd) (s.reb j).D
    (fun k w => (s.reb j).C *ᵥ n.vec i (z k w)) a fun b hb =>
      hz.2 i b j (s.mem_labels.mpr ((hs.rebate j).active_D a (s.mem_labels.mp hj) b hb))
  simp only [mulVec_mulVec, (hs.rebate j).inv, one_mulVec] at h
  exact h

private theorem recover (hs : s.Valid g) (hb : s.NoiseBound n L c e)
    (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).left (fun _ => s.noise n) ≤
      t.initial n ⊔ (s.noiseTap n L H).right (fun _ => s.P.env) := by
  refine Read.le_iff.mpr fun W y hy => sees_left.mpr ⟨hy.assigns, ?_⟩
  rw [initial, sees_sup, sees_sup, sees_prod, sees_sup, sees_right] at hy
  have hx := hy.1.2.1.1.assigns
  refine sees_sup.mpr ⟨hy.1.2.1.1, sees_finset_sup.mpr ⟨hx, fun a _ =>
    sees_finset_sup.mpr ⟨hx, fun i _ => sees_tapMod_of (s.P.typed _) hx ?_⟩⟩⟩
  have hp := (hb.taps hy.1.1 i a).mono (show s.h a ≤ _ from le_max_right ..)
  simp only [mix, mulVec_add, Pi.add_apply] at hp
  let f (z : Fin q × A → n.α) := (s.B *ᵥ n.vec i z) a
  obtain ⟨hz, hz'⟩ := sees_tap.mp hy.2.2
  rw [← add_sub_cancel_right (fun k w => (s.B *ᵥ s.output i (y k w).1) a)
    (fun k w => f (y k w).2)]
  exact hp.sub (hasTapMod_of_at
    (hz.typed (.of_forall fun _ => (s.noise_typed n f).mono s.P.angle.mid_le))
    (hz.zero.map _) (hz'.map _) (fun _ _ => by simpa using (hs.depth a).trans hH))

private def padded (n : Noise K) (t : s.Tags L) (H : ℝ) : s.OnBoth n L :=
  t.initial n ⊔ (t.encoded n (fun _ _ => H)).right (fun _ => s.P.env)

private theorem lower (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + (t.winnings n H).cost ≤ (t.padded n H).cost := by
  refine Read.cost_decouple ?_ (s.noiseTap n L H)
    ((recover hs hb hH).trans (sup_le_sup le_sup_left le_rfl))
  refine Read.le_iff.mpr fun W y hy => sees_right.mpr ⟨hy.assigns, ?_⟩
  rw [padded, initial, sees_sup, sees_sup, sees_prod, sees_right] at hy
  exact (sees_sup.mpr ⟨hy.1.2.2, hy.2.2⟩).mono (decode hs ht hH)

private theorem winnings_cost (ht : t.Valid n H) :
    (t.winnings n H).cost =
      (s.noiseTap n L s.base).cost + Asymptotic.const u (s.reward H) := by
  rw [winnings, Read.pi_cost, noiseTap, noise, Read.cost_tap_id_pi]
  simp only [ht.joint]
  rw [Finset.sum_add_distrib, atomTap, add_right_inj]
  rw [← map_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← mul_assoc, reward]

private theorem padding_ub (hs : s.Valid g) (ht : t.Valid n H) (hH : g.r 12000 ≤ H) :
    (t.encoded n (fun _ _ => H)).UB (t.encoded n s.level) (Asymptotic.const u (s.padding H)) := by
  have hp : s.padding H =
      ∑ _i : Fin q, ∑ a, ∑ j ∈ s.labels a,
        s.P.angle.ω * (2 * (s.band j).len * (H - s.level a j)) := by
    simp [← Finset.mul_sum, padding, mul_assoc]
  rw [hp, map_sum]
  refine Read.ub_finset_sup fun i _ => ?_
  rw [map_sum]
  refine Read.ub_finset_sup fun a _ => ?_
  rw [map_sum]
  refine Read.ub_finset_sup fun j ha => ?_
  exact (Probe.read_ub (.of_forall fun _ => s.noise_typed ..) _ _).weaken
    (ht.defect j (level_mem hs hH a j ha))

private theorem padded_upper (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.padded n H).cost ≤ (t.initial n).cost + Asymptotic.const u (s.padding H) := by
  refine (((padding_ub hs ht hH).comap (.of_forall fun _ => Env.local_snd)).sup_left
    (t.initial n)).cost.trans ?_
  exact add_le_add (Read.cost_mono (sup_le le_rfl (overlap hs ht hb hH))) le_rfl

private theorem initial_upper (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) :
    (t.initial n).cost ≤
      (Asymptotic.const u (s.leafCost + s.markerCost) + (s.noiseTap n L s.base).cost)
      + Asymptotic.const u (s.entropy c e) := by
  have hbase : s.jointBasal n L ≤ (t.markers ⊔ s.basal L).prod (s.noiseTap n L s.base) := by
    rw [jointBasal, ← Read.prod_tap_id]
    refine sup_le_sup ?_ le_rfl
    exact Read.comap_mono (.of_forall fun _ => Env.local_fst) le_sup_right
  refine (hb.bound _).trans (add_le_add ?_ le_rfl)
  rw [sup_eq_right.mpr hbase, Read.prod_cost]
  refine add_le_add ((ht.markers _).trans ?_) le_rfl
  rw [sup_idem, map_add, basal, Packet.cost_tap_id _ _ hs.base_nonneg, leafCost]

theorem dither (hs : s.Valid g) (ht : t.Valid n H)
    (hb : s.NoiseBound n L c e) (hH : g.r 12000 ≤ H) :
    (t.markers ⊔ s.raw L).cost + Asymptotic.const u (s.reward H) ≤
      Asymptotic.const u (s.leafCost + s.markerCost + s.entropy c e + s.padding H) := by
  have h := (lower hs ht hb hH).trans <|
    (padded_upper hs ht hb hH).trans (add_le_add (initial_upper hs ht hb) le_rfl)
  rw [winnings_cost ht] at h
  rw [map_add, map_add _ _ (s.entropy c e)]
  linear_combination (norm := (abel_nf; exact le_rfl)) h

end Tags
end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepInstantiate.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open Sweep OAI.NumberTheory.Transcendence.Arith Filter

variable {g : Rate} {v : FinPlace K}

theorem prime_unramified (K : Type) [Field K] [NumberField K] :
    ∀ᶠ g in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ PrimeOK g v := by
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have hb := (eventually_cofinite.mp h).image (fun v => v.resPrime.val)
  obtain ⟨N, hN⟩ := hb.bddAbove
  filter_upwards [prime_exists K N] with g hg
  obtain ⟨v, hv, hp⟩ := hg
  exact ⟨v, of_not_not fun h' => hv.not_ge (hN ⟨v, h', rfl⟩), hp⟩

abbrev tile (v : FinPlace K) : Noise K where
  α := ModO K (v.resPrime.val ^ 2)
  fin := by
    have : NeZero v.resPrime.val := ⟨v.resPrime.property.ne_zero⟩
    infer_instance
  play := ModO.rep (RingOfIntegers.basis K)

def span (g : Rate) : Band where
  lo := exp (-(g.r 70000))
  hi := exp (g.r 70000)
  pos := exp_pos _
  lt := exp_lt_exp.mpr (neg_lt_self_iff.mpr (g.r_pos _))

theorem span_simple (hp : PrimeOK g v) :
    (span g).hi ≤ v.resPrime.val * (span g).lo := by
  rw [mul_comm]
  exact hp.hi

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J}

theorem Valid.slot_le (hs : s.Valid g) (j : J) :
    (s.reb j).slot.band ≤ span g :=
  Band.le_iff.mpr ⟨hs.freq_lo j, hs.freq_hi j⟩

theorem Valid.slot_disjoint (hs : s.Valid g) {j k : J} (hne : j ≠ k)
    (hσ : (s.reb j).slot.σ = (s.reb k).slot.σ) :
    Disjoint ((s.reb j).slot.band : Set ℝ) ((s.reb k).slot.band : Set ℝ) := by
  rw [Set.disjoint_left]
  intro x hj hk
  rcases hs.apart j k hne with h | h | h
  · exact h.2 hσ
  · exact hj.2.not_ge (h.trans hk.1)
  · exact hk.2.not_ge (h.trans hj.1)

theorem Valid.slot_injective (hs : s.Valid g) :
    Function.Injective (fun j => (s.reb j).slot) := by
  intro j k h
  change (s.reb j).slot = (s.reb k).slot at h
  by_contra hne
  have hd := hs.slot_disjoint hne (congrArg Slot.σ h)
  rw [h, Set.disjoint_left] at hd
  exact hd (Band.lo_mem _) (Band.lo_mem _)

theorem Valid.spacious (hs : s.Valid g) : 4 * g.r 12000 ≤ s.top := by
  rw [hs.top]
  calc
    _ ≤ g.r 1 * g.r 12000 := by
      refine mul_le_mul_of_nonneg_right ?_ (g.r_pos _).le
      exact (by norm_num : (4 : ℝ) ≤ 10^30).trans g.big.le
    _ ≤ g.r 200000 := by rw [← g.r_add]; exact g.r_strictMono.monotone (by decide)

theorem Valid.base_le_top (hs : s.Valid g) : s.base ≤ s.top := by
  rw [hs.top]
  exact hs.base.2.trans (g.r_strictMono.monotone (by decide))

theorem Valid.mix_norm (hs : s.Valid g) (hp : PrimeOK g v)
    (σ : K →+* ℂ) (i : Fin q) (y : s.Assign (tile v)) (a : A) :
    ‖σ (s.mix (tile v) i y a)‖ ≤
      exp (2 * (s.P.leaf a).width + (g.r 10 + 1)) := by
  set M := 2 * (s.P.leaf a).width + g.r 10
  have h : g.r 490000 ≤ M := by
    unfold M
    linarith [(hs.width a).1, g.r_pos 490000, g.r_pos 10]
  change ‖σ ((s.output i y.1 a : K) + ((tile v).vec i y.2 a : K))‖ ≤ _
  rw [map_add, ← add_assoc]
  refine (norm_add_le ..).trans ((add_le_add ((hs.tame a).output ..)
    ((hp.small ..).trans (exp_le_exp.mpr h))).trans ?_)
  change exp M + exp M ≤ exp (M + 1)
  rw [exp_add M 1, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1 : ℝ)]) (exp_pos M).le

def error (s : SweepData K q A J) (g : Rate) (c e : ℝ) : ℝ :=
  g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
    (g.r 6000 + g.r (-9_000_000)) * c +
    Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
    e / s.P.angle.ω

def NoiseEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K} (_ : PrimeOK g v)
    {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)] (L : Series u),
    ∃ c e : ℝ, 0 ≤ c ∧ s.error g c e ≤ g.r 7500 ∧ s.NoiseBound (tile v) L c e

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/PolarRow.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.PolarAux
open ProbeCalculus Cone Spectral
open Matrix NumberField Real Module

variable {K : Type} [Field K] [NumberField K] {s : Input K}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} {A : Env X}

structure Row (s : Input K) (A : Env X) where
  c : Cut
  sig : X → Letter s.m → 𝓞 K
  typed : A.Typed c.I sig
  d : ℝ
  U : ℝ
  t : ℝ
  H : ℝ
  T : Trans s
  m : ℕ
  M : ℕ
  ht : 0 ≤ t
  hU : t ≤ U
  hH : d + U ≤ H
  hM : M ≠ 0
  hm : m * T.N ∣ M

namespace Row

variable (r : Row s A)

section

def ans (a : Act K s.m) (x : X) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ r.sig x

def fwd := Act.pure s r.U r.t
def bwd := Act.neg s r.U r.t r.T

section
variable [Finite X] [Nonempty X]

def taps (a : Act K s.m) (h : Letter s.m → ℝ) (m : ℕ) : Read L (fun _ => A) :=
  Finset.univ.sup fun i => Read.tapMod r.c (h i) m (fun x => r.ans a x i)

def path (a : Act K s.m) : Read L (fun _ => A) :=
  r.taps a (fun i => r.d + a.h i) 0

def endpt (a : Act K s.m) (m : ℕ) : Read L (fun _ => A) :=
  r.path a ⊔ r.taps a (fun _ => r.H) m

end

def price (a : Act K s.m) (m : ℕ) : ℝ :=
  ∑ i, r.c.J.mass * ((r.H - (r.d + a.h i)) * (finrank ℚ K * log m))

end

lemma trans_eq (x : X) (i : Fin 2) :
    r.ans r.bwd x (.inl (.inr i)) =
      r.T.N * r.ans r.fwd x (.inl (.inr i)) +
        ∑ j, r.T.A i j * r.ans r.fwd x (.inl (.inl j)) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, zero_mulVec, add_zero, Sum.elim_inl]
  simp only [mulVec, r.T.row, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

lemma z_eq (x : X) (i : Coord s.m) :
    r.ans r.fwd x (.inr i) = r.ans r.bwd x (.inr i) := by
  simp only [ans, bwd, fwd, Act.pure, Act.neg, Act.xOnly,
    fromBlocks_mulVec, Sum.elim_inr]

def hybrid (x : X) (i : Letter s.m) : 𝓞 K :=
  match i with
  | .inl (.inr _) => r.ans r.bwd x i
  | _ => r.ans r.fwd x i

lemma fwd_unit : IsUnit r.fwd.mat := Act.pure_unit ..
lemma bwd_unit : IsUnit r.bwd.mat := Act.neg_unit ..

lemma typed_ans (a : Act K s.m) (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.ans a x i) :=
  r.typed.post (fun v => (a.mat *ᵥ v) i)

lemma typed_hybrid (i : Letter s.m) :
    A.Typed r.c.I (fun x => r.hybrid x i) := by
  rcases i with ((i | i) | i) <;> exact r.typed_ans _ _

def mult : Letter s.m → ℕ
  | .inl (.inr _) => r.T.N
  | _ => 1

lemma mult_dvd (i : Letter s.m) : r.mult i ∣ r.T.N := by
  rcases i with ((i | i) | i) <;> simp [mult]

lemma bwd_h (i : Letter s.m) : r.bwd.h i = -r.fwd.h i := Act.neg_h ..

lemma fwd_h (i : Letter s.m) : r.fwd.h i ∈ Set.Icc 0 r.U :=
  Act.pure_h_mem _ r.ht r.hU _

section

open World

variable {W : World L} {x : W.Val (fun _ => X)}

lemma has_trans (i : Fin 2) {t : ℝ} {m : ℕ}
    (hy : W.HasTapMod r.c t m
      (fun k w => r.ans r.fwd (x k w) (.inl (.inr i))))
    (hc : ∀ j, W.HasTapMod r.c t 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j)))) :
    W.HasTapMod r.c t (m * r.T.N) (fun k w => r.ans r.bwd (x k w) (.inl (.inr i))) := by
  simp only [r.trans_eq]
  exact (hy.natCast_mul _).add
    (hasTapMod_pointwise_sum fun j _ => ((hc j).dvd (dvd_zero _)).mul_left _)

lemma basis_change {a : Act K s.m} (ha : IsUnit a.mat) {t : ℝ} {m : ℕ}
    (h : ∀ i, W.HasTapMod r.c t m (fun k w => r.ans a (x k w) i))
    (b : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t m (fun k w => r.ans b (x k w) i) :=
  hasTapMod_mulVec b.mat ((hasTapMod_mulVec_iff ha).mp h) i

lemma recover {t : ℝ}
    (h : ∀ i, W.HasTapMod r.c t 0 (fun k w => r.hybrid (x k w) i))
    (a : Act K s.m) (i : Letter s.m) :
    W.HasTapMod r.c t 0 (fun k w => r.ans a (x k w) i) := by
  refine r.basis_change r.fwd_unit ?_ a i
  rintro ((j | j) | j)
  · exact h (.inl (.inl j))
  · have hj := h (.inl (.inr j))
    simp only [hybrid, r.trans_eq] at hj
    apply HasTapMod.of_mul (a := (r.T.N : 𝓞 K)) _ (by exact_mod_cast r.T.pos.ne')
    have hc := hasTapMod_pointwise_sum (s := Finset.univ)
      (fun k _ => (h (.inl (.inl k))).mul_left (r.T.A j k))
    simp only [hybrid] at hc
    refine (hj.sub hc).congr (.of_forall fun _ => funext fun _ => ?_)
    exact add_sub_cancel_right ..
  · exact h (.inr j)

end

variable [Finite X] [Nonempty X]
open World

def bundle (i : Letter s.m) (d y z : ℝ) : Read L (fun _ => A) :=
  Read.tapMod r.c d 0 (fun x => r.hybrid x i) ⊔
    Read.tapMod r.c y r.m (fun x => r.ans r.bwd x i) ⊔
    Read.tapMod r.c z (r.m * r.mult i) (fun x => r.ans r.bwd x i)

variable [Fact (¬ CountableInterFilter u.toFilter)] {W : World L} {x : W.Val (fun _ => X)}

lemma sees_bundle (ha : W.Assigns (fun _ => A) x) {i : Letter s.m} {d y z : ℝ} :
    W.Sees (r.bundle i d y z) x ↔
      W.HasTapMod r.c d 0 (fun k w => r.hybrid (x k w) i) ∧
      W.HasTapMod r.c y r.m (fun k w => r.ans r.bwd (x k w) i) ∧
      W.HasTapMod r.c z (r.m * r.mult i) (fun k w => r.ans r.bwd (x k w) i) := by
  simp only [bundle, sees_sup, sees_tapMod (r.typed_hybrid _), sees_tapMod (r.typed_ans _ _),
    ha, true_and, and_assoc]

lemma sees_taps (ha : W.Assigns (fun _ => A) x)
    {a : Act K s.m} {t : Letter s.m → ℝ} {m : ℕ} :
    W.Sees (r.taps a t m) x ↔
      ∀ i, W.HasTapMod r.c (t i) m (fun k w => r.ans a (x k w) i) := by
  simp [taps, sees_finset_sup, sees_tapMod (r.typed_ans _ _), ha]

lemma bundle_fwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.fwd.h i) r.H (r.d + r.U) ≤ r.endpt r.fwd r.m := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [endpt, path, sees_sup, r.sees_taps ha, r.sees_taps ha] at hx
  obtain ⟨hp, hm⟩ := hx
  have hz := r.basis_change r.fwd_unit hm r.bwd i
  rw [r.sees_bundle ha]
  have hc (j) : W.HasTapMod r.c (r.d + r.U) 0
      (fun k w => r.ans r.fwd (x k w) (.inl (.inl j))) :=
    hp (.inl (.inl j))
  refine ⟨?_, hz, ?_⟩
  · rcases i with ((i | i) | i)
    · exact hp _
    · have hi := r.has_trans i (hp _) (fun j => (hc j).mono (add_le_add le_rfl r.hU))
      rw [zero_mul] at hi
      exact hi
    · exact hp _
  · rcases i with ((i | i) | i)
    · simpa [mult] using hz.mono r.hH
    · exact r.has_trans i ((hm _).mono r.hH) hc
    · simpa [mult] using hz.mono r.hH

lemma bundle_bwd (i : Letter s.m) :
    r.bundle (L := L) i (r.d + r.bwd.h i) (r.d + r.bwd.h i) (r.d + r.bwd.h i) ≤ r.path r.bwd := by
  refine Read.le_iff.mpr fun W x hx => ?_
  have ha := hx.assigns
  rw [path, r.sees_taps ha] at hx
  rw [r.sees_bundle ha]
  refine ⟨?_, (hx _).dvd (dvd_zero _), (hx _).dvd (dvd_zero _)⟩
  rcases i with ((i | i) | i)
  · refine r.basis_change r.bwd_unit ?_ r.fwd (.inl (.inl i))
    intro j
    apply (hx j).mono
    rw [r.bwd_h, r.bwd_h]
    exact add_le_add le_rfl (neg_le_neg (r.fwd_h j).2)
  · exact hx _
  · simp only [hybrid, r.z_eq]
    exact hx _

def hi (i : Letter s.m) : ℝ :=
  r.d + (r.H - (r.d + r.fwd.h i)) / 2

def lo (i : Letter s.m) : ℝ :=
  r.d + (r.U - r.fwd.h i) / 2

def mid : Read L (fun _ => A) :=
  Finset.univ.sup fun i => r.bundle i r.d (r.hi i) (r.lo i)

lemma interp_mid :
    Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) (r.mid (L := L)) := by
  refine (Read.interp_finset_sup ?_).mono
    (Finset.sup_le fun i _ => r.bundle_fwd i)
    (Finset.sup_le fun i _ => r.bundle_bwd i) le_rfl
  intro i _
  exact ((Read.interp_tapMod (r.typed_hybrid _) (by rw [r.bwd_h]; ring)).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, hi]; ring))).sup
    (Read.interp_tapMod (r.typed_ans _ _) (by rw [r.bwd_h, lo]; ring))

omit [Fact (¬ CountableInterFilter u.toFilter)] in
lemma bundle_le_mid (i : Letter s.m) :
    r.bundle i r.d (r.hi i) (r.lo i) ≤ r.mid (L := L) :=
  Finset.le_sup (f := fun i => r.bundle i r.d (r.hi i) (r.lo i)) (Finset.mem_univ i)

lemma base_le_mid (a : Act K s.m) (m : ℕ) (i : Letter s.m) :
    Read.tapMod r.c r.d m (fun x => r.ans a x i) ≤ r.mid (L := L) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tapMod_of (r.typed_ans _ _) hx.assigns ?_
  refine (r.recover ?_ a i).dvd (dvd_zero _)
  intro j
  exact ((r.sees_bundle hx.assigns).mp (hx.mono (r.bundle_le_mid j))).1

def testPrice (i : Letter s.m) : ℝ :=
  r.c.J.mass * ((r.H - r.d) * (finrank ℚ K * log r.M)) -
  (r.c.J.mass * ((r.H - (r.d + r.fwd.h i)) * (finrank ℚ K * log r.m)) +
    r.c.J.mass * ((r.U - r.fwd.h i) * (finrank ℚ K * log (r.mult i)))) / 2

lemma ub_letter (i : Letter s.m) :
    (Read.tapMod r.c r.H r.M (fun x => r.ans r.bwd x i)).UB
      (r.mid (L := L)) (Asymptotic.const u (r.testPrice i)) := by
  obtain ⟨hl, hu⟩ := r.fwd_h i
  have hH := r.hH
  have hlo : r.d ≤ r.lo i := by rw [lo]; linarith
  have hmid : r.lo i ≤ r.hi i := by rw [lo, hi]; linarith
  have hhi : r.hi i ≤ r.H := by rw [hi]; linarith
  have hd : r.m * r.mult i ∣ r.M := (mul_dvd_mul_left _ (r.mult_dvd i)).trans r.hm
  have hd' : r.m ∣ r.M := (dvd_mul_right ..).trans hd
  have t := r.typed_ans r.bwd i

  have raise₁ := Read.tapMod_upgrade (L := L) t hlo r.hM hd
  have raise₂ := Read.tapMod_upgrade (L := L) t hmid r.hM hd'
  have raise₃ := Read.tapMod_grow (L := L) t hhi r.hM
  have raise := raise₃.trans (raise₂.trans (raise₁.sup_right _))
  refine (raise.mono le_rfl ?_).weaken ?_
  · have hmid := r.bundle_le_mid (L := L) i
    rw [bundle, sup_le_iff, sup_le_iff] at hmid
    exact sup_le (sup_le (r.base_le_mid _ _ _) hmid.2) hmid.1.2
  have hn : (r.m : ℝ) * r.mult i ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero r.hM hd
  rw [← map_add, ← map_add, Asymptotic.const_le,
    Nat.cast_mul, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  apply le_of_eq
  unfold lo hi testPrice
  ring

lemma ub_mid :
    (r.endpt .idle r.M).UB (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
  have hu : (r.taps r.bwd (fun _ => r.H) r.M).UB
      (r.mid (L := L)) (Asymptotic.const u (∑ i, r.testPrice i)) := by
    rw [map_sum]
    exact (Read.ub_finset_sup fun i _ => r.ub_letter i).mono le_rfl
      (Finset.sup_le fun _ _ => le_rfl)
  refine (hu.sup_left (r.path .idle)).mono (sup_le_sup le_rfl ?_) (sup_le ?_ le_rfl)
  · refine Read.le_iff.mpr fun W x hx => ?_
    have ha := hx.assigns
    rw [r.sees_taps ha] at hx ⊢
    exact r.basis_change r.bwd_unit hx _
  · unfold path taps
    refine Finset.sup_le fun i _ => ?_
    simp only [Act.idle, add_zero]
    exact r.base_le_mid _ _ _

omit [Finite X] [Nonempty X] in
lemma sum_testPrice :
    ∑ i, r.testPrice i =
      r.price .idle r.M -
        (r.price r.fwd r.m +
          r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2 := by
  simp only [testPrice, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    price, Act.idle, add_zero]
  congr 3
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [mult, fwd, Act.pure, Act.xOnly, pureH]
  ring

theorem polar :
    ∃ S : Read L (fun _ => A),
      Read.Interp (1 / 2) (r.endpt r.fwd r.m) (r.path r.bwd) S ∧
      (r.endpt .idle r.M).UB S
        (Asymptotic.const u (r.price .idle r.M -
          (r.price r.fwd r.m + r.c.J.mass * ((r.U - r.t) * 2 * finrank ℚ K * log r.T.N)) / 2)) := by
  rw [← r.sum_testPrice]
  exact ⟨_, r.interp_mid, r.ub_mid⟩

end Row
end OAI.NumberTheory.Beal.Calibration.PolarAux

end
end

/- OAI/NumberTheory/Beal/Calibration/SweepNoise.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep SectorTap Filter

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {ι : Type} {u : Ultrafilter ι} [Fact (¬ CountableInterFilter u.toFilter)]
variable (L : Series u) {v : FinPlace K}

private def residual (hs : s.Valid g) :
    Residual s.B s.depth (fun a => 2 * (s.P.leaf a).width) s.len where
  rank := s.rank
  lo := s.lo
  diag := hs.diag
  tri := by
    intro σ a b h
    exact (hs.tri σ a b h).imp_right fun ⟨hr, hd⟩ => ⟨hr, max_le_max_left _ hd⟩
  nonneg := fun σ a => (hs.len σ a).1
  norm_sq := hs.norm_sq

omit [DecidableEq A] [Fintype J] [Fact (¬ CountableInterFilter u.toFilter)] in
private theorem basal_supply (n : Noise K) {f : s.Assign n → 𝓞 K} :
    Read.tapMod s.P.angle.cut s.base 0 f ≤ s.jointBasal n L := by
  refine (Read.tapMod_le_tap (s.context_typed n f)).trans (Read.le_iff.mpr ?_)
  intro W y hy
  rw [jointBasal, World.sees_tap] at hy
  exact World.sees_tap.mpr ⟨hy.1, hy.2.map (fun _ => f)⟩

private theorem resPrime_ne (v : FinPlace K) : NeZero v.resPrime.val :=
  ⟨v.resPrime.property.ne_zero⟩

local instance instNumberTheoryBealCalibrationSweepNoiseresPrime_ne : OAI.fieldType (@resPrime_ne) := @resPrime_ne

private theorem testPrice (hs : s.Valid g) (hp : PrimeOK g v)
    (d R : ℝ) (hd : g.r 10 + 1 ≤ d) (hdr : d ≤ R) (hr : 2 * g.r 510000 ≤ R)
    (hEnt : SweepEntropy K d) :
    s.NoiseBound (tile v) L (d^2) (d * g.r 12000 * R * exp (-d/4)) where
  taps h i a := by
    rw [noisy, World.sees_finset_sup] at h
    obtain ⟨_, ha⟩ := World.sees_finset_sup.mp (h.2 i (Finset.mem_univ _))
    exact ((World.sees_tapMod (s.context_typed _ _)).mp (ha a (Finset.mem_univ _))).2
  bound := by
    let e := d * g.r 12000 * R * exp (-d/4)
    have he : s.entropy (d^2) e =
        ∑ _i : Fin q, (s.P.angle.ω *
          (∑ a, (s.depth a - s.base) * (s.vol a + d^2)) + Fintype.card A * e) := by
      simp [entropy, mul_add, mul_assoc]
    rw [he, map_sum]
    let B (i : Fin q) : s.OnBoth (tile v) L := Finset.univ.sup fun a =>
      Read.tapMod s.P.angle.cut s.base 0 (fun y => s.mix (tile v) i y a)
    refine (Read.bound_finset_sup (S := B) ?_).mono le_rfl
      (Finset.sup_le fun _ _ => Finset.sup_le fun _ _ => basal_supply L _)
    intro i _
    rw [← s.P.angle.mass_mid]
    refine hEnt L (residual hs) (c := s.P.angle.cut) ?_
      hs.base_nonneg hs.base.2 (fun a => ⟨s.base_le_depth a, hs.depth_le a⟩)
      hdr ?_ _ (fun _ => s.context_typed _ _) ?_
    · change s.P.angle.all.hi - s.P.angle.all.lo ≤ 2
      linarith only [s.P.angle.all_hi, s.P.angle.all_lo]
    · intro a
      obtain ⟨ha, hb⟩ := hs.width a
      constructor
      · linarith only [ha, g.r_pos 490000]
      · linarith only [hb, hr]
    · exact fun σ a x => (hs.mix_norm hp σ i x a).trans
        (exp_le_exp.mpr (add_le_add le_rfl hd))

private theorem hundred (g : Rate) : 100 ≤ g.r 1 :=
  (by norm_num : (100 : ℝ) ≤ 10^30).trans g.big.le

private theorem twice (g : Rate) (k : ℤ) : 2 * g.r k ≤ g.r (1 + k) := by
  rw [g.r_add]
  refine mul_le_mul_of_nonneg_right ?_ (g.r_pos _).le
  exact (by norm_num : (2 : ℝ) ≤ 100).trans (hundred g)

private theorem slack (g : Rate) : g.r 10 + 1 ≤ g.r 11 := by
  refine le_trans ?_ (twice g 10)
  rw [two_mul, add_le_add_iff_left, ← g.r_zero]
  exact g.r_strictMono.monotone (by decide)

private theorem tiny (g : Rate) : exp (-g.r 11 / 4) ≤ g.r (-3_000_000_000) := by
  rw [← le_log_iff_exp_le (g.r_pos _), g.log_r]
  norm_num
  have h : 12_000_000_000 * log (g.r 1) ≤ g.r 10 * g.r 1 := by
    have hr1 := g.r_pos 1
    grw [log_le_self (g.r_pos _).le]
    gcongr
    exact (by norm_num : (12_000_000_000 : ℝ) ≤ 10^30).trans
      (g.big.le.trans (g.r_strictMono.monotone (by decide)))
  rw [← g.r_add, show (10 : ℤ) + 1 = 11 from rfl] at h
  linarith only [h]

private theorem budget (hs : s.Valid g) (hK : (finrank ℚ K : ℝ) ≤ g.r 1) :
    s.error g ((g.r 11)^2)
        (g.r 11 * g.r 12000 * g.r 510001 * exp (-g.r 11 / 4)) ≤
      g.r 7500 := by
  have hr0 := g.r_pos (1)
  have hr1 := g.r_pos (11)
  have hr2 := g.r_pos (12000)
  have hr3 := g.r_pos (200000)
  have hr4 := g.r_pos (510001)
  have hr5 := g.r_pos (600000)
  have hr6 := g.r_pos (-9000000)
  have hr7 := g.r_pos (-1000000000)
  have hr8 := g.r_pos (-3000000000)
  have h : g.r 7000 + g.r 7000 + g.r 7000 + g.r 7000 ≤ g.r 7500 := by
    rw [show ∀ x : ℝ, x + x + x + x = 2 * (2 * x) from fun _ => by ring]
    grw [twice, twice]
    exact g.r_strictMono.monotone (by decide)
  refine le_trans (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) h
  · grw [hK]
    simp only [← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · grw [show g.r (-9_000_000) ≤ g.r 6000 from g.r_strictMono.monotone (by decide)]
    rw [← two_mul]
    grw [twice]
    rw [g.r_pow, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [hs.angle, hs.top]
    have h8 : 8 ≤ g.r 1 := (by norm_num : (8 : ℝ) ≤ 100).trans (hundred g)
    grw [sub_le_self _ hs.base_nonneg, h8, Nat.cast_le.mpr hs.count]
    simp only [Rate.cast_n, ← g.r_add]
    exact g.r_strictMono.monotone (by decide)
  · rw [s.P.angle.omega_eq, hs.angle, div_div_eq_mul_div]
    grw [tiny, hundred g]
    rw [Rate.r_pow]
    simp only [← g.r_add, ← g.r_sub]
    exact g.r_strictMono.monotone (by decide)

theorem noiseEstimate (K : Type) [Field K] [NumberField K]
    (hEnt : ∀ᶠ d in atTop, SweepEntropy K d) :
    ∀ᶠ g in atTop, NoiseEstimate K g := by
  filter_upwards [Rate.big_r (finrank ℚ K),
    (Rate.tendsto_atTop (by decide : (0 : ℤ) < 11)).eventually hEnt] with g hK hent
  intro q A J _ _ _ s hs v hp ι u _ L
  exact ⟨_, _, sq_nonneg _, budget hs hK,
    testPrice L hs hp _ _ (slack g) (g.r_strictMono.monotone (by decide)) (twice g 510000) hent⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperCrop.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack a D H N)

def piece (i : Fin q) (τ : Gal(K/ℚ)) := J.jet τ (top₁ a H i) (top₂ a H i)

def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty (piece J i)) ⊔ Probe.tap (up d)

theorem piece_stable (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) :
    (piece J i τ).ScalarStable := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact fun c => J.stable τ c h₁ h₂ h₃

theorem piece_le (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) :
    piece J i τ ≤ Probe.tap (up H) := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact (J.ceil τ h₁ h₂ h₃).trans (Probe.tap_mono (by simp [h₃]))

variable {d : ℝ}

theorem crop_ge (i : Fin q) (d : ℝ) : Probe.tap (up d) ≤ crop J i d := le_sup_right

theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) :
    crop J i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff _ _).mpr fun τ _ => piece_le J h i τ)
    (Probe.tap_mono (by simp [hd]))

theorem rebate_le [IsGalois ℚ K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (Module.finrank ℚ K) H d i) ≤
      (crop J i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty (piece J i)).defect (Probe.tap (up d))
  unfold piece
  rw [J.joint _ (fun _ => top₁ a H i) (fun _ => top₂ a H i) (fun _ _ => tops a h i) hd]
  rw [Asymptotic.const_le, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ a H i + top₂ a H i - 2 * d = (top₁ a H i - d) + (top₂ a H i - d) by ring,
    mul_comm (Module.finrank ℚ K : ℝ) D.len, mul_assoc D.len, ← mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}

theorem has_piece_of_unit (h : 0 < H) (i : Fin q) (τ : Gal(K/ℚ)) (c : 𝓞 K)
    (hc : v.abv (τ⁻¹ (c:K)) = 1) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : W.HasResidue ((piece J i τ).focus a.all 0) (c • x)) :
    W.HasResidue ((piece J i τ).focus a.all 0) x := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue at *
  rw [← J.unit τ c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  refine ⟨World.has_tap.mpr ⟨hx.typed.map _, hx.floor.map _⟩, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using! hx'

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ, W.HasResidue ((piece J i τ).focus a.all 0) x) :
    W.HasResidue ((crop J i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P a.all 0)
      (fun P Q => Probe.focus_sup P Q 0 a.mid_le),
    World.has_sup, World.has_sup']
  exact ⟨fun τ _ => hx' τ, hx.hasResidue_exact le_rfl⟩

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepReduction.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open WindowPrice Sweep OAI.NumberTheory.Transcendence.Arith Filter
open scoped Topology

variable {g : Rate} {v : FinPlace K}

def TagEstimate (K : Type) [Field K] [NumberField K] (g : Rate) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (s : SweepData K q A J) (_ : s.Valid g) {v : FinPlace K}
    (_ : PrimeOK g v) (_ : v.abv (discr K) = 1)
    {κ : ℝ} (_ : 0 < κ) (L : ScaledModel v κ),
    ∃ t : s.Tags L.series,
      t.Valid (tile v) (g.r 12000) ∧
      t.markers = (s.P.markers s.slots s.top).read L

variable [Fintype A]
variable {κ : ℝ} {s : SweepData K q A J}

private theorem raw_read (s : SweepData K q A J) (L : ScaledModel v κ) :
    (s.P.taps s.B s.h).read L = s.raw L.series := by
  simp only [Packet.taps, Packet.tap, Test.read_sum, Test.read_tap]
  rfl

private theorem pure (s : SweepData K q A J) : s.test.Pure :=
  (Test.all_add ..).mpr ⟨s.P.markers_pure _ _, (s.P.taps_taps _ _ _).pure⟩

private theorem st_le_sub {ι : Type} {u : Ultrafilter ι}
    {x : Asymptotic u} {a b : ℝ} (hx : 0 ≤ x)
    (h : x + Asymptotic.const u a ≤ Asymptotic.const u b) :
    Asymptotic.st x + a ≤ b := by
  rw [← le_sub_iff_add_le, ← map_sub] at h
  rwa [← le_sub_iff_add_le, ← Asymptotic.const_le (u := u), Asymptotic.const_st_of_nonneg hx h]

variable [DecidableEq A] [Nonempty A] [Fintype J]

private theorem warm_bound
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1)
    (hk : 0 < κ) (L : ScaledModel v κ) :
    L.testPrice.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  obtain ⟨c, e, hc, herr, hb⟩ := hn s hs hp L.series
  obtain ⟨t, ht, hm⟩ := ht s hs hp hu hk L
  have hd := Tags.dither hs ht hb le_rfl
  rw [hm, ← raw_read, ← Test.read_add] at hd
  refine (dither_testPrice hs hs.base_le_top ?_ hc (st_le_sub (Read.cost_nonneg _) hd)).trans
    (add_le_add le_rfl herr)
  exact fun D => (s.P.angle.leaf_len_le D).trans (by linarith [s.P.angle.pos])

private theorem cold_bound (S : WindowPrice.PriceSystem K)
    (hn : NoiseEstimate K g) (ht : TagEstimate K g)
    (hs : s.Valid g) (hp : PrimeOK g v) (hu : v.abv (discr K) = 1) :
    S.C.cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500 := by
  have hd : 0 < q * s.P.angle.ω * Fintype.card A := by
    have := hs.q_pos
    have := s.P.angle.omega_pos
    positivity
  apply (div_le_iff₀ hd).mpr
  apply sub_nonpos.mp
  have hlim : Tendsto (fun κ : ℝ => κ * (s.test.fee / v.place.weight))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (a := 0) (s := Set.Ioi (0 : ℝ)) ((tendsto_id (α := ℝ)).mul_const (s.test.fee / v.place.weight))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with κ hk
  have hb : (S.W v κ).cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred + g.r 7500 := by
    refine TestPrice.transferLE (S.W_transfer v hk) (fun oracle => oracle.cost s.test / (↑q * s.P.angle.ω * ↑(Fintype.card A))) (fun oracle => s.pred + g.r 7500) (TestPrice.Aff.div_const (id (TestPrice.Aff.cost s.test)) (↑q * s.P.angle.ω * ↑(Fintype.card A))) (TestPrice.Aff.const (s.pred + g.r 7500)) ?_
    exact warm_bound hn ht hs hp hu hk
  exact (sub_le_sub_left ((div_le_iff₀ hd).mp hb) _).trans (S.pf_single v hk s.pure)

theorem sweepUpper_of_estimates (S : WindowPrice.PriceSystem K)
    (hn : ∀ᶠ g in atTop, NoiseEstimate K g)
    (ht : ∀ᶠ g in atTop, TagEstimate K g) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost := by
  filter_upwards [hn, ht, prime_unramified K] with g hn ht hp
  obtain ⟨v, hu, hp⟩ := hp
  intro q A J _ _ _ _ s hs
  exact cold_bound S hn ht hs hp hu

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperReadings.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)

open scoped Matrix

def packet (s : Input K) (x : A) (τ : Gal(K/ℚ)) : A × Letter s.m :=
  (x, .inl (.inl (s.slot τ)))

def signal (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) (z : S.P.Assign) : 𝓞 K :=
  let i := packet s j.1 τ
  (S.P.stage.M *ᵥ ((S.P.leaf i).sig (z i b))) j.2

def tintWin (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) : Win K S.P.env :=
  Win.marker (S.P.angle.side b) (fun z => τ⁻¹ • signal S j τ b z)
    ((S.P.typed_proj (packet s j.1 τ) b).post
      (fun x => τ⁻¹ • (S.P.stage.M *ᵥ ((S.P.leaf _).sig x)) j.2))

def tint (H : ℝ) : Read L.series (fun _ => S.P.env) :=
  Finset.univ.sup fun j => Finset.univ.sup fun τ => Finset.univ.sup fun b =>
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) (ramp H j.2) 0

variable {L} {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}

theorem realizesProfile_signal {H : ℝ} (ht : W.Sees (tint S L H) z)
    (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    L.RealizesProfile W (.full (S.P.angle.side b))
      ((S.P.angle.leaf S.band).up 0 (ramp H j.2))
      (fun i w => τ⁻¹ • signal S j τ b (z i w)) := by
  simp only [tint, World.sees_finset_sup, Win.sees_read, Band.lid_zero, Finset.mem_univ,
    forall_true_left] at ht
  exact (((ht.2 j).2 τ).2 b).2

variable (L) [L.WindowLaws]

private theorem low_le (j : A × Fin q) (τ : Gal(K/ℚ)) (b : Bool) :
    (tintWin S j τ b).read L (S.P.angle.leaf S.band) S.top 0 ≤ S.newMarks.read L := by
  refine Read.le_iff.mpr fun W z hz => ?_
  rw [Win.sees_read, Band.lid_zero]
  refine ⟨hz.assigns, ?_⟩
  simp only [S.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker, Finset.mem_univ, forall_true_left] at hz
  let x (k : Fin q) (i w) := τ⁻¹ • S.P.sig (packet s j.1 τ) b k (z i w)
  let D := S.P.angle.leaf S.band
  let c := Cut.full (S.P.angle.side b)
  have hx (k) : L.RealizesProfile W c (D.up 0 S.top) (x k) := ((hz.2 j.1).2 τ).2 b k
  have hs : L.RealizesProfile W c (D.up 0 S.top) (∑ k, (τ⁻¹ • S.P.stage.M j.2 k) • x k) :=
    .sum fun k _ => (hx k).smul (D.window_up ..).toRadial _
  refine hs.congr (.of_forall fun i => funext fun w => ?_)
  change _ = τ⁻¹ • signal S j τ b (z i w)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, signal, Matrix.mulVec,
    dotProduct, Finset.smul_sum, smul_mul']
  rfl

theorem tint_ub [IsGalois ℚ K] (H : ℝ) :
    (tint S L H).UB (S.newMarks.read L)
      (Asymptotic.const L.U (∑ j : A × Fin q,
        S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2)) := by
  refine collect fun j => ?_
  rw [show S.P.angle.ω * charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2 =
      Fintype.card Gal(K/ℚ) * (Fintype.card Bool *
        (S.P.angle.ω * (S.P.angle.leaf S.band).len * max (ramp H j.2 - S.top) 0)) by
    rw [charge, Fintype.card_bool, ← IsGalois.card_aut_eq_finrank,
      Nat.card_eq_fintype_card]
    norm_num; ring]
  refine collect_const fun τ => collect_const fun b => ?_
  rw [show S.P.angle.ω = (tintWin S j τ b).cut.J.mass from (S.P.angle.mass_side b).symm]
  refine ((tintWin _ _ _ _).read_ub_top L (le_max_right ..) ?_).mono le_rfl
    (low_le S L j τ b)
  intro r _
  simpa only [zero_div, add_zero] using
    sub_le_iff_le_add'.mp (le_max_left (ramp H j.2 - S.top) 0)

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperHarvest.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

theorem out (x : A) (k : Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J k τ).focus S.P.angle.all 0)
      (fun n w => S.P.out (packet s x τ) k (z n w)) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  let sig (i b n w) := signal S (x,i) τ b (z n w)
  have leaf (i : Fin q) (b : Bool) := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate Stage.mul
  apply World.hasResidue_pointwise_sum
  intro i _
  apply World.hasResidue_pointwise_sum
  intro j _
  split_ifs with he he'
  · have hh := J.supply τ 1 (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inl (tops_feed S.P.angle h he))
    simp only [one_mul] at hh
    exact hh
  · exact J.supply τ S.P.stage.δ (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inr ⟨hδ,tops_wrap S.P.angle he'⟩)
  · exact World.hasResidue_zero

theorem primed (j : A × Fin q) (τ : Gal(K/ℚ)) :
    W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (fun n w => S.X j (z n w) (.inl (s.slot τ))) := by
  have hp := (piece_stable J h j.2 τ).focus S.P.angle.mid_le
  unfold State.X State.primed
  apply World.hasResidue_pointwise_sum
  intro x _
  exact (out S J h hδ ht x j.2 τ).smul hp (S.B j.1 x)

def endpoint (s : Input K) (y : Fin 2) : Letter s.m := .inl (.inr y)

variable {U t : ℝ}

omit [NeZero N] h hδ ht in

private theorem cipher_gap (j : A × Fin q) (y : Fin 2)
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N
        (fun n w => S.resp (.pure s U t) j (z n w) i))
    (k : XCoord s.m) :
    W.HasTapMod S.P.angle.cut H N (fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y)) := by
  have ck := reserve (.inl (.inl k)) (by simp [endpoint])
  simp only [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  have rest : W.HasTapMod S.P.angle.cut H N (fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X j (z n w) (.inr l)) := by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve (.inl (.inr l)) (by simpa [endpoint] using Finset.mem_erase.mp hl |>.1)
    simp only [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    exact rl.mul_left (s.L k l)
  refine (ck.add rest).congr (.of_forall fun n => funext fun w => ?_)
  simp only [Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), ← sub_sub, sub_add_cancel]

theorem harvest (j : A × Fin q) {y : Fin 2} (hv : Aux s v y) {d : ℝ}
    (floor : W.HasTapMod S.P.angle.cut d 0
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)))
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N (fun n w => S.resp (.pure s U t) j (z n w) i)) :
    W.HasResidue ((crop J j.2 d).focus S.P.angle.all 0)
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)) := by
  simp only [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  refine has_crop J _ floor fun τ => ?_
  refine has_piece_of_unit J h j.2 τ _ (hv.unit_slot τ) floor ?_
  let x (i : Coord s.m) (n w) := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (x (.inl (s.slot τ)) - s.L (s.slot τ) y • x (.inr y)) :=
    (cipher_gap S j y reserve (s.slot τ)).hasResidue dvd_rfl (piece_le J h _ _)
  have hp : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0) (x (.inl (s.slot τ))) :=
    primed S J h hδ ht j τ
  have hsub := hp.sub hx
  rw [sub_sub_cancel] at hsub
  exact hsub

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepTag.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open Cone ProbeCalculus

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData

open OAI.NumberTheory.Transcendence.Arith Sweep WindowPrice

variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

variable (r : L.SweepPack s.P.angle.cut (span g) (g.r 12000))

private def tags : s.Tags L.series where
  N := r.N
  probe j := r.jet (s.reb j).slot
  markers := (s.P.markers s.slots s.top).read L

private def slotEmb (hs : s.Valid g) : J ↪ Slot K :=
  ⟨fun j => (s.reb j).slot, hs.slot_injective⟩

private theorem joint (hs : s.Valid g) (a : A) :
    (s.atomTap (tile v) L.series ⊔ (tags r).single (tile v) (g.r 12000) a).cost =
      (s.atomTap (tile v) L.series).cost +
        Asymptotic.const L.U (s.P.angle.ω *
          ∑ j ∈ s.labels a, 2 * (s.band j).len * (g.r 12000 - s.base)) := by
  let b := (s.labels a).map (slotEmb hs)
  have hle : ∀ i ∈ b, i.band ≤ span g := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact hs.slot_le j
  have hd : (b : Set (Slot K)).Pairwise (fun i j => i.σ = j.σ →
      Disjoint (i.band : Set ℝ) (j.band : Set ℝ)) := by
    intro i hi j hj hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hj
    exact hs.slot_disjoint (fun hij => hne (congrArg _ hij))
  have h := r.joint (s := b) (h := s.base) (tile v).play (ModO.modO_rep _) hle hd hs.base_nonneg hs.base.2
  dsimp only [b] at h
  rw [Finset.sup_map, Finset.sum_map] at h
  have e : s.P.angle.ω * (∑ j ∈ s.labels a, 2 * (s.band j).len * (g.r 12000 - s.base)) =
      s.P.angle.cut.J.mass * 2 * (∑ j ∈ s.labels a, ((slotEmb hs) j).band.len) * (g.r 12000 - s.base) := by
    rw [Angle.cut_J, Angle.mass_mid, ← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_assoc]
    rfl
  rw [e]
  exact h

private theorem tags_valid (hs : s.Valid g)
    (hm : ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost)) :
    (tags r).Valid (tile v) (g.r 12000) where
  markers := hm
  supply {W x} hx {a j} ha {d} hd i := by
    have hread := (s.P.sees_markers).mp hx
    have hmem : (s.reb j).slot ∈ s.slots a := by
      rw [hs.slots_eq]
      exact Multiset.mem_sum.mpr ⟨j, ha, by simp⟩
    have hfeed := s.P.feeds_out x a
      (show 4 * d ≤ s.top from le_trans (by gcongr; exact hd.2) hs.spacious)
      (hread.2 a _ hmem) i
    exact r.supply _ hfeed (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  joint := joint r hs
  ceil j _ hd := r.ceil _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  stable j _ hd a := r.stable _ a (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2
  defect j d hd := by
    refine (r.defect _ (hs.slot_le j) (hs.base_nonneg.trans hd.1) hd.2 le_rfl).le.trans ?_
    simp [band, Angle.cut_J, Angle.mass_mid, mul_assoc]

private theorem marker_bound [L.WindowLaws] (hs : s.Valid g) :
    ((s.P.markers s.slots s.top).read L).Bound (s.basal L.series)
      (Asymptotic.const L.U s.markerCost) := by
  refine Read.UB.bound (Read.UB.mono ?_ le_rfl (s.P.read_markers_le_tap L s.slots))
  simp only [hs.markers_eq, Test.read_sum, markerCost, Finset.mul_sum,
    map_sum, ← mul_assoc]
  exact Read.ub_finset_sup fun _ _ =>
    Read.ub_finset_sup fun _ _ => s.P.read_marker_ub L _ _ hs.base_le_top

theorem tagEstimate (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (g : Rate) : TagEstimate K g := by
  intro q A J _ _ _ s hs v hp hu κ hk L
  obtain ⟨r⟩ := JetAPI.sweep L hk hu s.P.angle.cut (span g) (span_simple hp)
    (g.r 12000) (g.r_pos _)
  exact ⟨tags r, tags_valid r hs (marker_bound hs), rfl⟩

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/PolarProof.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open ProbeCalculus Cone WindowPrice Spectral PolarAux
open Real Module OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

lemma aggregate {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J : Type} [Fintype J] {P Q R : J → Read L (fun _ => A)} {f : J → ℝ}
    (h : ∀ j, ∃ S, Read.Interp (1 / 2) (P j) (Q j) S ∧
      (R j).UB S (Asymptotic.const u (f j)))
    (B : Read L (fun _ => A)) :
    (B ⊔ Finset.univ.sup R).cost ≤
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup P).cost +
      (1 / 2 : ℝ) • (B ⊔ Finset.univ.sup Q).cost +
      Asymptotic.const u (∑ j, f j) := by
  choose S hI hU using h
  rw [map_sum]
  refine ((Read.ub_finset_sup fun j _ => hU j).sup_left B).cost.trans ?_
  apply add_le_add _ le_rfl
  have hm := ((Read.interp_refl _ B).sup (Read.interp_finset_sup (d := Finset.univ)
    fun j _ => hI j)).cost (by constructor <;> norm_num)
  rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hm

lemma normalize {x y z p q d b : ℝ} (hd : 0 < d)
    (h : x ≤ (1 / 2) * y + (1 / 2) * z + (d * p - (d * q + d * b) / 2)) :
    2 * (x / d - p) + b ≤ (y / d - q) + z / d := by
  field_simp
  linarith

lemma polar_lab (s : Input K) (L : ScaledModel v κ) [L.WindowLaws] :
    Polar s L.testPrice := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  let r (j : A × Fin q) : Row s S.P.env := {
    c := S.P.angle.cut
    sig := S.primed j
    typed := S.P.typed _
    d := S.d j.1
    U, t, T, m, M, H, ht, hU, hM, hm
    hH := hH j.1
  }
  have path (a) : (S.taps a).read L = Finset.univ.sup fun j => (r j).path a := by
    simp only [S.taps_eq, Test.read_sum, State.ask, Test.read_tap]
    rfl
  have endpt (a) (n) : (S.oldMarks + S.taps a + S.reserve a n H).read L =
      S.oldMarks.read L ⊔ Finset.univ.sup fun j => (r j).endpt a n := by
    simp only [Test.read_add, path, S.reserve_eq, Test.read_sum, State.ask, Test.read_tap]
    rw [sup_assoc, ← Finset.sup_sup]
    rfl
  have price (a) (n) : S.denom * S.resCost a n H = ∑ j, (r j).price a n := by
    simp only [S.denom_mul_resCost, Row.price, r, Angle.cut_J, Angle.mass_mid]
  unfold State.resNet State.cost
  refine normalize (S.denom_pos (NeZero.pos _)) ?_
  rw [price, price, ← S.sum_j_const, ← Finset.sum_add_distrib, Finset.sum_div,
    ← Finset.sum_sub_distrib, ← S.P.angle.mass_mid]
  apply (Asymptotic.const_le (u := L.U)).mp
  rw [map_add, map_add, Asymptotic.const_mul, Asymptotic.const_mul,
    L.const_testPrice, L.const_testPrice, L.const_testPrice, endpt, endpt, Test.read_add, path]
  exact aggregate (fun j => (r j).polar) _

theorem polar [Profiles] (s : Input K) (P : PriceSystem K) :
    Polar s P.C := by
  intro q hq A _ _ S U t T m M H ht hU hH hM hm
  refine TestPrice.transferLE (PriceSystem.C_transfer P) (fun oracle => 2 * S.resNet oracle Act.idle M H + (U - t) * 2 * ↑(finrank ℚ K) * log ↑T.N) (fun oracle => S.resNet oracle (Act.pure s U t) m H + S.cost oracle (S.oldMarks + S.taps (Act.neg s U t T))) (TestPrice.Aff.add (id (TestPrice.Aff.const_mul 2 (id (TestPrice.Aff.sub (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps Act.idle + S.reserve Act.idle M H))) S.denom)) (id (TestPrice.Aff.const (S.resCost Act.idle M H))))))) (id (TestPrice.Aff.const ((U - t) * 2 * ↑(finrank ℚ K) * log ↑T.N)))) (TestPrice.Aff.add (id (TestPrice.Aff.sub (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps (Act.pure s U t) + S.reserve (Act.pure s U t) m H))) S.denom)) (id (TestPrice.Aff.const (S.resCost (Act.pure s U t) m H))))) (id (TestPrice.Aff.div_const (id (TestPrice.Aff.cost (S.oldMarks + S.taps (Act.neg s U t T)))) S.denom))) ?_
  intro L
  exact polar_lab s L S U t T m M H ht hU hH hM hm

end OAI.NumberTheory.Beal.Calibration

end
end

/- OAI/NumberTheory/Beal/Calibration/TaperReserve.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

private theorem read_ask {m : ℕ} {f : S.P.Assign → 𝓞 K} :
    (S.ask f H m).read L = Read.tapMod S.P.angle.cut H m f := by
  rw [State.ask, Test.read_tap]
  rfl

variable {y : Fin 2} {U t : ℝ}
include J

theorem reserve_ub [IsGalois ℚ K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      (Asymptotic.const L.U (S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)) := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  refine collect fun j => ?_
  let f (i) (z) := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft (i) : S.P.env.Typed c.I (f i) := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free (i) : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H := by
    refine le_sup_of_le_left (Read.le_iff.mpr fun W z hz => ?_)
    exact World.sees_tapMod_of (ft i) hz.assigns
      (((State.sees_taps.mp hz).2 j i).dvd (dvd_zero _))
  have dh (i) : d i ≤ H := (hd _ _).2
  let k := endpoint s y
  refine last_rebate k ?_ ?_
  · intro i
    rw [read_ask, cm, ← mul_assoc]
    exact (Read.tapMod_grow (ft i) (dh i) (NeZero.ne N)).mono le_rfl (free i)
  intro R hR hothers
  let Q := crop J j.2 (d k)
  have qfree : (Q.focus c.I 0).read (fun _ z => modO N (f k z)) ≤ R := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_read (by exact .of_forall fun _ => (ft k).post (modO N))]
    refine ⟨hz.assigns, ?_⟩
    obtain ⟨ht,hr⟩ := World.sees_sup.mp (hz.mono hR)
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 j k)
      (fun i hi => (State.sees_ask.mp (hz.mono (hothers i hi))).2)
  rw [read_ask, map_sub]
  refine ((Read.tapMod_upgrade_probe (Q := Q) (ft k) (dh k) (NeZero.ne N) dvd_rfl
    (crop_ge J _ _) (crop_le J h _ (dh k))).mono le_rfl
      (sup_le ((free k).trans hR) qfree)).weaken (sub_le_sub ?_ ?_)
  · rw [cm, mul_assoc]
  · exact rebate_le J h _ (hd j.1 k).1

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Sweep.lean -/
section
section

namespace OAI.NumberTheory.Beal.Calibration
open Filter

theorem sweepUpper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (S : WindowPrice.PriceSystem K) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost :=
  SweepData.sweepUpper_of_estimates S
    (SweepData.noiseEstimate K (ProbeCalculus.SectorTap.sweep_entropy K))
    (.of_forall (SweepData.tagEstimate K))

end OAI.NumberTheory.Beal.Calibration

end
end

/- OAI/NumberTheory/Beal/Calibration/TaperThermal.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.band (Module.finrank ℚ K) H S.top q

variable [Nonempty A]

private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank ℚ K) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank ℚ K) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := Module.finrank ℚ K
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp only [waste, State.band, Band.len_scale, e, Finset.expect_const Finset.univ_nonempty]
    rw [neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  · rw [State.band, Band.hi_scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination total S h hq hm t

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Taper.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.PriceSystem K)

namespace Taper

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

private theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  let W := O.W v (H * S.κ)
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  let M := S.marks + S.taps a
  have hR : R.Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  have hM : M.Pure := (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps a).pure⟩
  have hf : R.fee = S.oldMarks.fee := by
    simp only [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero]
  have hw : W.cost R ≤ W.cost M + S.denom * (S.resCost a N H - gain S H t) := by
    unfold W
    refine TestPrice.transferLE (O.W_transfer v hk) (fun oracle => oracle.cost R) (fun oracle => oracle.cost M + S.denom * (S.resCost a N H - gain S H t)) (TestPrice.Aff.cost R) (TestPrice.Aff.add (id (TestPrice.Aff.cost M)) (id (TestPrice.Aff.const (S.denom * (S.resCost a N H - gain S H t))))) ?_
    intro L
    exact thermal S L h hq hm hv hδ hN hd
  have hp := O.pf_single v hk hR
  rw [hf] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc (H / _), div_mul_cancel₀ _ p.ne']
  linear_combination hp + hw + O.dom v hk hM

end Taper

open Taper

theorem taper (s : Input K) : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := exists_aux s
  refine ⟨v.resPrime.val, v.resPrime.property.ne_zero, ?_⟩
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (Module.finrank ℚ K), Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero (D^2) := ⟨pow_ne_zero _ hD⟩
  have hpδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (x : A) (i) : S.d x + a.h i ∈ Set.Icc 0 H := by
    have hi : a.h i ∈ Set.Icc 0 (g.r 12000) := by
      rcases i with (i|i)|i
      · exact ⟨ht.trans htU, hU⟩
      · exact ⟨ht, htU.trans hU⟩
      · exact ⟨le_rfl,(g.r_pos _).le⟩
    constructor
    · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) hi.2))) (Eq.refl true)
    · exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (hr.d_bounds x).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (hr.d_bounds x).2)) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) hi.1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) hi.2))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Eq.refl true)
  have err : waste S.P.angle s.band (Module.finrank ℚ K) H S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000) := by
    unfold waste
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Module.finrank ℚ K)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Module.finrank ℚ K) (g.n 1) he))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hlen) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 10000000) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (g.n 10000000) q hr.q_lo))) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.sq (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.top (g.r 200000) hr.top)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.ofNat 200000) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.top (g.r 200000) hr.top)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true))))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true))))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.div (Rate.Ladder.Fits.home g (Int.ofNat 500000) (Eq.refl true)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hw)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (hold S hr hε)))) (Rate.Ladder.Fits.home g (Int.negSucc 9999) (Eq.refl true)) (Eq.refl true)
  have est := cold O S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hpδ
    (pow_dvd_pow_of_dvd hp 2) hd
  dsimp only [gain] at est
  linear_combination est + err

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Calibrate.lean -/
section
namespace OAI.NumberTheory.Beal.Calibration

theorem calibrate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    (s : Spectral.Input K) (P : WindowPrice.PriceSystem K) : Calibrated s P.C := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (sweepUpper K P) (movesAPI s) (polar s P) (taper P s)

end OAI.NumberTheory.Beal.Calibration

end
