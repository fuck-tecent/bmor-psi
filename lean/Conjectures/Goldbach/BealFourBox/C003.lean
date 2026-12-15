import Mathlib
import Conjectures.Goldbach.BealFourBox.B006
import Conjectures.Goldbach.BealFourBox.B013
import Conjectures.Goldbach.BealFourBox.C001
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Calibration.SweepSetup
section
section
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
variable (s : SweepData K q A J)
def labels [DecidableEq A] [Fintype J] (a : A) : Finset J :=
  Finset.univ.filter (fun j => a ∈ (s.reb j).active)
section
variable [DecidableEq A] [Fintype J]
theorem mem_labels {a : A} {j : J} :
    j ∈ s.labels a ↔ a ∈ (s.reb j).active := by simp [labels]
end
def depth (a : A) : ℝ := max s.base (s.h a)
def level (a : A) (j : J) : ℝ := max s.base ((s.reb j).f a)
def vol (a : A) : ℝ := ∑ σ, s.len σ a
def band (j : J) : Band := (s.reb j).slot.band
theorem base_le_depth (a : A) : s.base ≤ s.depth a := le_max_left ..
theorem base_le_level (a : A) (j : J) : s.base ≤ s.level a j := le_max_left ..
variable [Fintype A]
def leafCost : ℝ :=
  2 * s.base * s.P.angle.ω * ∑ a, log (Fintype.card (s.P.leaf a).α)
def entropy (c e : ℝ) : ℝ :=
  q * (s.P.angle.ω * ∑ a, (s.depth a - s.base) * (s.vol a + c)) +
  q * Fintype.card A * e
variable [DecidableEq A] [Fintype J]
def markerCost : ℝ :=
  2 * q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a,
    (s.P.angle.leaf (s.band j)).len * (s.top - s.base)
def reward (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)
def padding (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)
namespace Valid
variable {g : Rate} {s : SweepData K q A J} (hs : s.Valid g)
include hs
theorem base_nonneg : 0 ≤ s.base := hs.base.1
theorem depth_le (a : A) : s.depth a ≤ g.r 12000 :=
  max_le hs.base.2 (hs.depth a)
theorem slots_eq (a : A) :
    s.slots a = ∑ j ∈ s.labels a, {(s.reb j).slot} := by
  rw [hs.slots, labels, Finset.sum_filter]
theorem markers_eq (t : ℝ) :
    s.P.markers s.slots t = ∑ a, ∑ j ∈ s.labels a, s.P.marker a (s.reb j).slot t := by
  unfold Packet.markers
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs.slots_eq]
  classical
  induction s.labels a using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih => simp [Finset.sum_insert hj, ih]
theorem level_le_depth (a b : A) (j : J) (ha : j ∈ s.labels a)
    (hne : (s.reb j).F a b ≠ 0) : s.level a j ≤ s.depth b :=
  max_le_max_left _ ((hs.rebate j).tri a ((s.mem_labels).mp ha) b hne)
theorem level_le (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ≤ g.r 12000 := by
  have h := (hs.rebate j).inv
  rw [mul_eq_one_comm, ← (hs.rebate j).factor, mul_assoc] at h
  have hex : ∃ b, (s.reb j).F a b ≠ 0 := by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr h a a
  obtain ⟨b, hb⟩ := hex
  exact (hs.level_le_depth a b j ha hb).trans (hs.depth_le b)
end Valid
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end

-- OAI.NumberTheory.Beal.Calibration.SweepProtocol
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
instance instNoiseFinite (t : Noise K) : Finite t.α := t.fin
instance instNoiseNonempty (t : Noise K) : Nonempty t.α := t.ne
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
instance instTagsNe {s : SweepData K q A J} {L : Series u} (a : s.Tags L) : NeZero a.N := a.ne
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

-- OAI.NumberTheory.Beal.Calibration.SweepPrime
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
    _ ≤ g.r 1 * g.r 70000 := by
      exact mul_le_mul_of_nonneg_right ((by norm_num : (6 : ℝ) ≤ 10^30).trans g.big.le)
        (g.r_pos _).le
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

-- OAI.NumberTheory.Beal.Calibration.SweepInstantiate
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
      exact mul_le_mul_of_nonneg_right ((by norm_num : (4 : ℝ) ≤ 10^30).trans g.big.le)
        (g.r_pos _).le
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

-- OAI.NumberTheory.Beal.Calibration.SweepDither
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

-- OAI.NumberTheory.Beal.Calibration.SweepBookkeeping
section
section
noncomputable section
open NumberField Real Module Matrix
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice
variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}
namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}
private def leafTerm (s : SweepData K q A J) (a : A) : ℝ :=
  s.base * s.vol a
private def bandTerm (s : SweepData K q A J) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (s.top - (s.reb j).f a)
private def markerTerm (s : SweepData K q A J) (a : A) : ℝ :=
  2 * ∑ j ∈ s.labels a, (s.P.angle.leaf (s.band j)).len * (s.top - s.base)
private def padTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)
private def rewardTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)
private theorem pred_split :
    s.pred = (𝔼 a, s.h a * s.vol a) + 𝔼 a, s.bandTerm a := by
  rw [pred, ← Finset.expect_add_distrib]
  simp only [vol, bandTerm, band, labels, Finset.sum_filter]
private theorem leafCost_eq (hs : s.Valid g) :
    s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a := by
  unfold leafCost leafTerm vol
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Embeddings.card]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have he : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  simp only [← Finset.mul_sum, Leaf.width, ← Finset.sum_div]
  field_simp
omit [Fintype A] in
private theorem band_bound
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    (H : ℝ) (a : A) :
    s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
      s.bandTerm a + Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) := by
  unfold markerTerm padTerm rewardTerm bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (s.labels a).card_le_univ)
    (mul_nonneg (mul_nonneg (by norm_num) s.P.angle.pos.le) (sub_nonneg.mpr ht))))
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw := mul_le_mul_of_nonneg_right (hL (s.band j)) (sub_nonneg.mpr ht)
  have hf := mul_le_mul_of_nonneg_left
    (show (s.reb j).f a ≤ s.level a j from le_max_right ..) (s.band j).len_pos.le
  linear_combination 2 * hw + 2 * hf
private theorem vol_bound (hs : s.Valid g) (a : A) :
    s.vol a ≤ finrank ℚ K * g.r 600000 := by
  unfold vol
  refine (Finset.sum_le_sum fun σ _ => (hs.len σ a).2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, le_refl]
omit [Fintype A] [DecidableEq A] [Fintype J] in
private theorem depth_id (s : SweepData K q A J) (a : A) :
    s.depth a = s.h a + max (s.base - s.h a) 0 := by
  unfold depth
  rw [add_max, add_sub_cancel, add_zero]
private theorem leaf_bound (hs : s.Valid g) (a : A) (c : ℝ) :
    s.leafTerm a + (s.depth a - s.base) * (s.vol a + c) ≤
      (s.h a * s.vol a + max (s.base - s.h a) 0 * (finrank ℚ K * g.r 600000)) +
        (s.depth a - s.base) * c := by
  have h := mul_le_mul_of_nonneg_left (vol_bound hs a) (le_max_right (s.base - s.h a) 0)
  rw [leafTerm, depth_id]
  linear_combination h
variable [Nonempty A]
private theorem depth_mean (hs : s.Valid g) :
    (𝔼 a, (s.depth a - s.base)) ≤ g.r 6000 + g.r (-9_000_000) := by
  simp only [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  linear_combination hs.mean + hs.tail
private theorem cost_norm (hs : s.Valid g) (H c e : ℝ) :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A) =
      ((𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c))) +
        (𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a))) +
      e / s.P.angle.ω := by
  rw [leafCost_eq hs]
  unfold markerCost markerTerm entropy padding padTerm reward rewardTerm
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have hω := s.P.angle.omega_pos
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q w n l m c p r : ℝ, 0 < q → 0 < w → 0 < n →
      (q*w*l + 2*q*w*m + (q*(w*c) + q*n*e) + q*w*p - q*w*r)/(q*w*n) =
        (l+c)/n + (2*m+p-r)/n + e/w from
    this _ _ _ _ _ _ _ _ hq hω (by positivity)
  intros
  field_simp
  ring
theorem dither_testPrice (hs : s.Valid g)
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost : ℝ} (hc : 0 ≤ c)
    (hd : cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e + s.padding H) :
    cost / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
        e / s.P.angle.ω) := by
  have hω := s.P.angle.omega_pos
  refine (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd) (by positivity)).trans ?_
  rw [cost_norm hs, pred_split]
  refine le_trans (add_le_add (add_le_add
    (Finset.expect_le_expect (fun a _ => leaf_bound hs a c))
    (Finset.expect_le_expect (fun a _ => band_bound ht hL H a))) le_rfl) ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hpos : 0 ≤ (finrank ℚ K : ℝ) * g.r 600000 :=
    mul_nonneg (Nat.cast_nonneg _) (g.r_pos _).le
  grw [hs.tail, depth_mean hs]
  exact le_of_eq (by abel)
end SweepData
end OAI.NumberTheory.Beal.Calibration
end
end
end
