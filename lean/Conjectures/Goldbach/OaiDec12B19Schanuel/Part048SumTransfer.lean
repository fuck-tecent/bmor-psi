import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part004Sums
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part090JetHeight
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part094ArithmeticBridge
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part097TransferChart
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part029Subfamily
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MarkedPoint
section

/-! # Marked points for meromorphic gates -/

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}

abbrev poles (L : Line k) := L.poles (algebraMap k ℂ)
abbrev Base (L : Line k) := U (poles L)

/-- Finite sheets marked by permutations. Think: a sheet gives
identification from a reference label set to the local one. -/
structure Point (A : Cover L) (Z : Type u) where
  base : Base L
  mark : A.Fiber (algebraMap k ℂ) base → Perm Z

variable {A : Cover L} {Z : Type u}
namespace Point

abbrev z (p : Point A Z) : ℂ := p.base
abbrev Sheets (p : Point A Z) := A.Fiber (algebraMap k ℂ) p.z

def shift (p : Point A Z) (e : Perm Z) : Point A Z :=
  ⟨p.base, fun x => e * p.mark x⟩

def moveTo (p : Point A Z) (w : Base L) : Point A Z :=
  ⟨w, fun x => p.mark ((A.monodromy (direct p.base w)).symm x)⟩

def move (p : Point A Z) (w : ℂ) : Point A Z :=
  p.moveTo (toU _ w)

variable (p : Point A Z)

lemma ext {p q : Point A Z} (hz : p.z = q.z)
    (h : ∀ (x : p.Sheets) (y : q.Sheets), x.val = y.val → p.mark x = q.mark y) : p = q := by
  rcases p with ⟨a,f⟩; rcases q with ⟨b,g⟩
  obtain rfl : a = b := Subtype.ext hz
  obtain rfl : f = g := funext fun x => h x x rfl
  rfl

@[simp] lemma shift_z (e : Perm Z) : (p.shift e).z = p.z := rfl

lemma shift_move (w : ℂ) (e : Perm Z) :
    (p.shift e).move w = (p.move w).shift e := rfl

lemma move_coe (w : Base L) : p.move w = p.moveTo w := by simp [move]

lemma move_z {w : ℂ} (hw : w ∈ Base L) : (p.move w).z = w := coe_toU hw

@[simp] lemma move_self : p.move p.z = p := by
  rw [move_coe p p.base]
  simp [moveTo]

private lemma mul {v w : Base L}
    (he : (direct p.base v).trans (direct v w) = direct p.base w) :
    (p.moveTo v).moveTo w = p.moveTo w := by
  have h : A.monodromy (direct p.base w) =
      (A.monodromy (direct p.base v)).trans (A.monodromy (direct v w)) := by
    rw [← he]
    exact Equiv.ext (A.monodromy_trans _ _)
  simp only [moveTo, h]
  rfl

lemma move_move {v w : ℂ} {s : Set ℂ}
    (hs : Convex ℝ s) (hU : s ⊆ Base L) (hp : p.z ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
    (p.move v).move w = p.move w :=
  p.mul (direct_trans hs hU hp (by rwa [coe_toU (hU hv)]) (by rwa [coe_toU (hU hw)]))

lemma eventually_move_move {w : ℂ} (h : segment ℝ p.z w ⊆ Base L) :
    ∀ᶠ t in 𝓝 w, (p.move w).move t = p.move t := by
  let y : Base L := ⟨w,h (right_mem_segment ..)⟩
  rw [p.move_coe y]
  exact ((tendsto_toU y).eventually
    (eventually_direct_trans (x := p.base) (y := y) h)).mono fun _ e => p.mul e
end Point

/-- Exhaustion by compact cores. -/
def Core (L : Line k) (H : ℝ) (z : ℂ) : Prop :=
  ‖z‖ ≤ Real.exp H ∧ ∀ x ∈ poles L, Real.exp (-H) ≤ dist z x

namespace Core
variable {H J : ℝ} {z w : ℂ}

lemma mono (h : Core L H z) (le : H ≤ J) : Core L J z :=
  ⟨h.1.trans (Real.exp_le_exp.mpr le),
    fun x hx => (Real.exp_le_exp.mpr (neg_le_neg le)).trans (h.2 x hx)⟩

lemma ball (h : Core L H z) : Metric.ball z (Real.exp (-H)) ⊆ Base L :=
  fun x hx bad => (h.2 x bad).not_gt (by rwa [Metric.mem_ball, dist_comm] at hx)

lemma mem (h : Core L H z) : z ∈ Base L := h.ball (Metric.mem_ball_self (Real.exp_pos _))

lemma near (h : Core L H z) (hH : 0 ≤ H) (hw : dist w z ≤ Real.exp (-(H+1))) :
    Core L (H+1) w := by
  have two : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  constructor
  · rw [Real.exp_add]
    have t : Real.exp (-(H+1)) ≤ Real.exp H := by gcongr; linarith
    nlinarith [h.1, show ‖w‖ ≤ dist w z + ‖z‖ by simpa using dist_triangle w z 0, Real.exp_pos H]
  · intro x hx
    have := h.2 x hx
    rw [show -H = -(H+1)+1 by ring, Real.exp_add] at this
    nlinarith [Real.exp_pos (-(H+1)), dist_triangle z w x, dist_comm w z]

lemma compact (L : Line k) (H : ℝ) : IsCompact {z | Core L H z} := by
  refine (isCompact_closedBall (0 : ℂ) (Real.exp H)).of_isClosed_subset ?_
    (fun z h => by simpa using h.1)
  simp only [Core, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

end Core
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Sectors
section

/-! # Rectangular sectors

K5 concentration tests general row systems with *variable wire counts* at
each site (avoiding the baseline synchronization of §K5.1). For the bridge
one needs room control at the **joint** dimension scale.

Certificate: a site-product density, with mass ≥ 1/d on the supported port
indices. This file gives the power trick used to turn such a room certificate
into rectangular regions (sector projectors) of small enough dimension.

Sectors can record all local histogram data at once. They depend only on
the layout, not the certificate or score. See also the global word type
calculation of `OAI.NumberTheory.Transcendence.Tensor.Price.Sums`, which we use here to count.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Classical

variable {S X : Type} (L : Layout S X) (n : ℕ)

def Room [Fintype X] (d : ℝ) (u : X → Prop) : Prop :=
  ∃ p : X → ℝ, L.Pure p ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    ∀ x, u x → 1 ≤ d * p x

def relation : Setoid (Fin n → X) where
  r x y := ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i))
  iseqv := by
    constructor
    · exact fun x a => ⟨.refl _, fun _ => L.refl _ _⟩
    · intro x y h a
      obtain ⟨σ, hσ⟩ := h a
      exact ⟨σ.symm, fun i => L.symm (by simpa using hσ (σ.symm i))⟩
    · intro x y z h k a
      obtain ⟨σ, hσ⟩ := h a
      obtain ⟨τ, hτ⟩ := k a
      exact ⟨σ.trans τ, fun i => L.trans (hσ i) (hτ _)⟩

/-- Histograms at each site. -/
def Sector := Quotient (relation L n)

instance [Finite X] : Fintype (Sector L n) :=
  letI : Finite (Sector L n) := by unfold Sector; infer_instance
  .ofFinite _

instance [Nonempty X] : Nonempty (Sector L n) := by
  unfold Sector
  exact ⟨Quotient.mk _ (fun _ => Classical.arbitrary _)⟩

variable {n}

def sector (x : Fin n → X) : Sector L n := Quotient.mk _ x

theorem sector_eq_iff {x y : Fin n → X} : sector L x = sector L y ↔
    ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i)) :=
  ⟨Quotient.exact, @Quotient.sound _ (relation L n) x y⟩

variable {L}

def Sector.rep (s : Sector L n) : Fin n → X := Quotient.out s

@[simp] theorem Sector.sector_rep (s : Sector L n) : sector L s.rep = s :=
  Quotient.out_eq s

variable (L n) in
theorem card_sector [Fintype X] :
    Fintype.card (Sector L n) ≤ (n+1) ^ Fintype.card X := by
  rw [← Fintype.card_fin (n+1), ← Fintype.card_fun]
  apply Fintype.card_le_of_injective (fun s => wordType s.rep)
  intro s t h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  rw [← s.sector_rep, ← t.sector_rep]
  exact (sector_eq_iff L).mpr (fun _ => ⟨σ, fun i => by rw [hσ]; exact L.refl ..⟩)

theorem sector_tpow_eq {x y : Fin n → X} {K : Type} [CommMonoid K]
    {p : X → K} (hp : L.Pure p) (h : sector L x = sector L y) :
    tpow p n x = tpow p n y := by
  obtain ⟨s,c,f,hf,hp⟩ := hp
  simp only [tpow_apply, hp, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i a => f a (x i)), Finset.prod_comm (f := fun i a => f a (y i))]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp h a
  apply Fintype.prod_equiv σ
  exact fun i => hf a _ _ (hσ i)

theorem sector_score_eq {x y : Fin n → X} {K : Type} [AddCommMonoid K]
    {score : X → K} {a : S} (hp : L.At a score) (h : sector L x = sector L y) :
    ∑ i, score (x i) = ∑ i, score (y i) := by
  obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp h a
  apply Fintype.sum_equiv σ
  exact fun i => hp _ _ (hσ i)

namespace Sector

variable (s : Sector L n)

/-- Port indices in the sector. -/
abbrev Seat := {x // sector L x = s}

instance : Nonempty s.Seat := ⟨⟨_, s.sector_rep⟩⟩

/-- Sector layout restricted to its rectangle. -/
def net : Layout S s.Seat where
  rel a x y := (L.pow n).rel a x.val y.val
  equivalence a := ((L.pow n).equivalence a).comap _
  separate h := Subtype.ext ((L.pow n).separate h)
  glue x f := by
    obtain ⟨y,hy⟩ := (L.pow n).glue x.val (fun a => (f a).val)
    refine ⟨⟨y, ?_⟩, hy⟩
    apply Eq.trans _ x.property
    rw [sector_eq_iff]
    intro a
    obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp ((f a).property.trans x.property.symm) a
    exact ⟨σ, fun i => L.trans (hy a i) (hσ i)⟩

theorem local_val : s.net.Local (L.pow n) Subtype.val := fun _ _ _ => id

theorem pure_mask [Finite X] (K : Type) [CommSemiring K] [DecidableEq (Sector L n)] :
    (L.pow n).Pure (fun x => if sector L x = s then (1 : K) else 0) := by
  let := Fintype.ofFinite s.Seat
  let G := L.pow n
  have h := (Layout.pure_eq (K := K) (G.local_fst s.net)
    (s.local_val.comp (G.local_snd s.net))).contract
  refine h.congr fun x => ?_
  dsimp only [Function.comp]
  split_ifs with hx
  · rw [Fintype.sum_eq_single (⟨x,hx⟩ : s.Seat)]
    · exact ite_eq_left rfl
    · intro y hy
      exact ite_eq_right fun e => hy (Subtype.ext e.symm)
  · exact Finset.sum_eq_zero fun y _ =>
      ite_eq_right fun (e : x = y.val) => hx ((congrArg (sector L) e).trans y.property)

end Sector

/-- A sector meeting the allowed columns admits dimension control. This is
a site-local version of the Kraft/type class calculation of
`OAI.NumberTheory.Transcendence.Tensor.Price.Sums`. -/
theorem Room.card_seat [Fintype X] {d : ℝ} {u : X → Prop}
    (h : Room L d u) (hd : 0 ≤ d) {s : Sector L n} (y : s.Seat)
    (hy : ∀ i, u (y.val i)) :
    (Nat.card s.Seat : ℝ) ≤ d ^ n := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  have nn (x : Fin n → X) : 0 ≤ d ^ n * tpow p n x :=
    mul_nonneg (pow_nonneg hd _) (Finset.prod_nonneg fun _ _ => h0 _)
  calc
    _ = ∑ _ : s.Seat, (1:ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ x : s.Seat, d ^ n * tpow p n x.val := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [sector_tpow_eq hp (x.property.trans y.property.symm)]
      simpa [Finset.prod_mul_distrib, tpow_apply] using
        Finset.one_le_prod₀ (s := Finset.univ) (fun i _ => hm (y.val i) (hy i))
    _ ≤ ∑ x : Fin n → X, d ^ n * tpow p n x := by
      let f x := d ^ n * tpow p n x
      simpa [f] using (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
        (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype
          (fun x => sector L x = s))))
        (fun x _ _ => nn x))
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold tpow tpi
      rw [← Fintype.prod_sum (fun _ : Fin n => p)]
      simp [h1]

namespace Room

variable {Y : Type} [Fintype X] [Fintype Y] {M : Layout S Y} {u : X → Prop} {d : ℝ}

theorem mono {v : X → Prop} {e : ℝ} (h : Room L d u)
    (he : d ≤ e) (hv : ∀ x, v x → u x) : Room L e v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  exact ⟨p,hp,h0,h1, fun x hx => (hm x (hv x hx)).trans
    (mul_le_mul_of_nonneg_right he (h0 _))⟩

theorem full [Nonempty X] (L : Layout S X) (u : X → Prop) :
    Room L (Fintype.card X) u := by
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨_, L.pure_const (Fintype.card X : ℝ)⁻¹,
    fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), by simp [this], fun _ _ =>
      (mul_inv_cancel₀ this).ge⟩

private theorem via {w : Y → Prop} (p : X → ℝ) (hp : L.Pure p) (h0 : ∀ x, 0 ≤ p x)
    (h1 : (∑ x, p x) = 1) {f : X → Y} (hf : L.Local M f)
    (hm : ∀ y, w y → 1 ≤ d * ∑ x, if f x = y then p x else 0) :
    Room M d w := by
  refine ⟨fun y => ∑ x, if f x = y then p x else 0, ?_, ?_, ?_, hm⟩
  · have r := Layout.res_kernel p (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    exact (hp.res r).congr fun y => by simp
  · exact fun y => Finset.sum_nonneg fun _ _ => ite_nonneg (h0 _) le_rfl
  · rw [Finset.sum_comm]
    simpa using h1

theorem push {v : Y → Prop} {f : X → Y} (h : Room L d u) (hd : 0 ≤ d)
    (hf : L.Local M f)
    (hv : ∀ y, v y → ∃ x, u x ∧ f x = y) : Room M d v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  apply via p hp h0 h1 hf
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hv y hy
  apply (hm x hx).trans
  refine mul_le_mul_of_nonneg_left ?_ hd
  exact le_trans (ite_eq_left hxy).ge
    (Finset.single_le_sum (f := fun x => if f x = y then p x else 0)
      (fun _ _ => ite_nonneg (h0 _) le_rfl) (Finset.mem_univ x))

/-- Merge two certificates at cost two per site.

Sample both port indices independently, then at each site choose by a private
coin between them, to produce an output port index. Each marginal is dominated
up to this cost (by choosing all the coins one way). The output law is pure
because the samplings and the selector are site-wise independent. -/
theorem merge (A : Finset S) (hA : L.supp ⊆ A) (hd : 0 ≤ d)
    {v : X → Prop} (hu : Room L d u) (hv : Room L d v) :
    Room L (d * 2 ^ A.card) (fun x => u x ∨ v x) := by
  let U := (A → Bool)
  let coin : Layout S U := Layout.shared (fun a : ↥A => a.val) Bool
  let input := coin.prod (L.prod L)
  obtain ⟨choose,hchoose⟩ := Classical.axiomOfChoice fun r : U × X × X =>
    L.glue r.2.1 (fun a => if hm : a ∈ A then
      if r.1 ⟨a, hm⟩ then r.2.1 else r.2.2 else r.2.1)
  have hl : input.Local L choose := by
    intro a r s hrs
    apply L.trans (hchoose r a)
    refine L.trans ?_ (L.symm (hchoose s a))
    split
    · rw [hrs.1 ⟨a, ‹_›⟩ rfl]
      split
      · exact hrs.2.1
      exact hrs.2.2
    exact hrs.2.1
  have const (x y : X) (b : Bool) :
      choose ((fun _ => b), x,y) = if b then x else y := by
    apply L.separate
    intro a
    by_cases hm : a ∈ A
    · simpa [hm] using hchoose ((fun _ => b),x,y) a
    exact L.rel_of_notMem (fun ha => hm (hA ha)) _ _
  obtain ⟨p,hp,hp0,hp1,hpm⟩ := hu
  obtain ⟨q,hq,hq0,hq1,hqm⟩ := hv
  have nne : 0 < (2:ℝ)^A.card := pow_pos (by norm_num) _
  have mass (x y : X) : 0 ≤ ((2:ℝ)^A.card)⁻¹ * (p x * q y) :=
    mul_nonneg (inv_nonneg.mpr nne.le) (mul_nonneg (hp0 _) (hq0 _))
  apply via _ ((coin.pure_const (((2:ℝ)^A.card)⁻¹)).tmul (hp.tmul hq))
    (fun _ => mass _ _) _ hl
  · intro z hz
    simp only [Fintype.sum_prod_type, tmul_apply]
    obtain ⟨b,hb⟩ : ∃ b : Bool, if b then u z else v z := by
      cases hz with
      | inl h => exact ⟨true, h⟩
      | inr h => exact ⟨false, h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ite_nonneg (mass _ _) le_rfl) (Finset.mem_univ (fun _ => b)))
      (mul_nonneg hd nne.le))
    simp_rw [const]
    cases b
    · simpa [← Finset.mul_sum, ← Finset.sum_mul, hp1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hqm z (by simpa using hb)
    · rw [Finset.sum_comm]
      simpa [← Finset.mul_sum, ← Finset.sum_mul, hq1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hpm z (by simpa using hb)
  · simp [Fintype.sum_prod_type, U, ← Finset.mul_sum, hq1, hp1, nne.ne']

end Room

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Scales
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Places
open scoped Topology

structure Plan where
  U : Ultrafilter ℕ
  k : ℕ → ℕ
  k_large (n) : 2 ≤ k n
  k_grows : Tendsto k U atTop
  η : ℝ
  margin : η ∈ Set.Ioo (0 : ℝ) 1
  μ : ℕ → Law
  P : Type
  [finiteP : Finite P]
  packet : ℕ → P → Set Arch
  mass (n s) : (k n : ℝ) ^ (η-1) ≤ (μ n).mass (packet n s)

instance fieldsch19124p0 : OAI.schProjectionType (@Plan.finiteP) := @Plan.finiteP

/-- Classical labels will be converted to words on this number of sites. -/
abbrev sites (b : ℕ) : ℕ := 2^b

lemma sites_pos (b) : 0 < sites b := pow_pos (by decide) _

abbrev Site (b : ℕ) := Fin (sites b)

def cloud : Ultrafilter ℕ := hyperfilter ℕ

lemma cloud_le : ↑cloud ≤ (atTop : Filter ℕ) := Nat.hyperfilter_le_atTop

lemma sites_grows : Tendsto sites cloud atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).mono_left cloud_le

namespace Plan

variable (p : Plan)

/-- `k` as a real. -/
def K (n : ℕ) : ℝ := p.k n

lemma two_le_K (n) : 2 ≤ p.K n := by unfold K; exact_mod_cast p.k_large n

lemma one_lt_K (n) : 1 < p.K n := one_lt_two.trans_le (p.two_le_K n)

lemma K_pos (n) : 0 < p.K n := zero_lt_one.trans (p.one_lt_K n)

lemma log_K_pos (n) : 0 < Real.log (p.K n) := Real.log_pos (p.one_lt_K n)

lemma K_grows : Tendsto p.K p.U atTop := tendsto_natCast_atTop_atTop.comp p.k_grows

def t (n b : ℕ) : ℝ := √(2 / (p.K n ^ 2 * Real.log (p.K n)) / sites b)

lemma t_pos (n b) : 0 < p.t n b :=
  Real.sqrt_pos.2 <| div_pos
    (div_pos zero_lt_two (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _)))
    (Nat.cast_pos.mpr (sites_pos _))

lemma t_sq_sites (n b) :
    p.t n b ^ 2 * sites b = 2 / (p.K n ^ 2 * Real.log (p.K n)) := by
  have s : (0 : ℝ) < sites b := Nat.cast_pos.mpr (sites_pos _)
  rw [t, Real.sq_sqrt, div_mul_cancel₀ _ s.ne']
  exact (div_pos (div_pos zero_lt_two
    (mul_pos (pow_pos (p.K_pos _) _) (p.log_K_pos _))) s).le

lemma t_small (n) : Tendsto (p.t n) cloud (𝓝 0) := by
  simpa only [Real.sqrt_zero] using!
    ((tendsto_const_nhds (x := 2 / (p.K n ^ 2 * Real.log (p.K n)))).div_atTop
      (tendsto_natCast_atTop_atTop.comp sites_grows)).sqrt

/-- Slack exponent, spending a small fixed fraction of the packet exponent. -/
def a : ℝ := p.η / 16

lemma a_pos : 0 < p.a := div_pos p.margin.1 (by norm_num)

lemma a_lt : p.a < 1 := by
  rw [a, div_lt_iff₀ (by norm_num : (0:ℝ) < 16), one_mul]
  exact p.margin.2.trans (by norm_num)

def h (n : ℕ) : ℝ := p.K n ^ p.a

lemma one_lt_h (n) : 1 < p.h n := Real.one_lt_rpow (p.one_lt_K _) p.a_pos

lemma h_pos (n) : 0 < p.h n := zero_lt_one.trans (p.one_lt_h n)

lemma h_grows : Tendsto p.h p.U atTop := (tendsto_rpow_atTop p.a_pos).comp p.K_grows

lemma h_pow (n) : p.h n ^ 16 = p.K n ^ p.η := by
  rw [h, ← Real.rpow_mul_natCast (p.K_pos _).le]
  rw [a, show p.η / 16 * (16:ℕ) = p.η by push_cast; ring]

lemma h_pow_lt (n) : p.h n ^ 16 < p.K n := by
  rw [h_pow]
  exact (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) p.margin.2).trans_eq
    (Real.rpow_one _)

lemma mass_h (n s) :
    p.h n ^ 16 / p.K n ≤ (p.μ n).mass (p.packet n s) := by
  have h : p.K n ^ (p.η - 1) ≤ (p.μ n).mass (p.packet n s) := p.mass n s
  simpa only [Real.rpow_sub (p.K_pos n), Real.rpow_one, h_pow] using h

end Plan

structure Waist (p : Plan) where
  β : ℝ
  lower : 1 - p.a < β
  upper : β < 1

namespace Waist

variable {p : Plan} (w : Waist p)

def S (n : ℕ) : ℝ := p.K n ^ w.β

lemma β_pos : 0 < w.β := (sub_pos.mpr p.a_lt).trans w.lower

lemma one_lt_S (n) : 1 < w.S n := Real.one_lt_rpow (p.one_lt_K _) w.β_pos

lemma S_pos (n) : 0 < w.S n := zero_lt_one.trans (w.one_lt_S n)

lemma S_grows : Tendsto w.S p.U atTop := (tendsto_rpow_atTop w.β_pos).comp p.K_grows

lemma S_lt (n) : w.S n < p.K n :=
  (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) w.upper).trans_eq (Real.rpow_one _)

lemma K_lt (n) : p.K n < w.S n * p.h n := by
  rw [S, Plan.h, ← Real.rpow_add (p.K_pos _)]
  exact (Real.rpow_one _).symm.trans_lt
    (Real.rpow_lt_rpow_of_exponent_lt (p.one_lt_K _) (sub_lt_iff_lt_add.mp w.lower))

lemma ratio_grows : Tendsto (fun n => p.K n / w.S n) p.U atTop := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr w.upper)).comp p.K_grows
  refine h.congr (fun n => ?_)
  rw [Function.comp_apply, Real.rpow_sub (p.K_pos _), Real.rpow_one, S]

end Waist

/-! ## Sampling circles

`false` = outer circle, `true` = inner circle.
The (typically k-dependent) log-scale is `S`. We use absolute coordinates
`Phase.z` and coordinates relative to the outer circle `Phase.shrink`.
-/

def outer (S : ℝ) : ℝ := Real.exp (-(4*S/5))

lemma outer_pos (S) : 0 < outer S := Real.exp_pos _

abbrev Phase := Bool × Circle

namespace Phase

def shrink (S : ℝ) (q : Phase) : ℂ :=
  if q.1 then (Real.exp (-(S/5)) : ℝ) * (q.2 : ℂ) else (q.2 : ℂ)

def z (S : ℝ) (q : Phase) : ℂ := outer S * shrink S q

lemma shrink_false (S) (x : Circle) : shrink S (false, x) = x := rfl
lemma shrink_true (S) (x : Circle) : shrink S (true, x) =
    Real.exp (-(S/5)) * (x : ℂ) := rfl

lemma z_false (S) (x : Circle) : z S (false, x) = outer S * (x : ℂ) := rfl
lemma z_true (S) (x : Circle) : z S (true, x) = Real.exp (-S) * (x : ℂ) := by
  rw [z, outer, shrink_true, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show -(4*S/5) + -(S/5) = -S by ring]

lemma continuous_shrink (S) : Continuous (shrink S) := by
  have h : Continuous (fun x : Circle => (x : ℂ)) := continuous_subtype_val
  rw [continuous_prod_of_discrete_left]
  rintro (_ | _)
  · exact h
  · exact continuous_const.mul h

lemma continuous_z (S) : Continuous (z S) :=
  continuous_const.mul (continuous_shrink S)

variable {S : ℝ}

lemma norm_shrink_le_one (h : 0 ≤ S) (q : Phase) : ‖shrink S q‖ ≤ 1 := by
  rcases q with ⟨_ | _, x⟩
  · rw [shrink_false, Circle.norm_coe]
  rw [shrink_true, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg h (by norm_num)))

lemma norm_z_le (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ outer S := by
  rw [z, norm_mul, Complex.norm_real, Real.norm_of_nonneg (outer_pos _).le]
  exact mul_le_of_le_one_right (outer_pos _).le (norm_shrink_le_one h q)

lemma norm_z_le_one (h : 0 ≤ S) (q : Phase) : ‖z S q‖ ≤ 1 :=
  (norm_z_le h q).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (mul_nonneg (by norm_num) h) (by norm_num))))

lemma le_norm_z (h : 0 ≤ S) (q : Phase) : Real.exp (-S) ≤ ‖z S q‖ := by
  rcases q with ⟨_ | _, x⟩
  · rw [z_false, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (outer_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [z_true, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

end Phase

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Presentation
open scoped Topology

/-- A prescription of wires. `X n` is the cloud register. -/
abbrev Rack := ℕ → Reg ℕ

abbrev Rack.prod (X Y : Rack) : Rack := fun n => (X n).prod (Y n)

/-- The dimensions on the rack, as reals. -/
def Rack.dim (X : Rack) (n b : ℕ) : ℝ := (X n).dim b

lemma Rack.dim_pos (X : Rack) (n b) : 0 < X.dim n b := (X n).dim_pos b

lemma Rack.one_le_dim (X : Rack) (n b) : 1 ≤ X.dim n b :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma Rack.dim_prod (X Y : Rack) (n b) :
    (X.prod Y).dim n b = X.dim n b * Y.dim n b :=
  (X n).dim_prod _ _

namespace Plan

variable (p : Plan)

def Bounded (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C

def Budget (c : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ C * p.h n ^ 3 / p.K n

def Cheap (c : ℕ → ℕ → ℝ) : Prop :=
  p.Budget (fun n b => p.t n b * c n b)

def Fits (d : ℕ → ℕ → ℝ) : Prop :=
  p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b))

def Sized (X : Rack) : Prop := p.Fits X.dim

variable {p}
variable {c d : ℕ → ℕ → ℝ}

private lemma map_scale_mono {n : ℕ} {x y : ℝ} (h : x ≤ y) :
    x * p.h n ^ 3 / p.K n ≤ y * p.h n ^ 3 / p.K n :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (pow_pos (p.h_pos n) _).le) (p.K_pos n).le

lemma Bounded.const (a : ℝ) : p.Bounded (fun _ _ => a) :=
  ⟨a, .of_forall fun _ => .of_forall fun _ => le_rfl⟩

lemma Bounded.mono (hc : p.Bounded c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Bounded d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h, ha] with n hn en
  filter_upwards [hn, en] with b hb eb using hb.trans eb

lemma Bounded.witness (hc : p.Bounded c) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ a := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨max a 1, le_max_right ..,
    ha.mono fun _ hn => hn.mono fun _ hb => hb.trans (le_max_left ..)⟩

lemma Bounded.add (hc : p.Bounded c) (hd : p.Bounded d) :
    p.Bounded (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb using add_le_add hb eb

lemma Budget.zero : p.Budget (fun _ _ => 0) :=
  ⟨0, .of_forall fun _ => .of_forall fun _ => by rw [zero_mul, zero_div]⟩

lemma Budget.mono (hc : p.Budget c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Budget d := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨a, ?_⟩
  filter_upwards [h,ha] with n hn en
  filter_upwards [hn,en] with b hb eb using hb.trans eb

lemma Budget.witness (hc : p.Budget c) :
    ∃ a : ℝ, 1 ≤ a ∧ ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      c n b ≤ a * p.h n ^ 3 / p.K n := by
  obtain ⟨a,ha⟩ := hc
  exact ⟨max a 1, le_max_right ..,
    ha.mono fun _ hn => hn.mono fun _ hb => hb.trans (map_scale_mono (le_max_left ..))⟩

lemma Budget.add (hc : p.Budget c) (hd : p.Budget d) :
    p.Budget (fun n b => c n b + d n b) := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨a + w, ?_⟩
  filter_upwards [ha,hw] with n hn en
  filter_upwards [hn,en] with b hb eb
  exact (add_le_add hb eb).trans_eq (by rw [add_mul, add_div])

lemma Budget.const_mul (hc : p.Budget c) {m} (h : 0 ≤ m) :
    p.Budget (fun n b => m * c n b) := by
  obtain ⟨a,ha⟩ := hc
  refine ⟨m * a, ha.mono fun _ hn => hn.mono fun _ hb => ?_⟩
  exact (mul_le_mul_of_nonneg_left hb h).trans_eq (by rw [← mul_div_assoc, ← mul_assoc])

lemma Budget.tiny (h : ∀ᶠ n in p.U, Tendsto (c n) cloud (𝓝 0)) : p.Budget c :=
  ⟨1, h.mono fun n hn => hn.eventually (ge_mem_nhds
    (div_pos (mul_pos zero_lt_one (pow_pos (p.h_pos n) _)) (p.K_pos n)))⟩

lemma Budget.weak (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ p.h n ^ 4 / p.K n := by
  obtain ⟨a,ha⟩ := hc
  filter_upwards [ha,p.h_grows.eventually (eventually_ge_atTop a)] with n hn en
  filter_upwards [hn] with b hb
  rw [show p.h n ^ 4 = p.h n * p.h n ^ 3 from pow_succ' _ _]
  exact hb.trans (map_scale_mono en)

lemma Budget.le_inv (hc : p.Budget c) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ 1 / p.h n ^ 12 := by
  refine hc.weak.mono fun n hn => hn.mono fun _ hb => hb.trans ?_
  rw [div_le_div_iff₀ (p.K_pos n) (pow_pos (p.h_pos n) _), one_mul, ← pow_add]
  exact (p.h_pow_lt n).le

lemma Budget.small (hc : p.Budget c) {ε} (h : 0 < ε) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b ≤ ε := by
  have lim : Tendsto (fun n => 1 / p.h n ^ 12) p.U (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp p.h_grows)
  filter_upwards [hc.le_inv, lim.eventually (ge_mem_nhds h)] with n hn en
  exact hn.mono fun _ hb => hb.trans en

lemma Budget.bounded (hc : p.Budget c) : p.Bounded c := ⟨1, hc.small zero_lt_one⟩

lemma Cheap.budget (hc : p.Cheap c) : p.Budget (fun n b => p.t n b * c n b) := hc

lemma Cheap.constCloud (f : ℕ → ℝ) : p.Cheap (fun n _ => f n) :=
  Budget.tiny (.of_forall fun n => by simpa only [zero_mul] using (p.t_small n).mul_const (f n))

lemma Cheap.const (x : ℝ) : p.Cheap (fun _ _ => x) := Cheap.constCloud _

lemma Cheap.add (hc : p.Cheap c) (hd : p.Cheap d) :
    p.Cheap (fun n b => c n b + d n b) := by
  simpa only [Cheap, mul_add] using hc.budget.add hd.budget

lemma Cheap.mono (hc : p.Cheap c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, d n b ≤ c n b) : p.Cheap d :=
  hc.budget.mono (h.mono fun n hn => hn.mono fun b hb =>
    mul_le_mul_of_nonneg_left hb (p.t_pos n b).le)

lemma Cheap.const_mul (hc : p.Cheap c) {m} (h : 0 ≤ m) :
    p.Cheap (fun n b => m * c n b) := by
  simpa only [Cheap, mul_left_comm (p.t _ _) m] using hc.budget.const_mul h

lemma Bounded.cheap (hc : p.Bounded c) : p.Cheap c := by
  obtain ⟨a,ha⟩ := hc
  exact (Cheap.const a).mono ha

lemma Fits.constCloud (f : ℕ → ℝ) : p.Fits (fun n _ => f n) := by
  refine Budget.bounded (Budget.tiny (.of_forall fun n => ?_))
  simpa using ((p.t_small n).pow 2).mul_const (p.K n ^ 2) |>.mul_const (Real.log (f n))

lemma Fits.const (x : ℝ) : p.Fits (fun _ _ => x) := Fits.constCloud _

lemma Fits.bounded (hd : p.Fits d) :
    p.Bounded (fun n b => p.t n b ^ 2 * p.K n ^ 2 * Real.log (d n b)) := hd

lemma Fits.mono (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, 0 < d n b ∧ d n b ≤ c n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb =>
    mul_le_mul_of_nonneg_left (Real.log_le_log hb.1 hb.2)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

lemma Fits.mul (hc : p.Fits c) (hd : p.Fits d) : p.Fits (fun n b => c n b * d n b) := by
  obtain ⟨a,ha,h⟩ := (hc.bounded.add hd.bounded).witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => ?_⟩
  dsimp only
  by_cases e : c n b * d n b = 0
  · rw [e, Real.log_zero, mul_zero]
    exact zero_le_one.trans ha
  rw [Real.log_mul (left_ne_zero_of_mul e) (right_ne_zero_of_mul e), mul_add]
  exact hb

lemma Fits.congr (hc : p.Fits c)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, c n b = d n b) : p.Fits d :=
  hc.bounded.mono (h.mono fun _ hn => hn.mono fun _ hb => by rw [hb])

variable {X Y : Rack}

lemma Sized.fits (h : p.Sized X) : p.Fits X.dim := h

lemma Sized.prod (hx : p.Sized X) (hy : p.Sized Y) : p.Sized (X.prod Y) :=
  (hx.fits.mul hy.fits).congr
    (.of_forall fun _ => .of_forall fun _ => (X.dim_prod Y ..).symm)

lemma Sized.mono (hx : p.Sized X)
    (h : ∀ᶠ n in p.U, ∀ᶠ b in cloud, Y.dim n b ≤ X.dim n b) : p.Sized Y :=
  hx.fits.mono (h.mono fun _ hn => hn.mono fun _ hb => ⟨Y.dim_pos .., hb⟩)

lemma Sized.fst (h : p.Sized (X.prod Y)) : p.Sized X :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_right (X.dim_pos ..).le (Y.one_le_dim ..))

lemma Sized.snd (h : p.Sized (X.prod Y)) : p.Sized Y :=
  h.mono (.of_forall fun n => .of_forall fun b => by
    rw [X.dim_prod Y]
    exact le_mul_of_one_le_left (Y.dim_pos ..).le (X.one_le_dim ..))

end Plan

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
section

/-! # Matrix polynomial heights

Hilbert operator norm on archimedean evaluation, entry max at finite places.
Gauss norm on polynomials, in both cases encoded by evaluation on unit disk
(coefficient bounds follow separately).
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Polynomial
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

open Places

variable {ι κ ν ρ : Type*}

section
variable (σ : Arch) (z : ℂ)

/-- Run the matrix polynomial at `z` after coefficientwise change of archimedean place. -/
def run (A : Matrix ι κ ℂ[X]) : Matrix ι κ ℂ :=
  A.map (eval₂RingHom σ.toAlgHom.toRingHom z)

lemma run_zero : run σ z (0 : Matrix ι κ ℂ[X]) = 0 :=
  Matrix.map_zero _ (map_zero _)
lemma run_one [DecidableEq ι] : run σ z (1 : Matrix ι ι ℂ[X]) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

variable (A B : Matrix ι κ ℂ[X])

lemma run_add : run σ z (A+B) = run σ z A + run σ z B :=
  Matrix.map_add _ (map_add _) _ _
lemma run_sub : run σ z (A-B) = run σ z A - run σ z B :=
  Matrix.map_sub _ (map_sub _) _ _
lemma run_neg : run σ z (-A) = -run σ z A :=
  Matrix.map_neg _ (map_neg _) _
lemma run_sum {j : Type*} (s : Finset j) (f : j → Matrix ι κ ℂ[X]) :
    run σ z (∑ i ∈ s, f i) = ∑ i ∈ s, run σ z (f i) := by
  ext; simp only [run, Matrix.sum_apply, Matrix.map_apply, map_sum]

lemma run_mul [Fintype κ] (B : Matrix κ ν ℂ[X]) :
    run σ z (A * B) = run σ z A * run σ z B :=
  Matrix.map_mul
lemma run_smul (r : ℂ[X]) :
    run σ z (r • A) = eval₂ σ.toAlgHom.toRingHom z r • run σ z A := by
  ext i j; exact map_mul (eval₂RingHom _ _) _ _
lemma run_kronecker (B : Matrix ν ρ ℂ[X]) :
    run σ z (A ⊗ₖ B) = run σ z A ⊗ₖ run σ z B := by
  ext i j; exact map_mul (eval₂RingHom _ _) _ _
lemma run_submatrix (f : ν → ι) (g : ρ → κ) :
    run σ z (A.submatrix f g) = (run σ z A).submatrix f g := rfl

lemma run_at_apply :
    run σ (σ z) A = (A.map (eval z)).map σ := by
  ext i j; exact eval₂_at_apply σ.toAlgHom.toRingHom z

lemma run_map_C (T : Matrix ι κ ℂ) :
    run σ z (T.map C) = T.map σ := by
  ext; simp [run]
end

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
variable [Fintype ν] [Fintype ρ] [DecidableEq ρ]

def LocalBound (v : Place) (b : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  match v with
  | .arch σ => ‖A.map σ‖ ≤ Real.exp b
  | .fin w => ∀ i j, w.abv (A i j) ≤ Real.exp b

def MeanMajorant (μ : Law) (b : ℝ) (P : Place → ℝ → Prop) : Prop :=
  ∃ B, Light B ∧ (∀ v, 0 ≤ B v) ∧ μ.mean B ≤ b ∧ ∀ v, P v (B v)

def MeanBound (μ : Law) (b : ℝ) (A : Matrix ι κ ℂ) : Prop :=
  MeanMajorant μ b (fun v c => LocalBound v c A)

structure LocalPolyBound (v : Place) (d : ℕ) (b : ℝ) (A : Matrix ι κ ℂ[X]) : Prop where
  degree : ∀ i j, (A i j).natDegree ≤ d
  eval : ∀ z, v.abv z ≤ 1 → LocalBound v b (A.map (eval z))

def MeanPolyBound (μ : Law) (d : ℕ) (b : ℝ) (A : Matrix ι κ ℂ[X]) : Prop :=
  MeanMajorant μ b (fun v c => LocalPolyBound v d c A)

variable {μ : Law} {v : Place} {b c : ℝ} {d e : ℕ}

namespace LocalBound
variable {A B : Matrix ι κ ℂ}

lemma arch {σ} (h : LocalBound (.arch σ) b A) : ‖A.map σ‖ ≤ Real.exp b := h

lemma entry (h : LocalBound v b A) (i j) : v.abv (A i j) ≤ Real.exp b := by
  cases v with
  | arch σ => exact (Matrix.norm_entry_le_l2_opNorm (A.map σ) i j).trans h
  | fin w => exact h i j

lemma mono (h : LocalBound v b A) (le : b ≤ c) : LocalBound v c A := by
  cases v
  · exact h.arch.trans (Real.exp_le_exp.mpr le)
  · exact fun i j => (h i j).trans (Real.exp_le_exp.mpr le)

lemma zero : LocalBound v b (0 : Matrix ι κ ℂ) := by
  cases v
  · rw [LocalBound, Matrix.map_zero _ (map_zero _), norm_zero]; positivity
  · intro i j; simp [Real.exp_nonneg]

lemma one : LocalBound v 0 (1 : Matrix κ κ ℂ) := by
  cases v
  · rw [LocalBound, Matrix.map_one _ (map_zero _) (map_one _), Real.exp_zero]
    exact Matrix.l2_opNorm_one_le
  · intro i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]

lemma neg (h : LocalBound v b A) : LocalBound v b (-A) := by
  cases v
  · rw [LocalBound, Matrix.map_neg _ (map_neg _), norm_neg]
    exact h
  · intro i j; simpa using h i j

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : LocalBound v b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    LocalBound v b (A.submatrix f g) := by
  cases v with
  | arch σ => exact (Matrix.l2_opNorm_submatrix_le hf hg (A.map σ)).trans h
  | fin w => exact fun _ _ => h _ _

lemma smul {r : ℂ} (h : LocalBound v b A) (hr : v.abv r ≤ Real.exp c) :
    LocalBound v (c + b) (r • A) := by
  cases v with
  | arch σ =>
    have e : (r • A).map σ = σ r • A.map σ := by ext; exact map_mul σ _ _
    rw [LocalBound, e, norm_smul, Real.exp_add]
    exact mul_le_mul hr h (norm_nonneg _) (Real.exp_nonneg _)
  | fin w =>
    intro i j; rw [Matrix.smul_apply, smul_eq_mul, map_mul, Real.exp_add]
    exact mul_le_mul hr (h i j) (w.abv.nonneg _) (Real.exp_nonneg _)

private lemma finSum {α : Type*} {s : Finset α} {f : α → ℂ}
    (w : FinitePlace) (h : ∀ i ∈ s, w.abv (f i) ≤ Real.exp b) :
    w.abv (∑ i ∈ s, f i) ≤ Real.exp b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.exp_nonneg]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.nonarch ..).trans (max_le (h i (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma sum {α : Type*} {s : Finset α} {f : α → Matrix ι κ ℂ}
    (h : ∀ i ∈ s, LocalBound v b (f i)) :
    LocalBound v (Real.log s.card * v.a + b) (∑ i ∈ s, f i) := by
  cases v with
  | arch σ =>
    have e : (∑ i ∈ s, f i).map σ = ∑ i ∈ s, (f i).map σ := by
      ext; simp [Matrix.sum_apply]
    rw [LocalBound, e, Place.a_arch, mul_one, Real.exp_add]
    simpa using (norm_sum_le_of_le s fun i hi => (h i hi).arch).trans
      (by simpa using mul_le_mul_of_nonneg_right (Real.le_exp_log s.card) (Real.exp_nonneg b))
  | fin w =>
    rw [Place.a_fin, mul_zero, zero_add]
    intro i j; rw [Matrix.sum_apply]; exact finSum w fun k hk => h k hk i j

lemma add (h : LocalBound v b A) (k : LocalBound v b B) : LocalBound v (v.a + b) (A+B) := by
  cases v with
  | arch σ =>
    rw [LocalBound, Matrix.map_add _ (map_add _), Place.a_arch, Real.exp_add]
    exact (norm_add_le ..).trans ((add_le_add h.arch k.arch).trans
      (by rw [← two_mul]; gcongr; linarith [Real.add_one_le_exp 1]))
  | fin w =>
    rw [Place.a_fin, zero_add]
    exact fun i j => (w.nonarch ..).trans (max_le (h i j) (k i j))

lemma sub (h : LocalBound v b A) (k : LocalBound v b B) : LocalBound v (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ} (h : LocalBound v b A) (k : LocalBound v c B) :
    LocalBound v (b+c) (A * B) := by
  cases v with
  | arch σ =>
    rw [LocalBound, Matrix.map_mul, Real.exp_add]
    exact (Matrix.l2_opNorm_mul ..).trans
      (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))
  | fin w =>
    intro i j
    rw [Matrix.mul_apply]
    apply finSum
    intro l _
    rw [map_mul, Real.exp_add]
    exact mul_le_mul (h i l) (k l j) (w.abv.nonneg _) (Real.exp_nonneg _)

lemma kronecker {B : Matrix ν ρ ℂ} (h : LocalBound v b A) (k : LocalBound v c B) :
    LocalBound v (b+c) (A ⊗ₖ B) := by
  cases v with
  | arch σ =>
    have e : (A ⊗ₖ B).map σ = A.map σ ⊗ₖ B.map σ := by ext; exact map_mul σ _ _
    rw [LocalBound, e, Matrix.l2_opNorm_kronecker, Real.exp_add]
    exact mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _)
  | fin w =>
    intro i j
    rw [Matrix.kroneckerMap_apply, map_mul, Real.exp_add]
    exact mul_le_mul (h ..) (k ..) (w.abv.nonneg _) (Real.exp_nonneg _)

end LocalBound

lemma LocalBound.map_C {A : Matrix ι κ ℂ} (h : LocalBound v b A) :
    LocalPolyBound v 0 b (A.map C) where
  degree _ _ := by simp
  eval z _ := by
    rwa [show (A.map C).map (eval z) = A from by ext; simp]

namespace LocalPolyBound
variable {A B : Matrix ι κ ℂ[X]}

lemma arch {σ} (h : LocalPolyBound (.arch σ) d b A)
    (z) (hz : ‖z‖ ≤ 1) : ‖run σ z A‖ ≤ Real.exp b := by
  obtain ⟨x,rfl⟩ := σ.surjective z
  rw [run_at_apply]
  exact h.eval x hz

lemma mono (h : LocalPolyBound v d b A) (de : d ≤ e) (bc : b ≤ c) :
    LocalPolyBound v e c A :=
  ⟨fun i j => (h.degree i j).trans de, fun z hz => (h.eval z hz).mono bc⟩

lemma zero : LocalPolyBound v d b (0 : Matrix ι κ ℂ[X]) := by
  simpa only [Matrix.map_zero _ (map_zero C)] using
    (LocalBound.zero (ι := ι) (κ := κ) (v := v) (b := b)).map_C.mono (Nat.zero_le d) le_rfl

lemma one : LocalPolyBound v 0 0 (1 : Matrix κ κ ℂ[X]) := by
  simpa only [Matrix.map_one _ (map_zero C) (map_one C)] using
    (LocalBound.one (κ := κ) (v := v)).map_C

lemma neg (h : LocalPolyBound v d b A) : LocalPolyBound v d b (-A) where
  degree i j := by simpa using h.degree i j
  eval z hz := by rw [Matrix.map_neg (Polynomial.eval z) (fun _ => eval_neg ..)]; exact (h.eval z hz).neg

lemma add (h : LocalPolyBound v d b A) (k : LocalPolyBound v d b B) :
    LocalPolyBound v d (v.a + b) (A+B) where
  degree i j := natDegree_add_le_of_degree_le (h.degree i j) (k.degree i j)
  eval z hz := by
    rw [Matrix.map_add (Polynomial.eval z) (fun _ _ => eval_add)]
    exact (h.eval z hz).add (k.eval z hz)

lemma sub (h : LocalPolyBound v d b A) (k : LocalPolyBound v d b B) :
    LocalPolyBound v d (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : LocalPolyBound v d b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    LocalPolyBound v d b (A.submatrix f g) where
  degree _ _ := h.degree _ _
  eval z hz := (h.eval z hz).submatrix hf hg

lemma smul {r : ℂ[X]} (h : LocalPolyBound v d b A) (hd : r.natDegree ≤ e)
    (hr : ∀ z, v.abv z ≤ 1 → v.abv (r.eval z) ≤ Real.exp c) :
    LocalPolyBound v (e+d) (c+b) (r • A) where
  degree i j := natDegree_mul_le.trans (Nat.add_le_add hd (h.degree i j))
  eval z hz := by
    rw [show (r • A).map (Polynomial.eval z) = r.eval z • A.map (Polynomial.eval z) from by
      ext; simp]
    exact (h.eval z hz).smul (hr z hz)

lemma mul {B : Matrix κ ρ ℂ[X]} (h : LocalPolyBound v d b A)
    (k : LocalPolyBound v e c B) : LocalPolyBound v (d+e) (b+c) (A * B) where
  degree i j := by
    rw [Matrix.mul_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun l _ => natDegree_mul_le.trans
      (Nat.add_le_add (h.degree i l) (k.degree l j))
  eval z hz := by
    change LocalBound _ _ ((A * B).map (evalRingHom z))
    rw [Matrix.map_mul]
    exact (h.eval z hz).mul (k.eval z hz)

lemma kronecker {B : Matrix ν ρ ℂ[X]} (h : LocalPolyBound v d b A)
    (k : LocalPolyBound v e c B) : LocalPolyBound v (d+e) (b+c) (A ⊗ₖ B) where
  degree i j := natDegree_mul_le.trans
    (Nat.add_le_add (h.degree _ _) (k.degree _ _))
  eval z hz := by
    rw [show (A ⊗ₖ B).map (Polynomial.eval z) =
      A.map (Polynomial.eval z) ⊗ₖ B.map (Polynomial.eval z) from by ext; exact eval_mul]
    exact (h.eval z hz).kronecker (k.eval z hz)

end LocalPolyBound

namespace MeanMajorant
variable {P Q R : Place → ℝ → Prop}

lemma nonneg (h : MeanMajorant μ b P) : 0 ≤ b :=
  let ⟨_, l, n, eb, _⟩ := h
  (μ.nonneg l n).trans eb

lemma mono (h : MeanMajorant μ b P) (bc : b ≤ c) : MeanMajorant μ c P :=
  let ⟨_, l, n, eb, p⟩ := h
  ⟨_, l, n, eb.trans bc, p⟩

lemma imp (h : MeanMajorant μ b P) (pq : ∀ v x, P v x → Q v x) : MeanMajorant μ b Q :=
  let ⟨_, l, n, eb, p⟩ := h
  ⟨_, l, n, eb, fun v => pq v _ (p v)⟩

lemma zero (h : ∀ v, P v 0) : MeanMajorant μ 0 P :=
  ⟨_, .zero, fun _ => le_rfl, (mean_zero _).le, h⟩

lemma add (h : MeanMajorant μ b P) (k : MeanMajorant μ c Q)
    (r : ∀ v x y, P v x → Q v y → R v (x+y)) : MeanMajorant μ (b+c) R :=
  let ⟨_, l, n, e, p⟩ := h
  let ⟨_, l', n', e', q⟩ := k
  ⟨_, l.add l', fun v => add_nonneg (n v) (n' v),
    (mean_add ..).le.trans (add_le_add e e'), fun v => r v _ _ (p v) (q v)⟩

lemma plus (h : MeanMajorant μ b P) (k : MeanMajorant μ c Q)
    (r : ∀ v x y, P v x → Q v y → x ≤ x+y → y ≤ x+y → R v (v.a+(x+y))) :
    MeanMajorant μ (1+(b+c)) R :=
  let ⟨_, l, n, e, p⟩ := h
  let ⟨_, l', n', e', q⟩ := k
  ⟨_, LogBoundedOn.a.add (l.add l'), fun v => add_nonneg v.a_nonneg (add_nonneg (n v) (n' v)),
    by rw [mean_add, mean_add]; exact add_le_add μ.mean_a.le (add_le_add e e'), fun v => r v _ _ (p v) (q v)
      (le_add_of_nonneg_right (n' v)) (le_add_of_nonneg_left (n v))⟩

end MeanMajorant

lemma LocalBound.permMatrix (e : Equiv.Perm κ) :
    LocalBound v 0 (e.permMatrix ℂ) := by
  rw [show e.permMatrix ℂ = (1 : Matrix κ κ ℂ).submatrix e id from by
    ext i j; by_cases h : e i = j <;> simp [Equiv.Perm.permMatrix, Matrix.one_apply, h]]
  exact LocalBound.one.submatrix e.injective Function.injective_id

namespace MeanBound
variable {A B : Matrix ι κ ℂ}

lemma nonneg (h : MeanBound μ b A) : 0 ≤ b := MeanMajorant.nonneg h

lemma mono (h : MeanBound μ b A) (bc : b ≤ c) :
    MeanBound μ c A :=
  MeanMajorant.mono h bc

lemma zero : MeanBound μ 0 (0 : Matrix ι κ ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.zero

lemma one : MeanBound μ 0 (1 : Matrix κ κ ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.one

lemma permMatrix (e : Equiv.Perm κ) : MeanBound μ 0 (e.permMatrix ℂ) :=
  MeanMajorant.zero fun _ => LocalBound.permMatrix _

lemma neg (h : MeanBound μ b A) : MeanBound μ b (-A) :=
  MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : MeanBound μ b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    MeanBound μ b (A.submatrix f g) :=
  MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (1+(b+c)) (A+B) :=
  MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono hp).add (q.mono hq)

lemma sub (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ} (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (b+c) (A * B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {B : Matrix ν ρ ℂ} (h : MeanBound μ b A) (k : MeanBound μ c B) :
    MeanBound μ (b+c) (A ⊗ₖ B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

end MeanBound

lemma LocalPolyBound.permMatrix (e : Equiv.Perm κ) :
    LocalPolyBound v 0 0 (e.permMatrix ℂ[X]) := by
  rw [show e.permMatrix ℂ[X] = (1 : Matrix κ κ ℂ[X]).submatrix e id from by
    ext i j; by_cases h : e i = j <;> simp [Equiv.Perm.permMatrix, Matrix.one_apply, h]]
  exact LocalPolyBound.one.submatrix e.injective Function.injective_id

namespace MeanPolyBound
variable {A B : Matrix ι κ ℂ[X]}

lemma nonneg (h : MeanPolyBound μ d b A) : 0 ≤ b := MeanMajorant.nonneg h

lemma mono (h : MeanPolyBound μ d b A) (de : d ≤ e) (bc : b ≤ c) :
    MeanPolyBound μ e c A :=
  MeanMajorant.mono (MeanMajorant.imp h (fun _ _ p => p.mono de le_rfl)) bc

lemma zero : MeanPolyBound μ d 0 (0 : Matrix ι κ ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.zero

lemma one : MeanPolyBound μ 0 0 (1 : Matrix κ κ ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.one

lemma permMatrix (e : Equiv.Perm κ) : MeanPolyBound μ 0 0 (e.permMatrix ℂ[X]) :=
  MeanMajorant.zero fun _ => LocalPolyBound.permMatrix _

lemma neg (h : MeanPolyBound μ d b A) : MeanPolyBound μ d b (-A) :=
  MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : ν → ι} {g : ρ → κ}
    (h : MeanPolyBound μ d b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    MeanPolyBound μ d b (A.submatrix f g) :=
  MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ d c B) :
    MeanPolyBound μ d (1+(b+c)) (A+B) :=
  MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono le_rfl hp).add (q.mono le_rfl hq)

lemma sub (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ d c B) :
    MeanPolyBound μ d (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {B : Matrix κ ρ ℂ[X]} (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ e c B) :
    MeanPolyBound μ (d+e) (b+c) (A * B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {B : Matrix ν ρ ℂ[X]} (h : MeanPolyBound μ d b A) (k : MeanPolyBound μ e c B) :
    MeanPolyBound μ (d+e) (b+c) (A ⊗ₖ B) :=
  MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

end MeanPolyBound

lemma MeanBound.map_C {A : Matrix ι κ ℂ} (h : MeanBound μ b A) :
    MeanPolyBound μ 0 b (A.map C) :=
  MeanMajorant.imp h fun _ _ p => p.map_C

lemma MeanPolyBound.degree {A : Matrix ι κ ℂ[X]} (h : MeanPolyBound μ d b A)
    (i j) : (A i j).natDegree ≤ d :=
  let ⟨_, _, _, _, g⟩ := h
  (g (.arch 1)).degree i j

lemma MeanBound.smul {A : Matrix ι κ ℂ} (h : MeanBound μ b A) (r : ℂ) :
    MeanBound μ (μ.h r + b) (r • A) :=
  let ⟨_, l, n, e, p⟩ := h
  ⟨_, ((LogBoundedOn.log r).max .zero).add l, fun v => add_nonneg (le_max_right ..) (n v),
    (mean_add ..).le.trans (add_le_add le_rfl e),
    fun v => (p v).smul ((v.abv_le_exp_log r).trans (Real.exp_le_exp.mpr (le_max_left ..)))⟩

end OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowTests
section

/-! # Scored generator tests for the arithmetic comparison step (§K5)

The coefficient matrix of the generator has full row rank.
Scores are on columns, with **log units**: applying embedding σ to the
coefficients and multiplying columns by exponentials of scores gives the
actual generator. Typically the score function factors through the port
at one site, for the rectangular sector method.

This file gives the test data and evaluation, and basic operations to
compile PP presentation row systems into these tests.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical

variable {I X Y : Type}

/-- A row test with arbitrary real log-scores on its columns. -/
structure RowTest (X : Type) where
  g : Gen X
  score : g.portLayout.port → ℝ

namespace RowTest

variable (t : RowTest X)

/-- Volume bridge room certificate. -/
def HasRoom (d : ℝ) : Prop :=
  Room t.g.portLayout.net d (fun j => ∃ i, t.g.mat i j ≠ 0)

/-- Actual generator: coefficient image followed by scoring the columns. -/
abbrev eval (σ : Places.Arch) : Gen X where
  portLayout := t.g.portLayout
  mat := Matrix.of (fun i j => σ (t.g.mat i j) * Real.exp (t.score j))
  surj := by
    intro y
    obtain ⟨x,hx⟩ := t.g.surj (σ.symm ∘ y)
    refine ⟨fun j => (Real.exp (t.score j) : ℂ)⁻¹ * σ (x j), ?_⟩
    ext i
    have e (j) : (Real.exp (t.score j) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.exp_pos _).ne'
    simpa only [mulVec, dotProduct, of_apply, mul_assoc, mul_inv_cancel_left₀ (e _),
      map_sum, map_mul, Function.comp_apply, AlgEquiv.apply_symm_apply] using
      congrArg σ (congrFun hx i)

theorem eval_mat (σ : Places.Arch) (i : X) (j : t.g.portLayout.port) :
    (t.eval σ).mat i j = σ (t.g.mat i j) * Real.exp (t.score j) :=
  rfl

theorem hasRoom_mono {d e : ℝ} (h : t.HasRoom d) (hle : d ≤ e) : t.HasRoom e :=
  Room.mono h hle (fun _ => id)

theorem hasRoom_port : t.HasRoom (Fintype.card t.g.portLayout.port) :=
  Room.full _ _

abbrev rows (r : Y → X) (hr : Function.Injective r) : RowTest Y where
  g := t.g.rows r hr
  score := t.score

theorem eval_rows (r : Y → X) (hr : Function.Injective r) (σ : Places.Arch) :
    (t.rows r hr).eval σ = (t.eval σ).rows r hr := rfl

theorem hasRoom_rows (r : Y → X) (hr : Function.Injective r)
    {d : ℝ} (h : t.HasRoom d) : (t.rows r hr).HasRoom d :=
  Room.mono h le_rfl (fun _ ⟨i,hi⟩ => ⟨r i,hi⟩)

private theorem gen_congr {m : PortLayout} {A B : Matrix X m.port ℂ}
    {ha : Surj A} {hb : Surj B} (h : ∀ i j, A i j = B i j) :
    Gen.mk m A ha = Gen.mk m B hb := by
  cases Matrix.ext h
  rfl

section
variable [Fintype X] (M : Matrix Y X ℂ) (hM : Surj M)

abbrev push : RowTest Y where
  g := t.g.push M hM
  score := t.score

theorem eval_push (σ : Places.Arch)
    (hσ : ∀ i j, σ (M i j) = M i j) :
    (t.push M hM).eval σ = (t.eval σ).push M hM := by
  apply gen_congr
  intro i j
  change σ ((M * t.g.mat) i j) * Real.exp (t.score j) = (M * (t.eval σ).mat) i j
  simp only [Matrix.mul_apply, map_sum, map_mul, hσ, Matrix.of_apply, Finset.sum_mul, mul_assoc]

theorem hasRoom_push {d : ℝ} (h : t.HasRoom d) :
    (t.push M hM).HasRoom d := by
  apply Room.mono h le_rfl
  rintro j ⟨i,hi⟩
  by_contra! h
  exact hi (show (M * t.g.mat) i j = 0 by simp [Matrix.mul_apply, h])

end

section

variable [Fintype I] [Nonempty I] {A : I → Type} (ts : ∀ i, RowTest (A i))

/-- Tagged row test; read tags to inherit scores at site zero. -/
abbrev sigma : RowTest (Sigma A) where
  g := Gen.sigma (fun i => (ts i).g)
  score q :=
    let i := q.2 ⟨0, PortLayout.zero_mem_tagSites _⟩
    (ts i).score (q.1 i)

theorem sigma_score_tag (i : I) (p : (ts i).g.portLayout.port) :
    (sigma ts).score (PortLayout.tag (fun i => (ts i).g.portLayout) i p) = (ts i).score p := by
  simp [sigma, PortLayout.tag]

theorem at_sigma (h : ∀ i, (ts i).g.portLayout.net.At 0 (ts i).score) :
    (sigma ts).g.portLayout.net.At 0 (sigma ts).score := by
  intro p q hpq
  simp only [sigma]
  rw [hpq.2 ⟨0, PortLayout.zero_mem_tagSites _⟩ rfl]
  exact h _ _ _ (hpq.1 _)

theorem eval_sigma (σ : Places.Arch) :
    (sigma ts).eval σ = Gen.sigma (fun i => (ts i).eval σ) := by
  apply gen_congr
  rintro ⟨i,x⟩ q
  change σ ((Gen.sigma (fun i => (ts i).g)).mat ⟨i,x⟩ q) *
      Real.exp ((sigma ts).score q) =
      (Gen.sigma (fun i => (ts i).eval σ)).mat ⟨i,x⟩ q
  by_cases hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i)
  · obtain ⟨p,rfl⟩ := hq
    rw [Gen.sigma_mat_tag, sigma_score_tag]
    exact (Gen.sigma_mat_tag (fun i => (ts i).eval σ) i x p).symm
  rw [Gen.sigma_mat_eq_zero _ _ _ _ hq,
      Gen.sigma_mat_eq_zero (fun i => (ts i).eval σ) _ _ _ hq, map_zero, zero_mul]

private theorem slice (i : I) {d : ℝ} (hd : 0 ≤ d) (h : (ts i).HasRoom d) :
    Room (sigma ts).g.portLayout.net d (fun q => ∃ x, (sigma ts).g.mat ⟨i,x⟩ q ≠ 0) := by
  refine Room.push h hd (f := PortLayout.tag (fun i => (ts i).g.portLayout) i)
    (fun _ _ _ => (PortLayout.tag_rel (fun i => (ts i).g.portLayout) i _ _ _).mpr) ?_
  rintro q ⟨x,hx⟩
  have hq : q ∈ Set.range (PortLayout.tag (fun i => (ts i).g.portLayout) i) := by
    by_contra h
    exact hx (Gen.sigma_mat_eq_zero (fun i => (ts i).g) i x q h)
  obtain ⟨p,rfl⟩ := hq
  exact ⟨p, ⟨x, fun he => hx ((Gen.sigma_mat_tag (fun i => (ts i).g) i x p).trans he)⟩, rfl⟩

end
local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

theorem hasRoom_sigma_bool {A : Bool → Type} (ts : ∀ i, RowTest (A i))
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, (ts i).HasRoom d) :
    (sigma ts).HasRoom (d * 2 ^ (sigma ts).g.portLayout.sites.card) := by
  apply Room.mono (Room.merge _ (fun _ ha => (PortLayout.mem_sites ..).mpr (.inr ha)) hd
    (slice ts false hd (h _)) (slice ts true hd (h _))) le_rfl
  rintro q ⟨⟨i,x⟩,hx⟩
  cases i
  · exact Or.inl ⟨x,hx⟩
  exact Or.inr ⟨x,hx⟩

end RowTest

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport
section

noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}

variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

/-- Slot i in the expansion at x of section b times input monomial
`(w-q)^j`. -/
def slot (x : A.Pt (algebraMap k ℂ)) (b : A) (q : ℂ) (j i : ℕ) : ℂ :=
  coeff i (A.taylor x b * (X + C (A.z x - q)) ^ j)

/-- From sheet x to sheet y, via the frame.
Input w-polynomial `(w-q)^j`, frame truncation at x to length
2D in powers of `(w-x)`, evaluation at y to mode i. -/
def sheet (x y : A.Pt (algebraMap k ℂ)) (q : ℂ) (D j i : ℕ) : ℂ :=
  ∑ b : Fin A.deg, ∑ r ∈ Finset.range (2*D),
    slot x (A.traceDual A.basis b) q j r * slot y (A.basis b) (A.z x) r i

def wave [DecidableEq Z] (p w : Point A Z) (q : ℂ) (D j i : ℕ) : Matrix Z Z ℂ :=
  (A.deg : ℂ)⁻¹ • ∑ x : p.Sheets, ∑ y : w.Sheets,
    sheet x.val y.val q D j i • (w.mark y * (p.mark x)⁻¹).pmat ℂ

end Build

def sheetTransport [DecidableEq Z] (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) :
    Matrix Z (Fin D × Z) ℂ :=
  .of fun b j => Build.wave p w q D j.1 0 b j.2

def exactTransport [DecidableEq Z] (p q : Point A Z) (D : ℕ) :
    Matrix (Fin D × Z) (Fin D × Z) ℂ :=
  .of fun i j => Build.wave p q q.z D j.1 i.1 i.2 j.2

/-- Allowable blocks of gates built from markings of p and w. -/
def Band [DecidableEq Z] (p w : Point A Z) : Submodule ℂ (Matrix Z Z ℂ) :=
  Submodule.span ℂ {M | ∃ (x : p.Sheets) (y : w.Sheets),
    (w.mark y * (p.mark x)⁻¹).pmat ℂ = M}

structure Vertex (A : Cover L) (Z : Type u) extends Point A Z where
  slope : ℂ

def Vertex.atZ (P : Vertex A Z) (s : ℂ) : Point A Z :=
  P.move (P.z + s * P.slope)

def trip [DecidableEq Z] (P Q : Vertex A Z) (D M : ℕ) :
    Matrix (Fin D × Z) (Fin D × Z) (Polynomial ℂ) :=
  .of fun i j => PowerSeries.trunc (M+1) (taylorSeries 0 fun s =>
    exactTransport (P.atZ s) (Q.atZ s) D i j)

open Places in
def Vertex.Mirror {L : Line ℚ} {A : Cover L}
    (σ : Arch) (e f : Perm Z) (P P' : Vertex A Z) : Prop :=
  σ P.z = P'.z ∧ σ P.slope = P'.slope ∧
  ∀ (x : P.Sheets) (x' : P'.Sheets),
    (∀ a, σ (x.val a) = x'.val a) → f * P.mark x = P'.mark x' * e

section
variable (A)

open PowerSeries in
structure TransportLaws (Z : Type u) [Fintype Z] [DecidableEq Z] : Prop where
  sheetTransport_shift (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (e : Perm Z) :
    sheetTransport p q D (w.shift e) = e.pmat ℂ * sheetTransport p q D w
  sheetTransport_band (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (j : Fin D) :
    (sheetTransport p q D w).submatrix id (Prod.mk j) ∈ Band p w
  analytic_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
      {z : ℂ} (hz : segment ℝ w.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => sheetTransport p q D (w.move t)) z
  principal (p : Point A Z) (q : ℂ) (D : ℕ)
      (i : Z) (j : Fin D × Z) (n : ℕ) (hn : n < 2*D) :
    coeff n (taylorSeries 0 (fun t => sheetTransport p q D (p.move (p.z+t)) i j -
      if i = j.2 then (p.z+t-q)^j.1.val else 0)) = 0
  jet (p q : Point A Z) (D : ℕ) (i j : Fin D × Z) :
    coeff i.1.val (taylorSeries 0 (fun t => sheetTransport p q.z D (q.move (q.z+t)) i.2 j)) =
      exactTransport p q D i j
  analytic_exactTransport (p q : Point A Z) (D : ℕ)
      {z : ℂ} (hz : segment ℝ q.z z ⊆ Base L) :
    AnalyticAt ℂ (fun t => exactTransport p (q.move t) D) z
  exactTransport_band (p q : Point A Z) (D : ℕ) (i j : Fin D) :
    (exactTransport p q D).submatrix (Prod.mk i) (Prod.mk j) ∈ Band p q
  trip_band (P Q : Vertex A Z) (D M : ℕ) (i j : Fin D) (s : ℂ) :
    ((trip P Q D M).map (Polynomial.eval s)).submatrix (Prod.mk i) (Prod.mk j) ∈
      Band P.toPoint Q.toPoint

/-- Estimates on compact cores. H is depth for step endpoints;
J (possibly much bigger) for evaluating sheetTransport. Constants very loose.
All bounds independently of register size. -/
structure TransportBounds (H J B : ℝ) (Z : Type u) [Fintype Z] [DecidableEq Z] : Prop where
  norm_sheetTransport (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z)
      (hp : Core L H p.z) (hq : ‖q‖ ≤ Real.exp H) (hw : Core L J w.z) :
    ‖sheetTransport p q D w‖ ≤ Real.exp (B + 1000*H*D) * max 1 (dist w.z p.z ^ (2*D))
  norm_exactTransport (p q : Point A Z) (D : ℕ)
      (hp : Core L H p.z) (hq : Core L H q.z) :
    ‖exactTransport p q D‖ ≤ Real.exp (B + 1000*H*D)
  short (p q : Point A Z) (D : ℕ) (hp : Core L H p.z)
      (hq : dist q.z p.z ≤ Real.exp (-1000*H)) (he : p.move q.z = q) :
    ‖exactTransport p q D - 1‖ ≤ Real.exp (B - H*D)
  arc (P Q : Vertex A Z) (D M : ℕ)
      (hp : Core L H P.z) (hq : Core L H Q.z)
      (hp' : ‖P.slope‖ ≤ Real.exp H) (hq' : ‖Q.slope‖ ≤ Real.exp H)
      (S : ℝ) (hS : 10*H ≤ S) (s : ℂ) (hs : ‖s‖ ≤ Real.exp (-S)) :
    ‖(trip P Q D M).map (Polynomial.eval s) - exactTransport (P.atZ s) (Q.atZ s) D‖ ≤
      Real.exp (B + 1000*H*D + (5*H-S)*(M+1))
end

structure TransportEstimates : Prop where
  laws {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L} (hA : 0 < A.deg)
    {Z : Type u} [Fintype Z] [DecidableEq Z] : TransportLaws A Z
  bounds {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L} (hA : 0 < A.deg)
    (H J : ℝ) (hH : 1 ≤ H) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (Z : Type u) [Fintype Z] [DecidableEq Z], TransportBounds A H J B Z

open Places

structure HeightEstimates : Prop where
  mirror {L : Line ℚ} {A : Cover L} (hA : 0 < A.deg)
      {Z : Type u} [Fintype Z] [DecidableEq Z]
      {σ : Arch} {e f g : Perm Z}
      {P P' Q Q' : Vertex A Z}
      (hp : Vertex.Mirror σ e f P P') (hq : Vertex.Mirror σ e g Q Q')
      (D M : ℕ) :
    Matrix.reindex (Equiv.prodCongr (.refl _) g) (Equiv.prodCongr (.refl _) f)
      ((trip P Q D M).map (Polynomial.map σ.toAlgHom.toRingHom)) =
        trip P' Q' D M
  height (L : Line ℚ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Cover L) (_hA : 0 < A.deg),
      ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g : ℕ) (_hg : A.SplittingBudget g)
        (μ : Law) (H : ℝ)
        (Z : Type u) [Fintype Z] [DecidableEq Z]
        (P Q : Vertex A Z) (_ : μ.h P.z ≤ H) (_ : μ.h P.slope ≤ H)
        (_ : μ.h Q.z ≤ H) (_ : μ.h Q.slope ≤ H)
        (D M : ℕ),
        MatrixHeight.MeanPolyBound μ M ((B + C*(D+M)) * (1 + H + Real.log g)) (trip P Q D M)

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.HeightBounds
section

/-! # Arithmetic validity of row tests (§K5)
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Matrix Classical Function
local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype
variable {X Y Z Q : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  {μ : Places.Law} {d e c : ℝ}

/-! ## Some padding lemmas for height

For local use we fix classical decidable equality on the column index type
when reading `MatrixHeight.MeanBound`.
-/

def HeightBound (μ : Places.Law) (c : ℝ) (A : Matrix X Y ℂ) : Prop :=
  MatrixHeight.MeanBound μ c A

namespace HeightBound

variable {A : Matrix X Y ℂ} {b : ℝ}

lemma iff [i : DecidableEq Y] : HeightBound μ c A ↔ MatrixHeight.MeanBound μ c A := by
  unfold HeightBound
  apply Iff.of_eq
  congr!

lemma neg (h : HeightBound μ c A) : HeightBound μ c (-A) := MatrixHeight.MeanBound.neg h
lemma add {B : Matrix X Y ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (A+B) := MatrixHeight.MeanBound.add h k
lemma mul {B : Matrix Y Z ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (c+b) (A*B) := MatrixHeight.MeanBound.mul h k
lemma submatrix (h : HeightBound μ c A) {f : Z → X} {g : Q → Y}
    (hf : Injective f) (hg : Injective g) :
    HeightBound μ c (A.submatrix f g) := MatrixHeight.MeanBound.submatrix h hf hg
lemma one [DecidableEq Y] : HeightBound μ 0 (1 : Matrix Y Y ℂ) := iff.mpr MatrixHeight.MeanBound.one

lemma pad {B : Matrix X Q ℂ} {f : Y → Q} (h : HeightBound μ c A)
    (hf : Injective f) (hy : ∀ x y, B x (f y) = A x y)
    (hz : ∀ x z, z ∉ Set.range f → B x z = 0) : HeightBound μ c B := by
  have e : A * (1 : Matrix Q Q ℂ).submatrix f id = B := by
    ext x z
    simp only [Matrix.mul_apply, submatrix_apply, Matrix.one_apply, id]
    by_cases hr : z ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hr
      simp [hf.eq_iff, hy]
    · simp [show ∀ y, f y ≠ z from fun y h => hr ⟨y,h⟩, hz x z hr]
  simpa only [add_zero, e] using h.mul (one.submatrix hf injective_id)

lemma rows {B : Matrix Z Y ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromRows A B) := by
  let u := (1 : Matrix (X ⊕ Z) (X ⊕ Z) ℂ)
  rw [show fromRows A B =
      u.submatrix id Sum.inl * A + u.submatrix id Sum.inr * B from by
    ext (i|i) j <;> simp [u,Matrix.mul_apply,Matrix.one_apply]]
  simpa only [zero_add] using
    ((one.submatrix injective_id Sum.inl_injective).mul h).add
      ((one.submatrix injective_id Sum.inr_injective).mul k)

lemma cols {B : Matrix X Z ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromCols A B) := by
  let u := (1 : Matrix (Y ⊕ Z) (Y ⊕ Z) ℂ)
  rw [show fromCols A B =
      A * u.submatrix Sum.inl id + B * u.submatrix Sum.inr id from by
    ext i (j|j) <;> simp [u,Matrix.mul_apply,Matrix.one_apply]]
  simpa only [add_zero] using
    (h.mul (one.submatrix Sum.inl_injective injective_id)).add
      (k.mul (one.submatrix Sum.inr_injective injective_id))

lemma blocks {B : Matrix Z Q ℂ} (h : HeightBound μ c A) (k : HeightBound μ b B) :
    HeightBound μ (1+(c+b)) (fromBlocks A 0 0 B) := by
  rw [show fromBlocks A 0 0 B = fromRows (fromCols A 0) (fromCols 0 B) by
    ext (i|i) (j|j) <;> rfl]
  apply rows
  · exact h.pad Sum.inl_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; exact (hj ⟨_,rfl⟩).elim; rfl)
  · exact k.pad Sum.inr_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; rfl; exact (hj ⟨_,rfl⟩).elim)

lemma split {R : Bool → Type} [∀ i, Fintype (R i)]
    (M : Matrix (Sigma R) Y ℂ) (h : ∀ i, HeightBound μ c (M.submatrix (Sigma.mk i) id)) :
    HeightBound μ (1+(c+c)) M := by
  let f : Sigma R → R false ⊕ R true
    | ⟨false,x⟩ => .inl x
    | ⟨true,x⟩ => .inr x
  have hf : Injective f := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> simp [f]
  have k := ((h false).rows (h true)).submatrix hf injective_id
  convert k using 1
  ext ⟨_|_,_⟩ _ <;> rfl

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)]
    (g : ∀ i, Gen (R i)) (h : ∀ i, HeightBound μ c (g i).mat) :
    HeightBound μ (1+(c+c)) (Gen.sigma g).mat :=
  split _ fun i =>
    (h i).pad (PortLayout.tag_injective (fun i => (g i).portLayout) i)
      (Gen.sigma_mat_tag g i)
      (Gen.sigma_mat_eq_zero g i)

end HeightBound

/-! ## Validity -/

namespace RowTest

/-- Validity of a test with room bound d, price error e and cost c. -/
structure Valid (r : RowTest X) (μ : Places.Law) (d e c : ℝ) : Prop where
  one : 1 ≤ d
  score : r.g.portLayout.net.At 0 r.score
  rad : r.g.portLayout.rad ≤ e
  room : r.HasRoom d
  paid : MatrixHeight.MeanBound μ c r.g.mat
  small (σ) : (r.eval σ).Small e d

lemma Valid.mono {r : RowTest X} (h : r.Valid μ d e c)
    {d' e' c'} (hd : d ≤ d') (he : e ≤ e') (hc : c ≤ c') : r.Valid μ d' e' c' :=
  ⟨h.one.trans hd, h.score, h.rad.trans he, r.hasRoom_mono h.room hd, h.paid.mono hc,
    fun σ => (h.small σ).mono he hd⟩

lemma Valid.e0 {r : RowTest X} (h : r.Valid μ d e c) : 0 ≤ e :=
  r.g.portLayout.rad_nonneg.trans h.rad

lemma Valid.c0 {r : RowTest X} (h : r.Valid μ d e c) : 0 ≤ c := h.paid.nonneg

lemma Valid.rows {r : RowTest X} (h : r.Valid μ d e c) (f : Y → X) (hf : Injective f) :
    (r.rows f hf).Valid μ d e c :=
  ⟨h.one, h.score, h.rad, r.hasRoom_rows f hf h.room, h.paid.submatrix hf injective_id,
    fun σ => (h.small σ).rows f hf⟩

lemma Valid.push {r : RowTest X} (h : r.Valid μ d e c)
    (M : Matrix Y X ℂ) (hM : Surj M) (hf : ∀ σ : Places.Arch, ∀ i j, σ (M i j) = M i j)
    {b} (hm : HeightBound μ b M) :
    (r.push M hM).Valid μ d e (b+c) :=
  ⟨h.one, h.score, h.rad, r.hasRoom_push M hM h.room, hm.mul h.paid,
   fun σ => by rw [r.eval_push _ _ σ (hf σ)]; exact (h.small σ).push M hM⟩

omit [Fintype X] in
lemma ofPort (g : Gen X) :
    g.Small 0 (Fintype.card g.portLayout.port) := by
  have h := (Gen.Small.pulse g.portLayout.net).push g.mat g.surj
  have e : (Gen.pulse g.portLayout.net).push g.mat g.surj = g := by
    cases g
    simp only [Gen.push, Gen.pulse, Matrix.mul_one] <;> rfl
  rwa [e] at h

lemma valid_port (r : RowTest X) (score : r.g.portLayout.net.At 0 r.score)
    (hp : HeightBound μ c r.g.mat) :
    r.Valid μ (Fintype.card r.g.portLayout.port) r.g.portLayout.rad c :=
  ⟨by exact_mod_cast Fintype.card_pos, score, le_rfl, r.hasRoom_port, hp,
    fun _ => (ofPort (r.eval _)).mono r.g.portLayout.rad_nonneg le_rfl⟩

/-- Overhead factor on d for binary combination when at most n sites. -/
def overhead (n : ℕ) : ℝ := 2 + 2^(2*n)

lemma overhead_two (n : ℕ) : 2 ≤ overhead n :=
  le_add_of_nonneg_right (pow_nonneg zero_le_two _)

lemma sites_sigma {R : Bool → Type} (rs : ∀ i, RowTest (R i))
    {n : ℕ} (hn : ∀ i, (rs i).g.portLayout.sites.card ≤ n) :
    (sigma rs).g.portLayout.sites.card ≤ 2*n := by
  apply (Finset.card_le_card (PortLayout.sites_sigma_subset (fun i => (rs i).g.portLayout))).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  simp [two_mul]


set_option maxHeartbeats 800000 in
lemma valid_sigma {R : Bool → Type} [∀ i, Fintype (R i)] (rs : ∀ i, RowTest (R i))
    (h : ∀ i, (rs i).Valid μ d e c)
    {n : ℕ} (hn : ∀ i, (rs i).g.portLayout.sites.card ≤ n) :
    (sigma rs).Valid μ (overhead n * d) (5*e) (1+(c+c)) := by
  have d0 := zero_le_one.trans (h true).one
  have e0 := (h true).e0
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_two.trans (overhead_two n)) (h true).one,
    at_sigma rs (fun i => (h i).score), ?_, ?_, HeightBound.sigma _ (fun i => (h i).paid), ?_⟩
  · exact (PortLayout.rad_sigma_le _ (fun i => (h i).rad)).trans (by linarith)
  · apply (sigma rs).hasRoom_mono (hasRoom_sigma_bool rs d0 (fun i => (h i).room))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two (sites_sigma rs hn)).trans
      (le_add_of_nonneg_left zero_le_two)) d0
  · intro σ
    rw [eval_sigma]
    apply (Gen.Small.sigma (fun i => (h i).small σ) e (fun i => (h i).rad)).mono
    · have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      nlinarith
    · simpa [two_mul] using mul_le_mul_of_nonneg_right (overhead_two n) d0

end RowTest

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Selection
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Filter Places Presentation
open scoped Topology

/-- ThermalScale data are prescribed (independent of price samples). -/
abbrev Plan.sky (p : Plan) (n : ℕ) : ThermalScale ℕ where
  U := cloud
  eps := p.t n
  temp := p.t n
  eps_pos := p.t_pos n
  eps_lim := p.t_small n
  temp_le _ := le_rfl
  temp_pos := p.t_pos n

abbrev Rack.post (X : Rack) (p : Plan) (n : ℕ) : ThermalReg (p.sky n) := (X n).post _

structure SelectedScales (p : Plan) where
  I : Type
  V : Ultrafilter I
  n : I → ℕ
  tendsto : Tendsto n V p.U
  σ : I → p.P → ℕ → Arch
  mem (i s b) : σ i s b ∈ p.packet (n i) s
  price (i : I) (s : p.P) (b : ℕ) : ThermalPrice.Thermal (p.t (n i) b)

namespace SelectedScales

variable {p : Plan} (f : SelectedScales p)

/-- Each sample sequence furnishes a cloud environment. -/
abbrev env (i : f.I) (s : p.P) : Env ℕ where
  U := cloud
  eps := p.t (f.n i)
  eps_pos := p.t_pos (f.n i)
  eps_zero := p.t_small (f.n i)
  t := p.t (f.n i)
  t_le _ := le_rfl
  price := f.price i s
  side _ := .east

lemma eventually {Q : ℕ → Prop} (h : ∀ᶠ n in p.U, Q n) :
    ∀ᶠ i in f.V, Q (f.n i) := f.tendsto.eventually h

lemma eventually_iff {Q : ℕ → Prop} :
    (∀ᶠ i in f.V, Q (f.n i)) ↔ ∀ᶠ n in p.U, Q n := by
  refine ⟨fun h => ?_, f.eventually⟩
  by_contra hn
  have g : ∀ᶠ n in p.U, ¬ Q n := Ultrafilter.eventually_not.mpr hn
  obtain ⟨_,h₁,h₂⟩ := (h.and (f.eventually g)).exists
  exact h₂ h₁

lemma K_grows : Tendsto (fun i => p.K (f.n i)) f.V atTop := p.K_grows.comp f.tendsto
lemma h_grows : Tendsto (fun i => p.h (f.n i)) f.V atTop := p.h_grows.comp f.tendsto

/-- Cheap mean cost gives a favorable bound for prescribed observables
along every selected packet. -/
def Focus : Prop :=
  ∀ (c : ℕ → ℕ → Place → ℝ),
    (∀ᶠ n in p.U, ∀ᶠ b in cloud, Light (c n b) ∧ ∀ v, 0 ≤ c n b v) →
    p.Cheap (fun n b => (p.μ n).mean (c n b)) →
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud,
      p.t (f.n i) b * c (f.n i) b (.arch (f.σ i s b)) ≤ 1 / p.h (f.n i) ^ 6

/-- Convenience principle: choose the payment functions in a height bound. -/
lemma Focus.choose {f : SelectedScales p} (h : f.Focus)
    (r : ℕ → ℕ → Place → ℝ → Prop)
    {d : ℕ → ℕ → ℝ} (hd : p.Cheap d)
    (hr : ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      ∃ c, Light c ∧ (∀ v, 0 ≤ c v) ∧ (p.μ n).mean c ≤ d n b ∧ (∀ v, r n b v (c v))) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud, ∃ x, 0 ≤ x ∧
      p.t (f.n i) b * x ≤ 1 / p.h (f.n i) ^ 6 ∧ r (f.n i) b (.arch (f.σ i s b)) x := by
  obtain ⟨c, hc⟩ := (hr.mono fun _ hn => hn.choice).choice
  have hc₁ := hc.mono fun _ hn => hn.mono fun _ hb => And.intro hb.1 hb.2.1
  have hc₂ := hd.mono (hc.mono fun _ hn => hn.mono fun _ hb => hb.2.2.1)
  filter_upwards [h c hc₁ hc₂, f.eventually hc] with i hi ei s
  filter_upwards [hi s, ei] with b hb eb
  exact ⟨_, eb.2.1 _, hb, eb.2.2.2 _⟩

end SelectedScales

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowAgreement
section

/-! # Packet matching criterion on arithmetic rows (§K5)

This is an input for the arithmetic compiler. It suffices to arrange a
coupling tested just on certain prescribed row probes (not on arbitrary
positive-primitive expressions that may vary after seeing samples).
The compiler is responsible for showing *which* distance comparisons
this licenses; selection is responsible for setting up the matching in
the first place.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Presentation Calibration Filter

variable {p : Plan}

/-- Samples agree on prescribed row tests satisfying the validity
and cost bounds. Agreement is up to an error decaying relative to
the dimension allowance d. -/
def Matched (f : SelectedScales p) : Prop :=
  ∀ (X : ℕ → ℕ → Type) [∀ n b, Fintype (X n b)] (r : ∀ n b, RowTest (X n b))
    (d e c : ℕ → ℕ → ℝ),
    p.Fits d → p.Budget e → p.Cheap c →
    (∀ᶠ n in p.U, ∀ᶠ b in cloud, (r n b).Valid (p.μ n) (d n b) (e n b) (c n b)) →
    ∀ᶠ i in f.V, ∀ s s', ∀ᶠ b in cloud,
      |((r (f.n i) b).eval (f.σ i s b)).total ⟨_, f.price i s b, .east⟩ -
       ((r (f.n i) b).eval (f.σ i s' b)).total ⟨_, f.price i s' b, .east⟩|
       ≤ d (f.n i) b / p.h (f.n i)^4

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.DirectSum
section

/-!
# Direct sums of presentation representatives

A register-indexed family (possibly asymptotically unbounded length) of
states has a candidate batch or direct sum, which we also want to manipulate
as one state, with the lattice, tensor and arrow calculus intact. Here we work
at the level of representatives. We provide a **predicate**, the candidate being
an explicit argument. Thus e.g. the batch after applying a family of gates can
be inferred by pushing the batch by the blocked matrix, rather than needing
a general direct-sum operator defined on arbitrary families.

The predicate essentially requires **literal** arrows along
component inclusions and projections. We can operate on such arrows uniformly,
while a volume-based defect allowed in each arrow would not work so well.
This file covers lattice/arrow operations on batch representatives, the
raw volume estimate of the tagged batch and scalar transfer.
The general transfers of volume and metric will come later.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Matrix Filter
open scoped Kronecker

/-! ### Component inclusions and projections -/

section
variable {J : Type*} [DecidableEq J]
variable (X : Type*) [DecidableEq X]

/-- Projection onto component j. -/
def eye (j : J) : Matrix X (J × X) ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix (Prod.mk j) id

/-- Inclusion from component j. -/
def pin (j : J) : Matrix (J × X) X ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix id (Prod.mk j)

lemma eye_apply (j : J) (x y) : eye X j x y = if (j,x) = y then 1 else 0 := Matrix.one_apply
lemma pin_apply (j : J) (x y) : pin X j x y = if x = (j,y) then 1 else 0 := Matrix.one_apply

variable [Fintype X]

lemma pin_mulVec (j : J) (x : X → ℂ) (k y) :
    (pin X j *ᵥ x) (k,y) = if k = j then x y else 0 := by
  simp [mulVec, dotProduct, pin_apply, ite_and]

variable [Fintype J]

lemma eye_mulVec (j : J) (x : J × X → ℂ) (y) :
    (eye X j *ᵥ x) y = x (j,y) := by
  simp [mulVec, dotProduct, eye_apply]

lemma pin_eye (J) [Fintype J] [DecidableEq J] : ∑ j : J, pin X j * eye X j = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, eye_apply, pin_apply, ite_and, Matrix.one_apply]

variable {X} {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma eye_block (M : J → Matrix Y X ℂ) (j : J) :
    eye Y j * rowBlockDiagonal M = M j * eye X j := by
  ext y ⟨k,x⟩
  simp only [Matrix.mul_apply, eye_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp [rowBlockDiagonal_apply, ite_and]

lemma block_pin (M : J → Matrix Y X ℂ) (j : J) :
    rowBlockDiagonal M * pin X j = pin Y j * M j := by
  ext ⟨k,y⟩ x
  simp [Matrix.mul_apply, pin_apply, rowBlockDiagonal_apply, ite_and]
  split <;> simp_all

end

variable {ι : Type} {W : Env ι}

abbrev Index (J : Reg ι) := ∀ i, J i
instance (J : Reg ι) : Nonempty (Index J) := ⟨fun _ => Classical.ofNonempty⟩

/-- Representative at register dimension scale. -/
abbrev Sample (W : Env ι) (X : Reg ι) := Rep W X.bulk X

lemma dim_one_le (J : Reg ι) (i) : 1 ≤ J.dim i :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma fits (W : Env ι) (J X : Reg ι) : W.Fits X.bulk (J.prod X).bulk :=
  Pace.fits_of_le fun i => by
    rw [Reg.bulk_prod, Bulk.mul_apply]
    exact le_mul_of_one_le_left (X.bulk.pos i).le (dim_one_le J i)

lemma fits_more (J : Reg ι) {X Y : Reg ι} (h : W.Fits X.bulk Y.bulk) :
    W.Fits (J.prod X).bulk (J.prod Y).bulk := by
  rw [Reg.bulk_prod, Reg.bulk_prod]
  exact (W.fits_refl _).mul h

/-- A family of representatives p laced to a batch q. -/
structure Laced (J X : Reg ι) (p : Index J → Sample W X) (q : Sample W (J.prod X)) : Prop where
  curtain : ∃ f : ∀ i, J i → PP (X i), ∀ j i, (p j).pp i = f i (j i)
  fromEye (j) : q.Lit ((p j).rescale (fits W J X)) (fun i => eye _ (j i))
  viaPin (j) : ((p j).rescale (fits W J X)).Lit q (fun i => pin _ (j i))

section
variable {d : Bulk ι} {X Y : Frame ι} [Kit]
  {p p' : Rep W d X} {q q' : Rep W d Y} {M : Mats Y X}

lemma lit_join (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.merge p' 1).Lit (q.merge q' 1) M := by
  apply Rep.merge_lit.mpr
  simp only [Pi.one_apply, Matrix.mul_one]
  exact ⟨h.post (Rep.lit_merge_left ..), k.post (Rep.lit_merge_right ..)⟩

lemma lit_meet (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.guardAlong p' 1).Lit (q.guardAlong q' 1) M := by
  apply Rep.lit_guardAlong.mpr
  simp only [Pi.one_apply, Matrix.one_mul]
  exact ⟨h.pre (Rep.guardAlong_lit_left ..), k.pre (Rep.guardAlong_lit_right ..)⟩

lemma lit_shift (h : p.Lit q M) (s : ℝ) :
    (p.shift s).Lit (q.shift s) M := by
  rw [Rep.shift, Rep.shift, Rep.push_lit]
  simp_rw [← dilation_mul]
  exact (Rep.lit_push ..).comp h

end

section
variable {c d e : Bulk ι} {X Y : Frame ι}

lemma rescale_merge (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.merge q M).rescale h = (p.rescale h).merge (q.rescale h) M := by
  apply Rep.ext; intro i; simp

lemma rescale_guard (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.guardAlong q M).rescale h = (p.rescale h).guardAlong (q.rescale h) M := by
  apply Rep.ext; intro i; simp

lemma rescale_shift (p : Rep W d X) (s : ℝ) (h : W.Fits d e) :
    (p.shift s).rescale h = (p.rescale h).shift s := by
  apply Rep.ext; intro i; simp

lemma rescale_push (p : Rep W d X) (M : Mats Y X) (hs : ∀ i, Surj (M i)) (h : W.Fits d e) :
    (p.push Y M hs).rescale h = (p.rescale h).push Y M hs := by
  apply Rep.ext; intro i; simp

lemma rescale_rescale (p : Rep W c X) (h : W.Fits c d) (k : W.Fits d e) :
    (p.rescale h).rescale k = p.rescale (h.trans k) := rfl

end

namespace Laced

variable [Kit] {J X Y : Reg ι} {p p' : Index J → Sample W X}
  {q q' : Sample W (J.prod X)}

lemma join (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).merge (p' j) 1) (q.merge q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).merge (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_merge]; exact lit_join (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_merge]; exact lit_join (h.viaPin j) (k.viaPin j)

lemma meet (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).guardAlong (p' j) 1) (q.guardAlong q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).guardAlong (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_guard]; exact lit_meet (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_guard]; exact lit_meet (h.viaPin j) (k.viaPin j)

lemma shift (h : Laced J X p q) (s : ℝ) :
    Laced J X (fun j => (p j).shift s) (q.shift s) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).shift (W.t i) s, fun j i => by simp [hf]⟩
  fromEye j := by rw [rescale_shift]; exact lit_shift (h.fromEye j) _
  viaPin j := by rw [rescale_shift]; exact lit_shift (h.viaPin j) _

lemma push (h : Laced J X p q) (e : W.Fits X.bulk Y.bulk)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i))) :
    Laced J Y (fun j => ((p j).rescale e).push Y _ (fun i => hs i (j i)))
      ((q.rescale (fits_more J e)).push (J.prod Y) _ hs') where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).push _ (hs i t), fun j i => by simp [hf]⟩
  fromEye j := by
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    simp_rw [eye_block]
    have H := (h.fromEye j).rescale (fits_more J e)
    rw [rescale_rescale] at H
    exact (Rep.lit_push _ Y _ (fun i => hs i (j i))).comp H
    all_goals exact W.fits_refl _
  viaPin j := by
    have H := (Rep.lit_push _ (J.prod Y) _ hs').comp ((h.viaPin j).rescale (fits_more J e))
    simp only [block_pin] at H
    rw [rescale_rescale] at H
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    exact H

end Laced

/-! ## Tagged sum as candidate -/

def Cheap (W : Pace ι) (J : Reg ι) : Prop :=
  W.Mild (fun i => Real.log (J.dim i))

section
variable {I X : Type} [Fintype I] [Nonempty I]

/-- Reindexed tagged sum. -/
abbrev sack (f : I → PP X) : PP (I × X) :=
  (PP.sigma f).reindex (Equiv.sigmaEquivProd I X)

lemma sack_size [Fintype X] (f : I → PP X) :
    (sack f).size = ∑ t, (f t).size := by
  rw [sack, PP.size_reindex, PP.size_sigma]

lemma sack_rad (f : I → PP X) {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    (sack f).portLayout.rad ≤ r :=
  PortLayout.rad_sigma_le _ h

lemma sack_vol [Fintype X] [Totals] (f : I → PP X) (b : VolumeData)
    {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    |(sack f).vol b - (∑ t, (f t).vol b) / Fintype.card I| ≤
      ((sack f).size / Fintype.card (I × X)) * r * Real.log (Fintype.card I) := by
  rw [sack_size]
  unfold sack PP.vol
  rw [Totals.reindex, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card X : ℝ), ← sub_div, abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ Fintype.card I * Fintype.card X by positivity),
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Totals.sigma b f h) (by positivity)

end

variable {J X : Reg ι}

lemma choose_worst (J : Reg ι) (f : ∀ i, J i → ℝ) : ∃ j : Index J, ∀ i t, f i t ≤ f i (j i) :=
  Classical.skolem.mp fun i => Finite.exists_max (f i)

variable {p : Index J → Sample W X} {f : ∀ i, J i → PP (X i)}

/-- Lacing by tagged sum. First construct the representative. -/
abbrev parcel (hf : ∀ j i, (p j).pp i = f i (j i)) : Sample W (J.prod X) where
  pp i := sack (f i)
  size := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).size)
    apply (p j).size.of_le
    intro i
    rw [hf, sack_size, Reg.bulk_prod, Bulk.mul_apply]
    simp only [Reg.bulk_apply]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (X.dim_pos i).le
    rw [div_le_iff₀' (J.dim_pos i)]
    exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])
  rad := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
    apply (p j).rad.of_le
    intro i
    rw [hf]
    exact div_le_div_of_nonneg_right (sack_rad _ (hj i)) (W.eps_pos i).le

open Topology

lemma parcel_vol [Totals] (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    (parcel hf).vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
  let s i := (sack (f i)).size / (J.prod X).dim i
  have hm : W.Mild s := (parcel hf).size
  have h := (hm.mul (p j).rad (fun i => div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)).mul hc
    (fun i => Real.log_nonneg (dim_one_le J i))
  simp only [hf] at h
  have t := h.tendsto (fun i => mul_nonneg (mul_nonneg
    (div_nonneg (PP.size_nonneg _) ((J.prod X).dim_pos i).le)
    (div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)) (Real.log_nonneg (dim_one_le J i)))
  rw [Rep.vol, trim_eq_iff]
  apply squeeze_zero_norm _ t
  intro i
  rw [Real.norm_eq_abs, ← mul_assoc, mul_left_comm (W.eps i), mul_comm (W.eps i),
    div_mul_cancel₀ _ (W.eps_pos i).ne']
  exact sack_vol (f i) (W.bell i) (hj i)

/-! ## Scalar array transfer -/

/-- Averages on batch indices. -/
def Mean (U : Filter ι) (J : Reg ι) (x : Index J → ℝ) (a : ℝ) : Prop :=
  ∃ r : ∀ i, J i → ℝ, (∀ j, Tendsto (fun i => r i (j i)) U (𝓝 (x j))) ∧
    Tendsto (fun i => (∑ t, r i t) / J.dim i) U (𝓝 a)

namespace Mean

variable {U : Filter ι} {x y : Index J → ℝ} {a b : ℝ}

lemma const (c : ℝ) : Mean U J (fun _ => c) c := by
  refine ⟨(fun _ _ => c), fun _ => tendsto_const_nhds,
    tendsto_const_nhds.congr fun i => ?_⟩
  simp [Frame.dim]

lemma add (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j + y j) (a+b) := by
  obtain ⟨r, hr, hr'⟩ := h
  obtain ⟨s, hs, hs'⟩ := k
  refine ⟨(fun i t => r i t + s i t), fun j => (hr j).add (hs j), ?_⟩
  simpa only [Finset.sum_add_distrib, add_div] using hr'.add hs'

lemma mul (h : Mean U J x a) (c : ℝ) :
    Mean U J (fun j => c * x j) (c*a) := by
  obtain ⟨r, hr, hr'⟩ := h
  refine ⟨(fun i t => c * r i t), fun j => (hr j).const_mul c, ?_⟩
  simpa only [← Finset.mul_sum, mul_div_assoc] using hr'.const_mul c

lemma sub (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j - y j) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma sum {K : Type*} (s : Finset K) (x : K → Index J → ℝ) (a : K → ℝ)
    (h : ∀ k, Mean U J (x k) (a k)) :
    Mean U J (fun j => ∑ k ∈ s, x k j) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (U := U) (J := J) 0
  | insert w s hw ih =>
    simp only [Finset.sum_insert hw]
    exact (h w).add ih

variable [U.NeBot]

lemma le_some (h : Mean U J x a) : ∃ j, a ≤ x j := by
  obtain ⟨r, hr, k⟩ := h
  obtain ⟨j, hj⟩ := choose_worst J r
  refine ⟨j, le_of_tendsto_of_tendsto' k (hr j) (fun i => ?_)⟩
  rw [div_le_iff₀' (J.dim_pos i)]
  exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])

lemma le (h : Mean U J x a) (k : Mean U J y b) (g : ∀ j, x j ≤ y j) : a ≤ b := by
  obtain ⟨j, hj⟩ := (h.sub k).le_some
  exact sub_nonpos.mp (hj.trans (sub_nonpos.mpr (g j)))

lemma unique (h : Mean U J x a) (k : Mean U J x b) : a = b :=
  le_antisymm (h.le k fun _ => le_rfl) (k.le h fun _ => le_rfl)

open MeasureTheory

/-- Integrate an antitone family; the one-sided limit inequality suffices,
so no uniform tail control needed. -/
lemma integral_le
    {F : Index J → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, Mean U J (fun j => F j t) (g t))
    (hmono : ∀ j, Antitone (F j)) (hnn : ∀ j t, 0 ≤ F j t)
    (hi : ∀ j, IntegrableOn (F j) (Set.Ioi 0) volume)
    (hg : IntegrableOn g (Set.Ioi 0) volume)
    (hx : Mean U J x a) (hf : ∀ j, (∫ t in Set.Ioi 0, F j t) ≤ x j) :
    (∫ t in Set.Ioi 0, g t) ≤ a := by
  suffices ∀ δ : ℝ, 0 < δ → (∫ t in Set.Ioi 0, g t) ≤ δ * g 0 + a by
    have hc : Tendsto (fun δ => δ * g 0 + a) (𝓝[>] 0) (𝓝 a) := by
      have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.mul_const (g 0)).add_const a
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono this)
  intro δ hδ
  have hma : AntitoneOn (fun t => g (δ*t)) (Set.Ici 0) :=
    fun _ _ _ _ e => (h _).le (h _) (fun j => hmono j (mul_le_mul_of_nonneg_left e hδ.le))
  have nn (t) : 0 ≤ g (δ*t) := (const 0).le (h _) fun j => hnn j _
  have hs := hma.summable_of_integrableOn_Ioi_zero
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa)) (fun t _ => nn t)
  have hit := hma.integral_le_tsum hs (fun t _ => nn t)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, hs.tsum_eq_zero_add,
    Nat.cast_zero, mul_zero] at hit
  rw [inv_mul_le_iff₀ hδ, mul_add] at hit
  apply hit.trans
  apply add_le_add le_rfl
  apply le_of_tendsto' (((summable_nat_add_iff 1).mpr hs).hasSum.tendsto_sum_nat.const_mul δ)
  intro n
  apply ((sum _ (fun i j => F j (δ * ↑(i+1 : ℕ))) _ (fun i => h _)).mul δ).le hx
  intro j
  have anti : Antitone (fun t => F j (δ*t)) :=
    fun _ _ e => hmono j (mul_le_mul_of_nonneg_left e hδ.le)
  have e := (anti.antitoneOn (Set.Icc 0 (n : ℝ))).sum_range_le_integral
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa using hi j)) (fun t _ => hnn j _)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, le_inv_mul_iff₀ hδ] at e
  exact e.trans (hf j)

end Mean

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumTransfer
section

/-!
# Volume transfer for laced batches

If we have two laced batches of the same representatives, and the batch
index type isn't too big, we can get literal arrows between the batches in
both directions: just sum the arrows through the components.

For this comparison we can **uniformize** expense bounds: among finitely
many upper rays (possible budgets), choose an inclusion-minimum. Then use
the TP sum rule. Comparing with tagged direct sum yields transfer of
volume; volume of any batch can now be read as a limit of averages.

The arrow comparison here is for the same representatives on components!
Transfer of relations *modulo* representative equivalence uses a different
argument via volume comparisons, below. We also give another basic batch:
repeating a representative arbitrarily many times (by tensoring).

`Tabulates J x y` is the Cell-level predicate. We deduce transfer of
metric estimates by integrating call transfers. For compatibility
with pushes, see `Tabulates.push`. Compatibility with repeat
will use the representative result here and the representative
description of tensor.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Tensor Matrix Filter
open scoped Kronecker

variable {ι : Type} {W : Env ι} {J : Reg ι}

section

variable {d : Bulk ι} {X Y : Frame ι}
  (p : Rep W d X) (q : Rep W d Y)
  (M : ∀ i, J i → Matrix (Y i) (X i) ℂ)

/-- Summing literal arrows indexed by a cheap set. -/
lemma lit_sum (hc : Cheap W.toPace J)
    (h : ∀ j : Index J, p.Lit q (fun i => M i (j i))) :
    p.Lit q (fun i => ∑ t, M i t) := by
  let budgets (i) (t : J i) : UpperSet ℝ :=
    ⟨{a | ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E a ∧
        (p.pp i).Action (q.pp i) (M i t) E}, by
      rintro _ _ hab ⟨E, ha, hE⟩
      exact ⟨E, ha.mono (W.t_pos i) hab, hE⟩⟩
  choose j hj using fun i => Finite.exists_max (budgets i)
  obtain ⟨a, ha, k⟩ := h j
  have b : W.Mild (fun i => bits (J i)) := by
    simpa only [bits, Nat.card_eq_fintype_card, Real.logb, div_eq_inv_mul, Frame.dim] using
      Pace.Mild.const_mul hc (show 0 ≤ (Real.log 2)⁻¹ by positivity)
  let r i := 2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i
  have rM : W.Mild (fun i => r i / W.eps i) := by
    -- Same accounting as in Cost's kit argument.
    simp only [r, add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact ((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t
  refine ⟨fun i => a i + r i * bits (J i), ?_, ?_⟩
  · simpa only [add_div, div_mul_eq_mul_div] using ha.add (rM.mul b (fun i => bits_nonneg _))
  · filter_upwards [k] with i hi
    have all (t) : ∃ E, Cost (W.t i) (p.pp i).portLayout (q.pp i).portLayout E (a i) ∧
        (p.pp i).Action (q.pp i) (M i t) E :=
      hj i t hi
    choose E he he' using all
    exact ⟨_, Cost.sum (W.t_pos i) he, PP.action_sum _ (fun t _ => he' t)⟩

end

section
variable {X : Reg ι} {p : Index J → Sample W X} {q q' : Sample W (J.prod X)}

lemma Laced.lit [Kit] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.Lit q' 1 :=
  (lit_sum (J := J) q q' (fun i t => pin (X i) t * eye (X i) t) hc
    (fun j => (k.viaPin j).comp (h.fromEye j))).congr
    (.of_forall fun i => pin_eye (X i) (J i))

lemma Laced.unique [Sound] (h : Laced J X p q) (k : Laced J X p q')
    (hc : Cheap W.toPace J) : q.lat = q'.lat :=
  le_antisymm (h.lit k hc).lat_le (k.lit h hc).lat_le

end

/-! ### Lacing the tagged sum -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (f : I → PP X) (j : I)

lemma sack_eye :
    (sack f).Action (f j) (eye X j) (PortLayout.tagOut (fun t => (f t).portLayout) j) := by
  intro v x hx
  have hy := (PP.sol_reindex ..).mp hx
  have hz := PP.sigma_out f j hy
  rw [probe_mulVec] at hz
  rw [show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact hz

lemma sack_pin :
    (f j).Action (sack f) (pin X j) (PortLayout.tagIn (fun t => (f t).portLayout) j) := by
  intro v x hx
  apply (PP.sol_reindex (PP.sigma f) (Equiv.sigmaEquivProd I X) ..).mpr
  have hy := PP.sigma_in f j hx
  have e : ((pin X j *ᵥ x) ∘ Equiv.sigmaEquivProd I X) = (probe (Sigma.mk j))ᵀ *ᵥ x := by
    ext ⟨k,y⟩
    change (pin X j *ᵥ x) (k,y) = _
    rw [pin_mulVec]
    by_cases h : k = j
    · subst k
      simp [mulVec, dotProduct, probe_apply]
    · simp [mulVec, dotProduct, probe_apply, h, Ne.symm h]
  rwa [e]

end

section
variable {X : Reg ι} {p : Index J → Sample W X}

lemma laced_parcel {f : ∀ i, J i → PP (X i)}
    (hf : ∀ j i, (p j).pp i = f i (j i)) :
    Laced J X p (parcel hf) where
  curtain := ⟨_, hf⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagOut (W.t i) (fun t => (f i t).portLayout) (j i), sack_eye (f i) (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, hf]
    exact ⟨_, Cost.tagIn (W.t i) (fun t => (f i t).portLayout) (j i), sack_pin (f i) (j i)⟩

lemma Laced.vol [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    {f : ∀ i, J i → PP (X i)} (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    q.vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  rw [← Rep.vol_lat, h.unique (laced_parcel hf) hc, Rep.vol_lat, parcel_vol hf hc]

lemma Laced.mean [Sound] {q : Sample W (J.prod X)} (h : Laced J X p q)
    (hc : Cheap W.toPace J) {x : Index J → ℝ} {a : ℝ}
    (hp : ∀ j, ShiftedLattice.vol (p j).lat = algebraMap ℝ _ (x j))
    (hq : ShiftedLattice.vol q.lat = algebraMap ℝ _ a) :
    Mean W.U J x a := by
  obtain ⟨f,hf⟩ := h.curtain
  refine ⟨fun i t => (f i t).vol (W.bell i), fun j => ?_, ?_⟩
  · have k := hp j
    simpa only [vol_floor_lat, hf, trim_tendsto_iff] using k
  · rwa [← trim_tendsto_iff, ← h.vol hf hc, ← Rep.vol_lat]

end

/-! ### Lacing a repeat -/

section
variable {I X : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [DecidableEq X]

omit [DecidableEq I] [DecidableEq X] in
lemma sol_repeat (p : PP X) (s : ℝ) (v : I × p.portLayout.port → ℂ) (x : I × X → ℂ) :
    ((PP.wire s I).prod p).Sol v x ↔ ∀ j : I, p.Sol (fun a => v (j,a)) (fun i => x (j,i)) :=
  (PP.sol_prod_swap ..).trans (p.sol_prod_wire_right s (v ∘ Prod.swap) (x ∘ Prod.swap))

lemma repeat_eye (p : PP X) (s : ℝ) (j : I) :
    ((PP.wire s I).prod p).Action p (eye _ j) (probe (Prod.mk j)) := by
  intro v x hx
  rw [probe_mulVec, show eye X j *ᵥ x = fun y => x (j,y) from funext (eye_mulVec _ _ _)]
  exact (sol_repeat p s v x).mp hx j

lemma repeat_pin (p : PP X) (s : ℝ) (j : I) :
    p.Action ((PP.wire s I).prod p) (pin _ j) (probe (Prod.mk j))ᵀ := by
  intro v x hx
  rw [probe_transpose_mulVec (Prod.mk_right_injective j)]
  apply (sol_repeat p s _ _).mpr
  intro k
  by_cases h : k = j
  · subst k
    simpa only [(Prod.mk_right_injective j).extend_apply, pin_mulVec, ↓reduceIte] using hx
  · have e : (fun a => Function.extend (Prod.mk j) v (0 : I × p.portLayout.port → ℂ) (k,a)) = 0 :=
      funext fun a => Function.extend_apply' _ _ _ (by simp [Ne.symm h])
    rw [e]
    simp only [pin_mulVec, ite_eq_right h]
    exact p.sol_zero

omit [DecidableEq I] in
lemma repeat_cost (t s : ℝ) (m : PortLayout) (j : I) :
    Cost t ((PortLayout.atom s I).prod m) m (probe (Prod.mk j)) 0 :=
  Cost.probe t (Prod.mk_right_injective j) (fun z _ _ h => ⟨(PortLayout.atom s I).net.refl z j, h⟩)

end

lemma laced_repeat (J X : Reg ι) (p : Sample W X) (q : Sample W (J.prod X))
    (e : ∀ i, q.pp i = (PP.wire 0 (J i)).prod (p.pp i)) :
    Laced J X (fun _ => p) q where
  curtain := ⟨fun i _ => p.pp i, fun _ _ => rfl⟩
  fromEye j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, repeat_cost _ _ (p.pp i).portLayout (j i), repeat_eye (p.pp i) _ (j i)⟩
  viaPin j := Rep.lit_of_cost_zero fun i => by
    rw [Rep.rescale_pp, e]
    exact ⟨_, (repeat_cost _ _ (p.pp i).portLayout (j i)).transpose, repeat_pin (p.pp i) _ (j i)⟩
    all_goals exact W.fits_refl _

/-! ## Cell-level batches -/

open ShiftedLattice

variable [Sound] {X Y : ThermalReg W.thermalScale}

/-- Candidate direct sum across the index register. -/
def Tabulates (J : Reg ι) (x : Index J → Cell W X)
    (y : Cell W ((J.post W).prod X)) : Prop :=
  ∃ p q, Laced J X p q ∧ (∀ j, (p j).lat = (x j).val) ∧ q.lat = y.val

namespace Tabulates

variable {x x' : Index J → Cell W X} {y y' : Cell W ((J.post W).prod X)}

lemma sup (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊔ x' j) (y ⊔ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.join k, fun j => ?_, ?_⟩
  · rw [Rep.merge_lat, hp, hr, Lat.merge_one, Cell.val_sup]
  · rw [Rep.merge_lat, hq, hs, Lat.merge_one, Cell.val_sup]

lemma inf (h : Tabulates J x y) (k : Tabulates J x' y') :
    Tabulates J (fun j => x j ⊓ x' j) (y ⊓ y') := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  obtain ⟨r,s,k,hr,hs⟩ := k
  refine ⟨_, _, h.meet k, fun j => ?_, ?_⟩
  · rw [Rep.guardAlong_lat, hp, hr, Lat.guardAlong_one, Cell.val_inf]
  · rw [Rep.guardAlong_lat, hq, hs, Lat.guardAlong_one, Cell.val_inf]

lemma shift (h : Tabulates J x y) (s : ℝ) :
    Tabulates J (fun j => ShiftedLattice.shift (x j) s) (ShiftedLattice.shift y s) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.shift s, fun j => ?_, ?_⟩
  · rw [Rep.shift_lat, hp, Cell.val_shift]
  · rw [Rep.shift_lat, hq, Cell.val_shift]

lemma push (h : Tabulates J x y) (e : W.Fits X.bulk Y.bulk)
    {z : Index J → Cell W Y} {w : Cell W ((J.post W).prod Y)}
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i)))
    (hz : ∀ j, ((x j).val.rescale e).push Y.toFrame _ (fun i => hs i (j i)) = (z j).val)
    (hw : (y.val.rescale (fits_more J e)).push (J.prod Y) _ hs' = w.val) :
    Tabulates J z w := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  refine ⟨_, _, h.push e M hs hs', fun j => ?_, ?_⟩
  · rw [Rep.push_lat, Rep.rescale_lat, hp, hz]
  · rw [Rep.push_lat, Rep.rescale_lat, hq, hw]

lemma volume (h : Tabulates J x y) (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => vol (x j)) (vol y) := by
  obtain ⟨p,q,h,hp,hq⟩ := h
  apply h.mean hc
  · intro j
    rw [hp, ← Cell.liftH_vol, liftH_ht]
  · rw [hq, ← Cell.liftH_vol, liftH_ht]

lemma gap (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J) :
    Mean W.U J (fun j => ShiftedLattice.gap (x j) (x' j)) (ShiftedLattice.gap y y') :=
  ((h.sup k).volume hc).sub (k.volume hc)

lemma le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (g : ∀ j, x j ≤ x' j) : y ≤ y' :=
  gap_le_zero.mp ((h.gap k hc).le (.const 0) fun j => gap_le_zero.mpr (g j))

lemma unique (h : Tabulates J x y) (k : Tabulates J x y') (hc : Cheap W.toPace J) :
    y = y' :=
  le_antisymm (h.le k hc fun _ => le_rfl) (k.le h hc fun _ => le_rfl)

lemma strip (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {r : ℝ} (g : ∀ j, Strip (x j) (x' j) r) : Strip y y' r :=
  ⟨h.le (k.shift r) hc fun j => (g j).1,
   k.le (h.shift r) hc fun j => (g j).2⟩

lemma calls (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    (s : ℝ) : Mean W.U J (fun j => call (x j) (x' j) s) (call y y' s) :=
  k.gap (h.shift s) hc

/-- Transfer of metric estimates with a constraint on the mean.
No uniform bound or tail control on the family is required. -/
lemma dist_sq_le (h : Tabulates J x y) (k : Tabulates J x' y') (hc : Cheap W.toPace J)
    {a : Index J → ℝ} {b : ℝ} (hm : Mean W.U J a b)
    (g : ∀ j, dist (x j) (x' j) ^ 2 ≤ a j) :
    dist y y' ^ 2 ≤ b := by
  rw [Priced.dist_sq, ← le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Mean.integral_le (F := fun j t => call (x j) (x' j) t + call (x' j) (x j) t)
    (hx := hm.mul 2⁻¹)
  · exact fun t => (h.calls k hc t).add (k.calls h hc t)
  · exact fun _ => (call_anti ..).add (call_anti ..)
  · exact fun _ _ => add_nonneg (call_nonneg ..) (call_nonneg ..)
  · exact fun _ => (integrable_call ..).add (integrable_call ..)
  · exact (integrable_call ..).add (integrable_call ..)
  · intro j
    rw [le_inv_mul_iff₀ (by norm_num : (0:ℝ) < 2), ← Priced.dist_sq]
    exact g j

end Tabulates

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

end
end
