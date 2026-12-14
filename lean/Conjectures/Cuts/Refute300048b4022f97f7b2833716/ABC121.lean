import Mathlib.LinearAlgebra.Matrix.Rank
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC014
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC021
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC022
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC023
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC024
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC025
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC096
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC118
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC119
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC120
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC002
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC003
import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC013

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

set_option maxRecDepth 5200 in
set_option maxHeartbeats 320000 in
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) [LT Label] extends LooseProbeData K σ Label where
  h_sep : ∀ i j, i < j → σ.separation * h i ≤ h j
  saving : ∀ i, toLooseProbeData.Saves i

  D : Type

  Minus : Type

  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B

  R : Label → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Fintype a.D := a.finD
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : DecidableEq a.D := a.decD
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Nonempty a.D := a.inhD
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Fintype a.Minus := a.finMinus
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : DecidableEq a.Minus := a.decMinus
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Nonempty a.Minus := a.inhMinus
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Fintype a.Plus := a.finPlus
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : DecidableEq a.Plus := a.decPlus
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {Label : Type} [LT Label] (a : Data K σ Label) : Nonempty a.Plus := a.inhPlus

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

set_option maxRecDepth 5200 in
structure ResidueFields {size : ℕ} (d : Data K σ (Fin size)) (p : ℕ) [Fact p.Prime] (budget : ℝ) where
  red : 𝓞 K →+* ZMod p

  V : Type

  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin size → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa budget (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

abbrev Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] := ResidueFields d p σ.B

instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : Fintype a.V := a.finV
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : DecidableEq a.V := a.decV
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : Nonempty a.V := a.inhV
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : Fintype a.B := a.finB
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : DecidableEq a.B := a.decB
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (a : Residue d p) : Nonempty a.B := a.inhB

variable (d : Data K σ)

def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.StackTensor
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D

abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

abbrev X := d.Base × d.Row

def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, d.R i j (y j) (x j)) * z i l r c
    else 0

def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, f (d.R i j (y j) (x j))) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack, apply_ite f, map_mul, map_prod, map_zero]

def skeleton : Cost.Data K σ :=
  { d with
    toLooseProbeData := d.toLooseProbeData
    R := fun _ _ => 1
    det_ne := by simp
    small := by
      intro i j y x
      have := d.h_pos i
      have := σ.zeta_pos
      have hl : |((1 : Matrix d.D d.D ℤ) y x : ℝ)| ≤ 1 := by
        rw [Matrix.one_apply]
        split <;> simp
      exact hl.trans (Real.one_le_exp (by positivity)) }

lemma layout_supp : d.layout.supp ⊆ σ.scene.sites :=
  d.skeleton.layout_supp

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.DistinguishedTerm
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data
open OAI.NumberTheory.ABC.Cost.MarkedBound (diff_abv size_bound)
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Arith NumberField
open Real (exp log)
open Data

section

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)

def distinguished (i : Fin σ.N) (a : d.Alt) : d.X → K :=
  (algebraMap (𝓞 K) K) ∘ d.stack (d.spike i (d.probe i a))

lemma price_difference (i : Fin σ.N) (a : d.Alt)
    (H : ColdPrice K) (m : ℕ) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first - distinguished d i a)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1))) := by
  let tag (b : Bool) (j : Fin σ.N) (l : d.Alt) : d.Alt :=
    if b then
      if j = i ∧ l = d.first then a else d.first
    else if j.val < i.val then l else d.first
  have old_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag false j l) = d.old i.val j l := by
    simp only [old, tag, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : j.val < i.val
    · rw [ite_eq_left (Nat.lt_succ_of_lt hj), ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj, sub_self, ite_self]
  have new_tag (j : Fin σ.N) (l : d.Alt) :
      d.old (i.val + 1) j (tag true j l) =
        d.spike i (d.probe i d.first) j l - d.spike i (d.probe i a) j l := by
    by_cases h : j = i ∧ l = d.first
    · rcases h with ⟨rfl, rfl⟩
      simp [old, spike, tag]
    · simp [old, spike, tag, h]
  apply markedTensor_price_le (f := fun
    (b, ((α, x, (j, l, y, c), δ), r)) ↦ ((α, x, (j, tag b j l, y, c), δ), r))
  · 
    rintro s ⟨b, ⟨_, _, m₁, _⟩, _⟩ ⟨b', ⟨_, _, m₂, _⟩, _⟩
      ⟨hb, ⟨hα, hx, hm, hδ⟩, hr⟩
    refine ⟨⟨hα, hx, fun e => ?_, hδ⟩, hr⟩
    obtain rfl : b = b' := hb e
    obtain rfl : m₁ = m₂ := hm e
    rfl
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [U, U, map_stack_apply, map_stack_apply, old_tag]
  · rintro ⟨⟨α, x, ⟨j, l, y, c⟩, δ⟩, r⟩
    rw [Pi.sub_apply, distinguished, distinguished, U,
      map_stack_apply, map_stack_apply, map_stack_apply, new_tag]
    split
    · rw [Matrix.sub_apply, map_sub, mul_sub]
    · exact sub_self _

lemma abv_le {x : 𝓞 K} {r : ℝ}
    (v : Place K) (hx : ∀ w : InfinitePlace K, w x ≤ exp r) :
    v.abv x ≤ exp (Gauge.arch v r) := by
  cases v with
  | inf v =>
    rw [Gauge.arch_eq (by simp)]
    exact hx v
  | fin v =>
    have hv : ¬ (Place.fin v).IsInf := by simp
    rw [Gauge.arch_eq_zero hv, Real.exp_zero]
    exact FinPlace.abv_le_one v x

lemma transport_abv (v : Place K) (i : Fin σ.N) (y x : d.DN) :
    v.abv (∏ j, (d.R i j (y j) (x j) : K)) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4)) := by
  rw [map_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun j _ =>
    abv_le v (d.small i j (y j) (x j)))).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_nat_mul, ← Gauge.arch_const_mul]
  have hn : (σ.n : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ)).mpr σ.n_pos |>.ne'
  congr 2
  field_simp

lemma stack_abv (v : Place K) (z : d.Blocks) (cost : ℝ)
    (h : ∀ i a r c, v.abv ((algebraMap (𝓞 K) K) (z i a r c)) ≤
      exp (cost - Gauge.arch v (σ.zeta * d.h i / 4)))
    (x : d.X) :
    v.abv (((algebraMap (𝓞 K) K) ∘ d.stack z) x) ≤ exp cost := by
  obtain ⟨⟨α, x, ⟨i, a, y, c⟩, δ⟩, r⟩ := x
  rw [map_stack_apply]
  split
  · rw [map_mul]
    refine (mul_le_mul (transport_abv d v i y x) (h i a r c) (v.abv.nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, add_sub_cancel]
  · simpa using (Real.exp_pos cost).le

lemma distinguished_abv (v : Place K) (i : Fin σ.N) (a : d.Alt) (g : ℝ)
    (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g) :
    ∀ x, v.abv (distinguished d i a x) ≤ exp (g + Gauge.arch v (σ.zeta * d.h i / 4)) := by
  apply stack_abv d
  intro j l r c
  rw [spike]
  split
  · rename_i he
    obtain rfl := he.1
    rw [add_sub_cancel_right]
    exact h r c
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

lemma old_abv (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    ∀ x, v.abv (((algebraMap (𝓞 K) K) ∘ d.U i.val) x) ≤
      exp (Gauge.arch v (σ.zeta * d.h i / 4 / m)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  apply stack_abv d
  intro j a r c
  rw [old]
  split
  · rename_i hj
    rw [Matrix.sub_apply, map_sub]
    refine (diff_abv d.toLooseProbeData j a v r c).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_sub]
    apply Gauge.arch_mono v
    rw [le_sub_iff_add_le, le_div_iff₀ hm0]
    calc
      _ ≤ (4 * d.h j) * m :=
        mul_le_mul_of_nonneg_right (by
          have : σ.zeta * d.h j ≤ 1 * d.h j :=
            mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos j).le
          linarith only [this, d.h_pos j]) hm0.le
      _ ≤ σ.zeta * (σ.separation * d.h j) / 4 := by
        have : 16 * (m : ℝ) ≤ σ.zeta * σ.separation := by
          rw [Scale.separation, mul_add, mul_one, mul_div_cancel₀ _ σ.zeta_pos.ne']
          linarith only [show (m : ℝ) ≤ σ.mstar by exact_mod_cast hm', hm0, σ.zeta_pos]
        linarith only [mul_le_mul_of_nonneg_right this (d.h_pos j).le]
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d.h_sep j i hj) σ.zeta_pos.le) (by norm_num)
  · simp only [Matrix.zero_apply, map_zero]
    exact (Real.exp_pos _).le

lemma markedTensor_cost (v : Place K) (i : Fin σ.N) (m : ℕ)
    (hm : 1 ≤ m) (hm' : m ≤ σ.mstar)
    (a : d.Alt) (g : ℝ) (h : ∀ r c, v.abv (d.probe i a r c : K) ≤ exp g)
    (x : Fin m × (Fin m → d.X)) :
    v.abv (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i a) x) ≤
      exp (g + Gauge.arch v (σ.zeta * d.h i / 2)) := by
  refine (markedTensor_abv m ?_ (old_abv d v i m hm hm')
    (distinguished_abv d v i a g h) x).trans_eq ?_
  · exact Gauge.arch_nonneg v (by have := σ.zeta_pos; have := d.h_pos i; positivity)
  rw [add_assoc, ← Gauge.arch_const_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne',
    ← Gauge.arch_add]
  congr 3
  ring

lemma price_first (i : Fin σ.N) (H : ColdPrice K) (ht : d.Tall (threshold σ))
    (menu : HeightPrice.Menu H) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ σ.mstar) :
    H.val (wave d.layout σ.scene.M m)
        (markedTensor m ((algebraMap (𝓞 K) K) ∘ d.U i.val) (distinguished d i d.first)) ≤
      ↑((m : ℝ) * H.real d.layout ((algebraMap (𝓞 K) K) ∘ d.U (i.val + 1)) +
        (Flat.width σ.scene.sites + 1) * 300 / σ.zeta) := by
  obtain ⟨f, light, mean, small⟩ := d.saving i
  have size : 16 + 8 * log (Nat.card (Fin m × (Fin m → d.X))) ≤ σ.zeta * d.h i :=
    size_bound d.skeleton ht i m hm hm'
  refine menu (h := d.h i) σ.scene.sites_nonempty
    (wave_supp m d.layout_supp σ.scene.M_mem)
    σ.zeta_pos σ.zeta_le_one ?_ ?_
    (light.add (Gauge.light_arch (σ.zeta * d.h i / 2))) ?_ ?_ ?_
  · exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) size
  · rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_trans (le_add_of_nonneg_left (by norm_num)) size
  · rw [Gauge.mean_add light (Gauge.light_arch _), Gauge.mean_arch]
    linarith only [mean]
  · intro v x
    refine (markedTensor_cost d v i m hm hm' _ _ (d.upper i d.first v) x).trans ?_
    rw [Real.exp_le_exp, ← Gauge.arch_add]
    apply Gauge.arch_mono
    linarith only [d.h_pos i, mul_le_mul_of_nonneg_right σ.zeta_le_one (d.h_pos i).le]
  · intro v
    obtain ⟨a, ha⟩ := small v
    refine ⟨_, price_difference d i a H m, fun x => ?_⟩
    rw [markedTensor_sub, sub_sub_cancel]
    exact markedTensor_cost d v i m hm hm' a (f v) ha x

end

theorem markedTensorBound (σ : Scale) :
    ∃ h₀ : ℝ,
    ∀ {K : Type} [Field K] [NumberField K]
      (d : Data K σ) (H : ColdPrice K),
      d.Tall h₀ → HeightPrice.Menu H →
      H.real d.layout (algebraMap _ K ∘ d.U σ.N) -
        H.real d.layout (algebraMap _ K ∘ d.U 1) ≤ 100 * σ.n * σ.B →
      ∃ i : Fin σ.N, 1 ≤ i.val ∧
        ∀ m : ℕ, 1 ≤ m → m ≤ σ.mstar →
          H.val (wave d.layout σ.scene.M m)
              (markedTensor m (algebraMap _ K ∘ d.U i.val) (algebraMap _ K ∘ d.C i)) ≤
            ↑((m : ℝ) * H.real d.layout (algebraMap _ K ∘ d.U i.val) + markingCost σ) := by
  refine ⟨threshold σ, ?_⟩
  intro K _ _ d H ht menu hf
  obtain ⟨i, hi, hstep⟩ := markedTensor_pigeonhole (N := σ.N) σ.one_le_nB
    (by rw [← mul_assoc]; exact Nat.le_ceil _)
    (fun j => H.real d.layout (algebraMap _ K ∘ d.U j))
    (by rw [← mul_assoc]; exact hf)
  refine ⟨i, hi, fun m hm hm' => (price_first d i H ht menu m hm hm').trans ?_⟩
  rw [WithBot.coe_le_coe, markingCost, ← add_assoc]
  exact add_le_add_left (hstep m (Nat.cast_nonneg _) (by
    rw [← mul_assoc (100 : ℝ)]
    exact (Nat.cast_le.mpr hm').trans σ.mstar_le)) _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Decodability
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

namespace Residue

variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)

lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _

lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h

end Residue

variable (d : Data K σ)

lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB

lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

-- OpenAI math · accompanying private estimates from the ABC cost modules.
section
noncomputable section
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.MatrixApprox

namespace OAI.NumberTheory.ABC.Cost.StackBound

private lemma mirror (s : Scene) :
    Mirror s.A s.L s.M s.T s.flip.L s.flip.M s.L0 s.M0 where
  al := s.dist_flip_AL
  lm := by rw [s.flip.dist_LM, s.dist_LM]
  mt := s.dist_flip_MT
  l_mid := s.mid_L.symm
  m_mid := s.mid_M.symm
  path := by
    rw [s.dist_AT, s.dist_AL0, s.dist_M0T, show dist s.L0 s.M0 = 1 from s.flat.dist_LM]
    ring

set_option maxRecDepth 4500 in
set_option maxHeartbeats 600000 in
private lemma loss {S : ℝ} (hS : 10 ^ 10 ≤ S) (hS1 : 1 ≤ S)
    (s : Scene) (hs : s = Scene.ofScale S hS1)
    (α D δ : Type) {l n : ℝ} (hn : 0 ≤ n)
    (ha : Real.log (Nat.card α) ≤ n * S ^ 200)
    (hd : Real.log (Nat.card δ) ≤ n * (S ^ 20 * S ^ 200))
    (hl : l ≤ n) :
    2 * (fee s.A s.L s.M s.T α D δ - fee s.A s.L0 s.M0 s.T α D δ +
      dist s.M s.T * l) ≤ 3 * n * S ^ 120 := by
  have ht : s.t = 1 / S ^ 40 := hs ▸ rfl
  have hg : s.g = S ^ 20 := hs ▸ rfl
  have hscale : s.t ^ 2 * (n * S ^ 200) = n * S ^ 120 := by rw [ht]; field_simp
  have hpos : 0 ≤ n * S ^ 200 := mul_nonneg hn (pow_nonneg (zero_le_one.trans hS1) _)
  have hin : (dist s.A s.L - 1) * Real.log (Nat.card α) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.A s.L - 1) * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_left ha s.al.1
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.al.2 hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hout : (dist s.M s.T - s.g) * Real.log (Nat.card δ) ≤ n * S ^ 120 / 2 := by
    calc
      _ ≤ (dist s.M s.T - s.g) * (n * (S ^ 20 * S ^ 200)) :=
        mul_le_mul_of_nonneg_left hd s.mt.1
      _ = (dist s.M s.T - s.g) * s.g * (n * S ^ 200) := by rw [hg]; ring
      _ ≤ s.t ^ 2 / 2 * (n * S ^ 200) :=
        mul_le_mul_of_nonneg_right s.mt' hpos
      _ = n * S ^ 120 / 2 := by rw [← hscale]; ring
  have hdist : dist s.M s.T ≤ S ^ 120 / 2 := by
    have haux : dist s.M s.T - s.g ≤ 1 := by
      calc
        _ ≤ (dist s.M s.T - s.g) * s.g := le_mul_of_one_le_right s.mt.1 s.gone
        _ ≤ s.t ^ 2 / 2 := s.mt'
        _ ≤ 1 := by nlinarith only [s.th.1, s.th.2]
    rw [hg] at haux
    calc
      _ ≤ S ^ 20 + 1 := sub_le_iff_le_add'.mp haux
      _ ≤ S ^ 21 / 2 := by
        linarith only [one_le_pow₀ (n := 20) hS1,
          mul_le_mul_of_nonneg_right (show 4 ≤ S by linarith only [hS])
            (show 0 ≤ S ^ 20 by positivity)]
      _ ≤ S ^ 120 / 2 := by gcongr; norm_num
  rw [fee, fee, s.dist_AL0, s.dist_LM,
    show dist s.L0 s.M0 = 1 from s.flat.dist_LM, s.dist_M0T]
  linarith only [hin, hout, mul_le_mul_of_nonneg_left hl
    (show 0 ≤ dist s.M s.T from dist_nonneg), mul_le_mul_of_nonneg_right hdist hn]

private lemma balanced_pi {I D A : Type} [Finite I] [Fintype D] [Fintype A] [Nonempty D]
    {m : D → A} (hm : Transport.EvenFibers m) : Balanced (fun x : I → D => m ∘ x) := by
  obtain ⟨e, he⟩ := hm.exists_prod
  exact ⟨I → Fin (Fintype.card D / Fintype.card A), inferInstance,
    ⟨fun _ => (e (Classical.arbitrary D)).2⟩,
    (Equiv.piCongrRight (fun _ => e)).trans (.arrowProdEquivProdArrow _ _ _),
    fun _ => funext (fun _ => he _)⟩

private lemma log_card {n : ℕ} {A : Type} [Fintype A] {b : ℝ}
    (h : Real.log (Fintype.card A) ≤ b) :
    Real.log (Nat.card (Fin n → A)) ≤ n * b := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.cast_pow, Real.log_pow]
  gcongr

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

private lemma drop_dec {R C : Type} [Fintype R] [DecidableEq C]
    {p : Matrix R C K} (h : ∃ q : Matrix C R K, q * p = 1) :
    HasLeftInv p := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  rw [hq]
  congr
  funext _ _; apply Subsingleton.elim

private lemma bench_eq (d : Data K σ) :
    benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P := by
  simp only [benchmark, fee, Data.P, Nat.card_eq_fintype_card]

private lemma fee_loss (d : Data K σ) :
    let g A L M T := fee A L M T d.MinusN d.DN d.PlusN
    let s := σ.scene
    2 * (g s.A s.L s.M s.T - g s.A s.L0 s.M0 s.T +
      dist s.M s.T * (Real.log (Nat.card d.Row) - Real.log (Nat.card d.Col))) ≤
      3 * σ.n * σ.S ^ 120 := by
  have hS1 : 1 ≤ σ.S := le_trans (by norm_num) σ.hS
  apply loss σ.hS hS1 σ.scene rfl
  · positivity
  · exact log_card d.size_minus
  · exact log_card d.size_plus
  · simp only [Nat.card_eq_fintype_card]
    exact sub_le_iff_le_add.mpr d.aspect

end OAI.NumberTheory.ABC.Cost.StackBound
end
end
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open Fintype (card)
open Real (log exp)

variable (σ : Scale)

private def thresh := σ.beta * σ.n / 2

private def labelCost := 1001 * σ.n * σ.B

private def adjust := 2 * σ.n + thresh σ * (-σ.lam * σ.B)

private def vertical := labelCost σ + (σ.n * σ.B + σ.n * (σ.cmask * σ.B))

private theorem common_rate :
    thresh σ * (-σ.lam * σ.B) = σ.n * (-(σ.S ^ 185) / 2) := by
  have hs := σ.S_pos
  unfold thresh Scale.beta Scale.lam Scale.B
  field_simp

private theorem rate_with_labels :
    labelCost σ + thresh σ * (-σ.kappa * σ.B) ≤ thresh σ * (-σ.lam * σ.B) := by
  have hs := σ.one_le_S
  have spos : 0 < σ.S := zero_lt_one.trans_le hs
  have left :
      labelCost σ + thresh σ * (-σ.kappa * σ.B) =
      σ.n * (1001 * σ.S ^ 200 - σ.S ^ 201 / 2) := by
    unfold labelCost thresh Scale.beta Scale.kappa Scale.B
    field_simp
    ring
  rw [left, common_rate]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have mono : σ.S ^ 185 ≤ σ.S ^ 200 := pow_le_pow_right₀ hs (by norm_num)
  linarith only [mono, pow_nonneg spos.le 200,
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg spos.le 200)]

private theorem net_rate :
    3 - σ.S ^ 185 / 2 + (1002 * σ.S ^ 160 + σ.S ^ 180) + σ.S ^ 25 ≤ -(σ.S ^ 180) := by
  have hs := σ.one_le_S
  have mono (i j : ℕ) (h : i ≤ j) : σ.S ^ i ≤ σ.S ^ j := pow_le_pow_right₀ hs h
  linarith only [mono 0 180 (by norm_num), mono 25 180 (by norm_num),
    mono 160 180 (by norm_num), mono 181 185 (by norm_num),
    mul_le_mul_of_nonneg_right σ.hS (pow_nonneg (zero_le_one.trans hs) 180)]

private theorem net :
    adjust σ + σ.scene.t * vertical σ + log 2 + σ.scene.g * (σ.n * σ.S ^ 5)
    ≤ -(σ.n * σ.S ^ 180) := by
  have short_side :
      σ.scene.t * vertical σ = σ.n * (1002 * σ.S ^ 160 + σ.S ^ 180) := by
    have hs := σ.S_pos
    change (1 / σ.S ^ 40) * vertical σ = _
    unfold vertical labelCost Scale.B Scale.cmask
    field_simp
    ring
  rw [adjust, common_rate, short_side, show σ.scene.g = σ.S ^ 20 from rfl]
  have hn : (1 : ℝ) ≤ σ.n := by exact_mod_cast σ.hn
  linarith only [hn, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left (net_rate σ) (Nat.cast_nonneg σ.n)]

private theorem budget (x : ℝ) {b v : ℝ} (haspect : v ≤ σ.n * σ.S ^ 5 + b) :
    adjust σ + (x + b) + σ.scene.t * vertical σ + log 2 + (b + σ.scene.g * v) ≤
      dist σ.scene.L σ.scene.M * x + dist σ.scene.A σ.scene.T * b - σ.n * σ.S ^ 180 := by
  rw [σ.scene.dist_LM, σ.scene.dist_AT]
  linarith only [net σ, mul_le_mul_of_nonneg_left haspect (zero_le_one.trans σ.scene.gone)]

variable {σ} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

end OAI.NumberTheory.ABC.Cost
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.UniformBounds
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost.StackBound

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

private def transport (d : Data K σ) (i : Fin σ.N) : Matrix d.DN d.DN K :=
  piKronecker fun j => (d.R i j).map (algebraMap (𝓞 K) K)

private lemma transport_inv (d : Data K σ) (i : Fin σ.N) :
    ∃ q : Matrix d.DN d.DN K, q * transport d i = (1 : Matrix d.DN d.DN K) := by
  apply IsUnit.exists_left_inv
  apply isUnit_piKronecker
  intro j
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change ((algebraMap (𝓞 K) K).mapMatrix _).det ≠ 0
  rw [← RingHom.map_det]
  have inj : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  exact (map_ne_zero_iff _ inj).mpr (d.det_ne i j)

private lemma block (d : Data K σ)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    Block (algebraMap (𝓞 K) K ∘ d.stack z)
      (fun x : d.DN => d.minus ∘ x) (fun y : d.DN => d.plus ∘ y)
      (transport d i) ((z i l).map (algebraMap (𝓞 K) K))
      (fun y c => (i, l, y, c)) where
  entry _ _ _ _ _ _ := by
    rw [d.map_stack_apply]
    split <;> rfl
  bal_in := balanced_pi d.even_minus
  bal_out := balanced_pi d.even_plus
  card_eq := rfl
  full_transport := drop_dec (transport_inv d i)
  full_probe := drop_dec hp

private lemma copied (d : Data K σ) (z : d.Blocks) :
    Copied (algebraMap (𝓞 K) K ∘ d.stack z) (fun x : d.DN => d.minus ∘ x) := by
  rintro a x ⟨i, l, y, c⟩ b r
  rw [d.map_stack_apply]
  split
  · rename_i h; exact fun _ => h.1
  · exact fun h => (h rfl).elim

private lemma inRange (d : Data K σ) (H : ColdPrice K)
    (z : d.Blocks) (i : Fin σ.N) (l : d.Alt)
    (hp : ∃ q : Matrix d.Col d.Row K, q * (z i l).map (algebraMap (𝓞 K) K) = 1) :
    d.InRange H (d.stack z) := by
  obtain ⟨up, lo⟩ := stackBound H.toPrice
    σ.scene.A σ.scene.L σ.scene.M σ.scene.T _ _ (copied d z)
  specialize lo (mirror σ.scene) (block d z i l hp)
  have value :
      benchmark σ.scene.A σ.scene.L σ.scene.M σ.scene.T d.MinusN d.DN d.PlusN d.Row = d.P :=
    bench_eq d.skeleton
  rw [value] at up lo
  have hne : algebraMap (𝓞 K) K ∘ d.stack z ≠ 0 := by
    intro h
    rw [h, H.val_zero] at lo
    exact WithBot.coe_ne_bot (bot_unique lo)
  rw [H.val_eq_real _ hne, WithBot.coe_le_coe] at up lo
  exact ⟨hne, le_trans (sub_le_sub_left (fee_loss d.skeleton) _) lo, up⟩

theorem inRange_both (d : Data K σ) (H : ColdPrice K) (dec : d.Decodable) :
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i) := by
  constructor
  · intro j hj
    have hN : 0 < σ.N := Nat.ceil_pos.mpr (Real.exp_pos _)
    let i : Fin σ.N := ⟨0, hN⟩
    obtain ⟨l, hl⟩ := d.another
    apply inRange d H (d.old j) i l
    rw [Data.old, ite_eq_left (show i.val < j from hj)]
    exact d.left_inv_diff dec i l hl
  · intro i
    apply inRange d H (d.spike i (d.probe i d.first)) i d.first
    rw [Data.spike, ite_eq_left ⟨rfl, rfl⟩]
    exact d.left_inv_first dec i

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Tail
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding Data
open Fintype (card)
open Real (log exp)

variable {σ : Scale} {K : Type} [Field K] [NumberField K] (d : Data K σ)
    {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private abbrev stack :=
  tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
    r.Fminus r.Fplus

set_option maxRecDepth 5600 in
set_option maxHeartbeats 520000 in
private theorem horizontal_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (hcut (stack d r)).rank ≤
      exp (adjust σ + (log (card d.DN) + log (card (Fin σ.n → r.B)))) := by
  have hlabels : card (Fin σ.N) * exp (thresh σ * (-σ.kappa * σ.B)) ≤
      exp (thresh σ * (-σ.lam * σ.B)) := by
    refine le_trans (mul_le_mul_of_nonneg_right (by simpa using hN :
      (card (Fin σ.N) : ℝ) ≤ exp (labelCost σ)) (Real.exp_pos _).le) ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (rate_with_labels σ)
  have hlam : -σ.lam * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.lam_pos.le) σ.B_pos.le
  have hkappa : -σ.kappa * σ.B ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr σ.kappa_pos.le) σ.B_pos.le
  have hthresh : 2 * thresh σ ≤ σ.beta * σ.n := by rw [thresh]; exact le_of_eq (by ring)
  have rank_bound := rank_hcut_tail σ.beta d.minus d.plus
    (fun i j => (d.R i j).map r.red) r.Fminus r.Fplus hlam hkappa hthresh hlabels r.split
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by positivity)]
  simpa only [stack, adjust, OAI.NumberTheory.Transcendence.MatrixApprox.LowRank, Data.DN,
    Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, mul_pow]
    using rank_bound

private theorem vertical_rank (hN : σ.N ≤ exp (labelCost σ)) :
    (vcut (stack d r)).rank ≤ exp (vertical σ) := by
  unfold stack
  refine le_trans (rank_vcut_tail ..) ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, vertical, Real.exp_add, Real.exp_nat_mul]
  gcongr
  · exact Real.le_exp_of_log_le d.size_minus
  · exact Real.le_exp_of_log_le d.size_plus

theorem aspect :
    log (card (Fin σ.n → r.V)) ≤ σ.n * σ.S ^ 5 + log (card (Fin σ.n → r.B)) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left r.aspect (Nat.cast_nonneg _)

theorem tailBound
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n) :
    R.Cheap
      ((Layout.atom σ.scene.A _).prod
        ((Layout.atom σ.scene.L _).prod
          ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _))))
      (tailTensor σ.beta d.minus d.plus (fun i j => (d.R i j).map r.red)
        r.Fminus r.Fplus)
      (dist σ.scene.L σ.scene.M * log (card d.DN) +
        dist σ.scene.A σ.scene.T * log (card (Fin σ.n → r.B)) - σ.n * σ.S ^ 180) := by
  have ht : 0 ≤ σ.scene.t :=
    one_div_nonneg.mpr (pow_nonneg σ.S_pos.le _)
  have hN : σ.N ≤ exp (labelCost σ) := Real.le_exp_of_log_le σ.log_N_le
  exact (R.cheap_rectangle σ.scene ht mid hw hn
    (horizontal_rank d r hN) (vertical_rank d r hN)).mono
    (budget σ _ (aspect d r))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.SingleTest
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC
open OAI.NumberTheory.ABC.Cost hiding Data

open Restore NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)
  {p : ℕ} [Fact p.Prime] (r : d.Residue p)

private lemma isStack (z : d.Blocks) :
    IsStack d.minus d.plus (fun i t => (d.R i t).map r.red)
      (fun i j => (z i j).map r.red) (r.red ∘ d.stack z) := by
  intro a x i j y k e h
  rw [d.map_stack_apply]
  split_ifs <;> rfl

private lemma cheap_error (R : UpperPrice (ZMod p))
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    {P Q : Fin σ.N → d.Alt → Matrix d.Row d.Col (ZMod p)}
    {U U' : d.X → ZMod p}
    (hU : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) P U)
    (hU' : IsStack d.minus d.plus (fun i t => (d.R i t).map r.red) Q U')
    (D : d.PlusN → Matrix ((Fin σ.n → r.B) × d.Row) ((Fin σ.n → r.V) × d.Row) (ZMod p))
    (hd : ∀ e i j, Robust σ.beta (D e) r.π (fun t => r.Fplus i t (e t)) (P i j) (Q i j)) :
    R.Cheap (d.layout.prod (.wire σ.scene.A σ.scene.T (Fin σ.n → r.B)))
      (act (feed r.Fminus) (readKernel D) U - tmul U' (wire (Fin σ.n → r.B) (ZMod p)))
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  have hβ : 0 ≤ σ.beta := by unfold Scale.beta; positivity
  rw [test_error hU hU' hβ r.proj_minus r.proj_plus hd]
  have ht := tailBound d r R mid hw hn
  have ht1 := R.tmul' ht (R.wire σ.scene.A σ.scene.L d.MinusN)
  have ht2 := R.tmul' ht1 (R.wire σ.scene.M σ.scene.T d.PlusN)
  have ht3 := R.tmul' ht2 (R.wire σ.scene.M σ.scene.T d.Row)
  refine R.mono' (R.res' ht3 (route_res ..)) ?_
  simp only [Nat.card_eq_fintype_card, Data.P]
  exact le_of_eq (by abel)

theorem cheapTest
    (R : UpperPrice (ZMod p)) {w : ℝ} {n : ℕ}
    (mid : R.HasMid w n) (hw : 2 ≤ w)
    (hn : Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ n)
    (target : Fin σ.N) :
    HasTest R σ.scene.A σ.scene.T (Fin σ.n → r.B) (Fin σ.n → r.V) d.layout
      (r.red ∘ d.U target.val) (r.red ∘ d.C target)
      (d.P + dist σ.scene.A σ.scene.T * Real.log (Nat.card (Fin σ.n → r.B)) -
        σ.n * σ.S ^ 180) := by
  choose D hD using restoring_decoder r.decode target
  refine ⟨feed r.Fminus, readKernel D, ?_, ?_, ?_, ?_⟩

  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v u
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]

  · have z : tmul (0 : d.X → ZMod p) (wire (Fin σ.n → r.B) (ZMod p)) = 0 := by
      funext x
      simp
    rw [← sub_zero (act _ _ _), ← z]
    refine cheap_error d r R mid hw hn (isStack d r (d.old target.val))
      (IsStack.zero _ _ _) D ?_
    intro e i j
    unfold Data.old
    split
    · rw [Matrix.map_sub (hf := r.red.map_sub)]
      exact (hD e).1 i j
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _

  · have hc := isStack d r (d.spike target (d.probe target d.first))
    refine cheap_error d r R mid hw hn hc hc D ?_
    intro e i j
    unfold Data.spike
    split
    · next h => rw [h.1]; exact (hD e).2
    · rw [Matrix.map_zero (h := r.red.map_zero)]
      exact Robust.zero _ _

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Residue
section
section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField OAI.NumberTheory.Transcendence.Tensor Filter

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

theorem select_residue (hd : d.Decodable)
    {H : ColdPrice K} (hH : Recovery H) (w : ℝ)
    {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 K) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : d.Residue p)
      (R : UpperPrice (ZMod p)) (b : ℕ),
      R.Recovers w b H r.red L F ∧
      Nat.card X * Nat.card (Fin σ.n → r.B) ^ 2 ≤ b ∧
      Nat.card (TailIdx σ.n (Fin σ.N) d.D r.B r.V) ≤ b := by
  obtain ⟨e, he⟩ := hd
  let c := σ.N * (Nat.card d.D ^ σ.n)^2
  obtain ⟨p, ⟨hp, r, hr⟩, recov, hx, hc⟩ :=
    (he.and_eventually ((hH L F w (1 + e * σ.n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  obtain ⟨R, hR⟩ := recov r.red
  have hv : Nat.card r.V ≤ p ^ e := by rwa [Nat.card_eq_fintype_card]
  have hb : Nat.card r.B ≤ p ^ e := by
    rw [Nat.card_eq_fintype_card]
    exact r.card_B_le.trans hr
  refine ⟨p, hp, r, R, _, hR, ?_, ?_⟩
  · simpa only [Nat.card_fun, Nat.card_fin, pow_add, pow_one, pow_mul] using
      Nat.mul_le_mul hx (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb σ.n) 2)
  · calc
      _ = c * (Nat.card r.B ^ σ.n * Nat.card r.V ^ σ.n) := by
        simp only [TailIdx, Nat.card_prod, Nat.card_fun, Nat.card_fin, c, pow_two]
        ac_rfl
      _ ≤ p * ((p ^ e)^σ.n * (p ^ e)^σ.n) :=
        Nat.mul_le_mul hc (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (Nat.pow_le_pow_left hv _))
      _ = _ := by simp only [pow_add, pow_one, pow_mul, pow_two]

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

open OAI.NumberTheory.ABC OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ABC.Cost hiding NoTransport
open Real (log)

private lemma price_growth {σ : Scale} {P y x : ℝ}
    (hy : y ≤ P) (hx : P - 3 * σ.n * σ.S ^ 120 ≤ x) :
    y - x ≤ 100 * σ.n * σ.B := by
  have := σ.S_gt_one.le
  calc
    _ ≤ 3 * σ.n * σ.S ^ 120 := by linear_combination hy + hx
    _ ≤ _ := by unfold Scale.B; gcongr <;> norm_num

set_option maxRecDepth 5600 in
set_option maxHeartbeats 520000 in
theorem noTransport : NoTransport := by
  intro σ
  obtain ⟨h₀, pick⟩ := markedTensorBound σ
  refine ⟨h₀, ?_⟩
  intro K _ _ d tall decodes
  obtain ⟨H, menu, pf⟩ := HeightPrice.exists_price K
  have recover : Recovery H := recovery_of_productFormulaAt H pf

  obtain ⟨hU, hC⟩ := d.inRange_both H decodes
  obtain ⟨i, ipos, fee⟩ := pick d H tall menu
    (price_growth (hU _ σ.N_pos).upper (hU 1 zero_lt_one).lower)
  specialize hU i.val ipos
  specialize hC i

  obtain ⟨p, hp, r, R, b, back, focalSize, tailSize⟩ :=
    d.select_residue decodes recover (max 2 (Flat.width σ.scene.sites))
      (focal d.layout σ.scene.M σ.scene.A σ.scene.T σ.mstar)
      (focus σ.mstar (d.U i.val) (d.C i))
  have testOK := cheapTest d r R back.mid (le_max_left ..) tailSize i

  have size :
      log (Nat.card (Fin σ.n → r.V)) ≤
        σ.n * σ.S ^ 5 + log (Nat.card (Fin σ.n → r.B)) := by
    simpa only [Nat.card_eq_fintype_card] using aspect d r
  refine (Final.mismatch σ hU.upper size).not_ge ?_
  refine activation σ.mstar_gt_one σ.scene.A_mem σ.scene.M_mem σ.scene.T_mem σ.scene.bonus
    ⟨d.baseLayout, rfl⟩ d.layout_supp (H.val_eq_real _ hU.ne) ?_ ?_ fee
    back (le_max_right ..) focalSize testOK
  · rw [H.val_eq_real _ hC.ne]
    exact WithBot.coe_le_coe.mpr hC.lower
  · have := H.width_nonneg _ σ.scene.sites_nonempty
    have := σ.zeta_pos
    unfold markingCost
    positivity

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
end
