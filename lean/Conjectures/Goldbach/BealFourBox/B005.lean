import Mathlib
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.G001
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.ScaledModel.Series
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K} {κ : ℝ}
abbrev series (Z : ScaledModel v κ) : ProbeCalculus.Series Z.U :=
  ⟨fun j => (Z.lab j.1).toPriceAt.lab⟩
end OAI.NumberTheory.Beal.ScaledModel
end
end
end

-- OAI.NumberTheory.Beal.Bose
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology
namespace Seed
def bitFee (q : ℕ) : ℝ := (Real.log q + 1) / q
def loss (p : Nat.Primes) (h b s : ℝ) : ℝ :=
  if p.val < cutoff b then
    boseCost h (q p (cutoff b) * s) + max h 0 * bitFee (q p (cutoff b))
  else
    boseCost h s
end Seed
namespace BoseDist
open scoped Classical
def cdf (F : ℝ → ℝ) : StieltjesFunction ℝ :=
  if h : Monotone (deriv F) then h.stieltjesFunction else .const ℝ 0
def zoom (F : ℝ → ℝ) (b : ℝ) : Measure ℝ :=
  if 0 < b then (cdf F).measure.map (fun x => b / x) else 0
end BoseDist
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
namespace LocalModel
def μ (L : LocalModel B p) (I : Sector) : ℝ → Measure ℝ :=
  BoseDist.zoom (fun h => L.pot I h 1)
theorem μ_def (L : LocalModel B p) (I : Sector) : L.μ I = BoseDist.zoom (fun h => L.pot I h 1) := by
  rw [μ]
structure QueryLaws (L : LocalModel B p) : Prop where
  shift_query {I S a c s} (hs : 0 ≤ s) (d) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s
  res_query {I J S a c s} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s
  tap_le_query {I S a c s} (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s
  query_le_taps {I S a c s} (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c
  query_floor {I S a b c s} (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s
  query_mono {I S a c c' s s'} (hs' : 0 ≤ s') (hs : s' ≤ s)
      (h : ∀ r ∈ I, temp r c ≤ temp r c') :
    L.query I S a c s ≤ L.query I S a c' s'
  query_interp {I S a c d s s' t} (hs : 0 ≤ s) (hs' : 0 ≤ s')
      (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s'
  pull_query_scale {I S a c s k u} (hs : 0 ≤ s)
      (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k)
  pull_query_unary_le {I S T a c s} {m n : ℕ} (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s)
  pull_query_unary {I S T a c s} {m n : ℕ} {g : Shape.Unary m n S T}
      (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s)
  has_query_coord {W : World L.series} {I S a c s x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d)
  has_query_bilin {W : World L.series} {I S T V a c s t x y} (g : Shape.Bilin S T V)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : W.Has (L.query I S a c s) x)
      (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z))
  cap_query {I a c s} (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a
  realizes_read_ask {I c s u} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c)
  realizes_tap_sup_read_ask {I a c s u} {X : ι B → Type} [∀ i, Finite (X i)]
      [∀ i, Nonempty (X i)] {A : ∀ i, Env (X i)} {x : ∀ i, X i → B}
      (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
      (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c)
  ub_tap_read_ask {I a c s} {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
      {A : ∀ i, Env (X i)} {Y : Type} [Finite Y]
      {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
      {x : ∀ i, Y → L.R i}
      (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
      (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s))
structure BoseLaws (L : LocalModel B p) : Prop extends QueryLaws L where
  μ_le_logHaar (I b) :
    L.μ I b ≤ logHaar
  μ_Ici_lt_top (I b) {r} (hr : 0 < r) :
    L.μ I b (Set.Ici r) < ∞
  μ_mul (I b) {t} (ht : 0 < t) :
    L.μ I (b*t) = (L.μ I b).map (fun r => t*r)
  μ_split {I J K : Sector} (h : I.Split J K) (b) :
    L.μ I b = L.μ J b + L.μ K b
  μ_partition {I : Sector} {s} (h : I.Partition s) (b) :
    L.μ I b = ∑ J ∈ s, L.μ J b
  integrable_hinge (I b h) {s} (hs : 0 < s) :
    Integrable (fun r => max (h - s / r) 0) (L.μ I b)
  cap_ask (I a h) {s b} (hb : 0 < b) (hs : 0 < s) :
    (L.ask I a (a + up h) (s/b)).cap a =
      Asymptotic.const (U B) (∫ r, max (h - s / r) 0 ∂L.μ I b)
  cap_ask_le (I a h) {s} (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a ≤ Asymptotic.const (U B) (boseCost h s)
  ask_seed (I h b) {s} {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
      (emb : A →+* B) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      ((L.ask I 0 (up h) s).read (fun i x => L.red i (emb (Seed.value A x))) :
        Read L.series (fun _ => Env.atom I (Seed b))).cost +
          Asymptotic.const (U B) (Seed.loss p h b s)
end LocalModel
class Bose : Prop where
  laws {B : Type} [Field B] [CharZero B] {p} (L : LocalModel B p) : L.BoseLaws
  tends_μ {B : Type} [Field B] [CharZero B] {p} {Z : Type} {z : Filter Z} {b}
      (L : Z → LocalModel B p) (I) (hb : Tendsto b z atTop)
      {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ r, f r ∂(L i).μ I (b i)) z
      (𝓝 (I.mass * ∫ r, f r ∂logHaar))
  tends_seed_loss {Z : Type} {z : Filter Z} (p h) {b s : Z → ℝ} (hb : Tendsto b z atTop)
      {c} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0)
theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.ScaledModel.Val
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith NumberField Filter
open scoped Topology
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)
def Val (x : ∀ j, Z.R j) (d : ℝ) : Prop :=
  ∃ c : Z.I → Z.B,
    (∀ᶠ i in Z.u, c i ∈ (Z.lab i).O ∧ c i ≠ 0) ∧
    (∀ᶠ j in Z.U, Z.red j (c j.1) = x j) ∧
    Tendsto (fun i => Z.b i * (- Real.log ((Z.lab i).av (c i)))) Z.u (𝓝 d)
lemma val_glob {a : 𝓞 K} (ha : a ≠ 0) :
    Z.Val (fun j => Z.glob j a) (κ * (- Real.log (v.abv a))) := by
  have ha' : (a : K) ≠ 0 := by simpa
  refine ⟨fun _ => Z.emb a, Eventually.of_forall fun i => ?_,
    Eventually.of_forall fun j => Z.red_emb j a, ?_⟩
  · obtain ⟨k, _⟩ := (LocalModel.U Z.B).toFilter.nonempty_of_mem univ_mem
    exact ⟨(Z.lab i).S_le_O k (Z.emb_mem a i k), (map_ne_zero _).mpr ha'⟩
  · apply (Z.tendsto_bt.mul_const _).congr
    intro i
    rw [Z.av_emb, Real.log_rpow (v.abv.pos ha'), mul_assoc, mul_neg]
lemma val_p : Z.Val (fun _ => v.resPrime.val) (κ * Real.log v.resPrime.val) := by
  simpa [v.abv_resPrime] using Z.val_glob
    (Nat.cast_ne_zero.mpr v.resPrime.property.ne_zero)
lemma val_one : Z.Val (fun _ => 1) 0 := by simpa using Z.val_glob one_ne_zero
variable {Z} {x y : ∀ j, Z.R j} {d e : ℝ}
lemma Val.nonneg (hx : Z.Val x d) : 0 ≤ d := by
  obtain ⟨c, hc, _, ht⟩ := hx
  exact ge_of_tendsto ht (hc.mono fun i hi => mul_nonneg (Z.b_pos i).le <|
    neg_nonneg.mpr <| Real.log_nonpos ((Z.lab i).av.nonneg _) ((Z.lab i).av_le_one hi.1))
lemma Val.congr (hx : Z.Val x d) (h : ∀ᶠ j in Z.U, x j = y j) : Z.Val y d := by
  obtain ⟨c, hc, hx, ht⟩ := hx
  exact ⟨c, hc, (hx.and h).mono fun _ hj => hj.1.trans hj.2, ht⟩
lemma Val.mul (hx : Z.Val x d) (hy : Z.Val y e) :
    Z.Val (fun j => x j * y j) (d + e) := by
  obtain ⟨a, ha, hx, ht⟩ := hx
  obtain ⟨b, hb, hy, ht'⟩ := hy
  refine ⟨fun i => a i * b i, ?_, ?_, ?_⟩
  · filter_upwards [ha, hb] with i ha hb
    exact ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
  · rw [Z.eventually_iff] at hx hy ⊢
    filter_upwards [ha, hb, hx, hy] with i ha hb hx hy
    filter_upwards [hx, hy, (Z.lab i).eventually_mem_S ha.1, (Z.lab i).eventually_mem_S hb.1]
      with j hx hy ha hb
    rw [← hx, ← hy]
    exact (Z.lab i).red_mul ha hb
  · apply (ht.add ht').congr'
    filter_upwards [ha, hb] with i ha hb
    rw [map_mul, Real.log_mul ((Z.lab i).av.pos ha.2).ne' ((Z.lab i).av.pos hb.2).ne',
      neg_add, mul_add]
lemma Val.pow (hx : Z.Val x d) (n : ℕ) :
    Z.Val (fun j => x j ^ n) (n * d) := by
  induction n with
  | zero => simpa using Z.val_one
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hx
end OAI.NumberTheory.Beal.ScaledModel
end
end
end
