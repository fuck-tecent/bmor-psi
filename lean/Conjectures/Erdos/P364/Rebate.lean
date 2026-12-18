import Conjectures.Erdos.P364.BaseState
import Conjectures.Erdos.P364.SplitPrimes

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QTree.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Tree
open Calibration.Tree
open Calibration (SweepData SweepUpper)

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral Filter
variable {m : ℕ}

def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)

theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

structure Move (s : QInput K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : QInput K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : s.B.H) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

def frame : Frame K (Letter s.m) s.B.H where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ.val,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois ℚ K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then s.k else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  by_cases h : a.mark <;> simp [frame, active, h, QInput.k]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * s.k else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * s.k else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

def idle (s : QInput K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp

def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp

def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end OAI.NumberTheory.Beal.QCalibration.Tree

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.Tree
open Calibration.Tree
open Calibration (SweepData SweepUpper)

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral WindowPrice

structure Bounds (s : QInput K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card (Letter s.m) : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1

abbrev Pay (K : Type) [Field K] [NumberField K] := Rate → ℝ → Slot K → ℝ

def earnings {A : Type} [Fintype A] (c : Pay K) (g : Rate) (κ : ℝ)
    (slots : A → Multiset (Slot K)) : ℝ :=
  𝔼 a, ∑ z : slots a, c g κ z.1

structure Run (s : QInput K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
  pay : Pay K
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

structure Node (K : Type) [Field K] [NumberField K] (A J : Type) where
  f : Frame K A J
  ix : A → ℕ

variable {s : QInput K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}

variable {A J : Type}

def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩

def freq (s : QInput K) (g : Rate) (l i : ℕ) : ℝ :=
  exp ((g.r 10000 - l) * g.r 50000 + i * s.band.len)

def band (s : QInput K) (g : Rate) (l i : ℕ) : Band :=
  s.band.scale (freq s g l i) (exp_pos _)


 
def Tuned {q : ℕ} [Fintype A] (c : Pay K) (g : Rate) (S : State s q A) : Prop :=
  (∀ x z, z ∈ S.old x → z.σ ∈ s.B.subgroup) ∧
  ∃ l ≤ g.n 10000, ∀ i < g.n 30000,
    (∀ x z, z ∈ S.old x → z.band.lo / freq s g l i ∈
      Set.Icc (exp (g.r 49000)) (exp (g.r 70000))) ∧
    earnings c g (freq s g l i) S.old ≤ earnings c g S.κ S.old

def mgf (g : Rate) [Fintype A] (h : A → ℝ) : ℝ :=
  𝔼 i, exp (g.r (-5200) * ((𝔼 j, h j) - h i))

namespace Run

variable (r : Run s C D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root (g.r 11000) (2 * (r.fam.leaf (g.n 500000)).width)

variable (l : ℕ)
variable [Fintype A] [DecidableEq A] [Fintype J]
variable (x : Node K A J)

def data : SweepData K r.fam.q A J where
  P := r.fam.packet x.ix
  B := x.f.mat
  h := x.f.h
  top := g.r 200000
  slots := x.f.slots
  reb := x.f.reb
  len := x.f.len
  lo := x.f.lo
  rank := x.f.rank
  base := (𝔼 a, x.f.h a) - g.r 6000

def denom (A : Type) [Fintype A] : ℝ :=
  r.fam.angle.ω * r.fam.q * Fintype.card A

def price : ℝ := C.cost (r.data x).test / r.denom A

def gap : ℝ := r.price x - x.f.pred (g.r 200000)

structure Valid : Prop where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix (a) : x.ix a ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)
  scale (a) : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags : ∃ (tag : J → ℕ) (pos : ℕ → ℕ), (∀ j, tag j < l ∧
    (x.f.reb j).slot.σ ∈ s.B.subgroup ∧ pos (tag j) < g.n 30000 ∧
    (x.f.reb j).slot.band = band s g (tag j) (pos (tag j))) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))

theorem best :
    ∃ i < g.n 30000, ∀ j < g.n 30000,
      earnings r.pay g (freq s g l j) x.f.slots ≤
        earnings r.pay g (freq s g l i) x.f.slots := by
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image (Finset.range (g.n 30000))
    (fun j => earnings r.pay g (freq s g l j) x.f.slots)
    (Finset.nonempty_range_iff.mpr (g.n_pos _).ne')
  exact ⟨i, Finset.mem_range.mp hi, fun j hj => h j (Finset.mem_range.mpr hj)⟩

def pick : ℕ := (r.best l x).choose

theorem pick_lt : r.pick l x < g.n 30000 := (r.best l x).choose_spec.1

def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq s g l (r.pick l x)
  κ_pos := exp_pos _
  top := g.r 200000

def child (a : Move s D) : Node K (A × Letter s.m) (J ⊕ s.B.H) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor (a.frame (r.snap l x).band)

def refPrice : ℝ :=
  Fintype.card (Letter s.m) * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)

def heights : Set ℝ :=
  {y | ∃ (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J)
      (x : Node K A J), r.Valid l x ∧ y = r.gap x}

structure Chosen : Prop extends r.Valid l x where
  room : l < g.n 10000
  next (y : ℝ) : y ∈ r.heights (l+1) → y ≤ r.gap x + g.r (-2000)

end Run

variable [Fintype A] {q : ℕ} (S : State s q A)

def Move.test (a : Move s D) : Test K S.P.env :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

def Move.charge (a : Move s D) : ℝ :=
  S.b * (∑ i, a.act.h i) + a.vol.pred +
  if a.mark then 2 * s.k * s.band.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0

open Filter OAI.NumberTheory.Transcendence.Arith

def TunedCalibration (s : QInput K) (C : TestPrice K) (c : Pay K) : Prop :=
  ∀ (U t : ℝ), s.Δ < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ Tuned c g S ∧ S.Good C U t small g (r.r (-500)) m

structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000

end OAI.NumberTheory.Beal.QCalibration.Tree

end
end
end
end

/- QRebate.lean -/
section
namespace OAI.NumberTheory.Beal.QCalibration
noncomputable section
open Real BealWork.SplitPrimes
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : QInput K}
  {q : ℕ} {A : Type} [Fintype A]

def pay (s : QInput K) : Tree.Pay K := fun g κ o =>
  ∑ p ∈ (Echo.primes (g.r 48000) (g.r 71000)).filter Split, Echo.amount s.band κ o.band p

namespace State

def rebate (S : State s q A) (p : Nat.Primes) : ℝ :=
  if Split p then 2 * 𝔼 x : A, ∑ z : S.old x, Echo.amount s.band S.κ z.1.band p else 0

theorem sum_rebate_eq (S : State s q A) (g : Rate) :
    ∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), S.rebate p =
      2 * Tree.earnings (pay s) g S.κ S.old := by
  unfold rebate Tree.earnings pay
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.expect_sum_comm]
  congr 1
  exact Finset.expect_congr rfl fun _ _ => Finset.sum_comm

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ ε : ℝ}
    (hr : S.Regular g δ) (hn : Tree.Tuned (pay s) g S)
    (hc : Echo.Clear (g.r 48000) 1)
    (hu : log 4 < g.r 48000)
    (he : 2 * (C + 1) ≤ g.n 30000 * ε)
    (hlo : g.r 48000 ≤ g.r 49000 - log s.band.hi)
    (hhi : g.r 70000 - log s.band.lo + s.band.len ≤ g.r 71000) :
    4 * s.Δ * (s.band.len - ε) * S.h ≤
      ∑ p ∈ Echo.primes (g.r 48000) (g.r 71000), S.rebate p := by
  obtain ⟨l,_,hl⟩ := hn.2
  let κ := Tree.freq s g l
  let N := g.n 30000
  have hn : 0 < N := g.n_pos _
  have hk (i : ℕ) : 0 < κ i := exp_pos _
  let m := (s.band.len - ε) * s.band.width
  have hm (x : A) (z : S.old x) :
      (N:ℝ) * m ≤ ∑ i ∈ Finset.range N, pay s g (κ i) z.1 := by
    let E := z.1.band
    have hE : E.len = s.band.len := hr.len x z Multiset.coe_mem
    have hd (i : ℕ) : log (κ (i+1)) = log (κ i) + E.len := by
      simp only [κ,Tree.freq,log_exp,hE,Nat.cast_add_one]
      ring
    have hfreq (i : ℕ) (hi : i < N) :
        g.r 49000 ≤ log (E.lo / κ i) ∧ log (E.lo / κ i) ≤ g.r 70000 := by
      have hp := div_pos E.pos (hk i)
      have ha := (hl i hi).1 x z Multiset.coe_mem
      exact ⟨(le_log_iff_exp_le hp).mpr ha.1,(log_le_iff_le_exp hp).mpr ha.2⟩
    refine le_trans ?_ (tile_sum hc hu s.band E κ hk hd hn
      (fun i hi => hlo.trans (sub_le_sub_right (hfreq i hi).1 _))
      (fun i hi => (add_le_add (sub_le_sub_right (hfreq i hi).2 _) hE.le).trans hhi))
    dsimp only [m,N]
    rw [hE]
    have := s.band.width_pos
    linear_combination s.band.width * he
  have h' : (N:ℝ) * (S.h * m) ≤
      ∑ i ∈ Finset.range N, Tree.earnings (pay s) g (κ i) S.old := by
    unfold Tree.earnings h
    rw [Finset.expect_mul,Finset.mul_expect,← Finset.expect_sum_comm]
    refine Finset.expect_le_expect fun x _ => ?_
    rw [Finset.sum_comm, mul_left_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun z _ => hm x z
  have h'' : S.h * m ≤ Tree.earnings (pay s) g S.κ S.old := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : 0 < (N:ℝ))
    refine h'.trans ?_
    exact (Finset.sum_le_sum (fun i hi => (hl i (Finset.mem_range.mp hi)).2)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [sum_rebate_eq]
  unfold m at h''
  unfold QInput.Δ
  linear_combination 2 * h''
end State
end
end OAI.NumberTheory.Beal.QCalibration
end

/- QComparison.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QSpectralBound

open WindowPrice Spectral QCalibration NumberField Real OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

structure Covers (s : QInput K) (small : Finset (FinPlace K)) : Prop where
  flag (v) : v ∉ small → (s.flag v).Null
  delta (v) : v ∉ small → s.δ v = 0
  base (v) : v ∉ small → v.abv 12 = 1
  disc (v) : v ∉ small → v.abv (discr K) = 1

structure Scene (s : QInput K) where
  small : Finset (FinPlace K)
  covers : Covers s small
  t : ℝ
  U : ℝ
  width_lt : s.Δ < t
  t_lt : t < U
  flag_lt (v) : (s.flag v).w / 2 < t
  flag_add_lt (v) : t + (s.flag v).w / 2 < U

  low : ℝ
  low_pos : 0 < low

  loss : FinPlace K → ℝ

  M : ℕ
  M_pos : 0 < M

variable {s : QInput K}

def Scene.gain (z : Scene s) (v : FinPlace K) : ℝ :=
  s.k *
    (2 * s.band.len * z.t + (s.flag v).psi s.band + 2 * s.band.width * s.δ v) -
    s.band.width * s.rel v -
    4 * z.loss v

variable {q : ℕ} {A : Type}

structure Ready (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ) : Prop where
  q_pos : 0 < q
  m_pos : 0 < m
  dvd : z.M ∣ m
  basal (x : A) : 0 ≤ S.d x
  top (x : A) : 4 * (S.d x + z.U) ≤ S.top
  ceil (x : A) : S.d x + z.U ≤ H
  len (x : A) (a : Slot K) : a ∈ S.old x → a.band.len = s.band.len
  fixed (x : A) (a : Slot K) : a ∈ S.old x → a.σ ∈ s.B.subgroup
  low_le : z.low ≤ S.top
  far_le : 2 / s.band.lo ≤ S.top

variable [Fintype A]

def capAt (S : State s q A) (l : ℝ) : ℝ :=
  2 * (s.band.len + 3 * S.P.angle.η) * l *
    (Fintype.card (Letter s.m) * S.h + s.k)

def shallow (S : State s q A) (l : ℝ) : Test K S.P.env :=
  S.marks.scale (l / S.top)

structure Record (z : Scene s) (S : State s q A) (m : ℕ) (H : ℝ)
    (C : TestPrice K) (W : FinPlace K → TestPrice K) : Prop where
  neutral (F : Finset (FinPlace K)) : Disjoint z.small F →
    (∑ v ∈ z.small, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.flagTest z.U z.t v))) +
      (∑ v ∈ F, v.place.weight * (S.cost C (S.pureTest z.U z.t) -
        S.cost (W v) (S.pureTest z.U z.t))) ≤
    S.cost C (S.pureTest z.U (z.t - s.Δ)) -
      S.cost C (S.pureTest z.U z.t) + S.κ * S.marks.fee / S.denom
  archive (v) :
    S.cost (W v) S.archive ≤ S.cost C S.archive
  archivePlus (v : FinPlace K) :
    v.place.weight * (S.cost C (S.archivePlus m H) -
      S.cost (W v) (S.archivePlus m H)) ≤ S.κ * S.oldMarks.fee / S.denom
  recession (v) (T : Test K S.P.env) : T.Taps → ∀ l : ℝ, 0 ≤ l → l ≤ S.top →
    S.cost (W v) (S.marks + T) ≤ S.cost (W v) (shallow S l) +
      (1 - l / S.top) * S.cost C (S.marks + T) + (l / S.top) * S.cost C T
  near (v) : v ∈ z.small →
    S.cost (W v) (shallow S z.low) ≤ capAt S z.low - 4 * z.loss v
  far (v) : v ∉ z.small →
    S.cost (W v) (shallow S (Echo.depth s.band v.resPrime)) ≤
      capAt S (Echo.depth s.band v.resPrime) - S.rebate v.resPrime
  exchange (v) : v ∈ z.small →
    S.cost (W v) (S.flagTest z.U z.t v) +
      S.cost (W v) (S.archivePlus m H) - S.resCost .idle m H + z.gain v ≤
    S.cost (W v) (S.mixTest z.U z.t v) + S.cost (W v) S.archive

def Source (s : QInput K) (C : TestPrice K) : Prop :=
  ∃ z : Scene s,
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A) (m : ℕ) (H : ℝ),
      Ready z S m H → ∃ W, Record z S m H C W

end OAI.NumberTheory.Beal.QSpectralBound

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QSpectralBound

open WindowPrice Spectral QCalibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {s : QInput K}

theorem exists_covers (s : QInput K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv 12 = 1 ∧ v.abv (discr K) = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr s.finite_δ).and
      ((Place.eventually_iff_fin.mp (Place.eventually_one (by norm_num : (12:K) ≠ 0))).and
        (Place.eventually_iff_fin.mp (Place.eventually_one hd))))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2.1,
    fun v hv => (h v hv).2.2.2⟩

theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.delta_pos.trans z.width_lt

theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos h.q_pos

variable (s)

def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi s.band + 2 * s.band.width * s.δ v - 2 * (s.flag v).w * s.S v

def charge (v : FinPlace K) : ℝ :=
  s.k * summand s v - s.band.width * s.rel v

def targetL : ℝ :=
  s.k * wsum (summand s) + s.band.width *
    (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K - s.k * log 12)

def targetR : ℝ :=
  s.k * (s.band.width * (s.j + s.band.len + 4 * theta s.band)) +
    s.band.width * (Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)

theorem bound_iff : s.Bound ↔ targetL s ≤ targetR s := by
  change (wsum (summand s) ≤
    s.band.width * (s.j + s.band.len + log 12 + 4 * theta s.band)) ↔ _
  rw [← mul_le_mul_iff_right₀ s.k_pos, targetL, targetR]
  constructor <;> intro h <;> linear_combination h

variable {s}

private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)

theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    simp [summand, hf.psi_eq_zero, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have h₁₂ : Total (fun v : FinPlace K => log (v.abv 12)) (-log 12) := by
    have h (σ : K →+* ℂ) : ‖σ (12:K)‖ = 12 := by
      rw [map_ofNat]
      simpa using (Complex.norm_natCast 12)
    simpa only [h, Fintype.expect_const] using total_log (12 : K)
  have hd : Total s.rel (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K -
      s.k * log 12)) := by
    simpa only [QInput.rel, mul_neg, neg_sub, sub_neg_eq_add,neg_add_eq_sub] using!
      (total_disc K).sub (h₁₂.mul s.k)
  have hc : Total (charge s) (targetL s) := by
    simpa only [targetL, mul_neg, sub_neg_eq_add] using!
      (ht.mul s.k).sub (hd.mul s.band.width)
  exact (hc.eq_sum z.small (fun v hv => by
    simp [charge, hs v hv, QInput.rel, z.covers.disc v hv, z.covers.base v hv])).symm

end OAI.NumberTheory.Beal.QSpectralBound

end
end
end
end
