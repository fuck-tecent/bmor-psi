import Mathlib
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.C000
import Conjectures.Goldbach.BealFourBox.C001
import Conjectures.Goldbach.BealFourBox.L004
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.T003
import Conjectures.Goldbach.BealFourBox.W001

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Calibration.TreeDefinitions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField
open scoped BigOperators Classical Kronecker
variable {K : Type} [Field K] [NumberField K]
open Spectral WindowPrice
structure Bounds (s : Input K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card (Letter s.m) : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1
structure Run (s : Input K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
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
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type}
def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩
def freq (g : Rate) (l : ℕ) : ℝ :=
  exp ((g.r 10000 - l) * g.r 50000)
def band (s : Input K) (g : Rate) (l : ℕ) : Band :=
  s.band.scale (freq g l) (exp_pos _)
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
  tags : ∃ tag : J → ℕ, (∀ j, tag j < l ∧ (x.f.reb j).slot.band = band s g (tag j)) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))
def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq g l
  κ_pos := exp_pos _
  top := g.r 200000
def child (a : Move s D) : Node K (A × Letter s.m) (J ⊕ Gal(K/ℚ)) where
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
  if a.mark then 2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0
structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TreePrice
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}
namespace Run
variable (r : Run s C D g ε)
lemma q_pos : 0 < r.fam.q := lt_of_lt_of_le (g.n_pos _) r.good.q_lo
lemma denom_pos (A : Type) [Fintype A] [Nonempty A] : 0 < r.denom A :=
  mul_pos (mul_pos r.fam.angle.omega_pos (Nat.cast_pos.mpr r.q_pos)) (by positivity)
lemma width_add (n k : ℕ) :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring
lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ (r.denom_pos Unit)]
  have hx := r.good.launch (g.n 500000)
    (g.n_strictMono.monotone (by decide)) (g.r 11000) (g.r_pos _).le
    (g.r_strictMono.monotone (by decide))
  have hs : (r.data r.root).slots = 0 := by
    funext a
    simp [data, Frame.slots]
  rw [SweepData.test, hs, Packet.markers_zero, zero_add]
  refine Eq.trans_le ?_ hx
  simp only [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring
variable [Fintype A] [DecidableEq A] [Fintype J]
section Widen
variable (x : Node K A J)
private def basic (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h) / r.denom A
private def net (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (fun _ => g.r 500000) (D^2)) / r.denom A -
    (𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ℕ)))
private lemma div_transfer {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)
variable [Nonempty A]
private lemma step (w : A → ℕ) (hx : x.f.Sound)
    (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.basic x w + ((𝔼 i, x.f.h i) * finrank ℚ K * (2 * log D) - g.r (-10000)) ≤
      r.net x (fun i => w i + 1) := by
  have h := div_transfer (r.denom_pos A)
    (r.good.step w _ hx.unit x.f.slots (g.r 200000) (g.r_strictMono.monotone (by decide)) _ hh)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  refine Eq.trans_le ?_ h
  rw [basic, Nat.cast_pow, log_pow]
  ring
private lemma div_transfer' {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)
private lemma net_le_basic (w : A → ℕ) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.net x w ≤ r.basic x w := by
  have hD : D ≠ 0 := (Nat.zero_lt_one.trans r.one).ne'
  rw [net, basic]
  apply div_transfer' (r.denom_pos A)
  rw [denom, mul_assoc (_ * _) (Fintype.card A : ℝ), Fintype.card_mul_expect]
  exact r.width.reserve _ _ _ _ _ hh _ (pow_ne_zero _ hD)
private lemma net_lower (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000)
    (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r (-10000)) ≤
      r.net x (fun a => x.ix a + inc i) := by
  change r.basic x x.ix + _ ≤ _
  have h₁ := r.step x x.ix hx hh
  cases i with
  | inl _ =>
    refine le_trans ?_ (r.step x (fun a => x.ix a + 1) hx hh)
    simp only [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans (r.net_le_basic x _ hh)
  | inr _ =>
    refine le_trans ?_ h₁
    simp only [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos (-10000)
lemma idle_lower (l : ℕ) (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤
      (r.snap l x).resNet C .idle (D^2) (g.r 500000) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.net_lower x hx hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans (le_of_eq ?_)
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost,
    Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
    ← Finset.sum_sub_distrib]
  rfl
end Widen
variable {r} {x : Node K A J}
omit [Fintype J] in
lemma Valid.band_of_label (hx : r.Valid l x) (j : J) :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain ⟨_,h,_⟩ := hx.tags
  exact ⟨_, h j⟩
omit [Fintype J] in
lemma Valid.band_len (hx : r.Valid l x) (j : J) :
    (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  rw [h]
  exact Band.len_scale ..
variable [Nonempty A]
private lemma slope_b (hx : r.Valid l x) :
    (𝔼 i, x.f.slope i) = (r.snap l x).b - finrank ℚ K * (4 * log D) := by
  rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
  simp only [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
    Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
    Nat.cast_ofNat]
  ring
variable (a : Move s D)
private theorem pred_bridge [IsGalois ℚ K] (hx : r.Valid l x) :
    Fintype.card (Letter s.m) *
      ((r.child l x a).f.pred (g.r 200000) + r.gap x) =
    r.refPrice x + a.charge (r.snap l x) := by
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor (a.frame (r.snap l x).band)).pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, slope_b hx, a.sum_row, a.sum_slope]
  rw [refPrice, Move.charge, State.band, Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring
variable (r l x)
omit [Nonempty A] [DecidableEq A] in
private lemma price_scale_aux (z : ℝ) :
    z / r.denom A = Fintype.card (Letter s.m) * (z / r.denom (A × Letter s.m)) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ (Fintype.card (Letter s.m) : ℝ), mul_div_cancel₀ _ (by positivity)]
omit [Nonempty A] in
private lemma price_child :
    (r.snap l x).cost C (a.test (r.snap l x)) =
      Fintype.card (Letter s.m) * r.price (r.child l x a) := by
  let S := r.snap l x
  have slots : (r.data (r.child l x a)).slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots := by
    funext i
    change (x.f.tensor (a.frame S.band)).slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    · rfl
    · rw [add_zero]; rfl
  have test : (r.data (r.child l x a)).test = a.test S := by
    rw [SweepData.test, Move.test, slots]
    split
    · rw [Packet.markers_add]; rfl
    · rfl
  rw [State.cost, price, test]
  exact r.price_scale_aux _
omit [Nonempty A] in
private lemma price_child_erase :
    (r.snap l x).cost C ((r.snap l x).taps a.act) =
      Fintype.card (Letter s.m) * r.price (r.child l x a).erase := by
  have hs : (r.data (r.child l x a).erase).slots = 0 := by
    funext i; exact Frame.slots_erase (r.child l x a).f i
  rw [State.cost, price, SweepData.test, hs, Packet.markers_zero, zero_add]
  exact r.price_scale_aux _
private theorem child_count [IsGalois ℚ K] (hm : a.mark = true) :
    Fintype.card (Letter s.m) *
      (𝔼 i, (((r.child l x a).f.slots i).card : ℝ)) =
    Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, a.count, hm, ite_true, Finset.expect_add_distrib, Fintype.expect_const]
  simp only [Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_expect]
  rfl
variable {r l x}
variable [IsGalois ℚ K]
theorem upper_exact (hx : r.Chosen l x)
    (hy : r.Valid (l+1) (r.child l x a)) :
    (r.snap l x).cost C (a.test (r.snap l x)) ≤
      r.refPrice x + a.charge (r.snap l x) +
        Fintype.card (Letter s.m) * g.r (-2000) := by
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [add_assoc]
  exact h
theorem bare_exact (hx : r.Chosen l x) (hm : a.mark = true)
    (hy : r.Valid (l+1) (r.child l x a))
    (hy' : r.Valid (l+1) (r.child l x a).erase)
    (hreb : ∀ j i, ((r.child l x a).f.reb j).f i ≤ g.r 12000) :
    (r.snap l x).cost C ((r.snap l x).taps a.act) ≤
      r.refPrice x + a.charge (r.snap l x) - (r.snap l x).budget +
        (Fintype.card (Letter s.m) * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           (Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K)) := by
  let y := r.child l x a
  have h : r.gap y.erase ≤ _ :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  have hp := y.f.pred_erase (g.r 200000) _ _ s.band.len_pos.le hy.band_len hreb
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← child_count l r x a hm]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by positivity)) ?_
  apply le_of_eq
  rw [show (r.snap l x).top = g.r 200000 from rfl]
  ring
end Run
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TreeValidity
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}
section Moment
variable {A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']
private theorem mgf_product (f : A → ℝ) (h : A' → ℝ) :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const]
  simp only [add_sub_add_comm (𝔼 i, f i), mul_add, exp_add]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
lemma step_sum {i j k : ℤ} (hi : i < k) (hj : j < k) :
    g.r i + g.r j < g.r k := by
  calc g.r i + g.r j
    _ ≤ g.r (k-1) + g.r (k-1) := add_le_add (g.r_strictMono.monotone (by omega)) (g.r_strictMono.monotone (by omega))
    _ < g.r k := by
      rw [← mul_two, show g.r k = g.r (k-1) * g.r 1 by rw [← g.r_add, sub_add_cancel]]
      exact (mul_lt_mul_of_pos_left (lt_trans (by norm_num) g.big) (g.r_pos _))
private theorem mgf_point {x y : ℝ} (hx : |x| ≤ g.r 1) (hy : |y| ≤ g.r 1) :
    exp (g.r (-5200) * (x-y)) ≤ g.r (-10100) + 1 + g.r (-5200) * (x-y) := by
  have h : |g.r (-5200) * (x-y)| ≤ g.r (-5200 + 2) := by
    rw [abs_mul, abs_of_pos (g.r_pos _), g.r_add (-5200) 2]
    apply mul_le_mul_of_nonneg_left _ (g.r_pos _).le
    exact (abs_sub x y).trans ((add_le_add hx hy).trans (step_sum (by decide) (by decide)).le)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (h.trans (g.r_zero ▸ g.r_strictMono.monotone (by decide))))).2
  rw [← sq_abs] at hh
  have h2 := hh.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [g.r_pow] at h2
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact h2.trans (g.r_strictMono.monotone (by decide))
private theorem mgf_small (f : A → ℝ) (h : ∀ i, |f i| ≤ g.r 1) :
    mgf g f ≤ exp (g.r (-10100)) := by
  have ha : |𝔼 i, f i| ≤ g.r 1 := (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))
  refine le_trans (Finset.expect_le_expect (fun i _ => mgf_point ha (h i))) ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _
omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} (hl : (l:ℝ) ≤ g.r 10000)
    (h : mgf g f ≤ exp (l * g.r (-10100))) :
    (𝔼 i, max ((𝔼 j, f j) - g.r 6000 - f i) 0) ≤ g.r (-9000000) := by
  apply le_of_mul_le_mul_left _ (g.r_pos (-5200))
  have hpt (x y : ℝ) : g.r (-5200) * max (x - g.r 6000 - y) 0 ≤
      exp (-g.r 800) * exp (g.r (-5200) * (x - y)) := by
    rw [← exp_add, mul_max_of_nonneg _ _ (g.r_pos _).le, mul_zero, sub_right_comm,
      mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
    refine max_le ?_ (exp_pos _).le
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect (fun i _ => hpt _ _)) ?_
  rw [← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le) ?_
  rw [← exp_add, ← g.r_add, ← le_log_iff_exp_le (g.r_pos _), g.log_r, neg_add_eq_sub]
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, sub_eq_add_neg, ← neg_mul]
  have hlog := (log_le_sub_one_of_pos (g.r_pos 1)).trans (sub_le_self _ zero_le_one)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hl (g.r_pos _).le)
     ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : _ ≤ (10:ℝ)^30).trans g.big.le) (g.r_pos 1).le))) ?_
  rw [← g.r_add, ← g.r_add]
  exact (step_sum (by decide) (by decide)).le
end Moment
namespace Run
theorem valid_root (r : Run s C D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := ⟨le_rfl, le_rfl⟩
  scale _ := rfl
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  len _ _ := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf, root, Frame.root]
private theorem deviation {x y b : ℝ} (hx : |x - b| ≤ l * g.r 1)
    (hy : |y| ≤ g.r 1) : |x + y - b| ≤ (↑(l+1 : ℕ) : ℝ) * g.r 1 := by
  rw [Nat.cast_add_one, add_mul, one_mul, add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hx hy)
lemma ix_step {n : ℕ} (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l))
    {m : ℕ} (i : Letter m) :
    n + inc i ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * (l+1)) := by
  have : inc i ≤ 2 := by cases i <;> simp [inc]
  rw [Set.mem_Icc] at hn ⊢
  omega
variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A]
theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  rebate := fun j => Empty.elim j }
theorem Valid.child [Fintype J] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a : Move s D} (ha : a.Small g) :
    r.Valid (l+1) (r.child l x a) where
  level := hl
  sound := Frame.sound_tensor hx.sound (a.sound _)
  ix i := ix_step (hx.ix i.1) i.2
  scale i := by
    change x.f.scale i.1 + shift D i.2 = 2 * (r.fam.leaf (x.ix i.1 + inc i.2)).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation (hx.len σ i.1) (ha.len σ i.2)
  h i := deviation (hx.h i.1) (ha.h i.2)
  rebate := by
    rintro (j|j) i
    · exact deviation (hx.rebate j i.1) (ha.h i.2)
    · exact deviation (hx.h i.1) ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (mgf_small _ ha.h)
      (Finset.expect_nonneg (fun _ _ => (exp_pos _).le)) (exp_pos _).le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    refine ⟨Sum.elim tag (fun _ => l), ?_, ?_⟩
    · rintro (j|j)
      · exact ⟨(hb j).1.trans (Nat.lt_succ_self _), (hb j).2⟩
      · exact ⟨Nat.lt_succ_self _, rfl⟩
    · rintro (j|j) (k|k) h
      · exact congrArg Sum.inl (hi h)
      · exact ((hb j).1.ne (congrArg Prod.fst h)).elim
      · exact ((hb k).1.ne (congrArg Prod.fst h.symm)).elim
      · exact congrArg Sum.inr (congrArg Prod.snd h)
end Run
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TaperDefinitions
section
section
namespace OAI.NumberTheory.Beal.Calibration
open Spectral WindowPrice NumberField Filter
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K]
def Taper (s : Input K)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧
  ∀ᶠ g : Rate in atTop, ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A)
      {ε U t : ℝ}, ε ≤ 1 → S.Regular g ε →
      (∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n) →
      0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + (2:ℝ) * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom
end OAI.NumberTheory.Beal.Calibration
end
end

-- OAI.NumberTheory.Beal.Calibration.TreeClose
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A : Type}
open Filter OAI.NumberTheory.Transcendence.Arith
def Selection (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ g : Rate in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base
variable {U t : ℝ}
private def gap (s : Input K) (t : ℝ) (v : FinPlace K) : ℝ :=
  finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v)
section Algebra
variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}
private def markers (S : State s q A) (t : ℝ) : ℝ :=
  2 * finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)
private def target (S : State s q A) (U t : ℝ) : ℝ :=
  S.b * (Fintype.card (XCoord s.m) * U + 2 * t) +
  (U-t) * finrank ℚ K * s.j + markers S t
private theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) (T : Trans s) (m : ℕ)
    (hD : (D^2) ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7)
    (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) :
    base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hpol := pol S U t T m (D^2) (g.r 500000) ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  have e : g.r (-10000) ≤ g.r (-1500) := g.r_strictMono.monotone (by decide)
  unfold target
  linear_combination 2*h.lower + hpol + hn + hp + htaper + 4*he + e
private theorem pure_charge (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) :
    (Move.pure htu V).charge S = target S U t := by
  rw [target, markers]
  simp only [Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]
private theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (w : ℝ) (ht : t - w ≤ U)
    (V : (Act.pure s U (t - w)).Vol (-2 * log D))
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j)
    (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U (t - w)) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest U (t - w)) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination hh + hl + 2*he + (g.r_pos (-1500)).le
private theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g)
    (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps (.pure s U t)) ≤ _ at hh
  linear_combination hh + hl + hg
private theorem idle (h : Sharp S C D g ε base)
    (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  have hid : (Move.idle s D).charge S = 0 := by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, Act.idle_pred]
    simp [Act.idle]
  rw [hid] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination hh + hl + 7*he + 5*(g.r_pos (-1500)).le
private theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (v : FinPlace K)
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g)
    (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps (.mix s U t v)) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7 := by
    unfold target markers gap
    simp only [Move.charge, Move.mix, Act.mix_h_sum, ite_true]
    linear_combination hp
  constructor
  · have hh := h.upper _ hm
    change S.cost C (S.mixTest U t v) ≤ _ at hh
    linear_combination hh + hv + hl + he
  · have hh := h.bare _ hm rfl
    change S.cost C (S.taps (.mix s U t v)) ≤ _ at hh
    linear_combination hh + hv + hl + hg
end Algebra
private theorem absorb {i j : ℤ} (x : ℝ) (hi : 1 ≤ i) (hij : i < j) :
    ∀ᶠ g : Rate in atTop, g.r i + x ≤ g.r j := by
  filter_upwards [Rate.big_r x, Rate.big_r 2] with g hx h2
  calc g.r i + x
    _ ≤ g.r i + g.r i := add_le_add le_rfl (hx.trans (g.r_strictMono.monotone hi))
    _ = g.r i * 2 := (mul_two _).symm
    _ ≤ g.r i * g.r 1 := mul_le_mul_of_nonneg_left h2 (g.r_pos _).le
    _ ≤ g.r j := by rw [← g.r_add]; exact g.r_strictMono.monotone (by omega)
private theorem multiple {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩
theorem calibration_of_selection (sel : Selection s C) (mv : MovesAPI s) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht : 0 ≤ t := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have hε : 0 < ε := r.r_pos _
  have hε' : ε ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  have he : 0 < ε / 7 := by positivity
  obtain ⟨T,hT⟩ := mv.neg U t _ ht htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      (Nat.mul_pos hM (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos))
      (eventually_all.mpr (fun v : ↥small => mv.mix U t v _ (h₁ v) (h₂ v) he))
  choose V hV using hMix
  obtain ⟨N,hN⟩ := hT (-2 * log D)
  obtain ⟨P,hP⟩ := mv.pure U t ht htu.le (-2 * log D)
  obtain ⟨B,hB⟩ := mv.pure U _ (sub_nonneg.mpr hwt.le) hw (-2 * log D)
  filter_upwards [sel D hD1 hDl ε hε, htap, Rate.small he, Rate.big_r U,
    absorb U (by decide : (1:ℤ) ≤ 12000) (by decide : (12000:ℤ) < 500000),
    (Move.idle s D).small_eventually, (Move.neg N).small_eventually,
    (Move.pure htu.le P).small_eventually, (Move.pure hw B).small_eventually,
    absorb (i := 30000) (j := 40000) (5 * (ε / 7)) (by decide) (by decide),
    eventually_all.mpr (fun v : ↥small =>
      ((Move.mix (h₁ v) (h₂ v) (V v)).small_eventually).and
       (absorb (i := 30000) (j := 40000) (gap s t v + 6 * (ε / 7)) (by decide) (by decide)))]
    with g hs htap' he' hU hU' i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone (by decide)).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd : p^2 * T.N ∣ D := (dvd_mul_left ..).trans hD
  have hdvdp : p ∣ D := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hdvd
  obtain ⟨q,A,f,ne,S,base,h⟩ := hs
  refine ⟨q,A,f,ne,S,D^2,hpos,dvd_pow ((dvd_mul_right ..).trans hD) (by decide),?_⟩
  have hδ : ∃ n : ℕ, (p : 𝓞 K) ∣ S.P.stage.δ ^ n := by
    obtain ⟨k,hk⟩ := h.dvd_pow
    exact ⟨k,(Nat.cast_dvd_cast hdvdp).trans hk⟩
  have hl := lower h pol T (p^2) hpos.ne' (dvd_pow hdvd (by decide)) ht htu.le hU'
    (htap' p hp dvd_rfl S hε' h.toRegular hδ ht htu.le
      (hU.trans (g.r_strictMono.monotone (by decide))))
    N hN n herr
  have hm := fun v : ↥small =>
    mixed h hl herr v (h₁ v) (h₂ v) (V v) (hV v) (m v).1 (m v).2
  exact ⟨h.toRegular, minus h hl herr _ hw B hB b, fun v hv => (hm ⟨v,hv⟩).1,
    pureBare h hl htu.le P hP p' hb, fun v hv => (hm ⟨v,hv⟩).2, idle h herr i⟩
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.TreeSelect
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical
variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}
namespace Run
section Estimates
variable {i j k : ℤ} {x y : ℝ}
private lemma r_mul (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (h : 0 ≤ y := by positivity) : x * y ≤ g.r (i+j) :=
  (mul_le_mul hx hy h (g.r_pos _).le).trans_eq (g.r_add ..).symm
private lemma r_two : 2 ≤ g.r 1 :=
  (show (2:ℝ) ≤ 10^30 by norm_num).trans g.big.le
private lemma grow (hx : x ≤ g.r i) (h : i ≤ k := by decide) : x ≤ g.r k :=
  hx.trans (g.r_strictMono.monotone h)
private lemma r_add (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (hi : i < k := by decide) (hj : j < k := by decide) : x + y ≤ g.r k :=
  (add_le_add hx hy).trans (step_sum hi hj).le
private lemma level_r (hl : l ≤ g.n 10000) : (l:ℝ) ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq (g.cast_n _)
private lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1)) (g.r_pos _).le
  obtain ⟨hx,hy⟩ := abs_sub_le_iff.mp (h.trans he)
  constructor
  · exact le_of_add_le_add_right
      ((step_sum (by decide) (by decide)).le.trans (sub_le_iff_le_add'.mp hy))
  · exact (sub_le_iff_le_add.mp hx).trans (step_sum (by decide) (by decide)).le
private lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) :
    x ∈ Set.Icc 0 (g.r 600000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1)) (g.r_pos _).le
  obtain ⟨hx,hx'⟩ := abs_sub_le_iff.mp (h.trans he)
  have hp := (g.r_pos _).le.trans hy.1
  constructor
  · have hlow : g.r (10000+1) ≤ y := (g.r_strictMono.monotone (by decide)).trans hy.1
    linear_combination hx' + hlow + hp
  · exact (sub_le_iff_le_add.mp hx).trans (r_add le_rfl (r_mul r_two hy.2))
variable (r : Run s C D g ε)
private lemma width_bounds {n : ℕ} (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  constructor
  · have hn' : g.r 500000 ≤ n := (g.cast_n 500000).symm.trans_le (Nat.cast_le.mpr hn.1)
    apply le_add_of_nonneg_of_le (Leaf.width_nonneg _)
    exact ((g.r_strictMono.monotone (by decide)).trans hn').trans
      (le_mul_of_one_le_right (by positivity) r.log_one)
  · have hn' : (n:ℝ) ≤ g.r 501000 := by
      refine (Nat.cast_le.mpr hn.2).trans ?_
      rw [Nat.cast_add, g.cast_n, Nat.cast_mul, Nat.cast_ofNat]
      exact r_add le_rfl (r_mul r_two (level_r hl))
    exact r_add r.good.width_zero (r_mul hn' r.bounds.step (zero_le_one.trans r.log_one))
private lemma log_lo :
    log (band s g l).lo = (g.r 10000 - l) * g.r 50000 + log s.band.lo := by
  change log (freq g l * s.band.lo) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.pos.ne', log_exp]
private lemma log_hi :
    log (band s g l).hi = (g.r 10000 - l) * g.r 50000 + log s.band.hi := by
  change log (freq g l * s.band.hi) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.hi_pos.ne', log_exp]
include r
private lemma band_lo (hl : l ≤ g.n 10000) :
    exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band s g l).pos, log_lo]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le
  · exact (abs_le.mp (grow r.bounds.band_lo)).1
private lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band s g l).hi_pos, log_hi]
  exact r_add (r_mul (sub_le_self _ (by positivity)) le_rfl (g.r_pos _).le) (abs_le.mp r.bounds.band_hi).2
omit r in
private lemma separation {t : ℕ} (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  have h : (t:ℝ) + 1 ≤ l := by exact_mod_cast ht
  have hp := g.r_pos 50000
  linear_combination (g.r 50000) * h
private lemma band_apart {t : ℕ} (ht : t < l) :
    (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band s g l).hi_pos (band s g t).pos, log_hi, log_lo]
  have h : s.band.len ≤ g.r 50000 := grow r.bounds.band_len
  rw [s.band.len_eq] at h
  linear_combination h + separation (g := g) ht
private lemma freq_bounds {t : ℕ} (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) := by
  constructor
  · rw [freq, le_div_iff₀ (exp_pos _), ← exp_add,
      ← le_log_iff_exp_le (band s g t).pos, log_lo]
    have h := step_sum (g := g) (by decide : (49000:ℤ) < 50000) (by decide : (1:ℤ) < 50000)
    linear_combination separation (g := g) ht + h.le + (abs_le.mp r.bounds.band_lo).1
  · have hp : 1 ≤ freq g l :=
      one_le_exp (mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le)
    exact (div_le_self (band s g t).pos.le hp).trans ((band s g t).lt.le.trans (r.band_hi))
end Estimates
variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]
private lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  obtain ⟨tag,h,hi⟩ := hx.tags
  let f : J → Fin l × Gal(K/ℚ) := fun j => (⟨tag j, (h j).1⟩, (x.f.reb j).slot.σ)
  have hf : Function.Injective f := fun _ _ e =>
    hi (congrArg (fun p : Fin l × Gal(K/ℚ) => ((p.1:ℕ),p.2)) e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul, g.cast_n]
  exact grow (r_mul (level_r hx.level) r.bounds.degree)
variable [Nonempty A]
private theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level (hx.ix i)
  base := by
    change (𝔼 i, x.f.h i) - g.r 6000 ∈ _
    constructor
    · exact sub_nonneg.mpr (Finset.le_expect Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).1))
    · exact (sub_le_self _ (g.r_pos _).le).trans (Finset.expect_le Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).2))
  depth i := (depth hx.level (hx.h i)).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_lo (ht.le.trans hx.level)
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_hi
  apart j k hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp only [data, (h j).2, (h k).2]
    rcases lt_trichotomy (tag j) (tag k) with h | h | h
    · exact .inr (.inr (r.band_apart h))
    · exact .inl ⟨congrArg _ h, fun e => hjk (hi (Prod.ext h e))⟩
    · exact .inr (.inl (r.band_apart h))
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.norm_sq σ i
  total σ := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.total σ
  len σ i := length hx.level (hx.len σ i)
    (r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right _ _⟩)
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment
private theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid
omit [Nonempty A] in
private theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have ⟨h,h'⟩ := depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room (ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    rw [h]
    exact r.freq_bounds ht hx.level
private theorem Chosen.sharp (hx : r.Chosen l x) :
    Sharp (r.snap l x) C D g ε (r.refPrice x) where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    refine le_trans ?_ (r.idle_lower x l hx.sound (fun i => grow (depth hx.level (hx.h i)).2))
    exact sub_le_sub_left (grow (r_mul r.bounds.letters (r_mul r_two le_rfl (g.r_pos _).le) (mul_nonneg (by norm_num) (g.r_pos _).le))) _
  upper a ha := by
    refine (upper_exact a hx (hx.toValid.child hx.room ha)).trans ?_
    exact add_le_add le_rfl (grow (r_mul r.bounds.letters le_rfl (g.r_pos _).le))
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    refine (bare_exact a hx hm hy hy.erase
      (fun j i => (depth hy.level (hy.rebate j i)).2)).trans ?_
    have hh : (r.snap l x).h ≤ g.r 12000 :=
      Finset.expect_le Finset.univ_nonempty
        (fun i _ => (Nat.cast_le.mpr (hx.regular.count i)).trans_eq (g.cast_n _))
    have hh0 : 0 ≤ (r.snap l x).h := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact add_le_add le_rfl (r_add (r_mul r.bounds.letters le_rfl (g.r_pos _).le)
      (r_mul (r_mul (r_mul r_two r.bounds.band_len s.band.len_pos.le) le_rfl (g.r_pos _).le)
        (r_add (k := 13000) (r_mul r.bounds.letters hh) r.bounds.degree)))
private theorem bottleneck (s : ℕ → Set ℝ) (b τ : ℝ) (n : ℕ)
    (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) :
    ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l+1), y ≤ x + τ := by
  by_contra! h
  have go (l : ℕ) (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x := by
    induction l with
    | zero => simpa using h₀
    | succ l ih =>
      obtain ⟨x,hx,hx'⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨y,hy,hy'⟩ := h l hl x hx
      refine ⟨y,hy,le_trans ?_ hy'.le⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add hx' le_rfl
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'
private theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000),
      y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    exact step_sum (by decide) (by decide)
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := bottleneck _ _ _ _ h₀ hn
  have hc : r.Chosen l x := ⟨hx,hl,h⟩
  exact ⟨_,A,f,ne,_,_,hc.sharp⟩
end Run
open Filter
private theorem eventual_bounds (s : Input K) (D : ℕ) : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r (Fintype.card (Letter s.m)), Rate.big_r (finrank ℚ K),
    Rate.big_r |log s.band.lo|, Rate.big_r |log s.band.hi|,
    Rate.big_r s.band.len, Rate.big_r (log D)] with g a b c d e f
  exact ⟨a,b,c,d,e,f⟩
theorem selection [IsGalois ℚ K] (s : Input K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) :
    Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩
theorem calibrate [IsGalois ℚ K] (s : Input K) (C : TestPrice K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost)
    (moves : MovesAPI s)
    (polar : Polar s C)
    (taper : Taper s C.cost) :
    Calibrated s C :=
  calibration_of_selection (selection s width sweep) moves polar taper
end OAI.NumberTheory.Beal.Calibration.Tree
end
end
end

-- OAI.NumberTheory.Beal.Calibration.LatticeApproximation
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.ArchApprox
open NumberField Module Filter
open scoped ComplexConjugate Topology
variable {K : Type*} [Field K] [NumberField K]
lemma exists_coeff (v : (K →+* ℂ) → ℂ) :
    ∃ a : Free.ChooseBasisIndex ℤ (𝓞 K) → ℝ, ∀ σ : K →+* ℂ,
      ∑ i, a i * σ (RingOfIntegers.basis K i) = (v σ + conj (v (star σ))) / 2 := by
  let z := (canonicalEmbedding.latticeBasis K).repr v
  have hv (σ : K →+* ℂ) :
      ∑ i, z i * σ (RingOfIntegers.basis K i) = v σ := by
    have h := congrFun ((canonicalEmbedding.latticeBasis K).sum_repr v) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      canonicalEmbedding.latticeBasis_apply, integralBasis_apply] at h
    exact h
  refine ⟨fun i => (z i).re, fun σ => ?_⟩
  rw [← hv σ, ← hv (star σ), map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.re_eq_add_conj, add_div, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div,
    map_mul, add_div]
  simp
lemma rounding :
    ∃ C : ℝ, ∀ v : (K →+* ℂ) → ℂ, (∀ σ, v (star σ) = conj (v σ)) →
      ∃ x : 𝓞 K, ∀ σ : K →+* ℂ, ‖σ x - v σ‖ ≤ C := by
  refine ⟨∑ σ : K →+* ℂ, ∑ i, ‖σ (RingOfIntegers.basis K i)‖, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff v
  simp only [hv, starRingEnd_self_apply, add_self_div_two] at ha
  refine ⟨∑ i, ⌊a i⌋ • RingOfIntegers.basis K i, fun σ => ?_⟩
  apply le_trans _ (Finset.single_le_sum
    (f := fun σ : K →+* ℂ => ∑ i, ‖σ (RingOfIntegers.basis K i)‖)
    (fun _ _ => by positivity) (Finset.mem_univ σ))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f _ - v σ‖ ≤ _
  rw [map_sum, ← ha, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖f _ - _ * f (RingOfIntegers.basis K i)‖ ≤ _
  rw [map_zsmul, zsmul_eq_mul, ← sub_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (a i)],
    by linarith [Int.floor_le (a i)]⟩
lemma approximate (v : (K →+* ℂ) → ℂ) (hv : ∀ σ, v (star σ) = conj (v σ)) :
    ∃ x : ℕ → 𝓞 K, ∀ σ : K →+* ℂ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * σ (x n)) atTop (𝓝 (v σ)) := by
  obtain ⟨C, h⟩ := rounding (K := K)
  choose x hx using fun n : ℕ => h (fun σ => n * v σ) (by simp [hv])
  refine ⟨x, fun σ => tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) ?_
      (tendsto_const_nhds.div_atTop (a := C) tendsto_natCast_atTop_atTop))⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀' (by positivity), ← Complex.norm_natCast, ← norm_mul, mul_sub,
    mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact hx n σ
end OAI.NumberTheory.Beal.ArchApprox
end
end
end

-- OAI.NumberTheory.Beal.Calibration.MoveCosts
section
noncomputable section
namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real Module Filter
open Spectral OAI.NumberTheory.Transcendence.Arith
open scoped Topology ComplexOrder BigOperators ComplexConjugate
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
namespace GS
section Gram
variable {i j : Type*} [Fintype i] [Fintype j]
def gram (A : Matrix i j ℂ) : Matrix i i ℂ :=
  A * Aᴴ
def vol [DecidableEq i] (A : Matrix i j ℂ) : ℝ :=
  log ‖(gram A).det‖ / 2
omit [Fintype i] in
lemma norm_gram_apply (A : Matrix i j ℂ) (x : i) :
    ‖gram A x x‖ = ∑ y, ‖A x y‖ ^ 2 := by
  have : gram A x x = Complex.ofReal (∑ y, ‖A x y‖ ^ 2) := by
    simp [gram, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  positivity
omit [Fintype i] in
lemma gram_rows (A : Matrix i j ℂ) {k : Type*} (f : k → i) :
    gram (A.submatrix f id) = (gram A).submatrix f f := rfl
lemma gram_mul {k : Type*} (L : Matrix k i ℂ) (A : Matrix i j ℂ) :
    gram (L * A) = L * gram A * Lᴴ := by
  simp [gram, Matrix.mul_assoc]
lemma gram_pos [DecidableEq i] {A : Matrix i i ℂ} (h : IsUnit A) :
    (gram A).PosDef := by
  simpa [gram] using PosDef.one.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit h)
lemma det_gram_mul {L : Matrix i i ℂ} [DecidableEq i] (h : L.det = 1)
    (A : Matrix i j ℂ) :
    (gram (L * A)).det = (gram A).det := by
  simp [gram_mul, h]
lemma vol_zero [DecidableEq i] {A : Matrix i i ℂ} (h : A.det = 1) :
    vol A = 0 := by
  simp [vol, gram, h]
structure Orth (r : i → ℕ) (A : Matrix i j ℂ) where
  inj : Function.Injective r
  pos : (gram A).PosDef
  L : Matrix i i ℂ
  diag (x : i) : L x x = 1
  tri {x y} : r x < r y → L x y = 0
  off {x y} : x ≠ y → gram (L * A) x y = 0
lemma orth_exists {r : i → ℕ} {A : Matrix i j ℂ} (hr : Function.Injective r)
    (ha : (gram A).PosDef) : Nonempty (Orth r A) := by
  let := LinearOrder.lift' r hr
  let : LocallyFiniteOrderBot i :=
    ⟨fun x => {y | y < x}, fun x => {y | y ≤ x}, by simp, by simp⟩
  let M := LDL.lowerInv ha
  have hd : (∏ x, M x x) ≠ 0 := by
    rw [← M.det_of_isLowerTriangular (fun _ _ h => LDL.isLowerTriangular_lowerInv ha h)]
    exact (isUnit_iff_isUnit_det M |>.mp (isUnit_of_invertible M)).ne_zero
  let D := diagonal fun x => (M x x)⁻¹
  refine ⟨hr, ha, D * M, ?_, ?_, ?_⟩
  · intro x
    rw [diagonal_mul, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mp hd x (Finset.mem_univ _))]
  · intro x y h
    rw [diagonal_mul, show M x y = 0 from LDL.isLowerTriangular_lowerInv ha h, mul_zero]
  · intro x y h
    rw [Matrix.mul_assoc, gram_mul, gram_mul, ← LDL.diag_eq_lowerInv_conj]
    simp [D, LDL.diag, h]
namespace Orth
variable {r : i → ℕ} {A : Matrix i j ℂ} (O : Orth r A)
def len (x : i) : ℝ :=
  log ‖gram (O.L * A) x x‖ / 2
lemma det [DecidableEq i] : O.L.det = 1 := by
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular _ (fun _ _ h => O.tri h)]
  simp [O.diag]
lemma nz (x : i) : 0 < ‖gram (O.L * A) x x‖ := by
  classical
  have u : IsUnit O.L := by
    rw [isUnit_iff_isUnit_det, O.det]
    exact isUnit_one
  rw [gram_mul]
  exact norm_pos_iff.mpr
    (O.pos.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit u)).diag_pos.ne'
lemma norm (x : i) :
    ∑ y, ‖(O.L * A) x y‖ ^ 2 = exp (2 * O.len x) := by
  rw [len, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log (O.nz x), norm_gram_apply]
lemma total [DecidableEq i] :
    ∑ x, O.len x = vol A := by
  simp_rw [len]
  rw [← Finset.sum_div, vol, ← det_gram_mul O.det]
  let := LinearOrder.lift' r O.inj
  rw [det_of_isLowerTriangular (gram (O.L * A)) (fun _ _ h => O.off (ne_of_lt h)), norm_prod,
    log_prod (fun x _ => (O.nz x).ne')]
lemma initial {k : Type*} [Fintype k] [DecidableEq k] (f : k → i)
    (hf : Function.Injective f)
    (h : ∀ x y, y ∉ Set.range f → r (f x) < r y) :
    ∑ x, O.len (f x) = vol (A.submatrix f id) := by
  have H : O.L.submatrix f f * A.submatrix f id = (O.L * A).submatrix f id := by
    ext x z
    rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Fintype.sum_of_injective _ hf _ _ ?_ (fun _ => rfl)
    intro y hy
    rw [O.tri (h x y hy), zero_mul]
  let W : Orth (r ∘ f) (A.submatrix f id) := {
    inj := O.inj.comp hf
    pos := O.pos.submatrix hf
    L := O.L.submatrix f f
    diag _ := O.diag _
    tri := O.tri
    off := by intro x y hxy; rw [H]; exact O.off (hf.ne hxy) }
  rw [← W.total]
  simp [len, W, H, gram_rows]
end Orth
end Gram
section MoveLift
variable {r : Coord m → ℕ} {A : Matrix (Coord m) (Coord m) ℂ}
section
variable (w c : ℝ)
def toll : ℝ :=
  log (1 + c ^ 2 * exp (2 * w)) / 2
@[simp] lemma toll_zero : toll w 0 = 0 := by simp [toll]
def corr : ℝ :=
  -(c * exp (2 * w)) / (1 + c ^ 2 * exp (2 * w))
lemma exp_toll : exp (2 * toll w c) = 1 + c ^ 2 * exp (2 * w) := by
  rw [toll, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), exp_log]
  positivity
lemma corr_norm :
    (corr w c) ^ 2 + (corr w c * c + 1) ^ 2 * exp (2 * w)
      = exp (2 * (w - toll w c)) := by
  rw [mul_sub, exp_sub, exp_toll, corr]
  field_simp
  ring
variable (O : Orth r A)
def liftedL : Matrix (Letter m) (Letter m) ℂ :=
  .fromBlocks O.L 0 (corr w c • A⁻¹) 1
lemma liftedL_mul (ha : A.det = 1) :
    liftedL w c O * fromBlocks A (c • A) 0 1 =
      fromBlocks (O.L * A) (c • (O.L * A)) (corr w c • 1) ((corr w c * c + 1) • 1) := by
  simp [liftedL, fromBlocks_multiply, nonsing_inv_mul _ (ha.symm ▸ isUnit_one), add_smul, mul_smul]
  exact smul_comm _ _ _
def lengths : Letter m → ℝ :=
  Sum.elim (fun i => O.len i + toll w c) (fun _ => w - toll w c)
lemma norm_lifted (ha : A.det = 1) (i : Letter m) :
    ∑ j, ‖(liftedL w c O * (fromBlocks A (c • A) 0 1 : Matrix (Letter m) (Letter m) ℂ)) i j‖ ^ 2 *
      exp (2 * Act.logScale w j) = exp (2 * lengths w c O i) := by
  rw [liftedL_mul w c O ha, Fintype.sum_sum_type]
  cases i with
  | inl i =>
    simp [Act.logScale, lengths, mul_pow, -Fintype.sum_sum_type]
    rw [← Finset.sum_mul, ← Finset.mul_sum, O.norm, mul_add, exp_add, exp_toll]
    ring
  | inr i =>
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simpa [Act.logScale, lengths, -Complex.ofReal_add, -Complex.ofReal_mul]
        using corr_norm w c
    all_goals intro j _ h; simp [Ne.symm h]
lemma total_lifted (ha : A.det = 1) :
    ∑ i, lengths w c O i = ∑ i : Letter m, Act.logScale w i := by
  rw [Fintype.sum_sum_type (f := Act.logScale w), Fintype.sum_sum_type]
  simp [Act.logScale, lengths, -Fintype.sum_sum_type, Finset.sum_add_distrib, O.total,
    vol_zero ha]
def liftedRank (r : Coord m → ℕ) : Letter m → ℕ :=
  Sum.elim r (fun _ => Finset.univ.sup r + 1)
lemma tri_lifted {h : Coord m → ℝ}
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (i j : Letter m) (hne : liftedL w c O i j ≠ 0) :
    i = j ∨ liftedRank r j < liftedRank r i ∧ Sum.elim h (fun _ => 0) i ≤
      Sum.elim h (fun _ => 0) j := by
  rcases i with i | i <;> rcases j with j | j
  · rcases lt_trichotomy (r j) (r i) with e | e | e
    · exact Or.inr ⟨e, hr i j e⟩
    · rw [O.inj e]; exact Or.inl rfl
    · exact (hne (O.tri e)).elim
  · exact (hne rfl).elim
  · right
    refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ j)), hc ?_ j⟩
    intro hz
    exact hne (by simp [liftedL, corr, hz])
  · left
    simpa [liftedL, Matrix.one_apply] using hne
end
lemma exists_lift (a : Act K m) (w c : ℝ) (h : Coord m → ℝ) (r : Coord m → ℕ)
    (M : (K →+* ℂ) → Matrix (Coord m) (Coord m) ℂ) (P : (K →+* ℂ) → ℝ)
    (hmat : ∀ σ : K →+* ℂ, a.mat.map (fun x => σ x) =
      fromBlocks (M σ) (c • M σ) 0 1)
    (hdet : ∀ σ, (M σ).det = 1)
    (hh : a.h = Sum.elim h (fun _ => 0))
    (hc : c ≠ 0 → ∀ j, 0 ≤ h j)
    (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M σ)), ∑ i, h i * O.len i = P σ) :
    ∃ V : a.Vol w, V.pred = (∑ σ, P σ) + Module.finrank ℚ K * (∑ i, h i) * toll w c := by
  let O (σ) : Orth r (M σ) :=
    (orth_exists hi (gram_pos (by rw [isUnit_iff_isUnit_det, hdet]; exact isUnit_one))).some
  let V : a.Vol w := {
    len σ := lengths w c (O σ)
    lo σ := liftedL w c (O σ)
    rank := liftedRank r
    diag σ i := by cases i <;> simp [liftedL, (O σ).diag]
    tri σ i j hne := hh.symm ▸ tri_lifted w c (O σ) hr hc i j hne
    norm_sq σ i := by rw [hmat]; exact (norm_lifted w c (O σ) (hdet σ) i).le
    total σ := total_lifted w c (O σ) (hdet σ) }
  refine ⟨V, ?_⟩
  unfold Act.Vol.pred
  rw [Fintype.sum_sum_type, hh]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [V, lengths, Sum.elim_inl, mul_add, Finset.sum_add_distrib, hpred, ← Finset.sum_mul]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
def front : Coord m → ℕ :=
  Sum.elim (fun i => (Fintype.equivFin _ i).val)
    (fun i => Fintype.card (XCoord m) + i.val)
lemma front_lt (i : XCoord m) (j : Fin 2) : front (.inl i) < front (m := m) (.inr j) :=
  lt_of_lt_of_le (Fintype.equivFin _ i).isLt (Nat.le_add_right _ _)
lemma front_injective : Function.Injective (front (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext h))
  · exact (front_lt i j).ne h |>.elim
  · exact (front_lt j i).ne' h |>.elim
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))
def back : Coord m → ℕ :=
  Sum.elim (fun i => 2 + (Fintype.equivFin _ i).val) (fun i => i.val)
lemma back_lt (i : XCoord m) (j : Fin 2) : back (m := m) (.inr j) < back (.inl i) :=
  lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)
lemma back_injective : Function.Injective (back (m := m)) := by
  rintro (i | i) (j | j) h
  · exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h)))
  · exact (back_lt i j).ne' h |>.elim
  · exact (back_lt j i).ne h |>.elim
  · exact congrArg _ (Fin.ext h)
def emb (σ : K →+* ℂ) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap (𝓞 K) K)
omit [NumberField K] in
lemma det_map (M : Matrix (Coord m) (Coord m) (𝓞 K)) (hd : M.det = 1) (σ : K →+* ℂ) :
    (M.map (emb σ)).det = 1 :=
  ((emb σ).map_det M).symm.trans (hd ▸ map_one (emb σ))
lemma lift_xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K))
    (h : Coord m → ℝ) (w : ℝ) (r : Coord m → ℕ) (P : (K →+* ℂ) → ℝ)
    (hdet : M.det = 1) (hi : Function.Injective r)
    (hr : ∀ i j, r j < r i → h i ≤ h j)
    (hpred : ∀ σ (O : Orth r (M.map (emb σ))), ∑ i, h i * O.len i = P σ) :
    ∃ V : (Act.xOnly M h).Vol w, V.pred = ∑ σ, P σ := by
  have hmat (σ : K →+* ℂ) : (Act.xOnly M h).mat.map (emb σ) =
      fromBlocks (M.map (emb σ)) ((0 : ℝ) • M.map (emb σ)) 0 1 := by
    ext (i | i) (j | j) <;> simp [Act.xOnly, Matrix.one_apply, apply_ite (emb σ)]
  simpa using exists_lift (Act.xOnly M h) w 0 h r (fun σ => M.map (emb σ)) P
    hmat (det_map M hdet) rfl (by simp) hi hr hpred
end MoveLift
section MoveGraph
variable (s : Input K) (σ : K →+* ℂ)
def linear : Matrix (XCoord s.m) (Fin 2) ℂ := s.L.map (emb σ)
def localJ : ℝ := log ‖(s.Xi σ).det‖ / 2
lemma sum_localJ :
    ∑ σ, localJ s σ = Module.finrank ℚ K * s.j := by
  rw [← Fintype.card_mul_expect, Embeddings.card]; rfl
lemma xi_eq : s.Xi σ = 1 + (linear s σ)ᴴ * linear s σ := rfl
lemma xi_pos : (s.Xi σ).PosDef :=
  .add_posSemidef .one (posSemidef_conjTranspose_mul_self (linear s σ))
lemma xi_ne : (s.Xi σ).det ≠ 0 := (xi_pos s σ).det_pos.ne'
def C : Matrix (XCoord s.m) (Coord s.m) ℂ := fromCols 1 (-(linear s σ))
def Y : Matrix (Fin 2) (Coord s.m) ℂ := fromCols 0 1
def H : Matrix (Fin 2) (XCoord s.m) ℂ := (s.Xi σ)⁻¹ * (linear s σ)ᴴ
def proj : Matrix (Fin 2) (Coord s.m) ℂ := Y s + H s σ * C s σ
lemma det_gram_C : (gram (C s σ)).det = (s.Xi σ).det := by
  simp [C, gram, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  exact det_one_add_mul_comm _ _
lemma vol_C : vol (C s σ) = localJ s σ := by rw [vol, det_gram_C]; rfl
lemma rows_cipher :
    (cipher s).map (emb σ) = fromRows (C s σ) (Y s) := by
  ext (i | i) (j | j) <;> simp [cipher, C, Y, linear, Matrix.one_apply, apply_ite (emb σ)]
lemma proj_eq :
    proj s σ = fromCols (H s σ) (s.Xi σ)⁻¹ := by
  have d : 1 - H s σ * linear s σ = (s.Xi σ)⁻¹ := by
    rw [H, Matrix.mul_assoc, sub_eq_iff_eq_add, ← mul_one_add,
      ← xi_eq, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ))]
  rw [← d]
  ext i (j | j) <;> simp [proj, Y, C, sub_eq_add_neg]
lemma orth_proj : proj s σ * (C s σ)ᴴ = 0 := by
  simp [proj_eq, C, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows, H]
lemma gram_proj : gram (proj s σ) = (s.Xi σ)⁻¹ := by
  rw [gram]
  nth_rw 2 [proj]
  rw [conjTranspose_add, conjTranspose_mul, Matrix.mul_add, ← Matrix.mul_assoc _ (C s σ)ᴴ,
    orth_proj]
  simp [proj_eq, Y, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
lemma vol_proj : vol (proj s σ) = -localJ s σ := by
  simp [vol, gram_proj, localJ, neg_div]
lemma det_gram_rows {i : Type*} [Fintype i] [DecidableEq i] (F : Matrix i (Fin 2) ℂ) :
    (gram (fromRows (C s σ) (F * Y s))).det =
      (s.Xi σ).det * (F * (s.Xi σ)⁻¹ * Fᴴ).det := by
  let L : Matrix (XCoord s.m ⊕ i) (XCoord s.m ⊕ i) ℂ :=
    fromBlocks 1 0 (F * H s σ) 1
  have hd : L.det = 1 := by simp [L]
  have he : L * fromRows (C s σ) (F * Y s) = fromRows (C s σ) (F * proj s σ) := by
    simp [L, fromBlocks_mul_fromRows, proj, Matrix.mul_add, Matrix.mul_assoc, add_comm]
  rw [← det_gram_mul hd, he, gram, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromRows_mul_fromCols, show F * proj s σ * (C s σ)ᴴ = 0 by
      rw [Matrix.mul_assoc, orth_proj, Matrix.mul_zero],
    det_fromBlocks_zero₂₁, ← gram, det_gram_C, ← gram, gram_mul, gram_proj]
end MoveGraph
section MoveForward
variable (s : Input K)
lemma head_len (σ : K →+* ℂ) {A : Matrix (Coord s.m) (Coord s.m) ℂ}
    (O : Orth front A) (h : A.submatrix Sum.inl id = C s σ) :
    ∑ i, O.len (.inl i) = localJ s σ := by
  rw [O.initial Sum.inl Sum.inl_injective, h, vol_C]
  rintro i (j | j) hj
  · exact (hj ⟨_, rfl⟩).elim
  exact front_lt i j
lemma exists_pure (U t : ℝ) (htu : t ≤ U) (w : ℝ) :
    ∃ V : (Act.pure s U t).Vol w, V.pred = (U - t) * finrank ℚ K * s.j := by
  rw [mul_assoc, ← sum_localJ, Finset.mul_sum]
  refine lift_xOnly _ _ w front _ (cipher_det s) front_injective ?_ ?_
  · rintro (i | i) (j | j) h
    · exact le_rfl
    · exact (front_lt i j).not_gt h |>.elim
    · exact htu
    · exact le_rfl
  · intro σ O
    have h := O.total
    rw [vol_zero (det_map _ (cipher_det s) σ), Fintype.sum_sum_type] at h
    rw [Fintype.sum_sum_type]
    simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum,
      ← head_len s σ O (by rw [rows_cipher]; rfl)]
    linear_combination t * h
variable (v : FinPlace K) (σ : K →+* ℂ)
def basisA : Matrix (Coord s.m) (Coord s.m) ℂ := (cipherFlag s v).map (emb σ)
lemma basisA_det : (basisA s v σ).det = 1 := det_map _ (cipherFlag_det s v) σ
lemma basisA_head : (basisA s v σ).submatrix Sum.inl id = C s σ := by
  ext i (j | j) <;> simp [basisA, cipherFlag, C, linear, Matrix.one_apply, apply_ite (emb σ)]
def seg : XCoord m ⊕ Unit → Coord m := Sum.map id (fun _ => 0)
theorem seg_injective : Function.Injective (@seg m) :=
  Function.injective_id.sumMap (Function.injective_of_subsingleton _)
theorem seg_lt (i : XCoord m ⊕ Unit) (j : Coord m) (h : j ∉ Set.range seg) :
    front (seg i) < front j := by
  obtain j | j := j
  · exact (h ⟨.inl j, rfl⟩).elim
  obtain i | i := i
  · exact front_lt i j
  fin_cases j
  · exact (h ⟨.inr (), rfl⟩).elim
  exact Nat.lt_succ_self _
def α : Fin 2 → ℂ := fun i => (s.flag v).α i
def flg : Matrix Unit (Fin 2) ℂ := .of (fun _ => α s v)
lemma seg_rows : (basisA s v σ).submatrix seg id =
    fromRows (C s σ) (flg s v * Y s) := by
  ext (i | _) j
  · exact congrFun (congrFun (basisA_head s v σ) i) j
  · obtain j | j := j <;>
      simp [basisA, cipherFlag, seg, Y, flg, α]
lemma seg_det :
    (gram ((basisA s v σ).submatrix seg id)).det =
      (s.Xi σ).det * ((α s v ᵥ* (s.Xi σ)⁻¹) ⬝ᵥ α s v) := by
  rw [seg_rows, det_gram_rows, det_unique (n := Unit)]
  simp only [flg, α, Matrix.mul_apply, vecMul, dotProduct, of_apply, conjTranspose_apply,
    star_intCast]
lemma seg_len (O : Orth front (basisA s v σ)) :
    (∑ i, O.len (.inl i)) + O.len (.inr 0) =
      localJ s σ / 2 + (s.flag v).fee (s.Xi σ) := by
  have hlen := O.initial seg seg_injective seg_lt
  rw [Fintype.sum_sum_type, Fintype.sum_unique (fun i : Unit => _), vol, seg_det] at hlen
  have ne : (gram ((basisA s v σ).submatrix seg id)).det ≠ 0 :=
    (O.pos.submatrix seg_injective).det_pos.ne'
  rw [seg_det, mul_ne_zero_iff] at ne
  refine hlen.trans ?_
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr ne.1) (norm_ne_zero_iff.mpr ne.2), localJ]
  unfold α
  simp only [Flag.fee]
  ring
lemma pred_flag (U t : ℝ) (O : Orth front (basisA s v σ)) :
    ∑ i, flagH s U t v i * O.len i =
      (U - t) * localJ s σ + (s.flag v).w * (s.flag v).fee (s.Xi σ) := by
  have h := O.total
  rw [vol_zero (basisA_det s v σ), Fintype.sum_sum_type, Fin.sum_univ_two] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [flagH, Sum.elim_inl, Sum.elim_inr, cons_val_zero, cons_val_one, ← Finset.mul_sum]
  linear_combination
    (t - (s.flag v).w / 2) * h +
    (U - t - (s.flag v).w / 2) * head_len s σ O (basisA_head s v σ) +
    (s.flag v).w * seg_len s v σ O
lemma flagH_front {U t : ℝ} (h : t + (s.flag v).w / 2 ≤ U)
    (i j : Coord s.m) (hij : front j < front i) :
    flagH s U t v i ≤ flagH s U t v j := by
  have hh : t - (s.flag v).w / 2 ≤ t + (s.flag v).w / 2 := by
    linarith only [(s.flag v).w_nonneg]
  rcases i with i | i <;> rcases j with j | j
  · exact le_rfl
  · exact (front_lt i j).not_gt hij |>.elim
  · fin_cases i
    · exact h
    · exact hh.trans h
  · have : j < i := Nat.lt_of_add_lt_add_left hij
    have hi : i = 1 := by omega
    have hj : j = 0 := by omega
    rw [hi, hj]
    exact hh
lemma exists_mix (U t : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (w : ℝ) :
    ∃ V : (Act.mix s U t v).Vol w,
      V.pred = (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v +
        finrank ℚ K * (∑ i, flagH s U t v i) * toll w 1 := by
  have hS : ∑ σ, (s.flag v).fee (s.Xi σ) = finrank ℚ K * s.S v := by
    rw [← Fintype.card_mul_expect, Embeddings.card]; rfl
  rw [mul_assoc (U - t), mul_comm _ (s.flag v).w, mul_assoc (s.flag v).w, ← hS,
    ← sum_localJ, Finset.mul_sum, Finset.mul_sum (a := (s.flag v).w),
    ← Finset.sum_add_distrib]
  refine exists_lift _ w 1 _ front (basisA s v) _ ?_ (basisA_det s v) rfl ?_ front_injective
    (flagH_front s v hu) (fun σ => pred_flag s v σ U t)
  · intro σ
    change (Act.mix s U t v).mat.map (emb σ) = _
    ext (i | i) (j | j) <;> simp [Act.mix, basisA, Matrix.one_apply, apply_ite (emb σ)]
  · exact fun _ i => (Act.mix_h_mem s v ht hu (.inl i)).1
lemma tendsto_toll : Tendsto (fun D : ℕ => toll (-2 * log D) 1) atTop (𝓝 0) := by
  have h := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := h.const_mul_atTop_of_neg (show (-2 : ℝ) < 0 by norm_num)
  have h'' := tendsto_exp_atBot.comp (h'.const_mul_atBot (show (0 : ℝ) < 2 by norm_num))
  simpa [toll, Function.comp_def] using ((h''.const_add 1).log (by simp)).div_const 2
lemma eventually_mix (U t ε : ℝ) (ht : 0 ≤ t - (s.flag v).w / 2)
    (hu : t + (s.flag v).w / 2 ≤ U) (he : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U - t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε := by
  filter_upwards [(tendsto_toll.const_mul
      (finrank ℚ K * ∑ i, flagH s U t v i)).eventually
        (ge_mem_nhds (a := ε) (by simpa using he))] with D hD
  obtain ⟨V, hV⟩ := exists_mix s v U t ht hu (-2 * log D)
  exact ⟨V, hV.trans_le (by gcongr)⟩
end MoveForward
section MoveBackward
variable (s : Input K)
def shearCol (n : ℕ) : Matrix (XCoord s.m) (Fin 2) (𝓞 K) :=
  fromRows 0 ((n - 1 : 𝓞 K) • 1)
variable (n : ℕ) (B : Matrix (Fin 2) (Fin s.m) (𝓞 K))
def backward : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) * cipher s
lemma backward_det : (backward s n B).det = 1 := by
  let R := Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  have h : (fromBlocks 1 (shearCol s n) (fromCols B 1) ((n : 𝓞 K) • 1) : R) =
      (fromBlocks 1 0 (fromCols B 1) 1 : R) * fromBlocks 1 (shearCol s n) 0 1 := by
    simp [fromBlocks_multiply, shearCol, fromCols_mul_fromRows, sub_smul]
  simp [backward, h, cipher_det]
def negativeMove (hn : 0 < n) : Trans s where
  N := n
  pos := hn
  A := fromCols B 1
  mat := backward s n B
  unit := by rw [isUnit_iff_isUnit_det, backward_det]; exact isUnit_one
  row i := by
    funext j
    rw [backward, Matrix.mul_apply, Fintype.sum_sum_type, add_comm]
    simp [Matrix.one_apply, -Fintype.sum_sum_type, -Fin.sum_univ_two]
variable (σ : K →+* ℂ)
def sent : Matrix (Fin 2) (Coord s.m) ℂ :=
  ((backward s n B).map (emb σ)).submatrix Sum.inr id
lemma sent_eq :
    sent s n B σ = (n : ℂ) • Y s + fromCols (B.map (emb σ)) 1 * C s σ := by
  rw [sent, backward, Matrix.map_mul, rows_cipher]
  rw [fromBlocks_map, fromBlocks_mul_fromRows, fromCols_map,
    Matrix.map_smulₛₗ _ (emb σ) _ (by simp), map_natCast,
    Matrix.map_one (n := Fin 2) _ (by simp) (by simp), Matrix.smul_mul, Matrix.one_mul]
  exact (add_comm _ _)
lemma sent_pos : (gram (sent s n B σ)).PosDef := by
  rw [sent, gram_rows]
  apply PosDef.submatrix _ Sum.inr_injective
  apply gram_pos
  rw [isUnit_iff_isUnit_det, det_map _ (backward_det s n B)]
  exact isUnit_one
lemma pred_negative (U t : ℝ) (O : Orth back ((backward s n B).map (emb σ))) :
    ∑ i, pureH s (-U) (-t) i * O.len i = (U - t) * vol (sent s n B σ) := by
  have h := O.total
  rw [vol_zero (det_map _ (backward_det s n B) σ), Fintype.sum_sum_type] at h
  rw [sent, ← O.initial Sum.inr Sum.inr_injective, Fintype.sum_sum_type]
  · simp only [pureH, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    linear_combination -U * h
  · rintro i (j | j) hj
    · exact back_lt j i
    · exact (hj ⟨j, rfl⟩).elim
lemma H_star :
    H s (star σ) = (H s σ).map conj := by
  have hL : linear s (star σ) = (linear s σ).map conj := rfl
  have hX : s.Xi (star σ) = (s.Xi σ).map conj := by
    rw [xi_eq, xi_eq, hL, Matrix.map_add _ (by simp),
      Matrix.map_one _ (by simp) (by simp), Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]
  have hI : (s.Xi (star σ))⁻¹ = ((s.Xi σ)⁻¹).map conj := by
    apply Matrix.inv_eq_left_inv
    rw [hX, ← Matrix.map_mul, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (xi_ne s σ)),
      Matrix.map_one _ (by simp) (by simp)]
  rw [H, H, hL, hI, Matrix.map_mul, conjTranspose_map conj (fun _ => rfl)]
lemma H_dummy (i j : Fin 2) : H s σ i (.inr j) = 0 := by
  simp [H, Matrix.mul_apply, linear, s.Ldummy]
lemma approx_sent :
    ∃ b : ℕ → Matrix (Fin 2) (Fin s.m) (𝓞 K), ∀ σ,
      Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • sent s n (b n) σ) atTop (𝓝 (proj s σ)) := by
  choose x hx using fun i j =>
    ArchApprox.approximate (fun σ => H s σ i (.inl j)) (fun σ => by rw [H_star]; rfl)
  let b (n : ℕ) := Matrix.of (fun i j => x i j n)
  refine ⟨b, fun σ => ?_⟩
  have h : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ • fromCols ((b n).map (emb σ)) 1)
      atTop (𝓝 (H s σ)) := by
    refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr ?_)
    rintro (j | j)
    · exact hx i j σ
    · simp only [H_dummy, Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]
      have ht : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv₀_cobounded.comp tendsto_natCast_atTop_cobounded
      simpa only [zero_mul] using ht.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
  have hc : Continuous (fun M : Matrix _ _ ℂ => Y s + M * C s σ) :=
    continuous_const.add (continuous_id.matrix_mul continuous_const)
  refine ((hc.tendsto _).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply, sent_eq, smul_add]
  rw [inv_smul_smul₀ (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0)]
  exact congrArg (Y s + ·) (Matrix.smul_mul _ _ _)
lemma continuousAt_vol {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) : ContinuousAt vol A := by
  have hc : Continuous (fun M : Matrix i j ℂ => ‖(gram M).det‖) :=
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_det.norm
  exact (hc.continuousAt.log (norm_ne_zero_iff.mpr h)).div_const _
lemma vol_smul {i j : Type*} [Fintype i] [Fintype j] [DecidableEq i]
    {A : Matrix i j ℂ} (h : (gram A).det ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    vol (z • A) = vol A + Fintype.card i * log ‖z‖ := by
  rw [vol, gram, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    det_smul, ← gram, norm_mul, norm_pow, norm_mul, norm_star, ← sq,
    log_mul (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)))
      (norm_ne_zero_iff.mpr h), log_pow, log_pow, vol]
  push_cast
  ring
lemma exists_sent_le (u ε : ℝ) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ B,
      ∑ σ, u * vol (sent s n B σ) ≤
        u * finrank ℚ K * (2 * log n - s.j) + ε := by
  obtain ⟨b, hb⟩ := approx_sent s
  have ht (σ) : Tendsto (fun n : ℕ => vol (sent s n (b n) σ) - 2 * log n)
      atTop (𝓝 (-localJ s σ)) := by
    rw [← vol_proj]
    have hne : (gram (proj s σ)).det ≠ 0 := by
      rw [gram_proj, det_nonsing_inv]
      simp [xi_ne]
    refine ((continuousAt_vol hne).tendsto.comp (hb σ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Function.comp_apply,
      vol_smul (sent_pos s n (b n) σ).det_pos.ne' _
        (inv_ne_zero (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0))]
    simp [sub_eq_add_neg]
  have hsum := (tendsto_finsetSum Finset.univ (fun σ _ => ht σ)).const_mul u
  obtain ⟨n, hn, hk⟩ := ((eventually_gt_atTop 0).and
    (hsum.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))).exists
  refine ⟨n, hn, b n, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, sum_localJ, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul] at hk
  rw [← Finset.mul_sum]
  linear_combination hk
lemma exists_neg (U t ε : ℝ) (htu : t ≤ U) (he : 0 < ε) :
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U - t) * finrank ℚ K * (2 * log T.N - s.j) + ε := by
  obtain ⟨n, hn, B, hB⟩ := exists_sent_le s (U - t) ε he
  refine ⟨negativeMove s n B hn, fun w => ?_⟩
  have hr (i j) (h : back j < back i) : pureH s (-U) (-t) i ≤ pureH s (-U) (-t) j := by
    rcases i with i | i <;> rcases j with j | j
    · exact le_rfl
    · exact neg_le_neg htu
    · exact (back_lt j i).not_gt h |>.elim
    · exact le_rfl
  obtain ⟨V, hV⟩ := lift_xOnly _ _ w _ _ (backward_det s n B) back_injective hr
    (fun σ => pred_negative s n B σ U t)
  exact ⟨V, hV.trans_le hB⟩
end MoveBackward
end GS
theorem movesAPI (s : Input K) : MovesAPI s where
  pure U t _ := GS.exists_pure s U t
  mix U t v := GS.eventually_mix s v U t
  neg U t ε _ := GS.exists_neg s U t ε
end OAI.NumberTheory.Beal.Calibration
end
end

-- OAI.NumberTheory.Beal.Calibration.PolarRow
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
