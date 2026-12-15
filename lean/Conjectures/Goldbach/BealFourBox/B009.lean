import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.B003
import Conjectures.Goldbach.BealFourBox.B005
import Conjectures.Goldbach.BealFourBox.B008
import Conjectures.Goldbach.BealFourBox.F000
import Conjectures.Goldbach.BealFourBox.F001
import Conjectures.Goldbach.BealFourBox.G001
import Conjectures.Goldbach.BealFourBox.L000
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.L005
import Conjectures.Goldbach.BealFourBox.T000
import Conjectures.Goldbach.BealFourBox.W000
import Conjectures.Goldbach.BealFourBox.W001
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.ABC.Witt.Shape
section
section
noncomputable section
open OAI.NumberTheory.Beal.Profile
namespace OAI.NumberTheory.ABC.Witt.W
variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
@[simp] lemma trunc_ofFull (h : m ≤ n) (x : WittVector p R) :
    trunc h (ofFull x) = ofFull x := rfl
lemma trunc_surjective (h : m ≤ n) :
    Function.Surjective (trunc (p := p) (R := R) h) := by
  rintro x
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  exact ⟨ofFull x, rfl⟩
@[simp] lemma trunc_teich (h : m ≤ n) (x : R) :
    trunc (p := p) h (teich x) = teich x := rfl
lemma trunc_map (h : m ≤ n) (f : R →+* T) (x : W p n R) :
    trunc h (map f x) = map f (trunc h x) := rfl
lemma trunc_trunc {l : ℕ} (h : l ≤ m) (g : m ≤ n) (x : W p n R) :
    trunc h (trunc g x) = trunc (h.trans g) x := rfl
@[simp] lemma trunc_refl (x : W p n R) :
    trunc le_rfl x = x := rfl
def final : R →+ W p (n+1) R where
  toFun := single n
  map_zero' := single_zero _
  map_add' x y := by
    apply W.ext; intro j
    rw [slot_add_of_starts]
    · rw [slot_single, slot_single, slot_single]; split <;> simp
    · intro k hk
      rw [slot_single, ite_eq_right (by omega)]
@[simp] lemma slot_final (x : R) (j : Fin (n+1)) :
    (final (p := p) x).slot j = if j.val = n then x else 0 := rfl
@[simp] lemma map_final (f : R →+* T) (x : R) :
    map (p := p) (s := n+1) f (final x) = final (f x) := by
  apply W.ext; intro
  simp [apply_ite f]
lemma exact_final :
    Function.Exact final (trunc (p := p) (R := R) (n.le_succ)) := by
  intro x
  constructor
  · intro hx
    refine ⟨x.slot (Fin.last n), ?_⟩
    apply W.ext; intro j
    rw [slot_final]; split
    · rename_i hj; rw [show Fin.last n = j from Fin.ext hj.symm]
    · let k : Fin n := ⟨j, by omega⟩
      rw [← show (k.castLE n.le_succ) = j from rfl, ← slot_trunc, hx, slot_zero]
  · rintro ⟨x,rfl⟩
    apply W.ext; intro
    rw [slot_trunc, slot_final, Fin.val_castLE, ite_eq_right (by omega), slot_zero]
private def ghostFun (x : W p (n+1) R) :=
  ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val))
private lemma ghostFun_ofFull (x : WittVector p R) :
    ghostFun (n := n) (ofFull x) = WittVector.ghostComponent n x := by
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, ← Fin.sum_univ_eq_sum_range]
  rfl
def ghost : W p (n+1) R →+* R :=
  ofDesc ghostFun (WittVector.ghostComponent _) ghostFun_ofFull
lemma ghost_ofFull (x : WittVector p R) :
    ghost (n := n) (ofFull x) = WittVector.ghostComponent n x :=
  ghostFun_ofFull _
private lemma ghost_def' (x : W p (n+1) R) : ghost x = ghostFun x := rfl
lemma ghost_def (x : W p (n+1) R) :
    ghost x = ∑ j : Fin (n+1), (p : R) ^ j.val * x.slot j ^ (p ^ (n - j.val)) := ghost_def' x
@[simp] lemma ghost_teich (x : R) :
    ghost (n := n) (p := p) (teich x) = x ^ (p ^ n) := by
  change ghost (n := n) (ofFull (WittVector.teichmuller p x)) = _
  rw [ghost_ofFull, WittVector.ghostComponent_teichmuller]
lemma ghost_map (f : R →+* T) (x : W p (n+1) R) :
    ghost (map f x) = f (ghost x) := by
  simp [ghost_def]
lemma ghost_dvd (x : W p (n+1) R) :
    (p : R) ∣ base x ^ (p ^ n) - ghost x := by
  rw [ghost_def, Fin.sum_univ_succ, base_apply, Fin.val_zero, pow_zero,
    Nat.sub_zero, one_mul, sub_add_cancel_left, dvd_neg]
  exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.succ_ne_zero _)) _
instance [Finite R] : Finite (W p n R) := Finite.of_equiv _ slotEquiv.symm
variable (p n)
abbrev shape : Shape where
  X := W p n
  group := by intros; infer_instance
  D := Fin n
  w i := p ^ i.val
  pos i := pow_pos (Fact.out (p := p.Prime)).pos _
  coord := slotEquiv
  map f := (map f).toAddMonoidHom
  scale r := AddMonoidHom.mulLeft (teich r)
  coord_map _ _ _ := rfl
  coord_scale := slot_teich_mul
@[simp] lemma card_shape : Nat.card (shape p n).D = n :=
  Nat.card_fin n
abbrev final_op : Shape.Unary (p^n) 1 .id (shape p (n+1)) where
  f := final
  map_f := map_final
  f_scale c x := by
    rw [pow_one]
    exact (teich_mul_single c n x).symm
lemma reflects_final : (final_op p n).Reflects := by
  intro _
  refine ⟨Fin.last n, ?_, fun x => ite_eq_left rfl⟩
  exact (mul_one _).trans (one_mul _).symm
abbrev ghost_op : Shape.Unary 1 (p^n) (shape p (n+1)) .id where
  f := ghost.toAddMonoidHom
  map_f f x := (ghost_map f x).symm
  f_scale c x := by
    change ghost (teich (c ^ 1) * x) = c ^ (p ^ n) * ghost x
    rw [map_mul, ghost_teich, pow_one]
abbrev mul_op : Shape.Bilin (shape p n) (shape p n) (shape p n) where
  f := AddMonoidHom.mul
  map_f f := map_mul (map f)
  scale_l c := mul_assoc (teich c)
  scale_r c x := mul_left_comm x (teich c)
variable {n}
abbrev trunc_op (h : m ≤ n) : Shape.Unary 1 1 (shape p n) (shape p m) where
  f := (trunc h).toAddMonoidHom
  map_f _ _ := rfl
  f_scale c x := map_mul (trunc h) (teich (c ^ 1)) x
end OAI.NumberTheory.ABC.Witt.W
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Slots
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
def ratio (B : Band) : ℝ := B.lo / B.hi
theorem ratio_pos (B : Band) : 0 < ratio B := div_pos B.pos B.hi_pos
theorem ratio_lt (B : Band) : ratio B < 1 := (div_lt_one B.hi_pos).mpr B.lt
def bandAt (B : Band) (j : ℕ) : Band :=
  B.scale ((ratio B)^j)⁻¹ (inv_pos.mpr (pow_pos (ratio_pos _) _))
theorem bandAt_lo (B : Band) (j : ℕ) :
    (bandAt B j).lo = B.lo / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]
theorem bandAt_hi (B : Band) (j : ℕ) :
    (bandAt B j).hi = B.hi / (ratio B)^j := by simp [bandAt, div_eq_inv_mul]
@[simp] theorem bandAt_zero (B : Band) : bandAt B 0 = B := by
  apply Band.ext <;> simp [bandAt]
@[simp] theorem ratio_scale (B : Band) (d : ℝ) (hd : 0 < d) :
    ratio (B.scale d hd) = ratio B := by
  simp [ratio, mul_div_mul_left _ _ hd.ne']
@[simp] theorem bandAt_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : ℕ) :
    bandAt (B.scale d hd) j = (bandAt B j).scale d hd := by
  apply Band.ext <;> simp [bandAt, mul_left_comm]
@[simp] theorem ratio_bandAt (B : Band) (j : ℕ) : ratio (bandAt B j) = ratio B :=
  ratio_scale ..
variable {N : ℕ}
def prob (B : Band) (j : Fin (N+1)) : ℝ :=
  ratio B ^ j.val * (if j = Fin.last N then 1 else 1 - ratio B)
theorem prob_pos (B : Band) (j : Fin (N+1)) : 0 < prob B j := by
  apply mul_pos (pow_pos (ratio_pos B) _)
  split
  · exact zero_lt_one
  · exact sub_pos.mpr (ratio_lt B)
@[simp] theorem prob_scale (B : Band) (d : ℝ) (hd : 0 < d) (j : Fin (N+1)) :
    prob (B.scale d hd) j = prob B j := by simp [prob]
theorem prob_zero (B : Band) : prob B (0 : Fin (N+2)) = 1 - ratio B := by
  simp [prob]
theorem prob_succ (B : Band) (j : Fin (N+1)) :
    prob B j.succ = ratio B * prob B j := by
  simp [prob, pow_succ', ← Fin.succ_last, mul_assoc]
theorem sum_prob (B : Band) (N : ℕ) : ∑ j : Fin (N+1), prob B j = 1 := by
  induction N with
  | zero => simp [prob]
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp [prob_zero, prob_succ, ← Finset.mul_sum, ih]
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Multiplexing
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone
structure BareTap (X : Type) where
  Y : Type
  f : X → Y
  h : ℝ
abbrev TapList (X : Type) := Multiset (BareTap X)
namespace TapList
variable {X Y : Type}
def ask (f : X → Y) (h : ℝ) : TapList X := {⟨Y, f, h⟩}
def scale (g : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := g * t.h }
@[simp] theorem scale_ask (g : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).scale g = ask f (g*h) := by simp [ask, scale]
theorem induct {P : TapList X → Prop} (t : TapList X)
    (zero : P 0)
    (ask : ∀ {Y : Type} (f : X → Y) (h : ℝ), P (ask f h))
    (add : ∀ s t, P s → P t → P (s+t)) : P t := by
  induction t using Multiset.induction_on with
  | empty => exact zero
  | cons b t ih =>
    rw [← Multiset.singleton_add]
    exact add _ _ (ask b.f b.h) ih
end TapList
structure Mux (K : Type) [Field K] {X : Type} (A : Env X) (J D : Type) (N : ℕ) where
  off : J → ℝ
  off_pos : ∀ s, 0 < off s
  tap : J → TapList X
  win : D → Win K A
  base : D → Band
  start : D → ℝ
  start_gt : ∀ i, (N:ℝ) < start i
  page : D → Fin N → J
  page_off : ∀ i j, off (page i j) = start i - j.val
  top : D → Fin N → ℝ
namespace Mux
variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)
def band (i : D) (j : Fin N) : Band := Sensor.bandAt (P.base i) j.val
def weight (i : D) : ℝ := (P.win i).cut.I.mass / (P.base i).lo
def scale (g d : ℝ) (hd : 0 < d) : Mux K A J D N :=
  { P with tap := fun s => (P.tap s).scale g
           base := fun i => (P.base i).scale d hd
           top := fun i j => g * P.top i j }
variable (g d : ℝ) (hd : 0 < d)
@[simp] theorem off_scale : (P.scale g d hd).off = P.off := rfl
@[simp] theorem tap_scale (s : J) :
    (P.scale g d hd).tap s = (P.tap s).scale g := rfl
@[simp] theorem win_scale : (P.scale g d hd).win = P.win := rfl
@[simp] theorem base_scale (i : D) :
    (P.scale g d hd).base i = (P.base i).scale d hd := rfl
@[simp] theorem start_scale : (P.scale g d hd).start = P.start := rfl
@[simp] theorem page_scale : (P.scale g d hd).page = P.page := rfl
@[simp] theorem top_scale (i : D) (j : Fin N) :
    (P.scale g d hd).top i j = g * P.top i j := rfl
@[simp] theorem band_scale (i : D) (j : Fin N) :
    (P.scale g d hd).band i j = (P.band i j).scale d hd := by simp [band]
@[simp] theorem weight_scale (i : D) :
    (P.scale g d hd).weight i = P.weight i / d := by simp [weight, div_mul_eq_div_div_swap]
end Mux
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.Sensor.TapRead
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open ProbeCalculus Cone
variable {ι : Type} {u : Ultrafilter ι} (L : Series u) {X : Type} [Finite X] [Nonempty X]
  (A : Env X)
def read (t : TapList X) : Read L (fun _ => A) :=
  (t.map (fun b => Read.tap (up b.h) (fun _ => b.f))).sup
@[simp] theorem read_zero : (0 : TapList X).read L A = ⊥ := by simp [read]
@[simp] theorem read_ask {Y : Type} (f : X → Y) (h : ℝ) :
    (ask f h).read L A = Read.tap (up h) (fun _ => f) := by simp [read, ask]
@[simp] theorem read_add (s t : TapList X) :
    (s + t).read L A = s.read L A ⊔ t.read L A := by simp [read]
theorem read_sum {κ : Type*} (s : Finset κ) (f : κ → TapList X) :
    (∑ k ∈ s, f k).read L A = s.sup (fun k => (f k).read L A) := by
  classical
  induction s using Finset.induction_on <;> simp_all
end OAI.NumberTheory.Beal.WindowPrice.TapList
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Read
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone ProbeCalculus OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} {N : ℕ} (P : Mux K A J D N)
  {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (δ : D → ℝ)
def slot (i : D) (j : Fin N) : Read L.series (fun _ => A) :=
  (P.win i).read L (P.band i j) (P.top i j) (δ i + (P.win i).slope v κ)
variable [Fintype D]
def read (s : J) : Read L.series (fun _ => A) :=
  (P.tap s).read L.series A ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then P.slot L δ i j else ⊥))
def cost [Fintype J] : ℝ :=
  ∑ s, Asymptotic.st (P.read L δ s).cost
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.Sensor.TapList
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.TapList
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis
variable {X Y Z : Type}
def pull (f : Y → X) : TapList X →+ TapList Y :=
  Multiset.mapAddMonoidHom fun t => { t with f := t.f ∘ f }
@[simp] theorem pull_ask (f : Y → X) (g : X → Z) (h : ℝ) :
    (ask g h).pull f = ask (g ∘ f) h := by simp [pull, ask]
def shift (a : ℝ) : TapList X →+ TapList X :=
  Multiset.mapAddMonoidHom fun t => { t with h := t.h + a }
@[simp] theorem shift_ask (a : ℝ) (f : X → Y) (h : ℝ) :
    (ask f h).shift a = ask f (h+a) := by simp [shift, ask]
def raise (t : TapList X) (a : ℝ) : TapList X := ask id a + t.shift a
theorem scale_shift (t : TapList X) (a g : ℝ) :
    (t.shift a).scale g = (t.scale g).shift (g*a) := by
  induction t using induct <;> simp_all [mul_add]
theorem scale_raise (t : TapList X) (a g : ℝ) :
    (t.raise a).scale g = (t.scale g).raise (g*a) := by simp [raise, scale_shift]
theorem scale_pull (t : TapList X) (f : Y → X) (g : ℝ) :
    (t.pull f).scale g = (t.scale g).pull f := by
  induction t using induct <;> simp_all
def view (t : TapList X) : View Plane X :=
  (t.map fun b => View.copy (up b.h) b.f).sup
@[simp] theorem view_zero : (0 : TapList X).view = ⊥ := by simp [view]
@[simp] theorem view_add (s t : TapList X) :
    (s+t).view = s.view ⊔ t.view := by simp [view]
@[simp] theorem view_ask (f : X → Y) (h : ℝ) :
    (ask f h).view = View.copy (up h) f := by simp [view, ask]
theorem view_scale (t : TapList X) (g : ℝ) :
    (t.scale g).view = t.view.map (g • ·) := by
  induction t using induct <;> simp_all [View.map_sup, View.map_copy, up_mul]
end OAI.NumberTheory.Beal.WindowPrice.TapList
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Parts
section
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Beal.Cut
open Cone
def cell (a b : ℝ) : Finset Sector :=
  if h : a < b then {⟨a,b,h⟩} else ∅
def parts (c : Cut) : Finset Sector :=
  insert c.J (cell c.I.lo c.J.lo ∪ cell c.J.hi c.I.hi)
theorem mem_cell {S : Sector} {a b : ℝ} :
    S ∈ cell a b ↔ S.lo = a ∧ S.hi = b := by
  unfold cell
  split
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h, k⟩
      exact Sector.ext h k
  · simp only [Finset.notMem_empty, false_iff]
    rintro ⟨rfl, rfl⟩
    exact ‹¬_› S.lt
variable (c : Cut)
theorem mem_parts_iff {S : Sector} : S ∈ c.parts ↔
    S = c.J ∨ S.lo = c.I.lo ∧ S.hi = c.J.lo ∨ S.lo = c.J.hi ∧ S.hi = c.I.hi := by
  simp only [parts, Finset.mem_insert, Finset.mem_union, mem_cell]
theorem mem_parts : c.J ∈ c.parts := (c.mem_parts_iff).mpr (.inl rfl)
theorem partition_parts : c.I.Partition c.parts := by
  obtain ⟨hl, hr⟩ := Sector.le_iff.mp c.le
  have hm := c.J.lt
  constructor
  · intro J hJ
    rw [c.mem_parts_iff] at hJ
    rw [Sector.le_iff]
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨hl,hr⟩
    · rw [h,h']; exact ⟨le_rfl,hm.le.trans hr⟩
    · rw [h,h']; exact ⟨hl.trans hm.le,le_rfl⟩
  · intro J hJ K hK hne
    rw [c.mem_parts_iff] at hJ hK
    unfold Sector.Apart
    rcases hJ with rfl|⟨h,h'⟩|⟨h,h'⟩ <;> rcases hK with rfl|⟨g,g'⟩|⟨g,g'⟩
    · exact (hne rfl).elim
    · exact .inr g'.le
    · exact .inl g.ge
    · exact .inl h'.le
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
    · exact .inl (h'.le.trans (hm.le.trans g.ge))
    · exact .inr h.ge
    · exact .inr (g'.le.trans (hm.le.trans h.ge))
    · exact (hne (Sector.ext (h.trans g.symm) (h'.trans g'.symm))).elim
  · rintro r ⟨hrl, hrr⟩
    rcases lt_or_ge r c.J.lo with h|h
    · exact ⟨⟨_, _, hrl.trans_lt h⟩,
        c.mem_parts_iff.mpr (.inr (.inl ⟨rfl,rfl⟩)), hrl, h.le⟩
    rcases lt_or_ge c.J.hi r with g|g
    · exact ⟨⟨_, _, g.trans_le hrr⟩,
        c.mem_parts_iff.mpr (.inr (.inr ⟨rfl,rfl⟩)), g.le, hrr⟩
    · exact ⟨_, c.mem_parts, h, g⟩
theorem cell_card_le (a b : ℝ) : (cell a b).card ≤ 1 := by
  unfold cell
  split <;> simp
theorem card_parts_le_three : c.parts.card ≤ 3 :=
  (Finset.card_insert_le ..).trans <| Nat.succ_le_succ <|
    (Finset.card_union_le ..).trans <| Nat.add_le_add (cell_card_le ..) (cell_card_le ..)
theorem parts_self (h : c.J = c.I) : c.parts = {c.I} := by
  simp [parts, h, cell]
end OAI.NumberTheory.Beal.Cut
end
end
end

-- OAI.NumberTheory.Beal.PowerPrice.PowerSensors
section
section
noncomputable section
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.ExtendedRiemannHypothesis
namespace OAI.NumberTheory.Beal.PowerPrice
structure Rig (A X : Type) [Field A] {S : Type} (ι : S → Type) where
  env : Env X
  tap : View Plane X
  top : S → ℝ
  coeff : ∀ s, ι s → X → A
  tap_zero : tap.Has 0 id
  integral : ∀ s i x, IsIntegral ℤ (coeff s i x)
namespace Rig
variable {A X S : Type} [Field A] {ι : S → Type} (R : Rig A X ι)
theorem ext {P Q : Rig A X ι} (h₁ : P.env = Q.env) (h₂ : P.tap = Q.tap)
    (h₃ : P.top = Q.top) (h₄ : P.coeff = Q.coeff) : P = Q := by
  cases P
  cases Q
  congr
lemma separates : R.tap.Separates :=
  fun _ _ h => R.tap_zero (h 0)
def Typed (I : S → Sector) : Prop :=
  ∀ s i, R.env.Typed (I s) (R.coeff s i)
def scale (g : ℝ) : Rig A X ι :=
  { R with
    tap := R.tap.map (g • ·)
    top := fun s => g * R.top s
    tap_zero := fun _ _ h => R.tap_zero (h 0 (smul_zero g)) }
variable [∀ s, Fintype (ι s)] {B C : Type} [CommRing B] [CommRing C]
def signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) : B :=
  ∑ i, z s i * e (R.coeff s i x)
lemma map_signal (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (x : X) (f : B →+* C) :
    f (R.signal e z s x) = R.signal (f.comp e) (fun t i => f (z t i)) s x := by
  simp [signal]
lemma signal_typed {I : S → Sector} (h : R.Typed I)
    (e : A →+* B) (z : ∀ s, ι s → B) (s : S) :
    R.env.Typed (I s) (R.signal e z s) := by
  intro x x' hr
  simp only [signal, h s _ hr]
end Rig
end OAI.NumberTheory.Beal.PowerPrice
end
end
end

-- OAI.NumberTheory.Beal.Sensor.PowerSensors
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor NumberField
open scoped Classical
variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)
def sector (i : D) : Sector := (P.win i).cut.I
abbrev Piece (i : D) : Type := ↥(P.win i).cut.parts
abbrev Term (i : D) : Type := Fin (N+1) × Option (P.Piece i)
abbrev Noise : Type := Σ i : D, Fin (N+1) × P.Piece i
abbrev Assign (b : ℝ) : Type := (J → X) × (P.Noise → Seed b)
def level (h T : ℝ) (u : P.Noise) : ℝ :=
  let i := u.1
  let j := u.2.1
  let a := u.2.2
  if a.val = (P.win i).cut.J then
    (P.start i - j.val) * (h*T) + Fin.lastCases 0 (P.top i) j
  else ((N:ℝ) - j.val) * (h*T)
def height (h T : ℝ) : ℝ := h*T^2
def floorScore (h T : ℝ) (i : D) : ℝ :=
  height h T * (P.base i).lo
def coeffScore (h T : ℝ) (i : D) (j : Fin (N+1)) : ℝ :=
  (bandAt (P.base i) j.val).lo / (1 - ratio (P.base i)) * (h*T)
def score (h T : ℝ) (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) : ℝ :=
  P.floorScore h T i + (P.coeffScore h T i t.1 + β i t.1 - if t.2.isSome then 0 else δ i)
def carrier (live : Bool) (i : D) (j : Fin (N+1)) (x : J → X) : 𝓞 K :=
  if live then Fin.lastCases 0 (fun k => (P.win i).x (x (P.page i k))) j else 0
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (e : K →+* F)
def coefficient (live : Bool) (b : ℝ) (i : D) (t : P.Term i) (x : P.Assign b) : F :=
  match t.2 with
  | none => e (P.carrier live i t.1 x.1)
  | some a => e (P.win i).d * Seed.value F (x.2 ⟨i, t.1, a⟩)
section Rig
variable [Fintype J] [Fintype D]
def rigEnv (b : ℝ) : Env (P.Assign b) :=
  (Env.pi (fun _ => A)).prod (Env.pi (fun u => Env.atom u.2.2.val (Seed b)))
def rigTap (h T : ℝ) (live : Bool) (b : ℝ) : TapList (P.Assign b) :=
  TapList.ask id 0 +
    ((∑ s, ((if live then P.tap s else 0).raise (P.off s * (h*T))).pull (fun x => x.1 s)) +
     (∑ u, TapList.ask (fun x => x.2 u) (P.level h T u)))
def rig (h T : ℝ) (live : Bool) (b : ℝ) : PowerPrice.Rig F (P.Assign b) P.Term where
  env := P.rigEnv b
  tap := (P.rigTap h T live b).view
  top _ := height h T
  coeff := P.coefficient e live b
  tap_zero := by
    rw [rigTap, TapList.view_add, TapList.view_ask, up_zero]
    exact fun _ _ h => h.1 rfl
  integral := by
    have he (x : 𝓞 K) : IsIntegral ℤ (e (x : K)) := x.prop.map e.toIntAlgHom
    rintro i ⟨j, _|a⟩ x
    · exact he _
    · exact (he _).mul (Seed.value_integral ..)
theorem rig_typed (h T : ℝ) (live : Bool) (b : ℝ) :
    (P.rig e h T live b).Typed P.sector := by
  rintro i ⟨j, _|a⟩ x y hxy
  · suffices hh : P.carrier live i j x.1 = P.carrier live i j y.1 from
      congrArg (fun z : 𝓞 K => e z) hh
    unfold carrier
    split
    · cases j using Fin.lastCases with
      | last => simp
      | cast k =>
        simpa only [Fin.lastCases_castSucc] using ((P.win i).typed (hxy.1 (P.page i k)))
    · rfl
  · let u : P.Noise := ⟨i, j, a⟩
    have hh : x.2 u = y.2 u := hxy.2 u ((P.win i).cut.partition_parts.le a.property)
    exact congrArg (fun z => e (P.win i).d * Seed.value F z) hh
end Rig
section Scale
variable (g d : ℝ) (hd : 0 < d) (h T : ℝ)
theorem height_scale : height (g*h) T = g * height h T :=
  mul_assoc ..
theorem floorScore_scale (i : D) :
    (P.scale g d hd).floorScore (g*h) T i = (g*d) * P.floorScore h T i := by
  simp only [floorScore, base_scale, Band.lo_scale, height_scale]
  ring
theorem coeffScore_scale (i : D) (j : Fin (N+1)) :
    (P.scale g d hd).coeffScore (g*h) T i j = (g*d) * P.coeffScore h T i j := by
  simp only [coeffScore, base_scale, bandAt_scale, Band.lo_scale, ratio_scale]
  ring
theorem score_scale (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) (i : D) (t : P.Term i) :
    (P.scale g d hd).score (g*h) T ((g*d) • δ) ((g*d) • β) i t =
      (g*d) * P.score h T δ β i t := by
  unfold score
  rw [floorScore_scale, coeffScore_scale]
  show _ + (_ + _ - if t.2.isSome then (0:ℝ) else _) = _
  simp only [Pi.smul_apply, smul_eq_mul]
  split <;> ring
theorem level_scale (u : P.Noise) :
    (P.scale g d hd).level (g*h) T u = g * P.level h T u := by
  rcases u with ⟨i, j, a⟩
  cases j using Fin.lastCases <;> simp [level] <;> split <;> ring
variable [Fintype J] [Fintype D] (live : Bool) (b : ℝ)
theorem rigTap_scale :
    (P.scale g d hd).rigTap (g*h) T live b = (P.rigTap h T live b).scale g := by
  have lvl (u : (P.scale g d hd).Noise) :
      (P.scale g d hd).level (g*h) T u = g * P.level h T u := P.level_scale g d hd h T u
  simp only [rigTap, tap_scale, off_scale, map_add, map_sum, TapList.scale_ask, mul_zero,
    TapList.scale_pull, TapList.scale_raise, lvl]
  have ht (a : ℝ) : a * (g*h*T) = g * (a*(h*T)) := by ring
  have hi (t : TapList X) :
      (if live then t.scale g else 0) = (if live then t else 0).scale g := by
    cases live <;> simp
  simp only [ht, hi]
  rfl
theorem rig_scale :
    (P.scale g d hd).rig e (g*h) T live b = (P.rig e h T live b).scale g := by
  apply PowerPrice.Rig.ext
  · rfl
  · dsimp only [rig, PowerPrice.Rig.scale]
    rw [rigTap_scale]
    exact TapList.view_scale (P.rigTap h T live b) g
  · exact funext fun _ => height_scale ..
  · funext i t x
    rcases t with ⟨j, _|a⟩ <;> rfl
end Scale
open Filter Topology
theorem tends_log_card [Finite X] [Nonempty X] [Finite J] [Finite D] :
    Tendsto (fun b => Real.log (Nat.card (P.Assign b)) / b) atTop (𝓝 0) := by
  let c : ℝ := Real.log (Nat.card (J → X))
  have h (b : ℝ) :
      Real.log (Nat.card (P.Assign b)) / b =
        c/b + Nat.card P.Noise * (Real.log (Nat.card (Seed b)) / b) := by
    unfold Assign
    rw [Nat.card_prod, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
      Nat.card_fun (α := P.Noise), Nat.cast_pow, Real.log_pow]
    simp [c, add_div, mul_div_assoc]
  simp_rw [h]
  have h' := Seed.tends_log_card.const_mul (Nat.card P.Noise : ℝ)
  rw [mul_zero] at h'
  have h'' := (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id).add h'
  simpa using h''
theorem height_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) : 0 < height h T :=
  mul_pos hh (pow_pos hT 2)
theorem floorScore_pos {h T : ℝ} (hh : 0 < h) (hT : 0 < T) (i : D) :
    0 < P.floorScore h T i :=
  mul_pos (height_pos hh hT) (P.base i).pos
theorem tendsto_coeffScore {h : ℝ} (hh : 0 < h) (i : D) (j : Fin (N+1)) :
    Tendsto (fun T => P.coeffScore h T i j) atTop atTop :=
  (tendsto_id.const_mul_atTop hh).const_mul_atTop
    (div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _)))
theorem eventually_floorScore_lt [Finite D] {h : ℝ} (hh : 0 < h)
    (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, ∀ i t, P.floorScore h T i < P.score h T δ β i t := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
  filter_upwards [(P.tendsto_coeffScore hh i t.1).eventually
    (eventually_gt_atTop ((if t.2.isSome then 0 else δ i) - β i t.1))] with T hT
  unfold score
  linarith
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Curve
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
structure Curve (N : ℕ) where
  H : ℝ
  Q : ℝ
  level : Fin (N+1) → ℝ
  slope : Fin (N+1) → ℝ
namespace Curve
variable {N : ℕ} (c : Curve N)
def full (r : ℝ) : ℝ := max 0 (c.H - c.Q / r)
def line (j : Fin (N+1)) (r : ℝ) : ℝ := c.level j + c.slope j / r
def lid (r : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => c.line j r)
def cap (r : ℝ) : ℝ := min (c.full r) (c.lid r)
def resid (r : ℝ) : ℝ := c.full r - c.cap r
structure Valid : Prop where
  Q : 0 < c.Q
  level (j : Fin (N+1)) : 0 ≤ c.level j
  slope (j : Fin (N+1)) : 0 ≤ c.slope j
end Curve
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Baseline
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor MeasureTheory OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {K : Type} [Field K] {X : Type} {A : Env X} {J D : Type} {N : ℕ}
  (P : Mux K A J D N)
def curve (h T : ℝ) (γ : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) : Curve N where
  H := height h T
  Q := P.floorScore h T i
  level j := P.level h T ⟨i,j,a⟩
  slope j := P.coeffScore h T i j + γ j
variable [Fintype J] [Fintype D] [Finite X]
def baseCost (h T b : ℝ) (μ : Sector → Measure ℝ) : ℝ :=
  (∑ s, A.drift (up (P.off s * (h*T)))) +
  (∑ u : P.Noise, (Env.atom u.2.2.val (Seed b)).drift (up (P.level h T u))) +
  ∑ i, ∑ a, ∫ r, (P.curve h T 0 i a).resid r ∂(μ a.val)
variable [NumberField K] {v : FinPlace K} {κ : ℝ}
def baseline (h T : ℝ) (L : ScaledModel v κ) (b : L.I → ℝ) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => P.baseCost h T (b k) (fun I => (L.lab k).μ I (L.b k))
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.PowerPrice.Cost
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.PowerPrice.Rig
open Cone
variable {A X S B : Type} [Field A] [Field B] {ι : S → Type}
variable (R : Rig A X ι)
lemma absorb_tap [Finite X] (L : PriceModel) :
    Body.view L R.tap + Body.tap L 0 id = Body.view L R.tap := by
  rw [Body.tap, ← Body.view_sup, sup_eq_left.mpr R.tap_zero.copy_le]
variable [∀ s, Fintype (ι s)]
lemma av_signal_lt (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S)
    {c : ℝ} (hc : 0 < c) (hz : ∀ i, p.av (z s i) < c) (x : X) :
    p.av (R.signal e z s x) < c := by
  refine Finset.sum_induction _ (fun y => p.av y < c)
    (fun _ _ h k => (p.ultra ..).trans_lt (max_lt h k)) (by rwa [map_zero]) ?_
  intro i _
  rw [map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (p.av.nonneg _) ?_) (hz i)
  exact OAI.NumberTheory.Transcendence.Arith.abv_le_one_of_isIntegral p.ultra
    ((R.integral s i x).map e.toIntAlgHom)
variable [Finite X]
def leg (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (s : S) (f : ℕ → ℝ) :
    Leg p.lab X :=
  Leg.series p.lab (R.signal e z s) f
variable [Fintype S]
variable (p : PriceAt B) (e : A →+* B) (z : ∀ s, ι s → B) (f : S → ℕ → ℝ)
def body : Body p.lab X :=
  Body.view p.lab R.tap + ∑ s, (R.leg p e z s (f s)).atSite (up (R.top s))
lemma sep_body : (R.body p e z f).Sep :=
  (Body.sep_view R.separates).add_right _
def charge : ℝ := (R.body p e z f).cost R.env
def cost : ℝ := R.charge p e z 0
lemma cost_eq_power (h : ∀ s x, p.av (R.signal e z s x) ≤ 1) :
    R.cost p e z =
      (Body.view p.lab R.tap +
        ∑ s, (Leg.power p.lab (R.signal e z s)).atSite (up (R.top s))).cost R.env := by
  simp only [cost, charge, body, leg, Pi.zero_apply,
    Leg.series_zero_pen (L := p.lab) (h _)]
end OAI.NumberTheory.Beal.PowerPrice.Rig
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Formula
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice
open Cone OAI.NumberTheory.Transcendence.Arith Asymptotic Sensor Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)
namespace Mux
def correction (v : FinPlace K) (κ : ℝ) (β : D → Fin (N+1) → ℝ) : ℝ :=
  ∑ i, P.weight i * ((∑ j, prob (P.base i) j * β i j) + (P.win i).slope v κ)
def raw {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} (h T : ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (σ : F →+* L.B)
    (z : L.I → ∀ i, P.Term i → L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (P.rig e h T live (b k)).cost (L.lab k).toPriceAt σ (z k)
def Formula : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) {h : ℝ}, 0 < h →
    ∀ (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ T in atTop, ∀ (live : Bool)
        (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
          (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
          ∀ (z : L.I → ∀ i, P.Term i → L.B),
            (∀ k i t, (L.lab k).av (z k i t) = Real.exp (-(P.score h T δ β i t / L.b k))) →
              |P.raw h T live L b e σ z - P.baseline h T L b -
                const L.u ((if live then P.cost L δ else 0) - P.correction v κ β)| ≤
                const L.u ε
def Bounded : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) (δ : D → ℝ), ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M
end Mux
def SensorFormula : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
    P.Formula ∧ P.Bounded
end OAI.NumberTheory.Beal.WindowPrice
end
end
end

-- OAI.NumberTheory.Beal.Sensor.NoiseProfile
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Profile MeasureTheory
def listen (a d : ℝ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  max 0 (f r - (a + d / r))
section
variable {a d : ℝ} {f g : ℝ → ℝ} {r : ℝ}
theorem listen_nonneg : 0 ≤ listen a d f r := le_max_left ..
theorem listen_eq_zero : listen a d f r = 0 ↔ f r ≤ a + d / r := by
  simp [listen]
theorem radial_listen (ha : 0 ≤ a) (hd : 0 ≤ d) (hf : Radial 0 f) :
    Radial 0 (listen a d f) :=
  hf.of_le
    (measurable_const.max
      (hf.measurable.sub (measurable_const.add (measurable_const.div measurable_id'))))
    (fun _ _ => listen_nonneg)
    (fun _ hr => max_le (hf.le hr)
      (sub_le_self _ (add_nonneg ha (div_nonneg hd hr.le))))
theorem listen_mono (h : f r ≤ g r) : listen a d f r ≤ listen a d g r :=
  max_le_max_left _ (sub_le_sub_right h _)
end
namespace Curve
variable {N : ℕ} (c : Curve N)
section
variable (r : ℝ) (j : Fin (N+1))
theorem full_nonneg : 0 ≤ c.full r := le_max_left ..
theorem lid_le_line : c.lid r ≤ c.line j r :=
  Finset.inf'_le (fun k => c.line k r) (Finset.mem_univ j)
theorem cap_le_full : c.cap r ≤ c.full r := min_le_left ..
theorem cap_le_lid : c.cap r ≤ c.lid r := min_le_right ..
theorem cap_le_line : c.cap r ≤ c.line j r :=
  (c.cap_le_lid r).trans (c.lid_le_line r j)
theorem listen_cap : listen (c.level j) (c.slope j) c.cap r = 0 :=
  listen_eq_zero.mpr (c.cap_le_line r j)
theorem resid_eq : c.resid r = max 0 (c.full r - c.lid r) := by
  rw [resid, cap, ← max_sub_sub_left, sub_self]
theorem resid_nonneg : 0 ≤ c.resid r := sub_nonneg.mpr (c.cap_le_full r)
theorem measurable_full : Measurable c.full :=
  measurable_const.max (measurable_const.sub (measurable_const.div measurable_id'))
theorem measurable_line : Measurable (c.line j) :=
  measurable_const.add (measurable_const.div measurable_id')
theorem measurable_lid : Measurable c.lid := by
  unfold lid
  simp_rw [Finset.inf'_univ_eq_ciInf]
  exact Measurable.iInf c.measurable_line
theorem measurable_cap : Measurable c.cap :=
  c.measurable_full.min c.measurable_lid
theorem measurable_resid : Measurable c.resid :=
  c.measurable_full.sub c.measurable_cap
end
theorem le_lid {r y : ℝ} (h : ∀ j, y ≤ c.line j r) : y ≤ c.lid r :=
  Finset.le_inf' _ _ (fun j _ => h j)
private theorem pivot_aux (r : ℝ) : ∃ n : ℕ, c.lid r = c.line (Fin.ofNat (N+1) n) r := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j => c.line j r)
  have e : Fin.ofNat (N+1) j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  exact ⟨j.val, by rw [e]; exact hj⟩
def pivot (r : ℝ) : Fin (N+1) := Fin.ofNat (N+1) (Nat.find (c.pivot_aux r))
theorem lid_eq (r : ℝ) : c.lid r = c.line (c.pivot r) r :=
  Nat.find_spec (c.pivot_aux r)
theorem measurable_pivot : Measurable c.pivot :=
  (measurable_of_countable (Fin.ofNat (N+1))).comp
    (measurable_find c.pivot_aux (fun _ => measurableSet_eq_fun c.measurable_lid (c.measurable_line _)))
def pay (j : Fin (N+1)) (r : ℝ) : ℝ :=
  if c.pivot r = j then c.full r else 0
def comp (j : Fin (N+1)) (r : ℝ) : ℝ :=
  if c.pivot r = j then 0 else c.full r
theorem pay_le_full (j : Fin (N+1)) (r : ℝ) : c.pay j r ≤ c.full r := by
  unfold pay; split; exact le_rfl; exact c.full_nonneg r
theorem pay_le_comp {j k : Fin (N+1)} (h : j ≠ k) (r : ℝ) : c.pay j r ≤ c.comp k r := by
  by_cases e : c.pivot r = j
  · simp [pay, comp, e, h]
  · rw [pay, ite_eq_right e]
    unfold comp; split; exact le_rfl; exact c.full_nonneg r
theorem max_pay_comp (j : Fin (N+1)) (r : ℝ) :
    max (c.pay j r) (c.comp j r) = c.full r := by
  unfold pay comp; split
  · exact max_eq_left (c.full_nonneg r)
  · exact max_eq_right (c.full_nonneg r)
namespace Valid
variable {c} (h : c.Valid) {r : ℝ}
include h
theorem line_nonneg (hr : 0 < r) (j : Fin (N+1)) : 0 ≤ c.line j r := add_nonneg (h.level j) (div_nonneg (h.slope j) hr.le)
theorem lid_nonneg (hr : 0 < r) : 0 ≤ c.lid r :=
  c.le_lid (h.line_nonneg hr)
theorem radial_full : Radial 0 c.full := Radial.hinge _ _ h.Q
theorem radial_cap : Radial 0 c.cap :=
  h.radial_full.of_le c.measurable_cap
    (fun r hr => le_min (c.full_nonneg r) (h.lid_nonneg hr))
    (fun r _ => c.cap_le_full r)
theorem radial_resid : Radial 0 c.resid :=
  h.radial_full.of_le c.measurable_resid (fun r _ => c.resid_nonneg r)
    (fun _ hr => sub_le_self _ (h.radial_cap.le hr))
theorem listen_full (hr : 0 < r) (j : Fin (N+1)) :
    listen (c.level j) (c.slope j) c.full r =
      max 0 (c.H - c.level j - (c.Q + c.slope j) / r) := by
  have hl : 0 ≤ c.level j + c.slope j / r := h.line_nonneg hr j
  rw [listen, full, ← max_sub_sub_right, ← max_assoc, max_eq_left (sub_nonpos.mpr hl)]
  rw [add_div]
  congr 1
  ring
theorem radial_pay (j : Fin (N+1)) : Radial 0 (c.pay j) := by
  refine h.radial_full.of_le ?_ ?_ (fun r _ => c.pay_le_full j r)
  · exact Measurable.ite (measurableSet_eq_fun c.measurable_pivot measurable_const)
      c.measurable_full measurable_const
  · intro r _; unfold pay; split; exact c.full_nonneg r; exact le_rfl
theorem radial_comp (j : Fin (N+1)) : Radial 0 (c.comp j) := by
  refine h.radial_full.of_le ?_ ?_ ?_
  · exact Measurable.ite (measurableSet_eq_fun c.measurable_pivot measurable_const)
      measurable_const c.measurable_full
  · intro r _; unfold comp; split; exact le_rfl; exact c.full_nonneg r
  · intro r _; unfold comp; split; exact c.full_nonneg r; exact le_rfl
theorem sum_savings (hr : 0 < r) :
    ∑ j, (listen (c.level j) (c.slope j) c.full r -
      listen (c.level j) (c.slope j) (c.comp j) r) = c.resid r := by
  rw [Finset.sum_eq_single_of_mem (c.pivot r) (Finset.mem_univ _)]
  · rw [(listen_eq_zero (f := c.comp _)).mpr ?_, sub_zero, listen, resid_eq, lid_eq]
    · rfl
    · rw [comp, ite_eq_left rfl]
      exact h.line_nonneg hr _
  · intro j _ hj
    rw [listen, listen, comp, ite_eq_right (Ne.symm hj), sub_self]
end Valid
end Curve
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Port
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Profile MeasureTheory
structure Port (N : ℕ) where
  level : Fin N → ℝ
  slope : Fin N → ℝ
namespace Port
variable {N : ℕ} (p : Port N) (c : Curve N)
def line (j : Fin N) (r : ℝ) : ℝ := p.level j + p.slope j / r
open Classical in
def channel (lower : Bool) (j : Fin N) (r : ℝ) : ℝ :=
  if lower → ∀ k ≠ j, c.cap r ≤ p.line k r then c.cap r else 0
def depth (lower : Bool) (j : Fin N) : ℝ → ℝ :=
  listen (p.level j) (p.slope j) (p.channel c lower j)
structure Valid : Prop where
  level (j : Fin N) : 0 ≤ p.level j
  slope (j : Fin N) : 0 ≤ p.slope j
variable (lower : Bool) (j : Fin N) {r : ℝ}
theorem channel_eq_cap (h : ∀ k ≠ j, c.cap r ≤ p.line k r) :
    p.channel c lower j r = c.cap r :=
  ite_eq_left (fun _ => h)
theorem channel_upper : p.channel c false j = c.cap := by
  ext r; simp [channel]
theorem depth_nonneg : 0 ≤ p.depth c lower j r := listen_nonneg
theorem measurable_line : Measurable (p.line j) :=
  measurable_const.add (measurable_const.div measurable_id')
theorem measurable_channel : Measurable (p.channel c lower j) := by
  refine Measurable.ite ?_ c.measurable_cap measurable_const
  simp_rw [Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun k => .iInter fun _ =>
    measurableSet_le c.measurable_cap (p.measurable_line k)
variable {c}
theorem channel_le (hc : c.Valid) (hr : 0 < r) :
    p.channel c lower j r ≤ c.cap r := by
  unfold channel; split; exact le_rfl; exact hc.radial_cap.le hr
theorem radial_channel (hc : c.Valid) : Radial 0 (p.channel c lower j) :=
  hc.radial_cap.of_le (p.measurable_channel c lower j)
    (by intro r hr; unfold channel; split; exact hc.radial_cap.le hr; exact le_rfl)
    (fun _ => p.channel_le lower j hc)
theorem depth_le (hc : c.Valid) (hr : 0 < r) :
    p.depth c lower j r ≤ max 0 (c.cap r - p.line j r) :=
  listen_mono (p.channel_le lower j hc hr)
theorem depth_zero (hc : c.Valid) (hr : 0 < r) (h : c.cap r ≤ p.line j r) :
    p.depth c lower j r = 0 :=
  listen_eq_zero.mpr ((p.channel_le lower j hc hr).trans h)
variable {p}
theorem Valid.radial_depth (hp : p.Valid) (hc : c.Valid) :
    Radial 0 (p.depth c lower j) :=
  radial_listen (hp.level j) (hp.slope j) (p.radial_channel lower j hc)
theorem Valid.line_nonneg (hp : p.Valid) (hr : 0 < r) :
    0 ≤ p.line j r := add_nonneg (hp.level j) (div_nonneg (hp.slope j) hr.le)
theorem Valid.listen_other (hp : p.Valid) {k : Fin N} (hne : k ≠ j) (hr : 0 < r) :
    listen (p.level k) (p.slope k) (p.channel c true j) r = 0 := by
  apply listen_eq_zero.mpr
  unfold channel
  split
  · rename_i h; exact h rfl k hne
  · exact hp.line_nonneg k hr
end Port
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Bracket
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ}
def core (P : Mux K A J D N) (i : D) : P.Piece i := ⟨_, (P.win i).cut.mem_parts⟩
structure Schedule (P : Mux K A J D N) (v : FinPlace K) (κ : ℝ) where
  h : ℝ
  pos : 0 < h
  δ : D → ℝ
  β : D → Fin (N+1) → ℝ
namespace Schedule
variable {P : Mux K A J D N} {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)
def γ (i : D) (j : Fin (N+1)) := S.β i j + (P.win i).slope v κ
def η (i : D) (j : Fin N) := S.β i j.castSucc - S.δ i
def target (i : D) (j : Fin N) :=
  (P.band i j).lid 0 (P.top i j) (S.δ i + (P.win i).slope v κ)
variable (T : ℝ)
def raiseBy (s : J) := P.off s * (S.h*T)
def port (i : D) : Port N where
  level j := (P.start i - j.val) * (S.h*T)
  slope j := P.coeffScore S.h T i j.castSucc + S.η i j
abbrev curve (i : D) (a : P.Piece i) : Curve N := P.curve S.h T (S.γ i) i a
def depth (lower : Bool) (i : D) (j : Fin N) :=
  (S.port T i).depth (S.curve T i (P.core i)) lower j
structure OK : Prop where
  t_pos : 0 < T
  score_gt (i t) : P.floorScore S.h T i < P.score S.h T S.δ S.β i t
  curve (i a) : (S.curve T i a).Valid
  nominal (i a) : (P.curve S.h T 0 i a).Valid
  port (i) : (S.port T i).Valid
  window (lower i j) : Window 0 (S.depth T lower i j)
  exterior (i j) {a} : a ≠ P.core i → ∀ r, 0 < r →
    (S.curve T i a).cap r ≤ (S.port T i).line j r
def slotErr (lower : Bool) (i : D) (j : Fin N) : ℝ :=
  (P.win i).cut.J.mass * ∫ r, |S.depth T lower i j r - S.target i j r| ∂logHaar
variable [Fintype D] [Fintype J]
def error (lower : Bool) : ℝ :=
  ∑ _s : J, ∑ i, ∑ j, S.slotErr T lower i j
structure Run (L : ScaledModel v κ) where
  ok : S.OK T
  live : Bool
  b : L.I → ℝ
  scale : ∃ g > 0, ∀ k, L.b k = g * b k
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [isAlgClosed : IsAlgClosed F]
  e : K →+* F
  σ : F →+* L.B
  emb : σ.comp e = L.emb
  z : L.I → ∀ i, P.Term i → L.B
  av (k i t) : (L.lab k).av (z k i t) = Real.exp (-(P.score S.h T S.δ S.β i t / L.b k))
section
variable {S T} {L : ScaledModel v κ}
instance (R : S.Run T L) : Field R.F := R.field
instance (R : S.Run T L) : CharZero R.F := R.charZero
instance (R : S.Run T L) : IsAlgClosed R.F := R.isAlgClosed
end
namespace Run
variable {S T} {L : ScaledModel v κ} (R : S.Run T L)
  [Finite X] [Nonempty X]
def raw : Asymptotic L.u := P.raw S.h T R.live L R.b R.e R.σ R.z
def protocol : ℝ := if R.live then P.cost L S.δ else 0
def backing : Asymptotic L.u :=
  Asymptotic.mk L.u fun k =>
    (∑ s, A.drift (up (S.raiseBy T s))) +
    (∑ u : P.Noise, (Env.atom u.2.2.val (Seed (R.b k))).drift (up (P.level S.h T u))) +
    ∑ i, ∑ a, ∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))
def Bracket : Prop :=
  R.raw - R.backing - const L.u R.protocol ∈
    Set.Icc (-const L.u (S.error T true)) (const L.u (S.error T false))
end Run
end Schedule
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Regions
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open MeasureTheory Profile Set
variable (B : Band)
def rate (n : ℕ) : ℝ := (bandAt B n).lo / (1 - ratio B)
def lead (n : ℕ) (r : ℝ) : ℝ := rate B n / r - n
theorem rate_pos (n : ℕ) : 0 < rate B n :=
  div_pos (bandAt _ _).pos (sub_pos.mpr (ratio_lt _))
theorem lo_succ (n : ℕ) : (bandAt B (n+1)).lo = (bandAt B n).hi := by
  rw [bandAt_lo, bandAt_hi, pow_succ, div_mul_eq_div_div_swap]
  rw [show B.lo / ratio B = B.hi by
    unfold ratio; field_simp [B.pos.ne']]
theorem lo_mono : Monotone (fun n => (bandAt B n).lo) :=
  monotone_nat_of_le_succ fun n => (bandAt B n).lt.le.trans_eq (lo_succ ..).symm
theorem lo_base (n : ℕ) : B.lo ≤ (bandAt B n).lo := by
  simpa using lo_mono B (Nat.zero_le n)
theorem rate_succ (n : ℕ) : rate B (n+1) = rate B n + (bandAt B n).hi := by
  have h : (bandAt B n).lo = ratio B * (bandAt B n).hi :=
    (div_eq_iff (bandAt B n).hi_pos.ne').mp (ratio_bandAt B n)
  have : 0 < 1 - ratio B := sub_pos.mpr (ratio_lt _)
  rw [rate, lo_succ, rate, h]
  field_simp
  ring
theorem lead_succ (n : ℕ) (r : ℝ) :
    lead B (n+1) r - lead B n r = (bandAt B n).hi / r - 1 := by
  rw [lead, rate_succ, add_div, lead]
  push_cast
  ring
variable {N : ℕ}
def region (j : Fin (N+1)) : Set ℝ :=
  if j = Fin.last N then Ici (bandAt B j.val).lo else (bandAt B j.val : Set ℝ)
theorem region_cast (j : Fin N) : region B j.castSucc = (bandAt B j.val : Set ℝ) := by
  simp [region]
theorem measurableSet_region (j : Fin (N+1)) : MeasurableSet (region B j) := by
  unfold region; split
  · exact measurableSet_Ici
  · exact Band.measurableSet _
variable {B}
theorem mem_region {j : Fin (N+1)} {r : ℝ} :
    r ∈ region B j ↔
      (bandAt B j.val).lo ≤ r ∧ (j ≠ Fin.last N → r < (bandAt B j.val).hi) := by
  unfold region
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h, Band.mem_iff]
theorem region_subset (B : Band) (j : Fin (N+1)) :
    region B j ⊆ Ici B.lo := fun _ h => (lo_base ..).trans (mem_region.mp h).1
theorem region_unique {j k : Fin (N+1)} {r : ℝ}
    (hj : r ∈ region B j) (hk : r ∈ region B k) : j = k := by
  wlog h : j ≤ k
  · exact (this hk hj (le_of_not_ge h)).symm
  by_contra hne
  have hlt : j < k := lt_of_le_of_ne h hne
  have hj' := (mem_region.mp hj).2 (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))
  rw [← lo_succ] at hj'
  exact (not_lt_of_ge ((lo_mono B (Nat.succ_le_iff.mpr hlt)).trans (mem_region.mp hk).1)) hj'
private theorem mem_region_of_min {r : ℝ} (hr : B.lo < r)
    (he : ∀ n, r ≠ (bandAt B n).hi)
    {j : Fin (N+1)} (hj : ∀ k : Fin (N+1), lead B j.val r ≤ lead B k.val r) :
    r ∈ region B j := by
  have hp := B.pos.trans hr
  rw [mem_region]
  constructor
  · cases j using Fin.cases with
    | zero => simpa using hr.le
    | succ j =>
      rw [Fin.val_succ, lo_succ, ← div_le_one hp, ← sub_nonpos, ← lead_succ]
      exact sub_nonpos.mpr (hj j.castSucc)
  · intro h
    refine lt_of_le_of_ne ?_ (he _)
    cases j using Fin.lastCases with
    | last => exact False.elim (h rfl)
    | cast j =>
      rw [← one_le_div hp, ← sub_nonneg, ← lead_succ]
      exact sub_nonneg.mpr (hj j.succ)
variable (B)
structure Winner (j : Fin (N+1)) (r : ℝ) : Prop where
  gt : B.lo < r
  mem : r ∈ region B j
  lt {k : Fin (N+1)} : k ≠ j → lead B j.val r < lead B k.val r
theorem ae_winner (N : ℕ) :
    ∀ᵐ r ∂logHaar, r < B.lo ∨ ∃ j : Fin (N+1), Winner B j r := by
  have h (x : ℝ) : ∀ᵐ r ∂logHaar, r ≠ x := by simp [ae_iff]
  filter_upwards [h B.lo, ae_all_iff.mpr (fun n => h (bandAt B n).hi)] with r hr he
  rcases hr.lt_or_gt with hr|hr
  · exact .inl hr
  · obtain ⟨j,hj⟩ := Finite.exists_min (fun j : Fin (N+1) => lead B j.val r)
    have hj' := mem_region_of_min hr he hj
    refine .inr ⟨j, hr, hj', fun {k} hk => ?_⟩
    exact lt_of_not_ge fun h => hk <| region_unique
      (mem_region_of_min hr he fun _ => h.trans (hj _)) hj'
theorem integrableOn_region_inv (j : Fin (N+1)) :
    IntegrableOn (fun r => r⁻¹) (region B j) logHaar :=
  (logHaar_integrableOn_Ici_inv B.pos).mono_set (region_subset ..)
theorem integral_region_inv (j : Fin (N+1)) :
    ∫ r in region B j, r⁻¹ ∂logHaar = prob B j / B.lo := by
  unfold prob region
  split
  · rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
      logHaar_integral_Ioi_inv (bandAt _ _).pos, bandAt_lo, inv_div, mul_one]
  · rw [Band.integral_inv, Band.width, ← lo_succ, one_div, one_div,
      bandAt_lo, bandAt_lo, inv_div, inv_div, pow_succ]
    ring
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Trajectory
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Filter
structure Trajectory (N : ℕ) where
  B : Band
  h : ℝ
  pos : 0 < h
  off : ℝ
  large : (N : ℝ) ≤ off
  top : Fin (N+1) → ℝ
  last : top (Fin.last N) = 0
namespace Trajectory
variable {N : ℕ} (z : Trajectory N)
def curve (γ : Fin (N+1) → ℝ) (T : ℝ) : Curve N where
  H := z.h*T^2
  Q := z.h*T^2 * z.B.lo
  level j := (z.off - j.val) * (z.h*T) + z.top j
  slope j := rate z.B j.val * (z.h*T) + γ j
def port (d : ℝ) (σ : Fin N → ℝ) (T : ℝ) : Port N where
  level j := (d - j.val) * (z.h*T)
  slope j := rate z.B j.val * (z.h*T) + σ j
theorem eventually_step {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, b ≤ a * (z.h*T) :=
  ((tendsto_id.const_mul_atTop z.pos).const_mul_atTop ha).eventually
    (eventually_ge_atTop b)
private theorem eventually_nonneg {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ T in atTop, 0 ≤ a * (z.h*T) + b :=
  (z.eventually_step ha (-b)).mono fun _ h => by linarith
private theorem eventually_affine {a a' : ℝ} (ha : a < a') (b b' : ℝ) :
    ∀ᶠ T in atTop, a * (z.h*T) + b ≤ a' * (z.h*T) + b' := by
  filter_upwards [z.eventually_step (sub_pos.mpr ha) (b-b')] with T h
  linarith
private theorem eventually_quadratic {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ∀ᶠ T in atTop, b * (z.h*T) + c ≤ a * (z.h*T^2) := by
  filter_upwards [z.eventually_step one_pos (max c 0),
    (tendsto_id.const_mul_atTop ha).eventually (eventually_ge_atTop (b+1))] with T h h'
  change b + 1 ≤ a * T at h'
  rw [one_mul, max_le_iff] at h
  linarith [mul_le_mul_of_nonneg_right h' h.2]
set_option maxHeartbeats 700000 in
theorem eventually_curve (γ : Fin (N+1) → ℝ) :
    ∀ᶠ T in atTop, (z.curve γ T).Valid := by
  have hl : ∀ᶠ T in atTop, ∀ j, 0 ≤ (z.curve γ T).level j := by
    refine eventually_all.mpr fun j => ?_
    cases j using Fin.lastCases with
    | last =>
      filter_upwards [eventually_ge_atTop 0] with T hT
      simpa only [curve, Fin.val_last, z.last, add_zero] using
        mul_nonneg (sub_nonneg.mpr z.large) (mul_nonneg z.pos.le hT)
    | cast j =>
      have : (j.val : ℝ) < z.off := (Nat.cast_lt.mpr j.isLt).trans_le z.large
      exact z.eventually_nonneg (sub_pos.mpr this) _
  filter_upwards [eventually_gt_atTop 0, hl,
    eventually_all.mpr (fun j : Fin (N+1) => z.eventually_nonneg (rate_pos z.B j.val) (γ j))]
    with T h hl hs
  exact ⟨mul_pos (mul_pos z.pos (pow_pos h _)) z.B.pos, hl, hs⟩
set_option maxHeartbeats 700000 in
theorem eventually_port {d : ℝ} (hd : z.off ≤ d) (σ : Fin N → ℝ) :
    ∀ᶠ T in atTop, (z.port d σ T).Valid := by
  filter_upwards [eventually_ge_atTop 0,
    eventually_all.mpr (fun j : Fin N => z.eventually_nonneg (rate_pos z.B j.val) (σ j))]
    with T h hs
  refine ⟨fun j => ?_, hs⟩
  exact mul_nonneg (sub_nonneg.mpr ((Nat.cast_le.mpr j.isLt.le).trans (z.large.trans hd)))
    (mul_nonneg z.pos.le h)
variable (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ)
theorem curve_line (T : ℝ) (j : Fin (N+1)) (r : ℝ) :
    (z.curve γ T).line j r =
      (z.off + lead z.B j.val r) * (z.h*T) + (z.top j + γ j / r) := by
  simp only [curve, Curve.line, lead]
  ring
theorem port_line (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.port d σ T).line j r =
      (d + lead z.B j.val r) * (z.h*T) + σ j / r := by
  simp only [port, Port.line, lead]
  ring
theorem line_gap (d T : ℝ) (j : Fin N) (r : ℝ) :
    (z.curve γ T).line j.castSucc r - (z.port d σ T).line j r =
      (z.top j.castSucc + (γ j.castSucc - σ j) / r) - (d - z.off) * (z.h*T) := by
  rw [curve_line, port_line, Fin.val_castSucc]
  ring
theorem full (T r : ℝ) :
    (z.curve γ T).full r = max 0 ((1 - z.B.lo / r) * (z.h*T^2)) := by
  simp only [curve, Curve.full]
  congr 1
  ring
variable {r : ℝ}
theorem full_zero (T : ℝ) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).full r = 0 :=
  (z.full γ T r).trans <| max_eq_left <| mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((one_le_div hr).mpr hb)) (mul_nonneg z.pos.le (sq_nonneg T))
theorem cap_zero {T : ℝ} (hc : (z.curve γ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r = 0 :=
  ((Curve.cap_le_full ..).trans_eq (z.full_zero γ T hr hb)).antisymm (hc.radial_cap.le hr)
theorem eventually_cap {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, (z.curve γ T).cap r = (z.curve γ T).line j r := by
  have hl : ∀ᶠ T in atTop, ∀ k, (z.curve γ T).line j r ≤ (z.curve γ T).line k r := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : k = j
    · subst k; exact Eventually.of_forall fun _ => le_rfl
    · simp_rw [curve_line]
      exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  have hu : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.curve γ T).full r := by
    simp_rw [curve_line, full]
    have : 0 < 1 - z.B.lo / r :=
      sub_pos.mpr ((div_lt_one (z.B.pos.trans hj.gt)).mpr hj.gt)
    exact (z.eventually_quadratic this _ _).mono fun _ h => h.trans (le_max_right ..)
  filter_upwards [hl, hu] with T hl hu
  exact le_antisymm (Curve.cap_le_line ..) (le_min hu (Curve.le_lid _ hl))
theorem eventually_other {j : Fin (N+1)} (hj : Winner z.B j r) :
    ∀ᶠ T in atTop, ∀ k : Fin N, k.castSucc ≠ j →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line k r := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun hk => ?_
  have hl : ∀ᶠ T in atTop, (z.curve γ T).line j r ≤ (z.port z.off σ T).line k r := by
    simp_rw [curve_line, port_line]
    exact z.eventually_affine (add_lt_add_right (hj.lt hk) _) _ _
  exact hl.mono fun _ h => (Curve.cap_le_line ..).trans h
end Trajectory
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Depth
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Trajectory
open MeasureTheory Set Profile Filter Topology
variable {N : ℕ} (z : Trajectory N)
  (γ : Fin (N+1) → ℝ) (σ : Fin N → ℝ) (lower : Bool) (j : Fin N)
private theorem div_bound {r : ℝ} (hb : z.B.lo ≤ r) (x : ℝ) : x / r ≤ |x| / z.B.lo :=
  div_le_div₀ (abs_nonneg _) (le_abs_self _) z.B.pos hb
private theorem cheap {r T d : ℝ} (hc : (z.curve γ T).Valid)
    (hp : (z.port d σ T).Valid) (hr : 0 < r) (hb : r ≤ z.B.lo) :
    (z.curve γ T).cap r ≤ (z.port d σ T).line j r :=
  (z.cap_zero γ hc hr hb).trans_le (hp.line_nonneg j hr)
theorem eventually_exterior {d : ℝ} (hd : z.off < d) :
    ∀ᶠ T in atTop, ∀ r, 0 < r → (z.curve γ T).cap r ≤ (z.port d σ T).line j r := by
  filter_upwards [z.eventually_curve γ, z.eventually_port hd.le σ,
    z.eventually_step (sub_pos.mpr hd)
      (z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo)]
    with T hc hp h r hr
  rcases le_total r z.B.lo with hb|hb
  · exact z.cheap γ σ j hc hp hr hb
  · refine ((z.curve γ T).cap_le_line r j.castSucc).trans ?_
    rw [← sub_nonpos, z.line_gap]
    exact sub_nonpos.mpr ((add_le_add le_rfl (z.div_bound hb _)).trans h)
abbrev sent (T : ℝ) : ℝ → ℝ := (z.port z.off σ T).depth (z.curve γ T) lower j
abbrev target : ℝ → ℝ :=
  (bandAt z.B j.val).lid 0 (z.top j.castSucc) (γ j.castSucc - σ j)
private theorem ae_sent_eq :
    ∀ᵐ r ∂logHaar, ∀ᶠ T in atTop, z.sent γ σ lower j T r = z.target γ σ j r := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  unfold sent target
  rcases he with he|⟨k,hk⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ] with T hc hp
    rw [Port.depth_zero _ _ _ hc hr (z.cheap γ σ j hc hp hr he.le),
      Band.lid_of_notMem]
    exact fun hj => he.not_ge ((lo_base ..).trans hj.1)
  · filter_upwards [z.eventually_curve γ, z.eventually_cap γ hk, z.eventually_other γ σ hk]
      with T hc he ho
    by_cases e : j.castSucc = k
    · subst k
      have hb := hk.mem
      rw [region_cast] at hb
      rw [Band.lid_of_mem _ _ _ _ hb]
      show max 0 (_ - (z.port z.off σ T).line j r) = _
      rw [Port.channel_eq_cap _ _ _ _
          (fun k h => ho k (Fin.castSucc_injective _ |>.ne h)),
        he, z.line_gap, sub_self, zero_mul, sub_zero]
    · rw [Port.depth_zero _ _ _ hc hr (ho j e), Band.lid_of_notMem]
      intro hj
      exact e (region_unique (by rw [region_cast]; exact hj) hk.mem)
private theorem eventually_tail :
    ∀ᶠ T in atTop, ∀ r, z.B.lo ≤ r → 2 * (bandAt z.B j.val).hi ≤ r →
      (z.curve γ T).cap r ≤ (z.port z.off σ T).line j r := by
  filter_upwards [eventually_ge_atTop 0,
    z.eventually_step (show (0:ℝ) < 1/2 by norm_num)
      (z.top j.succ + |γ j.succ - σ j| / z.B.lo)]
    with T hT h r hb hr
  refine ((z.curve γ T).cap_le_line r j.succ).trans ?_
  rw [curve_line, port_line]
  have h' : z.top j.succ + γ j.succ / r - σ j / r ≤
      (lead z.B j.val r - lead z.B j.succ.val r) * (z.h*T) := by
    rw [add_sub_assoc, ← sub_div]
    refine ((add_le_add le_rfl (z.div_bound hb _)).trans h).trans ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg z.pos.le hT)
    rw [Fin.val_succ, ← neg_sub, lead_succ]
    have : (bandAt z.B j.val).hi / r ≤ 1 / 2 :=
      (div_le_iff₀ (z.B.pos.trans_le hb)).mpr (by linarith)
    linarith
  linarith
private theorem eventually_bounded :
    ∃ f : ℝ → ℝ, Window 0 f ∧ ∀ᶠ T in atTop,
      Radial 0 (z.sent γ σ lower j T) ∧
      ∀ r, 0 < r → z.sent γ σ lower j T r ≤ f r := by
  let K := z.top j.castSucc + |γ j.castSucc - σ j| / z.B.lo
  let s := Icc z.B.lo (2 * (bandAt z.B j.val).hi)
  have hs : IsBand s := isBand_Icc z.B.pos _
  refine ⟨_, hs.window_rise 0 K, ?_⟩
  filter_upwards [z.eventually_curve γ, z.eventually_port le_rfl σ, z.eventually_tail γ σ j]
    with T hc hp ht
  refine ⟨hp.radial_depth _ _ hc, fun r hr => ?_⟩
  by_cases h : r ∈ s
  · rw [rise_of_mem _ _ h]
    refine (Port.depth_le _ _ _ hc hr).trans <| max_le_max_left _ <|
      (sub_le_sub_right ((z.curve γ T).cap_le_line r j.castSucc) _).trans ?_
    rw [line_gap, sub_self, zero_mul, sub_zero]
    exact add_le_add le_rfl (z.div_bound h.1 _)
  · rw [rise_of_notMem _ _ h]
    refine le_of_eq (Port.depth_zero _ _ _ hc hr ?_)
    rcases le_total r z.B.lo with hb|hb
    · exact z.cheap γ σ j hc hp hr hb
    · exact ht r hb (le_of_not_ge (fun hr => h ⟨hb,hr⟩))
theorem eventually_window : ∀ᶠ T in atTop, Window 0 (z.sent γ σ lower j T) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  filter_upwards [h] with T hT
  exact hf.of_le hT.1.measurable (fun _ hr => hT.1.le hr) hT.2
theorem tends_sent :
    Tendsto (fun T => ∫ r, |z.sent γ σ lower j T r - z.target γ σ j r| ∂logHaar)
      atTop (𝓝 0) := by
  obtain ⟨f,hf,h⟩ := z.eventually_bounded γ σ lower j
  have ht : Window 0 (z.target γ σ j) := Band.window_lid ..
  rw [← integral_zero ℝ ℝ (μ := logHaar)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun r => max (f r) (z.target γ σ j r)) ?_ ?_ ?_ ?_
  · filter_upwards [h] with T hT
    exact (hT.1.measurable.sub ht.measurable).norm.aestronglyMeasurable
  · filter_upwards [h] with T hT
    filter_upwards [logHaar_ae_pos] with r hr
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    exact ⟨(sub_le_self _ (ht.le hr)).trans ((hT.2 r hr).trans (le_max_left ..)),
      (sub_le_self _ (hT.1.le hr)).trans (le_max_right ..)⟩
  · simpa only [sub_zero] using (hf.sup ht).logIntegrable
  · filter_upwards [z.ae_sent_eq γ σ lower j] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr] with T hT
    rw [hT, sub_self, abs_zero]
end OAI.NumberTheory.Beal.Sensor.Trajectory
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Measure
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor
open Profile MeasureTheory Cone
variable [Bose] {B : Type} [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p)
  (I : Sector) (b : ℝ)
theorem μ_ae_pos : ∀ᵐ r ∂(L.μ I b), 0 < r :=
  Filter.Eventually.filter_mono (ae_mono (L.bose.μ_le_logHaar I b)) logHaar_ae_pos
theorem integral_ready {f : ℝ → ℝ} (hf : Radial 0 f) :
    Integrable f (L.μ I b) := by
  simpa using hf.integrable (μ_ae_pos L I b) (fun _ => L.bose.μ_Ici_lt_top I b)
end OAI.NumberTheory.Beal.Sensor
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Reduction
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Sensor.Trajectory
open MeasureTheory Set Profile Filter Topology
variable {N : ℕ} (z : Trajectory N) (γ : Fin (N+1) → ℝ)
def reduction (T r : ℝ) : ℝ :=
  (z.curve 0 T).resid r - (z.curve γ T).resid r
theorem reduction_eq (T r : ℝ) :
    z.reduction γ T r = (z.curve γ T).cap r - (z.curve 0 T).cap r := by
  rw [reduction, Curve.resid, Curve.resid, full, full]
  abel
theorem measurable_reduction (T : ℝ) : Measurable (z.reduction γ T) :=
  (Curve.measurable_resid _).sub (Curve.measurable_resid _)
theorem line_shift (T r : ℝ) (j : Fin (N+1)) :
    (z.curve γ T).line j r - (z.curve 0 T).line j r = γ j / r := by
  rw [curve_line, curve_line, Pi.zero_apply, zero_div]
  abel
private theorem lid_shift {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |(z.curve γ T).lid r - (z.curve 0 T).lid r| ≤ K / r := by
  have h (j : Fin (N+1)) :
      |(z.curve γ T).line j r - (z.curve 0 T).line j r| ≤ K / r := by
    rw [line_shift, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hK j) hr.le
  rw [abs_sub_le_iff]
  constructor
  · rw [(z.curve 0 T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).1)
  · rw [(z.curve γ T).lid_eq r]
    exact (sub_le_sub_right (Curve.lid_le_line ..) _).trans ((abs_sub_le_iff.mp (h _)).2)
private theorem reduction_le {K : ℝ} (hK : ∀ j, |γ j| ≤ K) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    |z.reduction γ T r| ≤ K / r := by
  rw [reduction_eq, Curve.cap, Curve.cap, full, full]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  exact z.lid_shift γ hK T hr
theorem integrable_reduction {T : ℝ}
    (h₀ : (z.curve 0 T).Valid) (h : (z.curve γ T).Valid) :
    Integrable (z.reduction γ T) logHaar := by
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  exact h₀.radial_resid.logIntegrable_sub h.radial_resid _
    (fun _ => z.reduction_le γ hj T)
private def limiting (r : ℝ) : ℝ :=
  ∑ j, (region z.B j).indicator (fun r => γ j * r⁻¹) r
private theorem ae_limit :
    ∀ᵐ r ∂logHaar, Tendsto (fun T => z.reduction γ T r) atTop (𝓝 (z.limiting γ r)) := by
  filter_upwards [logHaar_ae_pos, ae_winner z.B N] with r hr he
  refine tendsto_const_nhds.congr' ?_
  rcases he with he|⟨j,hj⟩
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    rw [reduction_eq, z.cap_zero γ h hr he.le, z.cap_zero 0 h₀ hr he.le, sub_zero]
    exact Finset.sum_eq_zero (fun _ _ => indicator_of_notMem
      (fun hk => he.not_ge (region_subset _ _ hk)) _)
  · filter_upwards [z.eventually_cap γ hj, z.eventually_cap 0 hj] with T h h₀
    rw [reduction_eq, h, h₀, line_shift,
      limiting, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [indicator_of_mem hj.mem, div_eq_mul_inv]
    · intro k _ hk
      exact indicator_of_notMem (fun hm => hk (region_unique hm hj.mem)) _
private theorem integral_limiting :
    ∫ r, z.limiting γ r ∂logHaar = (∑ j, prob z.B j * γ j) / z.B.lo := by
  unfold limiting
  rw [integral_finsetSum, Finset.sum_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_indicator (measurableSet_region ..), integral_const_mul, integral_region_inv]
    ring
  · intro j _
    exact (integrable_indicator_iff (measurableSet_region ..)).mpr
      ((integrableOn_region_inv ..).const_mul _)
theorem tends_reduction :
    Tendsto (fun T => ∫ r, z.reduction γ T r ∂logHaar) atTop
      (𝓝 ((∑ j, prob z.B j * γ j) / z.B.lo)) := by
  rw [← integral_limiting]
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => |γ j|)
  refine tendsto_integral_filter_of_dominated_convergence
    ((Ici z.B.lo).indicator (fun r => |γ j| * r⁻¹))
    (Eventually.of_forall fun T => (z.measurable_reduction γ T).aestronglyMeasurable)
    ?_ ?_ (z.ae_limit γ)
  · filter_upwards [z.eventually_curve γ, z.eventually_curve 0] with T h h₀
    filter_upwards [logHaar_ae_pos] with r hr
    by_cases hb : r ∈ Ici z.B.lo
    · rw [indicator_of_mem hb, Real.norm_eq_abs, ← div_eq_mul_inv]
      exact z.reduction_le γ hj T hr
    · have hlt : r < z.B.lo := lt_of_not_ge hb
      rw [indicator_of_notMem hb, reduction_eq, z.cap_zero γ h hr hlt.le,
        z.cap_zero 0 h₀ hr hlt.le, sub_zero, norm_zero]
  · exact (integrable_indicator_iff measurableSet_Ici).mpr
      ((logHaar_integrableOn_Ici_inv z.B.pos).const_mul _)
end OAI.NumberTheory.Beal.Sensor.Trajectory
end
end
end

-- OAI.NumberTheory.Beal.Sensor.FormulaLimit
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux
open Cone Sensor OAI.NumberTheory.Transcendence.Arith MeasureTheory Profile Asymptotic Filter Topology
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
namespace Schedule
variable {v : FinPlace K} {κ : ℝ} (S : Schedule P v κ)
def path (i : D) (a : P.Piece i) : Trajectory N where
  B := P.base i
  h := S.h
  pos := S.pos
  off := if a.val = (P.win i).cut.J then P.start i else N
  large := by split; exact (P.start_gt i).le; exact le_rfl
  top j := if a.val = (P.win i).cut.J then Fin.lastCases 0 (P.top i) j else 0
  last := by simp
omit [NumberField K] in
theorem path_curve (T : ℝ) (g : Fin (N+1) → ℝ) (i : D) (a : P.Piece i) :
    P.curve S.h T g i a = (S.path i a).curve g T := by
  unfold Mux.curve Trajectory.curve
  congr 1
  funext j
  dsimp only [level, path]
  split; rfl; rw [add_zero]
omit [NumberField K] in
theorem off_core (i : D) : (S.path i (P.core i)).off = P.start i := by
  simp [path, core]
theorem sent_core (T : ℝ) (lower : Bool) (i : D) (j : Fin N) :
    S.depth T lower i j =
      (S.path i (P.core i)).sent (S.γ i) (S.η i) lower j T := by
  rw [Trajectory.sent, off_core, depth, curve, path_curve]
  rfl
theorem target_core (i : D) (j : Fin N) :
    S.target i j =
      (S.path i (P.core i)).target (S.γ i) (S.η i) j := by
  have he : S.γ i j.castSucc - S.η i j = S.δ i + (P.win i).slope v κ := by
    unfold γ η
    ring
  rw [Trajectory.target, he, target]
  simp [path, band, core]
theorem eventually_ok [Finite D] : ∀ᶠ T in atTop, S.OK T := by
  have hcurve (f : D → Fin (N+1) → ℝ) :
      ∀ᶠ T in atTop, ∀ i a, (P.curve S.h T (f i) i a).Valid := by
    simp_rw [S.path_curve]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ => Trajectory.eventually_curve ..
  have hport : ∀ᶠ T in atTop, ∀ i, (S.port T i).Valid :=
    eventually_all.mpr fun i =>
      Trajectory.eventually_port _ (S.off_core i).le (S.η i)
  have hw : ∀ᶠ T in atTop, ∀ l i j, Window 0 (S.depth T l i j) := by
    simp_rw [sent_core]
    exact eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      eventually_all.mpr fun _ => Trajectory.eventually_window ..
  have he : ∀ᶠ T in atTop, ∀ i j a, a ≠ P.core i → ∀ r, 0 < r →
      (S.curve T i a).cap r ≤ (S.port T i).line j r := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun a => eventually_all.mpr fun ha => ?_
    have ho : (S.path i a).off < P.start i := by
      have hne : a.val ≠ (P.win i).cut.J := fun h => ha (Subtype.ext h)
      simpa [path, hne] using P.start_gt i
    simp_rw [curve, S.path_curve]
    exact Trajectory.eventually_exterior _ (S.γ i) (S.η i) j ho
  filter_upwards [eventually_gt_atTop 0, P.eventually_floorScore_lt S.pos S.δ S.β,
    hcurve S.γ, hcurve 0, hport, hw, he]
    with T ht hs hc hn hp hw he
  exact ⟨ht, hs, hc, hn, hp, hw, fun i j _ => he i j _⟩
theorem tends_slotErr (lower : Bool) (i : D) (j : Fin N) :
    Tendsto (fun T => S.slotErr T lower i j) atTop (𝓝 0) := by
  unfold slotErr
  simp_rw [sent_core, target_core]
  simpa only [mul_zero] using
    (Trajectory.tends_sent ..).const_mul (P.win i).cut.J.mass
private theorem tends_sum_zero {ι : Type} [Fintype ι] (f : ℝ → ι → ℝ)
    (h : ∀ j, Tendsto (fun T => f T j) atTop (𝓝 0)) :
    Tendsto (fun T => ∑ j, f T j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun j _ => h j)
theorem tends_error [Fintype D] [Fintype J] (lower : Bool) :
    Tendsto (fun T => S.error T lower) atTop (𝓝 0) :=
  tends_sum_zero _ fun _ => tends_sum_zero _ fun _ => tends_sum_zero _ (S.tends_slotErr lower _)
variable [Fintype D]
def adjustment (T : ℝ) : ℝ :=
  ∑ i, ∑ a : P.Piece i, a.val.mass *
    ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar
theorem tends_adjustment :
    Tendsto S.adjustment atTop (𝓝 (P.correction v κ S.β)) := by
  unfold adjustment correction
  refine tendsto_finsetSum _ fun i _ => ?_
  have hg : (∑ j, prob (P.base i) j * S.β i j) + (P.win i).slope v κ =
      ∑ j, prob (P.base i) j * S.γ i j := by
    simp only [γ, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prob, one_mul]
  have hm : (P.win i).cut.I.mass = ∑ a : P.Piece i, a.val.mass := by
    rw [(P.win i).cut.partition_parts.mass]
    exact (Finset.sum_attach _ _).symm
  rw [weight, div_mul_eq_mul_div, mul_div_assoc, hm, hg, Finset.sum_mul]
  exact tendsto_finsetSum _ fun a _ =>
    ((S.path i a).tends_reduction (S.γ i)).const_mul a.val.mass
variable {S} [Bose] {T : ℝ} {L : ScaledModel v κ}
omit [Fintype D] in
theorem OK.zoom_reduction (ho : S.OK T) (L : ScaledModel v κ) (i : D) (a : P.Piece i) :
    Tendsto (fun k =>
      (∫ r, (P.curve S.h T 0 i a).resid r ∂((L.lab k).μ a.val (L.b k))) -
      (∫ r, (S.curve T i a).resid r ∂((L.lab k).μ a.val (L.b k))))
      L.u (𝓝 (a.val.mass * ∫ r, (S.path i a).reduction (S.γ i) T r ∂logHaar)) := by
  have hi : Integrable ((S.path i a).reduction (S.γ i) T) logHaar := by
    apply Trajectory.integrable_reduction
    · rw [← path_curve]
      exact ho.nominal i a
    · rw [← path_curve]
      exact ho.curve i a
  refine (Bose.tends_μ L.lab a.val L.tendsto_b hi).congr (fun k => ?_)
  rw [← integral_sub (integral_ready _ _ _ (ho.nominal i a).radial_resid)
    (integral_ready _ _ _ (ho.curve i a).radial_resid)]
  simp_rw [Schedule.curve, S.path_curve]
  rfl
variable [Fintype J]
theorem Run.adjustment_eq (R : S.Run T L) :
    P.baseline S.h T L R.b - R.backing = const L.u (S.adjustment T) := by
  unfold baseline backing baseCost
  rw [← mk_sub, mk_eq_const]
  simp only [raiseBy, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact tendsto_finsetSum _ (fun _ _ =>
    tendsto_finsetSum _ (fun _ _ => R.ok.zoom_reduction ..))
theorem Run.final_bound [Finite X] [Nonempty X]
    (R : S.Run T L) (h : R.Bracket) {ε : ℝ}
    (he : ∀ lower, S.error T lower ≤ ε / 2)
    (ha : |S.adjustment T - P.correction v κ S.β| ≤ ε / 2) :
    |R.raw - P.baseline S.h T L R.b - const L.u (R.protocol - P.correction v κ S.β)| ≤
      const L.u ε := by
  rw [sub_eq_iff_eq_add.mp R.adjustment_eq]
  calc
    _ = |(R.raw - R.backing - const L.u R.protocol) +
          -const L.u (S.adjustment T - P.correction v κ S.β)| := by
        simp only [map_sub]
        congr 1
        abel
    _ ≤ const L.u (ε / 2) + const L.u (ε / 2) := by
      apply (abs_add_le ..).trans
      apply add_le_add
      · exact abs_le.mpr
          ⟨(neg_le_neg (const_le.mpr (he _))).trans h.1, h.2.trans (const_le.mpr (he _))⟩
      · rwa [abs_neg, ← const_abs, const_le]
    _ = _ := by rw [← map_add, add_halves]
end Schedule
theorem formula_limit [Bose]
    [Fintype D] [Fintype J] [Finite X] [Nonempty X]
    (H : ∀ {v κ} {S : Schedule P v κ} {T L} (R : S.Run T L), R.Bracket) :
    P.Formula := by
  intro v κ h hh δ β ε hε
  let S : Schedule P v κ := ⟨h,hh,δ,β⟩
  have he : ∀ᶠ T in atTop, ∀ lower, S.error T lower ≤ ε / 2 :=
    eventually_all.mpr fun l => (S.tends_error l).eventually (ge_mem_nhds (half_pos hε))
  filter_upwards [S.eventually_ok, he,
    Metric.tendsto_nhds.mp S.tends_adjustment _ (half_pos hε)]
    with T hok he ha live L b hb F _ _ _ e σ heσ z hz
  rw [Real.dist_eq] at ha
  let R : S.Run T L :=
    { ok := hok, live, b, scale := hb, F, e, σ, emb := heσ, z, av := hz }
  exact R.final_bound (H R) he ha.le
end OAI.NumberTheory.Beal.WindowPrice.Mux
end
end

-- OAI.NumberTheory.Beal.Sensor.Readings
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
abbrev Random (k : L.ι) := P.Noise → Seed (R.b k.1)
abbrev Data (k : L.ι) := (J → X) × R.Random k
abbrev onPage (_R : S.Run T L) (_ : L.ι) := A
abbrev atom (u : P.Noise) (k : L.ι) : Env (Seed (R.b k.1)) :=
  Env.atom u.2.2.val _
abbrev pageEnv [Fintype J] (k : L.ι) : Env (J → X) :=
  Env.pi fun _ => R.onPage k
abbrev seedEnv [Fintype D] (k : L.ι) : Env (R.Random k) :=
  Env.pi fun u => R.atom u k
abbrev env [Fintype D] [Fintype J] (k : L.ι) : Env (R.Data k) :=
  (R.pageEnv k).prod (R.seedEnv k)
abbrev focus (P : Mux K A J D N) (i : D) (a : P.Piece i) : Cut :=
  ⟨(P.win i).cut.I, a, (P.win i).cut.partition_parts.le a.property⟩
def gauge (_R : S.Run T L) (i : D) (k : L.I) : L.B :=
  (L.lab k).lab.scl (P.floorScore S.h T i / L.b k)
def phase (i : D) (t : P.Term i) (k : L.I) : L.B :=
  R.z k i t / R.gauge i k
def sigCoeff (i : D) (j : Fin N) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j.castSucc, none) k.1)
def sig (i : D) (k : L.ι) (x : X) : L.R k :=
  if R.live then L.glob k ((P.win i).x x) else 0
def noiseCoeff (i : D) (j : Fin (N+1)) (a : P.Piece i) (k : L.ι) : L.R k :=
  L.red k (R.phase i (j, some a) k.1) * L.glob k (P.win i).d
def noise (k : L.ι) (x : Seed (R.b k.1)) : L.R k :=
  L.red k (R.σ (Seed.value R.F x))
def sigMix (i : D) (k : L.ι) (x : J → X) : L.R k :=
  ∑ j, R.sigCoeff i j k * R.sig i k (x (P.page i j))
def noiseMix (i : D) (a : P.Piece i) (k : L.ι) (x : R.Random k) : L.R k :=
  ∑ j, R.noiseCoeff i j a k * R.noise k (x ⟨i,j,a⟩)
def mix (i : D) (k : L.ι) (x : R.Data k) : L.R k :=
  R.sigMix i k x.1 + ∑ a, R.noiseMix i a k x.2
variable [Finite X] [Nonempty X] [Fintype D] [Fintype J]
def bare (s : J) : Read L.series R.onPage :=
  (if R.live then P.tap s else 0).read L.series A
def pageRead (f : D → Fin N → ℝ → ℝ) (s : J) : Read L.series R.onPage :=
  R.bare s ⊔
    Finset.univ.sup (fun i => Finset.univ.sup (fun j =>
      if P.page i j = s then (L.view (P.win i).cut .id 0 (f i j)).read (R.sig i)
      else ⊥))
def pageBase : Read L.series R.pageEnv :=
  Read.pi fun s => (R.bare s).raise (S.raiseBy T s)
def pages (lower : Bool) : Read L.series R.pageEnv :=
  Read.pi fun s => (R.pageRead (S.depth T lower) s).raise (S.raiseBy T s)
def ear (_R : S.Run T L) (u : P.Noise) (f : ℝ → ℝ) :=
  listen (P.level S.h T u) ((S.curve T u.1 u.2.2).slope u.2.1) f
def noiseRead (u : P.Noise) (f : ℝ → ℝ) : Read L.series (R.atom u) :=
  (L.win u.2.2.val .id 0 (R.ear u f)).read R.noise
def noiseBase : Read L.series R.seedEnv :=
  Read.pi fun u => (Read.raise ⊥ (P.level S.h T u) : Read L.series (R.atom u))
def noises (f : P.Noise → ℝ → ℝ) : Read L.series R.seedEnv :=
  Read.pi fun u => (R.noiseRead u (f u)).raise (P.level S.h T u)
def extraMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).comp u.2.1
def winMode (_R : S.Run T L) (u : P.Noise) : ℝ → ℝ :=
  (S.curve T u.1 u.2.2).full
def base : Read L.series R.env :=
  R.pageBase.prod R.noiseBase
def send (i : D) (f : P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  Finset.univ.sup (fun a => (L.view (focus P i a) .id 0 (f a)).read (R.mix i))
def transcript (f : ∀ i, P.Piece i → ℝ → ℝ) : Read L.series R.env :=
  R.base ⊔ Finset.univ.sup fun i => R.send i (f i)
def full (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).full
def cap (_R : S.Run T L) (i : D) (a : P.Piece i) : ℝ → ℝ :=
  (S.curve T i a).cap
def padded : Read L.series R.env :=
  R.transcript R.full ⊔ (R.noises R.extraMode).right R.pageEnv
def side : Read L.series R.pageEnv :=
  Finset.univ.sup (fun i => Finset.univ.sup fun a =>
    (L.view (focus P i a) .id 0 (R.full i a)).read (R.sigMix i))
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end

-- OAI.NumberTheory.Beal.Sensor.Phase
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)
variable (i : D) (t : P.Term i) (k : L.I)
theorem gauge_ne : R.gauge i k ≠ 0 :=
  (L.lab k).lab.scl_ne_zero _
theorem av_gauge :
    (L.lab k).av (R.gauge i k) = Real.exp (-(P.floorScore S.h T i / L.b k)) :=
  (L.lab k).lab.av_scl _
def gap (_R : S.Run T L) (i : D) (t : P.Term i) :=
  P.score S.h T S.δ S.β i t - P.floorScore S.h T i
theorem gap_pos : 0 < R.gap i t := sub_pos.mpr (R.ok.score_gt _ _)
theorem av_phase :
    (L.lab k).av (R.phase i t k) = Real.exp (-(R.gap i t / L.b k)) := by
  rw [phase, map_div₀, R.av, R.av_gauge, ← Real.exp_sub, gap, sub_div, neg_sub']
theorem phase_O : R.phase i t k ∈ (L.lab k).O := by
  apply (L.lab k).mem_O_of_lt
  rw [av_phase, Real.exp_lt_one_iff, neg_neg_iff_pos]
  exact div_pos (R.gap_pos i t) (L.b_pos k)
theorem val_phase :
    L.Val (fun j => L.red j (R.phase i t j.1)) (R.gap i t) := by
  refine ⟨R.phase i t, .of_forall fun k => ⟨R.phase_O i t k, ?_⟩, .of_forall fun _ => rfl, ?_⟩
  · exact ne_zero_of_map ((R.av_phase i t k).trans_ne (Real.exp_pos _).ne')
  · refine tendsto_const_nhds.congr (fun k => ?_)
    rw [av_phase, Real.log_exp, neg_neg, mul_div_cancel₀ _ (L.b_pos k).ne']
theorem val_sigCoeff (j : Fin N) :
    L.Val (R.sigCoeff i j) ((S.port T i).slope j) := by
  have e : (S.port T i).slope j = R.gap i (j.castSucc, none) := by
    simp [port, η, gap, score, add_sub_assoc]
  rw [e]
  exact R.val_phase ..
theorem val_noiseCoeff (j : Fin (N+1)) (a : P.Piece i) :
    L.Val (R.noiseCoeff i j a) ((S.curve T i a).slope j) := by
  have e : (S.curve T i a).slope j =
      R.gap i (j, some a) + (P.win i).slope v κ := by
    simp [curve, Mux.curve, γ, gap, score, add_assoc]
  rw [e]
  exact (R.val_phase ..).mul (L.val_glob (P.win i).ne)
theorem sig_typed : ∀ᶠ j in L.U, A.Typed (P.win i).cut.I (R.sig i j) := by
  refine .of_forall fun j x y h => ?_
  rw [sig, sig, (P.win i).typed h]
theorem noise_typed (u : P.Noise) :
    ∀ᶠ j in L.U, (R.atom u j).Typed u.2.2.val (R.noise j) :=
  .of_forall fun _ => Env.typed_atom
theorem sigMix_typed [Fintype J] :
    ∀ᶠ j in L.U, (R.pageEnv j).Typed (P.win i).cut.I (R.sigMix i j) := by
  filter_upwards [R.sig_typed i] with j h
  intro x y e
  exact Finset.sum_congr rfl fun n _ => congrArg (_ * ·) (h (e _))
theorem mix_typed [Fintype J] [Fintype D] :
    ∀ᶠ j in L.U, (R.env j).Typed (P.win i).cut.I (R.mix i j) := by
  filter_upwards [R.sigMix_typed i] with j h
  intro x y e
  rw [mix, mix, h e.1]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold noiseMix
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [e.2 ⟨i,n,a⟩ (focus P i a).le]
include R
theorem raise_nonneg (s : J) : 0 ≤ S.raiseBy T s :=
  (mul_pos (P.off_pos _) (mul_pos S.pos R.ok.t_pos)).le
omit [NumberField K] R in
theorem at_slot (j : Fin N) :
    S.raiseBy T (P.page i j) = (S.port T i).level j := by
  rw [raiseBy, P.page_off]
  rfl
theorem level_nonneg (u : P.Noise) : 0 ≤ P.level S.h T u :=
  (R.ok.curve u.1 u.2.2).level u.2.1
theorem radial_full (a : P.Piece i) : Radial 0 (R.full i a) :=
  (R.ok.curve i a).radial_full
theorem radial_cap (a : P.Piece i) : Radial 0 (R.cap i a) :=
  (R.ok.curve i a).radial_cap
theorem radial_extra (u : P.Noise) : Radial 0 (R.extraMode u) :=
  (R.ok.curve u.1 u.2.2).radial_comp u.2.1
theorem radial_win (u : P.Noise) : Radial 0 (R.winMode u) :=
  R.radial_full u.1 u.2.2
theorem radial_ear (u : P.Noise) {f : ℝ → ℝ} (hf : Radial 0 f) :
    Radial 0 (R.ear u f) :=
  radial_listen (R.level_nonneg u) ((R.ok.curve u.1 u.2.2).slope _) hf
end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run
end
end
end
