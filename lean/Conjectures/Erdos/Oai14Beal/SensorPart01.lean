import Conjectures.Erdos.Oai14Beal.BosePart01
import Conjectures.Erdos.Oai14Beal.BosePart02
import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.ConePart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart07
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Erdos.Oai14Beal.Projection
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PriceView

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Sensor/Slots.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Parts.lean -/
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
    exact ⟨fun h => ⟨congrArg Sector.lo h, congrArg Sector.hi h⟩, fun h => Sector.ext h.1 h.2⟩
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

/- OAI/NumberTheory/Beal/Sensor/Curve.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Multiplexing.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/NoiseProfile.lean -/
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

theorem line_nonneg (hr : 0 < r) (j : Fin (N+1)) : 0 ≤ c.line j r :=
  (add_nonneg) (h.level j) (div_nonneg (h.slope j) hr.le)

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

/- OAI/NumberTheory/Beal/Sensor/TapList.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Port.lean -/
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
    0 ≤ p.line j r :=
  (add_nonneg) (hp.level j) (div_nonneg (hp.slope j) hr.le)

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

/- OAI/NumberTheory/Beal/Sensor/PowerSensors.lean -/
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
  simp only [rigTap, tap_scale, off_scale, map_add, map_sum, TapList.scale_ask, mul_zero,
    TapList.scale_pull, TapList.scale_raise, level_scale]
  have ht (a : ℝ) : a * (g*h*T) = g * (a*(h*T)) := by ring
  have hi (t : TapList X) :
      (if live then t.scale g else 0) = (if live then t else 0).scale g := by
    cases live <;> simp
  simp only [ht, hi]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (TapList.ask (fun x : P.Assign b => x.2 u)) (P.level_scale g d hd h T u)

private theorem rig_eq {A X S : Type} [Field A] {ι : S → Type} {r s : PowerPrice.Rig A X ι}
    (he : r.env = s.env) (ht : r.tap = s.tap) (hh : r.top = s.top) (hc : r.coeff = s.coeff) : r = s := by
  cases r; cases s; simp_all

theorem rig_scale :
    (P.scale g d hd).rig e (g*h) T live b = (P.rig e h T live b).scale g := by
  apply rig_eq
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

/- OAI/NumberTheory/Beal/Sensor/TapRead.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Raise.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus

open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : ι → Type} {I : Sector} {A : ∀ i, Env (X i)}

section

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem World.has_shift_neg {W : World L} {P : Probe L I Y} {a : Plane} {y : W.Val Y} :
    (W.shift (-a)).Has P y ↔ W.Has (P.shift a) y := by
  rw [← has_shift (a := a), shift_shift, neg_add_cancel, shift_zero]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {f : ∀ i, X i → Y i} {t : ℝ}

theorem Probe.raise_read (P : Probe L I Y) (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    (P.read f : Read L A).raise t = Read.raise ⊥ t ⊔ (P.shift (up t)).read f := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_raise ht, World.sees_read hf, World.has_shift_neg, World.sees_sup,
    World.sees_raise ht, World.sees_bot, World.sees_read hf, and_iff_right hx]

theorem Probe.ub_raise_read (P Q : Probe L I Y)
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) (ht : 0 ≤ t) :
    ((P.read f : Read L A).raise t).UB ((Q.read f).raise t) (P.defect Q) := by
  rw [P.raise_read hf ht, Q.raise_read hf ht, ← defect_shift _ _ (up t)]
  exact (read_ub hf _ _).sup_left _

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

theorem Read.cost_tap_drift [Costs] (ht : 0 ≤ t) :
    (tap (up t) (fun _ => id) : Read L A).cost =
      Asymptotic.mk u (fun i => (A i).drift (up t)) := by
  have hz : (tap (-up t) (fun _ => id) : Read L A) = ⊥ := by
    refine le_bot_iff.mp (le_iff.mpr (fun W x hx => ?_))
    exact W.sees_tap.mpr ⟨hx.assigns, hx.assigns.zero.cool (by simp [ht])⟩
  rw [← zero_add (Asymptotic.mk _ _), ← cost_bot (L := L) (A := A), ← hz,
    (realizes_tap ..).cost, (realizes_tap ..).cost, ← Asymptotic.mk_add]
  congr 1
  funext i
  rw [← Costs.cost_shift _ ((Body.sep_tap _).add_right _)]
  simp [add_comm]

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Baseline.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Measure.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Listening.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut} {I : Sector} {f : ℝ → ℝ} {a : ℝ}
  {x : W.Val L.R}

section Sectors

theorem has_piece_iff (hx : W.Typed c.J x) :
    W.Has (L.view c .id a f) x ↔ W.Has (L.win c.J .id a f) x := by
  rw [← L.view_res (c := c), World.has_res c.le, and_iff_right hx]

theorem has_auto_apart (hx : W.Typed I x) (hy : W.At (up a) x)
    (hi : I ≤ c.I) (ha : c.J.Apart I) :
    W.Has (L.view c .id a f) x := by
  refine ((World.has_res hi).mp ?_).2
  rw [ScaledModel.view, Probe.res_focus_apart _ _ c.le hi ha]
  exact World.has_tap.mpr ⟨hx, hy⟩

theorem has_full_iff [L.WindowLaws] {p : Finset Sector} (hp : I.Partition p)
    (hne : Nonempty ↥p) (hf : Radial a f) :
    W.Has (L.win I .id a f) x ↔
    ∀ J : p, W.Has (L.view ⟨I,J,hp.le J.property⟩ .id a f) x := by
  refine ⟨fun h J => h.mono (L.view_le_win hf), fun h => ?_⟩
  let P (J : p) : Probe L.series I L.R := L.view ⟨I,J,hp.le J.property⟩ .id a f
  have hu : W.Has (Finset.univ.sup' Finset.univ_nonempty P) x :=
    World.has_sup'.mpr (fun J _ => h J)
  refine hu.mono ((Probe.le_partition hp).mpr ?_)
  intro J hJ
  refine le_trans ?_ (Probe.res_mono (hp.le hJ) (Finset.le_sup' P (Finset.mem_univ (⟨J,hJ⟩ : p))))
  rw [L.win_res hf (hp.le hJ)]
  exact (L.view_res (c := ⟨I,J,hp.le hJ⟩)).ge

end Sectors

section Listen

variable [L.WindowLaws] {u : ∀ k, L.R k} {d : ℝ}

theorem has_mul_iff (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) ↔
      (W.shift (-up a)).Has (L.view c .id 0 (listen a d f)) x := by
  have he : (fun r => listen a d f r + a) =
      (fun r => max a (max 0 (f r - d / r))) := by
    ext r
    rw [listen, ← max_add_add_right, zero_add,
      ← max_assoc, max_eq_left ha]
    congr 1
    ring
  have hz : W.At (up 0) x := ht.cool (by simp [ha])
  rw [World.has_shift_neg, L.view_shift (radial_listen ha hu.nonneg hf), zero_add, he,
    ← L.view_raise (hf.tilt hu.nonneg) ha, ← L.view_pull_scale hf hu,
    World.has_sup, World.has_pull, World.has_tap, World.has_tap,
    and_iff_left ⟨hx,ht⟩, and_iff_right ⟨hx,hz⟩]
  rfl

theorem has_mul_auto (hf : Radial 0 f)
    (ha : 0 ≤ a) (hu : L.Val u d) (hx : W.Typed c.I x) (ht : W.At (up a) x)
    (h : ∀ r, 0 < r → listen a d f r = 0) :
    W.Has (L.view c .id 0 f) (fun k w => u k * x k w) := by
  rw [has_mul_iff hf ha hu hx ht,
    L.view_congr (radial_listen ha hu.nonneg hf) (.const _) h,
    L.view_const, World.has_tap, World.shift_typed, World.shift_at,
    sub_neg_eq_add, up_zero, zero_add]
  exact ⟨hx,ht⟩

end Listen

end OAI.NumberTheory.Beal.Sensor

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Toll.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Sensor

open Cone OAI.NumberTheory.Transcendence.Arith ProbeCalculus Profile Asymptotic MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (L : ScaledModel v κ) {f g : ℝ → ℝ}

def toll (I : Sector) (f : ℝ → ℝ) : Asymptotic L.U :=
  Asymptotic.mk L.U fun k => ∫ r, f r ∂(L.lab k.1).μ I (L.b k.1)

theorem len_win [L.WindowLaws] (I : Sector) (hf : Radial 0 f) :
    (L.win I .id 0 f).len = toll L I f := by
  simpa only [up_zero, Probe.cap_zero, sub_zero, LocalModel.μShape_id, toll] using
    L.win_cap_μ (I := I) (S := .id) hf

theorem toll_sub [Bose] (I : Sector) (hf : Radial 0 f) (hg : Radial 0 g) :
    toll L I f - toll L I g = toll L I (fun r => f r - g r) := by
  rw [toll, toll, ← mk_sub, toll]
  exact congrArg _ (funext fun _ =>
    (integral_sub (integral_ready _ _ _ hf) (integral_ready _ _ _ hg)).symm)

section Curve

variable [Bose] {N : ℕ} {c : Curve N}

theorem toll_resid [L.WindowLaws] (p : Cut) (hc : c.Valid) :
    (L.view p .id 0 c.full).defect (L.view p .id 0 c.cap) = toll L p.J c.resid := by
  rw [ScaledModel.view, ScaledModel.view, Probe.defect_focus _ _ _ p.le,
    Probe.defect_of_ge
      (L.win_mono hc.radial_cap hc.radial_full (fun r _ => c.cap_le_full r)),
    len_win _ _ hc.radial_full, len_win _ _ hc.radial_cap,
    toll_sub _ _ hc.radial_full hc.radial_cap]
  rfl

theorem toll_savings (I : Sector) (hc : c.Valid) :
    ∑ j, (toll L I (listen (c.level j) (c.slope j) c.full) -
      toll L I (listen (c.level j) (c.slope j) (c.comp j))) =
      toll L I c.resid := by
  have hf j := radial_listen (hc.level j) (hc.slope j) hc.radial_full
  have hg j := radial_listen (hc.level j) (hc.slope j) (hc.radial_comp j)
  simp only [toll_sub L I (hf _) (hg _)]
  unfold toll
  rw [← mk_sum]
  congr 1
  funext k
  rw [← integral_finsetSum]
  · exact integral_congr_ae ((μ_ae_pos _ _ _).mono fun _ hr => hc.sum_savings hr)
  · exact fun j _ => (integral_ready _ _ _ (hf j)).sub (integral_ready _ _ _ (hg j))

end Curve

theorem slot_defect [L.WindowLaws] (p : Cut) (hf : Window 0 f) (hg : Window 0 g) :
    (L.view p .id 0 f).defect (L.view p .id 0 g) ≤
      const L.U (p.J.mass * ∫ r, |f r - g r| ∂logHaar) := by
  have hi : Integrable (fun r => f r - g r) logHaar := by
    simpa only [sub_zero] using hf.logIntegrable.sub' hg.logIntegrable
  have hp : Integrable (fun r => max (f r - g r) 0) logHaar :=
    hi.sup (integrable_zero ..)
  rw [L.view_defect hf.toRadial hg.toRadial hp, ScaledModel.Shape.card_id, Nat.cast_one, one_mul, const_le]
  refine mul_le_mul_of_nonneg_left (integral_mono hp hi.abs ?_) measureReal_nonneg
  exact fun _ => max_le (le_abs_self _) (abs_nonneg _)

end OAI.NumberTheory.Beal.Sensor

end
end
end

/- OAI/NumberTheory/Beal/Sensor/Read.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Formula.lean -/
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

/- OAI/NumberTheory/Beal/Sensor/Bracket.lean -/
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

instance instNumberTheoryBealSensorBracketRunfield : OAI.fieldType (@Run.field) := @Run.field
instance instNumberTheoryBealSensorBracketRuncharZero : OAI.fieldType (@Run.charZero) := @Run.charZero
instance instNumberTheoryBealSensorBracketRunisAlgClosed : OAI.fieldType (@Run.isAlgClosed) := @Run.isAlgClosed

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
