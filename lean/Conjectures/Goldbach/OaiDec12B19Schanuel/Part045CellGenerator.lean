import Conjectures.Goldbach.OaiDec12B19Schanuel.Part006QuasiAdditivePi
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part033TailLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Component
section

/-!
# Components

From ultraproduct-valued volumes to real-valued volumes, metric, and
completeness via a weak diagonal closure property.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

open MeasureTheory Set Filter Topology

/-- Group of heights. On admissible heights we have a real standard-part property. -/
class HeightGroup (H : Type*) [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H] where
  liftH : ℝ →+o H
  strictMono_liftH : StrictMono liftH
  legal : AddSubgroup H
  range_between {r s : ℝ} {t : H} : t ∈ legal → liftH r ≤ t → t ≤ liftH s → ∃ a, liftH a = t

export HeightGroup (liftH strictMono_liftH)

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
  [HeightGroup H]

@[simp] theorem liftH_le {a b : ℝ} : (liftH a : H) ≤ liftH b ↔ a ≤ b :=
  strictMono_liftH.le_iff_le

@[simp] theorem liftH_inj {a b : ℝ} : (liftH a : H) = liftH b ↔ a = b :=
  strictMono_liftH.injective.eq_iff

def realH (h : H) : ℝ := Function.invFun liftH h

@[simp] theorem realH_liftH (a : ℝ) : realH (liftH a : H) = a :=
  Function.leftInverse_invFun strictMono_liftH.injective a

theorem liftH_realH {r s : ℝ} {t : H} (ht : t ∈ HeightGroup.legal)
    (l : liftH r ≤ t) (u : t ≤ liftH s) :
    liftH (realH t) = t := by
  obtain ⟨a, rfl⟩ := HeightGroup.range_between ht l u
  rw [realH_liftH]

variable {X : Type*} [Lattice X] [Ledger X H]

/-- Square integrability condition in one direction. -/
def Thin (x y : X) : Prop :=
  ∃ f : ℝ → ℝ, IntegrableOn f (Ioi 0) ∧ ∀ s : ℝ, 0 ≤ s → call x y s ≤ liftH (f s)

/-- In the same metric component. -/
def Same (x y : X) : Prop := Thin x y ∧ Thin y x

/-- Basepoint and unit normalisation for the component construction. -/
class IsOrigin (o : X) : Prop where
  vol_mem (x : X) : vol x ∈ HeightGroup.legal
  vol_origin : vol o = 0
  vol_shift_origin (s : ℝ) : vol (shift o s) = liftH s

structure Component (o : X) where
  val : X
  same : Same o val

/-- Realisation of countably many constraints on gaps. -/
def Closeable (p : X → Prop) : Prop :=
  ∀ (x : ℕ → X) (r : ℕ → ℝ),
    (∀ n, ∃ y, p y ∧ ∀ i ≤ n, gap (x i) y ≤ liftH (r i) ∧ gap y (x i) ≤ liftH (r i)) →
    ∃ y, p y ∧ ∀ i, gap (x i) y ≤ liftH (r i) ∧ gap y (x i) ≤ liftH (r i)

variable {x y z w o : X} {s r : ℝ}

theorem Thin.of_le (h : y ≤ x) : Thin x y := by
  refine ⟨fun _ => 0, integrableOn_zero, fun s hs => ?_⟩
  rw [call_of_le h hs, map_zero]

theorem Thin.trans (h : Thin x y) (h' : Thin y z) : Thin x z := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
  · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
        IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
    exact (sc f hf).add (sc g hg)
  · intro s hs
    have h := call_triangle x y z (1/2*s) (1/2*s)
    rw [show 1/2*s + 1/2*s = s by ring] at h
    rw [map_add]
    exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

theorem Thin.sup (h : Thin x y) (h' : Thin z w) : Thin (x ⊔ z) (y ⊔ w) := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [map_add]
  exact (call_sup_le ..).trans (add_le_add (bf _ hs) (bg _ hs))

theorem Thin.inf (h : Thin x y) (h' : Thin z w) : Thin (x ⊓ z) (y ⊓ w) := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := h'
  refine ⟨fun s => f s + g s, hf.add hg, fun s hs => ?_⟩
  rw [map_add]
  exact (call_inf_le ..).trans (add_le_add (bf _ hs) (bg _ hs))

theorem Thin.gap_bounded (h : Thin x y) : ∃ s, gap y x ≤ liftH s := by
  obtain ⟨_, _, b⟩ := h
  exact ⟨_, (call_zero x y) ▸ b _ le_rfl⟩

theorem Same.refl (x : X) : Same x x := ⟨Thin.of_le le_rfl, Thin.of_le le_rfl⟩

theorem Same.symm (h : Same x y) : Same y x := ⟨h.2, h.1⟩

theorem Same.trans (h : Same x y) (h' : Same y z) : Same x z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem Same.sup (h : Same x y) (h' : Same z w) : Same (x ⊔ z) (y ⊔ w) :=
  ⟨h.1.sup h'.1, h.2.sup h'.2⟩

theorem Same.inf (h : Same x y) (h' : Same z w) : Same (x ⊓ z) (y ⊓ w) :=
  ⟨h.1.inf h'.1, h.2.inf h'.2⟩

section origin

variable (o) [IsOrigin o]
include o

theorem vol_shift_of_origin (x : X) (s : ℝ) : vol (shift x s) = vol x + liftH s := by
  have h := vol_shift_sub x o s
  rw [IsOrigin.vol_shift_origin (o := o), IsOrigin.vol_origin (o := o), sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem thin_of_shift (h : y ≤ shift x s) : Thin x y := by
  rcases le_total s 0 with hs|hs
  · exact Thin.of_le (h.trans (shift_le x hs))
  refine ⟨(Icc 0 s).indicator (fun _ => s), ?_, ?_⟩
  · exact ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (measure_Icc_lt_top).ne)).integrableOn
  · intro t ht
    rcases le_or_gt t s with hts|hst
    · rw [indicator_of_mem (mem_Icc.mpr ⟨ht, hts⟩)]
      refine (call_anti _ _ ht).trans ?_
      rw [call_zero]
      refine (gap_mono_left h x).trans ?_
      rw [gap_eq_sub (le_shift _ hs), vol_shift_of_origin o, add_sub_cancel_left]
    · rw [indicator_of_notMem (fun hm => hst.not_ge (mem_Icc.mp hm).2), map_zero]
      exact (call_eq_zero.mpr (h.trans (shift_mono_right _ hst.le))).le

theorem same_shift (x : X) (s : ℝ) : Same x (shift x s) :=
  ⟨thin_of_shift o le_rfl, thin_of_shift o (shift_neg_cancel x s).ge⟩

theorem Strip.same (h : Strip x y s) : Same x y :=
  ⟨thin_of_shift o h.2, thin_of_shift o h.1⟩

end origin

namespace Component

def origin (o : X) : Component o := ⟨o, Same.refl o⟩

instance : Inhabited (Component o) := ⟨origin o⟩

@[simp] theorem val_origin : (origin o).val = o := rfl

theorem val_injective : Function.Injective (val (o := o)) := by
  intro x y h
  cases x; cases y; congr

instance : Lattice (Component o) := by
  letI : LE (Component o) := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT (Component o) := ⟨fun x y => x.val < y.val⟩
  letI : Max (Component o) :=
    ⟨fun x y => ⟨x.val ⊔ y.val, by simpa using x.same.sup y.same⟩⟩
  letI : Min (Component o) :=
    ⟨fun x y => ⟨x.val ⊓ y.val, by simpa using x.same.inf y.same⟩⟩
  exact val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem val_le {x y : Component o} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] theorem val_sup (x y : Component o) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp] theorem val_inf (x y : Component o) : (x ⊓ y).val = x.val ⊓ y.val := rfl

variable [IsOrigin o]

private theorem hok (x : Component o) : liftH (realH (vol x.val)) = vol x.val := by
  obtain ⟨s, hs⟩ := x.same.2.gap_bounded
  obtain ⟨t, ht⟩ := x.same.1.gap_bounded
  have hl := (vol_sub_le_gap ..).trans hs
  have hu := (vol_sub_le_gap ..).trans ht
  rw [IsOrigin.vol_origin (o := o), zero_sub] at hl
  rw [IsOrigin.vol_origin (o := o), sub_zero] at hu
  exact liftH_realH (r := -s) (IsOrigin.vol_mem (o := o) _) (by simpa using neg_le_neg hl) hu

instance : Book (Component o) where
  vol x := realH (vol x.val)
  vol_strictMono := by
    intro x y h
    apply (strictMono_liftH (H := H)).lt_iff_lt.mp
    rw [hok, hok]
    exact vol_strictMono (show x.val < y.val from h)
  vol_sup_add_vol_inf := by
    intro x y
    apply (liftH_inj (H := H)).mp
    rw [map_add, map_add, hok, hok, hok, hok, val_sup, val_inf]
    exact vol_sup_add_vol_inf ..
  shift x s := ⟨shift x.val s, x.same.trans (same_shift o x.val s)⟩
  shift_zero _ := val_injective (shift_zero _)
  shift_shift _ _ _ := val_injective (shift_shift ..)
  shift_mono_left s _ _ h := val_le.mp (shift_mono_left s (val_le.mpr h))
  shift_mono_right _ _ _ h := val_le.mp (shift_mono_right _ h)
  vol_shift_sub _ _ _ := by
    apply (liftH_inj (H := H)).mp
    rw [map_sub, map_sub, hok, hok, hok, hok]
    exact vol_shift_sub ..
  vol_shift _ _ := by
    apply (liftH_inj (H := H)).mp
    rw [map_add, hok, hok]
    exact vol_shift_of_origin o ..

@[simp] theorem val_shift (x : Component o) (s : ℝ) : (shift x s).val = shift x.val s := rfl

theorem liftH_vol (x : Component o) : liftH (vol x) = vol x.val :=
  hok x

@[simp] theorem vol_origin : vol (origin o) = 0 := by
  apply (liftH_inj (H := H)).mp
  rw [map_zero, liftH_vol, val_origin, IsOrigin.vol_origin]

theorem liftH_gap (x y : Component o) : liftH (gap x y) = gap x.val y.val := by
  rw [gap, map_sub, liftH_vol, liftH_vol, val_sup]; rfl

theorem liftH_call (x y : Component o) (s : ℝ) : liftH (call x y s) = call x.val y.val s :=
  liftH_gap ..

instance : Light (Component o) where
  integrable_call x y := by
    obtain ⟨_, hf, bf⟩ := (x.same.symm.trans y.same).1
    refine hf.mono' (continuous_call ..).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (call_nonneg ..), ← liftH_le (H := H), liftH_call]
    exact bf s (le_of_lt hs)

instance : MetricSpace (Component o) := metric _

instance : Priced (Component o) := priced_metric

/-- Closed metric balls are also closed for gap convergence,
even in the ambient ledger. -/
theorem of_approx (x : Component o) (y : X) {R : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : Component o, dist x z ≤ R ∧
      gap z.val y ≤ liftH ε ∧ gap y z.val ≤ liftH ε) :
    ∃ z : Component o, z.val = y ∧ dist x z ≤ R := by
  let c (s : ℝ) := call x.val y s + call y x.val s
  have c0 (s) : 0 ≤ c s := add_nonneg (call_nonneg ..) (call_nonneg ..)
  have b (ε : ℝ) (hε : 0 < ε) : ∃ z : Component o, dist x z ≤ R ∧
      ∀ s, c s ≤ liftH (call x z s + call z x s + ε + ε) := by
    obtain ⟨z, hz, h₁, h₂⟩ := h ε hε
    refine ⟨z, hz, fun s => ?_⟩
    have k := call_triangle x.val z.val y s 0
    have l := call_triangle y z.val x.val 0 s
    rw [add_zero, call_zero] at k
    rw [zero_add, call_zero] at l
    rw [map_add, map_add, map_add, liftH_call, liftH_call]
    calc
      _ ≤ _ := add_le_add k l
      _ ≤ (call x.val z.val s + liftH ε) + (liftH ε + call z.val x.val s) := add_le_add (add_le_add le_rfl h₂) (add_le_add h₁ le_rfl)

      _ = _ := by abel
  obtain ⟨z₀, hz₀, b₀⟩ := b 1 zero_lt_one
  let f s := realH (c s)
  have hf (s) : liftH (f s) = c s :=
    liftH_realH (r := 0)
      (HeightGroup.legal.add_mem
        (HeightGroup.legal.sub_mem (IsOrigin.vol_mem (o := o) _) (IsOrigin.vol_mem (o := o) _))
        (HeightGroup.legal.sub_mem (IsOrigin.vol_mem (o := o) _) (IsOrigin.vol_mem (o := o) _)))
      (by rw [map_zero]; exact c0 _) (b₀ s)
  have f0 (s) : 0 ≤ f s := by
    rw [← liftH_le (H := H), hf, map_zero]
    exact c0 _
  have fa : Antitone f := by
    intro a b h
    rw [← liftH_le (H := H), hf, hf]
    exact add_le_add (call_anti _ _ h) (call_anti _ _ h)
  have trunc (t) (ht : (0:ℝ) ≤ t) :
      ∫ s in (0:ℝ)..t, f s ≤ R^2 / 2 := by
    have hm : Continuous (fun ε : ℝ => R^2 / 2 + t*ε + t*ε) := by fun_prop
    suffices ∫ s in (0:ℝ)..t, f s ≤ R^2 / 2 + t*0 + t*0 by simpa
    refine ge_of_tendsto (hm.continuousWithinAt (s := Ioi 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨z, hz, bz⟩ := b ε hε
    have ci : IntervalIntegrable (fun s => call x z s + call z x s) volume 0 t :=
      ((continuous_call ..).add (continuous_call ..)).intervalIntegrable ..
    have cmp := intervalIntegral.integral_mono ht (fa.intervalIntegrable ..)
      ((ci.add intervalIntegrable_const).add intervalIntegrable_const)
      (show f ≤ fun s => call x z s + call z x s + ε + ε from fun s => by
        rw [← liftH_le (H := H), hf]; exact bz s)
    apply cmp.trans
    rw [intervalIntegral.integral_add (ci.add intervalIntegrable_const) intervalIntegrable_const,
      intervalIntegral.integral_add ci intervalIntegrable_const,
      intervalIntegral.integral_add ((continuous_call ..).intervalIntegrable ..)
        ((continuous_call ..).intervalIntegrable ..),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hdz := pow_le_pow_left₀ dist_nonneg hz 2
    rw [dist_sq_tail] at hdz
    linarith only [hdz, tail_sq_sub x z 0 t, tail_sq_sub z x 0 t,
      sq_nonneg (tail x z t), sq_nonneg (tail z x t)]
  have fi : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (R^2 / 2) 0
      (fun _ => (fa.intervalIntegrable ..).1) tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa only [id_eq, Real.norm_of_nonneg (f0 _)] using trunc t ht
  have hs : Same x.val y :=
    ⟨⟨f, fi, fun s _ => (hf s).symm ▸ le_add_of_nonneg_right (call_nonneg ..)⟩,
     ⟨f, fi, fun s _ => (hf s).symm ▸ le_add_of_nonneg_left (call_nonneg ..)⟩⟩
  let z : Component o := ⟨y, x.same.trans hs⟩
  refine ⟨z, rfl, le_of_sq_le_sq ?_ (dist_nonneg.trans hz₀)⟩
  have hc (s) : call x z s + call z x s = f s := by
    rw [← liftH_inj (H := H), map_add, liftH_call, liftH_call, hf]
  simp only [Priced.dist_sq, hc]
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 fi tendsto_id)
  filter_upwards [eventually_ge_atTop 0] with t ht using trunc t ht

theorem complete_on {p : X → Prop} (h : Closeable p) :
    IsComplete {x : Component o | p x.val} := by
  intro f hf hp
  obtain ⟨hne, hc⟩ := Metric.cauchy_iff.mp hf
  have hp' : ∀ᶠ x in f, p x.val := le_principal_iff.mp hp
  obtain ⟨r, _, r0, hr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hb (i : ℕ) : ∃ x : Component o, ∀ᶠ z in f, dist x z ≤ r i := by
    obtain ⟨s, hs, hs'⟩ := hc _ (r0 i)
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hs
    refine ⟨x, ?_⟩
    filter_upwards [hs] with _ hz using (hs' _ hx _ hz).le
  choose x hx using hb
  have hpair (i) : ∀ᶠ z in f, gap (x i).val z.val ≤ liftH (r i) ∧
      gap z.val (x i).val ≤ liftH (r i) := by
    filter_upwards [hx i] with z hz
    rw [← liftH_gap, ← liftH_gap, liftH_le, liftH_le]
    exact ⟨(gap_le_dist ..).trans hz, (gap_le_dist ..).trans ((dist_comm ..).le.trans hz)⟩
  obtain ⟨y, hy, hxy⟩ := h (fun i => (x i).val) r fun n => by
    obtain ⟨z, hz, hz'⟩ := (hp'.and ((eventually_all_finset (Finset.Iic n)).mpr
      fun i _ => hpair i)).exists
    exact ⟨z.val, hz, by simpa using hz'⟩
  have hit (i) : ∃ w : Component o, w.val = y ∧ dist (x i) w ≤ r i := by
    apply of_approx
    intro ε hε
    obtain ⟨j, hj⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
    change r j < ε/2 at hj
    obtain ⟨z, hz, hz'⟩ := ((hx i).and (hpair j)).exists
    have b : (liftH (r j) : H) + liftH (r j) ≤ liftH ε := by
      rw [← map_add, liftH_le]
      linarith only [hj]
    exact ⟨z, hz, (gap_triangle ..).trans ((add_le_add hz'.2 (hxy j).1).trans b),
      (gap_triangle ..).trans ((add_le_add (hxy j).2 hz'.1).trans b)⟩
  obtain ⟨w, rfl, _⟩ := hit 0
  refine ⟨w, hy, ?_⟩
  rw [← tendsto_id', Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi⟩ := (hr.eventually (gt_mem_nhds (half_pos hε))).exists
  change r i < ε/2 at hi
  obtain ⟨v, hv, hv'⟩ := hit i
  rw [val_injective hv] at hv'
  filter_upwards [hx i] with z hz
  rw [dist_comm] at hz
  exact (dist_triangle z (x i) w).trans_lt (by linarith only [hi, hz, hv'])

theorem completeSpace (h : Closeable (fun _ : X => True)) :
    CompleteSpace (Component o) := by
  constructor
  intro f hf
  obtain ⟨x, _, hx⟩ := complete_on h f hf (by simp)
  exact ⟨x, hx⟩

end Component

/-! The mesoscopic heights use `OAI.Analysis.trim` to select admissible values. -/

open OAI.Analysis
variable {ι : Type*} (U : Ultrafilter ι)

instance : HeightGroup (RealGerm U) where
  liftH :=
    { (algebraMap ℝ (RealGerm U)).toAddMonoidHom with
      monotone' := (algebraMap_strictMono (α := ℝ) (RealGerm U)).monotone }
  strictMono_liftH := algebraMap_strictMono (α := ℝ) (RealGerm U)
  legal := (LinearMap.range (trimLinear U)).toAddSubgroup
  range_between := by
    rintro a b _ ⟨f, rfl⟩ hl hu
    exact ⟨_, (trim_bounded (a := a) (b := b) (f := f) (U := U) hl hu).symm⟩

theorem liftH_ht (r : ℝ) : (liftH r : RealGerm U) = algebraMap ℝ _ r := rfl

theorem trim_legal (f : ι → ℝ) : trim U f ∈ HeightGroup.legal := ⟨f, rfl⟩

end OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

open ShiftedLattice Filter Topology

section

variable {I A B : Type} {a m b n : ℝ}

/-- Finite-budget small presentation. -/
abbrev PP.Small (p : PP A) (a m : ℝ) : Prop := p.gen.Small a m

lemma Gen.Small.pp {g : Gen A} (h : g.Small a m) : g.pp.Small a m :=
  h.rows _ (by exact Equiv.injective _)

namespace PP.Small

variable {p : PP A} {q : PP B}

lemma mono (h : p.Small a m) (hb : a ≤ b) (hn : m ≤ n) : p.Small b n :=
  Gen.Small.mono h hb hn

lemma reindex (h : p.Small a m) (e : A ≃ B) : (p.reindex e).Small a m :=
  h.rows _ (by exact Equiv.injective _)

lemma push [Fintype A] (h : p.Small a m) (M : Matrix B A ℂ) (hs : Surj M) :
    (p.push M hs).Small a m :=
  Gen.Small.push h _ (Surj.one.blocks hs)

lemma fiber [Fintype A] {p : PP (A ⊕ B)} (h : p.Small a m) : p.fiber.Small a m :=
  h.rows _ (by exact Equiv.injective _)

lemma pull [Fintype A] [Fintype B] (h : q.Small a m) (M : Matrix B A ℂ) (hi : Inj M) :
    (q.pull M hi).Small a m :=
  (h.push _ _).fiber

lemma sigma [Fintype I] [Nonempty I] {T : I → Type} {qs : ∀ i, PP (T i)} {ms : I → ℝ}
    (h : ∀ i, (qs i).Small a (ms i)) {r : ℝ} (hr : ∀ i, (qs i).portLayout.rad ≤ r) :
    (PP.sigma qs).Small (a + 4 * r * Real.log (Fintype.card I)) (∑ i, ms i) :=
  (Gen.Small.sigma h r hr).rows _ (by exact Equiv.injective _)

lemma sum (h : p.Small a m) (k : q.Small b n) :
    (p.sum q).Small (max a b + 4 * max p.portLayout.rad q.portLayout.rad * Real.log 2) (m + n) := by
  have t : ∀ i : Bool, (sides p q i).Small (max a b) (bif i then n else m)
    | false => h.mono (le_max_left ..) le_rfl
    | true => k.mono (le_max_right ..) le_rfl
  have hr : ∀ i : Bool, (sides p q i).portLayout.rad ≤ max p.portLayout.rad q.portLayout.rad
    | false => le_max_left ..
    | true => le_max_right ..
  apply reindex
  simpa [add_comm] using sigma t hr

lemma prod [Fintype A] [Fintype B] (h : p.Small a m) (k : q.Small b n) :
    (p.prod q).Small (a + b) (m * n) :=
  (Gen.Small.prod h k).rows _ (by exact Equiv.injective _)

end PP.Small

end

variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y : Frame ι}

namespace Rep

variable {p : Rep W d X} {q : Rep W d Y}

/-- Small witness with mildly growing budgets. -/
def Small (p : Rep W d X) : Prop :=
  ∃ a m : ι → ℝ,
    W.Mild (fun i => a i / W.eps i) ∧
    W.Mild (fun i => m i / d i) ∧
    ∀ᶠ i in W.U, (p.pp i).Small (a i) (m i)

namespace Small

lemma witnesses (h : p.Small) :
    ∃ a m : ι → ℝ,
      W.Mild (fun i => a i / W.eps i) ∧
      W.Mild (fun i => m i / d i) ∧
      (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ m i) ∧
      ∀ᶠ i in W.U, (p.pp i).Small (a i) (m i) := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  refine ⟨fun i => max (a i) 0, fun i => max (m i) 0, ?_, ?_,
    fun _ => le_max_right .., fun _ => le_max_right ..,
    h.mono fun _ hi => hi.mono (le_max_left ..) (le_max_left ..)⟩
  · simpa [← max_div_div_right (W.eps_pos _).le] using ha.max (W.mild_const 0)
  · simpa [← max_div_div_right (d.pos _).le] using hm.max (W.mild_const 0)

lemma ofGen {g : ∀ i, Gen (X i)} {a m : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (h : ∀ᶠ i in W.U, (g i).Small (a i) (m i)) {hs hr} :
    (Rep.ofGen (W := W) (d := d) X g hs hr).Small :=
  ⟨a,m,ha,hm,h.mono fun _ hi => hi.pp⟩

lemma rescale (h : p.Small) (s : W.Fits d e) : (p.rescale s).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm.rescale s,h⟩

lemma reindex (h : p.Small) (Y : Frame ι) (s : ∀ i, X i ≃ Y i) : (p.reindex Y s).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun _ hi => hi.reindex _⟩

lemma push (h : p.Small) (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    (p.push Y M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.push _ (hs i)⟩

lemma pull (h : q.Small) (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    (q.pull X M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.pull _ (hs i)⟩

lemma shift (h : p.Small) (s : ℝ) : (p.shift s).Small := h.push _ _ _

lemma sum (h : p.Small) (k : q.Small) : (p.sum q).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  obtain ⟨b,n,hb,hn,k⟩ := k
  refine ⟨_,_,?_,?_,(h.and k).mono fun _ hi => hi.1.sum hi.2⟩
  · refine ((ha.max hb).add ((p.rad.max q.rad).const_mul
      (show 0 ≤ 4 * Real.log 2 by positivity))).of_le fun i => le_of_eq ?_
    simp only [max_div_div_right (W.eps_pos i).le]
    ring
  · simpa only [add_div] using hm.add hn

lemma merge (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.merge q M).Small :=
  (h.sum k).push _ _ _

lemma guardAlong (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.guardAlong q M).Small :=
  (h.sum k).pull _ _ _

lemma prod {q : Rep W e Y} (h : p.Small) (k : q.Small) : (p.prod q).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  obtain ⟨b,n,hb,hn,_,hn',k⟩ := k.witnesses
  refine ⟨_,_,?_,?_,(h.and k).mono fun _ hi => hi.1.prod hi.2⟩
  · simpa only [add_div] using ha.add hb
  · simpa [div_mul_div_comm] using hm.mul hn (fun i => div_nonneg (hn' i) (e.pos i).le)

end Small

lemma small_wire (W : Env ι) (R : Reg ι) (y : ι → ℝ) h :
    (wire W R y h).Small :=
  .ofGen (by simpa using W.mild_const 0) (wire W R y h).dim
    (.of_forall fun _ => .wire ..)

lemma small_origin (W : Env ι) (R : Reg ι) : (origin W R).Small := small_wire ..

end Rep

/-- Has a small representative. -/
def Lat.Small (x : Lat W d X) : Prop :=
  ∃ p : Rep W d X, p.Small ∧ p.lat = x

lemma Rep.Small.lat {p : Rep W d X} (h : p.Small) : p.lat.Small := ⟨_,h,rfl⟩

lemma small_origin (W : Env ι) (R : Reg ι) : (origin W R).Small := (Rep.small_origin ..).lat

variable [Sound]

namespace Lat.Small

variable {x x' : Lat W d X} {y : Lat W d Y}

lemma rescale (h : x.Small) (s : W.Fits d e) : (x.rescale s).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.rescale s,Rep.rescale_lat ..⟩

lemma push (h : x.Small) (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    (x.push Y M hs).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.push _ _ hs,Rep.push_lat ..⟩

lemma pull (h : y.Small) (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    (y.pull X M hs).Small := by
  obtain ⟨p,h,rfl⟩ := h
  exact ⟨_,h.pull _ _ hs,Rep.pull_lat ..⟩

lemma shift (h : x.Small) (s : ℝ) : (shift x s).Small := h.push ..

lemma sum (h : x.Small) (k : y.Small) : (x.sum y).Small := by
  obtain ⟨p,h,rfl⟩ := h
  obtain ⟨q,k,rfl⟩ := k
  exact ⟨_,h.sum k,Rep.sum_lat ..⟩

lemma merge (h : x.Small) (k : y.Small) (M : Mats Y X) : (x.merge y M).Small :=
  (h.sum k).push ..

lemma guardAlong (h : x.Small) (k : y.Small) (M : Mats Y X) : (x.guardAlong y M).Small :=
  (h.sum k).pull ..

lemma sup (h : x.Small) (k : x'.Small) : (x ⊔ x').Small := h.merge k 1

lemma inf (h : x.Small) (k : x'.Small) : (x ⊓ x').Small := h.guardAlong k 1

end Lat.Small

lemma Lat.vol_legal (x : Lat W d X) : vol x ∈ HeightGroup.legal := trim_legal ..

instance (W : Env ι) (R : Reg ι) : IsOrigin (origin W R) where
  vol_mem := Lat.vol_legal
  vol_origin := vol_origin ..
  vol_shift_origin s := by rw [Floor.vol_shift, vol_origin, zero_add, liftH_ht]

/-- Origin component. -/
abbrev Space (W : Env ι) (R : Reg ι) := Component (origin W R)

/-- Small part of the origin component. -/
structure Cell (W : Env ι) (R : ThermalReg W.thermalScale) where
  point : Space W R
  small : point.val.Small

def spaceO (W : Env ι) (R : Reg ι) : Space W R := .origin _

@[simp] lemma val_spaceO (W : Env ι) (R : Reg ι) : (spaceO W R).val = origin W R := rfl

@[simp] lemma vol_spaceO (W : Env ι) (R : Reg ι) : vol (spaceO W R) = 0 :=
  Component.vol_origin

def cellO (W : Env ι) (R : ThermalReg W.thermalScale) : Cell W R := ⟨spaceO W R, small_origin ..⟩

namespace Cell

variable {R : ThermalReg W.thermalScale}
instance : Inhabited (Cell W R) := ⟨cellO W R⟩

/-- As lattice. -/
abbrev val (x : Cell W R) : Floor W R := x.point.val

lemma same (x : Cell W R) : Same (origin W R) x.val := x.point.same

lemma point_injective : Function.Injective (point (W := W) (R := R)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl
  rfl

lemma val_injective : Function.Injective (val (W := W) (R := R)) :=
  Component.val_injective.comp point_injective

lemma ext {x y : Cell W R} (h : x.val = y.val) : x = y := val_injective h

instance : Lattice (Cell W R) := by
  letI : LE (Cell W R) := ⟨fun x y => x.point ≤ y.point⟩
  letI : LT (Cell W R) := ⟨fun x y => x.point < y.point⟩
  letI : Max (Cell W R) :=
    ⟨fun x y => ⟨x.point ⊔ y.point, x.small.sup y.small⟩⟩
  letI : Min (Cell W R) :=
    ⟨fun x y => ⟨x.point ⊓ y.point, x.small.inf y.small⟩⟩
  exact point_injective.lattice point Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : Book (Cell W R) where
  vol x := vol x.point
  vol_strictMono _ _ h := vol_strictMono h
  vol_sup_add_vol_inf x y := vol_sup_add_vol_inf x.point y.point
  shift x s := ⟨shift x.point s, x.small.shift s⟩
  shift_zero _ := point_injective (shift_zero _)
  shift_shift _ _ _ := point_injective (shift_shift ..)
  shift_mono_left s x y h := shift_mono_left s (show x.point ≤ y.point from h)
  shift_mono_right x _ _ h := shift_mono_right x.point h
  vol_shift_sub x y s := vol_shift_sub x.point y.point s
  vol_shift x s := vol_shift x.point s

instance : MetricSpace (Cell W R) := MetricSpace.induced point point_injective inferInstance

instance : Priced (Cell W R) where
  integrable_call x y := integrable_call x.point y.point
  dist_sq x y := Priced.dist_sq x.point y.point

instance : TopologicalLattice (Cell W R) := topologicalLattice

lemma isometry_point : Isometry (point (W := W) (R := R)) := fun _ _ => rfl

lemma continuous_point : Continuous (point (W := W) (R := R)) :=
  isometry_point.continuous

variable (x y : Cell W R) (s : ℝ)

lemma dist_point : dist x.point y.point = dist x y := rfl

lemma vol_point : vol x.point = vol x := rfl
lemma gap_point : gap x.point y.point = gap x y := rfl
lemma call_point : call x.point y.point s = call x y s := rfl
lemma tail_point : tail x.point y.point s = tail x y s := rfl

lemma liftH_vol : liftH (vol x) = vol x.val := x.point.liftH_vol
lemma liftH_gap : liftH (gap x y) = gap x.val y.val := x.point.liftH_gap y.point
lemma liftH_call : liftH (call x y s) = call x.val y.val s := x.point.liftH_call y.point s

@[simp] lemma point_sup : (x ⊔ y).point = x.point ⊔ y.point := rfl
@[simp] lemma point_inf : (x ⊓ y).point = x.point ⊓ y.point := rfl
@[simp] lemma point_shift : (shift x s).point = shift x.point s := rfl
lemma point_le : x.point ≤ y.point ↔ x ≤ y := Iff.rfl

@[simp] lemma val_sup : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_inf : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_shift : (shift x s).val = shift x.val s := rfl
lemma val_le : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp] lemma val_mk (x : Space W R) h : (Cell.mk (R := R) x h).val = x.val := rfl

end Cell

@[simp] lemma point_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).point = spaceO W R := rfl

@[simp] lemma val_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).val = origin W R := rfl

@[simp] lemma vol_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    vol (cellO W R) = 0 := vol_spaceO W R

variable {R₀ : Reg ι}
instance : TopologicalLattice (Space W R₀) := topologicalLattice

/-! ### Slow diagonal extraction -/

section
omit [Sound]

namespace Pace

/-- Property holds for sufficiently slowly growing diagonals.
The definition records a sufficient countable list of largeness conditions. -/
def Slow (P : Pace ι) (D : (ι → ℕ) → Prop) : Prop :=
  ∃ H : ℕ → ι → Prop, (∀ n, ∀ᶠ i in P.U, H n i) ∧ ∀ j : ι → ℕ, Tendsto j P.U atTop →
    (∀ᶠ i in P.U, H (j i) i) → D j

variable {P : Pace ι} {D E : (ι → ℕ) → Prop}

lemma Slow.mono (h : P.Slow D) (f : ∀ j, D j → E j) : P.Slow E := by
  obtain ⟨H,h,k⟩ := h
  exact ⟨H,h,fun j hj hd => f j (k j hj hd)⟩

lemma Slow.and (h : P.Slow D) (k : P.Slow E) : P.Slow (fun j => D j ∧ E j) := by
  obtain ⟨H,h,f⟩ := h
  obtain ⟨G,k,g⟩ := k
  exact ⟨fun n i => H n i ∧ G n i, fun n => (h n).and (k n),
    fun j hj hd => ⟨f j hj (eventually_and.mp hd).1,g j hj (eventually_and.mp hd).2⟩⟩

lemma slow_eventually {H : ℕ → ι → Prop} (h : ∀ n, ∀ᶠ i in P.U, H n i) :
    P.Slow (fun j => ∀ᶠ i in P.U, H (j i) i) :=
  ⟨_, h, fun _ _ hd => hd⟩

lemma slow_all_nat {D : ℕ → (ι → ℕ) → Prop} (h : ∀ n, P.Slow (D n)) :
    P.Slow (fun j => ∀ n, D n j) := by
  choose H h k using h
  refine ⟨fun m i => ∀ n ∈ Finset.Iic m, H n m i,
    fun m => (Finset.eventually_all _).mpr fun n _ => h n m,
    fun j hj hd n => k n j hj ?_⟩
  filter_upwards [hd, hj.eventually (eventually_ge_atTop n)] with i hi hn using
    hi _ (Finset.mem_Iic.mpr hn)

lemma slow_eventually_tail {H : ℕ → ι → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ i in P.U, H n i) :
    P.Slow (fun j => ∀ᶠ i in P.U, H (j i) i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 h
  refine ⟨fun m i => H (max m n) i, fun m => hn _ (le_max_right ..), fun j hj hd => ?_⟩
  filter_upwards [hd, hj.eventually (eventually_ge_atTop n)] with i hi hn
  rwa [max_eq_left hn] at hi

lemma slow_mild {f : ℕ → ι → ℝ} (h : ∀ n, P.Mild (f n)) :
    P.Slow (fun j => P.Mild (fun i => f (j i) i)) := by
  simp only [mild_iff_countable] at h ⊢
  exact slow_all_nat fun n => slow_eventually fun m => h m n

private lemma trim_le_countable {u : Ultrafilter ι} {f g : ι → ℝ} :
    trim u f ≤ trim u g ↔ ∀ n : ℕ, ∀ᶠ i in u, f i < g i + 1 / ((n : ℝ) + 1) := by
  rw [trim_le_iff]
  refine ⟨fun h n => h _ (by positivity), fun h c hc => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hc
  exact (h n).mono fun _ hi => hi.trans (by gcongr)

lemma slow_trim_le {f g : ℕ → ι → ℝ}
    (h : ∀ᶠ n in atTop, trim P.U (f n) ≤ trim P.U (g n)) :
    P.Slow (fun j => trim P.U (fun i => f (j i) i) ≤ trim P.U (fun i => g (j i) i)) := by
  simp only [trim_le_countable] at h ⊢
  exact slow_all_nat fun n => slow_eventually_tail (h.mono fun _ hm => hm n)

lemma slow_liftH {f : ℕ → ι → ℝ} {r : ℝ} (h : ∀ᶠ n in atTop, trim P.U (f n) ≤ liftH r) :
    P.Slow (fun j => trim P.U (fun i => f (j i) i) ≤ liftH r) := by
  simp only [liftH_ht, ← trim_const] at h ⊢
  exact slow_trim_le h

lemma Slow.exists (h : P.Slow D) : ∃ j, Tendsto j P.U atTop ∧ D j := by
  have he : Tendsto P.eps P.U (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨P.eps_zero,.of_forall fun i => P.eps_pos i⟩
  have : CAT.UL.Free P.U :=
    ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp he)⟩
  obtain ⟨H,h,k⟩ := h
  obtain ⟨j,hj,hd⟩ := CAT.UL.diagonal h
  exact ⟨j,hj,k j hj hd⟩

end Pace

open Pace

lemma Rep.slow (p : ℕ → Rep W d X) :
    W.Slow (fun j => ∃ q : Rep W d X, ∀ i, q.pp i = (p (j i)).pp i) :=
  ((slow_mild (fun n => (p n).size)).and (slow_mild (fun n => (p n).rad))).mono
    fun _ h => ⟨⟨_,h.1,h.2⟩,fun _ => rfl⟩

lemma Rep.slow_small {p : ℕ → Rep W d X} (h : ∀ n, (p n).Small) :
    W.Slow (fun j => ∃ q : Rep W d X, (∀ i, q.pp i = (p (j i)).pp i) ∧ q.Small) := by
  choose a m ha hm h using h
  apply ((slow p).and ((slow_mild ha).and ((slow_mild hm).and (slow_eventually h)))).mono
  rintro j ⟨⟨q,rfl'⟩,ha,hm,h⟩
  refine ⟨q,rfl', fun i => a (j i) i, fun i => m (j i) i, ha, hm,
    h.mono (fun i hi => ?_)⟩
  rwa [rfl']

end

/-! ### Closure and completeness -/

/-- Finite precursor of a gap (total, not normalized). -/
def PP.jointGain {A : Type} [Fintype A] [DecidableEq A] (p q : PP A) (b : VolumeData) : ℝ :=
  (p.merge q 1).total b - q.total b

lemma Rep.gap_lat (p q : Rep W d X) :
    gap p.lat q.lat = trim W.U (fun i => (p.pp i).jointGain (q.pp i) (W.bell i) / d i) := by
  rw [gap, ← Lat.merge_one, ← merge_lat, vol_lat, vol_lat, vol, vol, ← trim_sub]
  simp [PP.jointGain, sub_div]

lemma Rep.closeable (F : Rep W d X → Prop)
    (hs : ∀ p : ℕ → Rep W d X, (∀ n, F (p n)) →
      W.Slow (fun j => ∃ q : Rep W d X, (∀ i, q.pp i = (p (j i)).pp i) ∧ F q)) :
    Closeable (fun x => ∃ p, F p ∧ p.lat = x) := by
  intro x r h
  choose z hz using fun n => (x n).exists_rep
  have h' (n : ℕ) : ∃ p, F p ∧ ∀ m ≤ n,
      gap (z m).lat p.lat ≤ liftH (r m) ∧ gap p.lat (z m).lat ≤ liftH (r m) := by
    obtain ⟨_,⟨p,hp,rfl⟩,hy⟩ := h n
    exact ⟨p,hp,by simpa only [hz]⟩
  choose p hp hg using h'
  simp only [gap_lat] at hg
  have hd := Pace.slow_all_nat (P := W.toPace) fun m =>
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).1)).and
    (Pace.slow_liftH ((eventually_ge_atTop m).mono fun n hn => (hg n m hn).2))
  obtain ⟨j,_,⟨q,hq,hF⟩,hd⟩ := ((hs p hp).and hd).exists
  refine ⟨q.lat,⟨q,hF,rfl⟩,fun m => ?_⟩
  simpa only [← hz, gap_lat, hq] using hd m

lemma Lat.closeable_small : Closeable (Lat.Small (W := W) (d := d) (X := X)) :=
  Rep.closeable _ fun _ h => Rep.slow_small h

lemma Lat.closeable : Closeable (fun _ : Lat W d X => True) := by
  have e : (fun x : Lat W d X => ∃ p : Rep W d X, True ∧ p.lat = x) = (fun _ => True) := by
    ext x
    simp [exists_rep]
  rw [← e]
  exact Rep.closeable _ fun p _ => by simpa only [and_true] using Rep.slow p

instance : CompleteSpace (Space W R₀) := Component.completeSpace Lat.closeable

lemma isClosed_small : IsClosed {x : Space W R₀ | x.val.Small} :=
  (Component.complete_on Lat.closeable_small).isClosed

variable {R : ThermalReg W.thermalScale}
instance : CompleteSpace (Cell W R) := by
  apply Cell.isometry_point.isUniformInducing.completeSpace
  have e : Set.range (Cell.point (W := W) (R := R)) = {x | x.val.Small} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.small
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
  rw [e]
  exact Component.complete_on Lat.closeable_small

end OAI.NumberTheory.Transcendence.Schanuel.Presentation

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeApprox
section

/-!
# Volume-accurate pairs

The tensor-product volume Law; and its application to arrows.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

/-- A frame has bounded dimension at the scale. -/
def DimFits {ι : Type} (W : Env ι) (d : Bulk ι) (X : Frame ι) : Prop :=
  ∃ x, Tendsto (fun i => X.dim i / d i) W.U (𝓝 x)

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

lemma DimFits.reg (W : Env ι) (R : Reg ι) : DimFits W R.bulk R :=
  W.fits_refl R.bulk

namespace Rep

def density (p : Rep W d X) (i : ι) : ℝ :=
  (p.pp i).total (W.bell i) / d i

/-- The intensive volume with an extra factor: relative dimension
of a different frame at its scale. -/
def cross (p : Rep W d X) (e : Bulk ι) (Y : Frame ι) : RealGerm W.U :=
  trim W.U (fun i => (Y.dim i / e i) * p.density i)

lemma cross_reg (p : Rep W d X) (R : Reg ι) : p.cross R.bulk R = p.vol := by
  simp [cross, div_self (R.dim_pos _).ne']
  rfl

/-- A pair whose tensor-product volume equals the expected one. -/
def Accurate (p : Rep W d X) (q : Rep W e Y) : Prop :=
  (p.prod q).vol = p.cross e Y + q.cross d X

lemma cross_congr {p p' : Rep W d X} (hy : DimFits W e Y) (h : p.vol = p'.vol) :
    p.cross e Y = p'.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U p.density = trim W.U p'.density := h
  rw [trim_eq_iff] at h
  rw [cross, cross, trim_eq_iff]
  simpa only [mul_sub, mul_zero] using ha.mul h

lemma cross_defect [Sound] (p : Rep W d X) (r : Rep W d Z)
    (hy : DimFits W e Y) (M : Mats Z X) :
    (p.merge r M).cross e Y + (p.guardAlong r M).cross e Y =
      p.cross e Y + r.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U (p.merge r M).density + trim W.U (p.guardAlong r M).density =
      trim W.U p.density + trim W.U r.density :=
    Sound.valid.defect ..
  rw [← trim_add, ← trim_add, trim_eq_iff] at h
  unfold cross
  rw [← trim_add, ← trim_add, trim_eq_iff]
  simpa only [mul_sub, mul_add, mul_zero] using ha.mul h

lemma defect_vol (p : Rep W d X) (q : Rep W e Y) :
    trim W.U (fun i => TensorBound.defect (W.bell i) (p.pp i) (q.pp i) / (d i * e i)) =
    (p.prod q).vol - (p.cross e Y + q.cross d X) := by
  rw [vol, cross, cross, ← trim_add, ← trim_sub]
  apply congrArg (trim _)
  ext i
  simp only [prod_pp, Bulk.mul_apply, density, TensorBound.defect]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (e i), sub_div, sub_div,
    sub_add_eq_sub_sub]
  rfl

private lemma trim_nonpos_aux {p d' e' k : ι → ℝ} {C : ℝ}
    (hd : W.Mild (fun i => d' i / d i))
    (he : W.Mild (fun i => e' i / e i))
    (hk : W.Mild (fun i => k i / W.eps i)) (hc : 0 ≤ C)
    (h : ∀ᶠ i in W.U, 0 ≤ d' i ∧ 0 ≤ e' i ∧
      p i ≤ C * k i * d' i * e' i / (d i * e i)) :
    trim W.U p ≤ 0 := by
  have hd₁ := hd.max (W.mild_const 0)
  have he₁ := he.max (W.mild_const 0)
  have hk₁ := hk.const_mul hc
  have t := (((hk₁.mul hd₁ (fun _ => le_max_right ..)).mul he₁
    (fun _ => le_max_right ..)).max (W.mild_const 0)).tendsto (fun _ => le_max_right ..)
  rw [← trim_zero t]
  apply trim_mono
  filter_upwards [h] with i hi
  rw [max_eq_left (div_nonneg hi.1 (d.pos i).le), max_eq_left (div_nonneg hi.2.1 (e.pos i).le)]
  refine hi.2.2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (W.eps_pos i).le)
  apply le_of_eq
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (W.eps i) C,
    mul_div_cancel₀ _ (W.eps_pos i).ne']
  ring

private lemma pair_mild (p : Rep W d X) (q : Rep W e Y) :
    W.Mild (fun i => ((W.bell i).t + (p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simp only [add_div]
  exact Pace.Mild.add (Pace.Mild.add ((W.mild_const 1).of_le
    (fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i))) p.rad) q.rad

variable [HasInterchange]

lemma le_vol_prod (p : Rep W d X) (q : Rep W e Y) :
    p.cross e Y + q.cross d X ≤ (p.prod q).vol := by
  rw [← sub_nonneg, ← defect_vol, ← neg_nonpos, ← trim_neg]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  refine trim_nonpos_aux p.size q.size (pair_mild p q) h.nonneg (.of_forall fun i =>
    ⟨(p.pp i).size_nonneg, (q.pp i).size_nonneg, ?_⟩)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (h.lower ..) (mul_pos (d.pos i) (e.pos i)).le

lemma accurate_small (p : Rep W d X) (q : Rep W e Y)
    {a b m n : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (hp : ∀ᶠ i in W.U, (p.pp i).gen.Small (a i) (m i))
    (hb : W.Mild (fun i => b i / W.eps i)) (hn : W.Mild (fun i => n i / e i))
    (hq : ∀ᶠ i in W.U, (q.pp i).gen.Small (b i) (n i)) : p.Accurate q := by

  refine le_antisymm ?_ (le_vol_prod p q)
  rw [← sub_nonpos, ← defect_vol]
  obtain ⟨C,h⟩ := HasInterchange.bounds
  have hk := ((pair_mild p q).add ha).add hb
  simp only [← add_div] at hk
  refine trim_nonpos_aux hm hn hk h.nonneg ?_
  filter_upwards [hp,hq] with i s t
  exact ⟨s.size_nonneg,t.size_nonneg,div_le_div_of_nonneg_right
    (h.upper _ _ _ s t) (mul_pos (d.pos i) (e.pos i)).le⟩

lemma accurate_gen_left (g : ∀ i, Gen (X i)) {hs hr} (q : Rep W e Y) :
    (ofGen (d := d) X g hs hr).Accurate q := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_left]

lemma accurate_gen_right (p : Rep W d X) (g : ∀ i, Gen (Y i)) {hs hr} :
    p.Accurate (ofGen (d := e) Y g hs hr) := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [HasInterchange.exact_right]

variable [Sound]

lemma prod_lat_arrow_left {p : Rep W d X} {q : Rep W e Y} {r : Rep W d Z}
    {M : Mats Z X} (ha : p.Accurate q) (hy : DimFits W e Y)
    (h : p.lat.Arrow r.lat M) :
    (p.prod q).lat.Arrow (r.prod q).lat (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod_left q) ?_)
  · simpa using! h₁.prod_left q
  · exact ha.trans_le ((congrArg (· + _) (cross_congr hy hv).symm).trans_le
      (le_vol_prod ..))

/-- Arrows out of a pair with expected volume tensor to arrows. -/
lemma prod_lat_arrow {p : Rep W d X} {q : Rep W e Y} {r : Rep W d Z} {s : Rep W e T}
    {M : Mats Z X} {N : Mats T Y} (ha : p.Accurate q)
    (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat.Arrow r.lat M) (k : q.lat.Arrow s.lat N) :
    (p.prod q).lat.Arrow (r.prod s).lat (fun i => M i ⊗ₖ N i) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  obtain ⟨u,k₁,k₂,kv⟩ := (lat_arrow.mp k).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod k₂) ?_)
  · simpa using! h₁.prod k₁
  · rw [ha, ← cross_congr hy hv, ← cross_congr hx kv]
    exact le_vol_prod ..

lemma prod_lat_congr {p r : Rep W d X} {q s : Rep W e Y}
    (a : p.Accurate q) (b : r.Accurate s) (hx : DimFits W d X) (hy : DimFits W e Y)
    (h : p.lat = r.lat) (k : q.lat = s.lat) :
    (p.prod q).lat = (r.prod s).lat := by
  apply le_antisymm
  · have h₁ : p.lat.Arrow r.lat 1 := h.le
    have k₁ : q.lat.Arrow s.lat 1 := k.le
    simpa using! prod_lat_arrow a hx hy h₁ k₁
  · have h₁ : r.lat.Arrow p.lat 1 := h.ge
    have k₁ : s.lat.Arrow q.lat 1 := k.ge
    simpa using! prod_lat_arrow b hx hy h₁ k₁

lemma prod_lat_congr_left {p r : Rep W d X} {q : Rep W e Y}
    (a : p.Accurate q) (b : r.Accurate q) (hy : DimFits W e Y)
    (h : p.lat = r.lat) :
    (p.prod q).lat = (r.prod q).lat := by
  apply le_antisymm
  · have h₁ : p.lat.Arrow r.lat 1 := h.le
    simpa using! prod_lat_arrow_left a hy h₁
  · have h₁ : r.lat.Arrow p.lat 1 := h.ge
    simpa using! prod_lat_arrow_left b hy h₁

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reindexing
section

/-!
# Presentation equivalence by layout and output permutations
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace PP

variable {A B C : Type}

/-- Equivalence of solution spaces by permuting ports and outputs. -/
def Track (p : PP A) (q : PP B) (e : A ≃ B) : Prop :=
  ∃ σ : p.portLayout.port ≃ q.portLayout.port,
    p.portLayout.net.Local q.portLayout.net σ ∧
    ∀ v x, p.Sol v x ↔ q.Sol (v ∘ σ.symm) (x ∘ e.symm)

lemma Track.refl (p : PP A) : Track p p (.refl _) :=
  ⟨.refl _, fun _ _ _ => id, fun _ _ => Iff.rfl⟩

lemma Track.trans {p : PP A} {q : PP B} {r : PP C} {e : A ≃ B} {f : B ≃ C}
    (h : Track p q e) (k : Track q r f) : Track p r (e.trans f) := by
  obtain ⟨σ,hσ,hs⟩ := h
  obtain ⟨τ,hτ,ks⟩ := k
  exact ⟨σ.trans τ, hτ.comp hσ, fun v x => (hs v x).trans (ks _ _)⟩

lemma Track.symm {p : PP A} {q : PP B} {e : A ≃ B}
    (h : Track p q e) : Track q p e.symm := by
  obtain ⟨σ,hσ,hs⟩ := h
  exact ⟨σ.symm, hσ.symm, fun v x => by rw [hs]; simp [Function.comp_def]⟩

lemma track_reindex (p : PP A) (e : A ≃ B) : Track p (p.reindex e) e :=
  ⟨.refl _, fun _ _ _ => id, fun _ _ => by simp [sol_reindex, Function.comp_def]⟩

variable [Fintype A] [Fintype B] [Fintype C]

lemma track_swap (p : PP A) (q : PP B) : Track (p.prod q) (q.prod p) (.prodComm A B) :=
  ⟨.prodComm .., fun _ _ _ h => ⟨h.2,h.1⟩, sol_prod_swap p q⟩

lemma track_assoc (p : PP A) (q : PP B) (r : PP C) :
    Track ((p.prod q).prod r) (p.prod (q.prod r)) (.prodAssoc A B C) :=
  ⟨.prodAssoc .., fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩, sol_prod_assoc p q r⟩

lemma track_gens (g : Gen A) (k : Gen B) :
    Track (g.pp.prod k.pp) (g.prod k).pp (.refl _) :=
  ⟨.refl _, fun _ _ _ => id,
    fun v x => (sol_prod_gens g k v x).trans (sol_pp ..).symm⟩

lemma track_unit_right (p : PP A) (y : ℝ) :
    Track (p.prod (wire y Unit)) p (.prodPUnit A) := by
  refine ⟨.prodPUnit _, fun _ _ _ h => h.1, fun v x => ?_⟩
  rw [sol_prod_wire_right]
  exact ⟨fun h => h (), fun h _ => h⟩

lemma track_unit_left (p : PP A) (y : ℝ) :
    Track ((wire y Unit).prod p) p (.punitProd A) :=
  (track_swap _ _).trans (track_unit_right p y)

lemma track_pulse [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B]
    {L : Layout ℝ A} {K : Layout ℝ B}
    (e : A ≃ B) (h : L.Local K e) :
    Track (Gen.pulse L).pp (Gen.pulse K).pp e := by
  refine ⟨e,h,fun v x => ?_⟩
  rw [sol_pp, sol_pp]
  change (1 : Matrix A A ℂ) *ᵥ v = x ↔
    (1 : Matrix B B ℂ) *ᵥ (v ∘ e.symm) = x ∘ e.symm
  rw [one_mulVec, one_mulVec]
  exact (e.symm.surjective.injective_comp_right).eq_iff.symm

lemma track_wires [Nonempty A] [Nonempty B] (y : ℝ) :
    Track ((wire y A).prod (wire y B)) (wire y (A × B)) (.refl _) := by
  unfold wire
  rw [Gen.wire_pulse, Gen.wire_pulse, Gen.wire_pulse]
  suffices Track ((Gen.pulse (.atom y A)).prod (Gen.pulse (.atom y B))).pp
      (Gen.pulse (.atom y (A × B))).pp (.refl _) from (track_gens ..).trans this
  rw [Gen.pulse_prod]
  exact track_pulse _ (fun _ _ _ h hy => Prod.ext (h.1 hy) (h.2 hy))

end PP

namespace Rep

variable {ι : Type} {W : Env ι} {d : Bulk ι} {X Y : Frame ι}

lemma lit_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i)) :
    p.Lit q (fun i => (e i).pmat ℂ) := by
  choose σ hl ht using h
  refine lit_of_solution σ hl ?_
  intro i v x hx
  rw [Equiv.pmat_mulVec]
  exact (ht i v x).mp hx

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Subquotient
section

/-!
# Tensoring preserves subquotients

On volume-accurate pairs, tensoring preserves pulls and pushes (hence
merging too). More precisely, see hypotheses below. We work in the
left slot; symmetry follows from `lit_swap`.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma prod_pull (p : Rep W d Z) (q : Rep W e Y)
    (X : Frame ι) (M : Mats Z X) (h : ∀ i, Inj (M i))
    (k : ∀ i, Inj (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ))) :
    ((p.pull X M h).prod q).lat =
    (p.prod q).lat.pull (X.prod Y) _ k := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨r,rfl⟩ := x.exists_rep
  constructor
  · intro h
    rw [Lat.le_pull]
    exact (((p.pull_lit ..).prod_left q).lat_arrow).pre h
  · rw [Lat.le_pull, lat_arrow]
    intro h
    obtain ⟨s,sr,h,v⟩ := h.shrink
    refine lat_le.mpr (Arrow.of_shrink sr ?_ v.ge)
    rw [lit_pull_prod]
    simpa

lemma prod_guard (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (M : Mats Z X) :
    ((p.guardAlong s M).prod q).lat =
    (p.prod q).lat.guardAlong (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  rw [← guardAlong_lat]
  have e (u : Rep W (d*e) (X.prod Y)) :
      u.Lit ((p.guardAlong s M).prod q) 1 ↔
      u.Lit ((p.prod q).guardAlong (s.prod q) (fun i => M i ⊗ₖ 1)) 1 := by
    rw [lit_guard_prod, lit_guardAlong]
  exact le_antisymm ((e _).mp (lit_one _)).lat_le ((e _).mpr (lit_one _)).lat_le

lemma prod_merge (p : Rep W d X) (s : Rep W d Z) (q : Rep W e Y)
    (hy : DimFits W e Y) (M : Mats Z X)
    (a : p.Accurate q) (b : s.Accurate q)
    (g : (p.guardAlong s M).Accurate q) (m : (p.merge s M).Accurate q) :
    ((p.merge s M).prod q).lat =
    (p.prod q).lat.merge (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  symm
  apply ShiftedLattice.eq_of_le_of_vol
  · rw [Lat.merge_le]
    refine ⟨((lit_merge_left ..).prod_left q).lat_arrow, ?_⟩
    simpa using! ((lit_merge_right p s M).prod_left q).lat_arrow

  · rw [eq_sub_of_add_eq (Lat.defect ..), ← prod_guard]
    rw [le_sub_iff_add_le, vol_lat, vol_lat, vol_lat, vol_lat,
      m, g, a, b, add_add_add_comm, cross_defect p s hy, add_comm (q.cross d Z), add_add_add_comm]

end Rep

lemma Lat.push_via_merge (x : Lat W d X) (Z : Frame ι)
    (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i))
    (h : ∀ i, M i * N i = 1) :
    x.push Z M hm = x.merge (x.pull Z N hn) M := by
  apply eq_of_forall_ge_iff
  intro y
  rw [push_le, merge_le, iff_self_and]
  intro a
  simpa only [h] using! a.comp (x.pull_arrow Z N hn)

omit [Sound] in
lemma split_surj (M : Mats Z X) (h : ∀ i, Surj (M i)) :
    ∃ N : Mats X Z, (∀ i, Inj (N i)) ∧ ∀ i, M i * N i = 1 := by
  choose v hv using fun i j => h i (Pi.single j 1)
  let N : Mats X Z := fun i => .of (fun x z => v i z x)
  have e i : M i * N i = 1 := by
    ext z j
    refine (congrFun (hv i j) z).trans ?_
    simp [Matrix.one_apply, Pi.single_apply]
  refine ⟨N, ?_,e⟩
  intro i a b hab
  replace hab := congrArg (M i *ᵥ ·) hab
  simpa [mulVec_mulVec,e] using hab

namespace Rep

lemma prod_push_aux (p : Rep W d X) (q : Rep W e Y) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i)) (h : ∀ i, M i * N i = 1)
    (a : p.Accurate q)
    (b : (p.pull Z N hn).Accurate q)
    (g : (p.guardAlong (p.pull Z N hn) M).Accurate q)
    (m : (p.merge (p.pull Z N hn) M).Accurate q) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  have hi i : Inj (N i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) :=
    (hn i).kron (fun _ _ => by rw [one_mulVec, one_mulVec]; exact id)
  rw [Lat.push_via_merge _ _ _ _ _ hi (by intro i; simp [← mul_kronecker_mul, h]),
    ← prod_pull (h := hn), ← prod_merge _ _ _ hy _ a b g m]
  have l₁ : (p.push Z M hm).Lit (p.merge (p.pull Z N hn) M) 1 := by
    rw [push_lit]
    simpa using lit_merge_left p (p.pull Z N hn) M
  have l₂ : (p.merge (p.pull Z N hn) M).Lit (p.push Z M hm) 1 := by
    rw [merge_lit]
    exact ⟨by simpa using lit_push p Z M hm,
      by simpa [h] using! (lit_push p Z M hm).comp (pull_lit p Z N hn)⟩

  apply le_antisymm
  · simpa using! (l₁.prod_left q).lat_arrow
  · simpa using! (l₂.prod_left q).lat_arrow

lemma prod_shift (p : Rep W d X) (q : Rep W e Y) (c : ℝ) :
    ((p.shift c).prod q).lat = ShiftedLattice.shift (p.prod q).lat c := by
  rw [Lat.shift_eq]
  let I : Mats (X.prod Y) (X.prod Y) := fun i => dilation (W.t i) (-c) _
  have fwd : p.Lit (p.shift c) (fun i => dilation (W.t i) c _) := p.lit_push ..
  have bwd : (p.shift c).Lit p (fun i => dilation (W.t i) (-c) _) := by
    rw [shift, push_lit]
    simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p
  have e a i :
      dilation (W.t i) a (X i) ⊗ₖ (1 : Matrix (Y i) _ ℂ) =
      dilation (W.t i) a ((X.prod Y) i) := by
    simp [dilation, smul_kronecker]
  refine le_antisymm ?_ (Lat.push_le.mpr ?_)
  · have b : ((p.shift c).prod q).lat.Arrow (p.prod q).lat I := by
      simpa only [e] using (bwd.prod_left q).lat_arrow
    simpa only [I, dilation_comp, neg_add_cancel, dilation_zero] using!
      ((p.prod q).lat.arrow_push _ _ (fun i => Surj.dilation (W.t i) c _)).comp b
  · simpa only [e] using (fwd.prod_left q).lat_arrow

lemma push_track {p : Rep W d X} {q : Rep W d Y} {e : ∀ i, X i ≃ Y i}
    (h : ∀ i, (p.pp i).Track (q.pp i) (e i))
    (s : ∀ i, Surj ((e i).pmat ℂ)) :
    p.lat.push Y _ s = q.lat := by
  refine le_antisymm (Lat.push_le.mpr (lit_track h).lat_arrow) ?_
  simpa using! (p.lat.arrow_push Y _ s).comp (lit_track (fun i => (h i).symm)).lat_arrow

lemma eq_track {p q : Rep W d X}
    (h : ∀ i, (p.pp i).Track (q.pp i) (.refl _)) : p.lat = q.lat := by
  apply le_antisymm
  · simpa using! (lit_track h).lat_arrow
  · simpa using! (lit_track (fun i => (h i).symm)).lat_arrow

/-- At register scales, convenience spelling `prodR` (with
`(R.prod S).bulk` instead of `R.bulk * S.bulk`). -/
abbrev prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    Rep W (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (R.bulk_prod S).symm)

lemma prodR_congr [HasInterchange]
    {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (a : p.Accurate q) (b : p'.Accurate q')
    (h : p.lat = p'.lat) (k : q.lat = q'.lat) :
    (p.prodR q).lat = (p'.prodR q').lat := by
  simp only [prodR, rescale_lat]
  rw [prod_lat_congr a b (.reg ..) (.reg ..) h k]

lemma Accurate.vol_prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) :
    ShiftedLattice.vol (p.prodR q).lat = ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat := by
  rw [vol_lat, vol_lat, vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      ((p.prod q).rescale (Pace.fits_of_eq h)).vol = p.vol + q.vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact a.trans (by rw [cross_reg, cross_reg])

lemma prodR_inf (p p' : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ((p.guardAlong p' 1).prodR q).lat = (p.prodR q).lat ⊓ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.guardAlong p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊓ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_guard p p' q 1

lemma prodR_shift (p : Rep W R.bulk R) (q : Rep W S.bulk S) (c : ℝ) :
    ((p.shift c).prodR q).lat = ShiftedLattice.shift (p.prodR q).lat c := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.shift c).prod q).rescale r).lat = ShiftedLattice.shift ((p.prod q).rescale r).lat c from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact prod_shift p q c

lemma prodR_sup (p p' : Rep W R.bulk R) (q : Rep W S.bulk S)
    (a : p.Accurate q) (b : p'.Accurate q)
    (g : (p.guardAlong p' 1).Accurate q) (m : (p.merge p' 1).Accurate q) :
    ((p.merge p' 1).prodR q).lat = (p.prodR q).lat ⊔ (p'.prodR q).lat := by
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      let r := Pace.fits_of_eq (P := W.toPace) h
      (((p.merge p' 1).prod q).rescale r).lat =
        ((p.prod q).rescale r).lat ⊔ ((p'.prod q).rescale r).lat from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa using! prod_merge p p' q (.reg ..) 1 a b g m

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorEstimate
section

/-!
# Shifted lattice bound for tensors

A common sub-presentation, so even a **one-sided** volume
bound on the product suffices to control gaps. Calls between tensors
are bounded by the sum of calls. These bounds are enough for metric
component membership, before knowing isometry with one input fixed.
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} {W : Env ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [Sound]

namespace Rep

lemma lit_prodR {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}
    (h : p.Lit p' 1) (k : q.Lit q' 1) :
    (p.prodR q).Lit (p'.prodR q') 1 := by
  change (p.prod q).Lit (p'.prod q') 1
  simpa using! h.prod k

omit [Sound] in
private lemma dial (a b t : ℝ) (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    dilation t a X ⊗ₖ dilation t b Y = dilation t (a+b) (X × Y) := by
  simp only [dilation, smul_kronecker, kronecker_smul, smul_smul,
    one_kronecker_one, add_div, Real.exp_add, Complex.ofReal_mul]
  rw [mul_comm]

private lemma lit_reverse (p : Rep W d X) (a : ℝ) :
    (p.shift a).Lit p (fun i => dilation (W.t i) (-a) _) := by
  rw [shift, push_lit]
  simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p

lemma lit_shift_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) (a b : ℝ) :
    ((p.shift a).prodR (q.shift b)).Lit ((p.prodR q).shift (a+b)) 1 := by
  have h : ((p.shift a).prodR (q.shift b)).Lit (p.prodR q)
      (fun i => dilation (W.t i) (-a + -b) _) := by
    simpa only [dial] using! (lit_reverse p a).prod (lit_reverse q b)
  have k := (lit_push (p.prodR q) _ _
    (fun i => Surj.dilation (W.t i) (a+b) _)).comp h
  simpa only [dilation_comp, ← neg_add, neg_add_cancel, dilation_zero] using! k

variable [HasInterchange]

lemma le_vol_prodR (p : Rep W R.bulk R) (q : Rep W S.bulk S) :
    ShiftedLattice.vol p.lat + ShiftedLattice.vol q.lat ≤ ShiftedLattice.vol (p.prodR q).lat := by
  rw [vol_lat,vol_lat,vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      p.vol + q.vol ≤ ((p.prod q).rescale (Pace.fits_of_eq h)).vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa only [cross_reg] using! le_vol_prod p q

lemma call_prodR_le (p : Rep W R.bulk R) (q : Rep W S.bulk S)
    {p' : Rep W R.bulk R} {q' : Rep W S.bulk S}
    (h : p'.Accurate q') (a b : ℝ) :
    ShiftedLattice.call (p.prodR q).lat (p'.prodR q').lat (a+b) ≤
      ShiftedLattice.call p.lat p'.lat a + ShiftedLattice.call q.lat q'.lat b := by
  simp only [ShiftedLattice.call, ShiftedLattice.gap_eq_inf]
  rw [h.vol_prodR, sub_add_sub_comm]
  apply sub_le_sub_left
  rw [← shift_lat, ← shift_lat, ← shift_lat,
    ← Lat.guardAlong_one p'.lat, ← Lat.guardAlong_one q'.lat,
    ← guardAlong_lat, ← guardAlong_lat]
  apply le_trans (le_vol_prodR ..)
  refine ShiftedLattice.vol_mono (le_inf ?_ ?_)
  · exact (lit_prodR (guardAlong_lit_left ..) (guardAlong_lit_left ..)).lat_le
  · exact ((lit_prodR (guardAlong_lit_right ..) (guardAlong_lit_right ..)).post
      (lit_shift_prodR ..)).lat_le

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorProduct
section

/-!
# Cell tensoring
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

namespace Rep

variable {R S : Reg ι}

lemma Small.prodR {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (h : p.Small) (k : q.Small) : (p.prodR q).Small :=
  (h.prod k).rescale _

lemma Small.accurate [HasInterchange] {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) : p.Accurate q := by
  obtain ⟨_,_,ha,hm,h⟩ := h
  obtain ⟨_,_,hb,hn,k⟩ := k
  exact accurate_small p q ha hm h hb hn k

variable [Sound] [HasInterchange]

lemma Small.prod_push {p : Rep W d X} {q : Rep W e Y}
    (h : p.Small) (k : q.Small) (hy : DimFits W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i)) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  obtain ⟨N,hn,r⟩ := split_surj M hm
  have s := h.pull Z N hn
  exact prod_push_aux p q hy Z M hm N hn r (h.accurate k) (s.accurate k)
    ((h.guardAlong s M).accurate k) ((h.merge s M).accurate k)

variable {p p' : Rep W R.bulk R} {q q' : Rep W S.bulk S}

omit [HasInterchange] in
lemma prodR_origin (W : Env ι) (R S : Reg ι) :
    ((origin W R).prodR (origin W S)).lat = Presentation.origin W (R.prod S) :=
  eq_track (fun _ => PP.track_wires 0)

open Set MeasureTheory in
lemma thin_prodR (a : p'.Accurate q') (h : Thin p.lat p'.lat) (k : Thin q.lat q'.lat) :
    Thin (p.prodR q).lat (p'.prodR q').lat := by
  obtain ⟨f, hf, bf⟩ := h
  obtain ⟨g, hg, bg⟩ := k
  refine ⟨fun s => f (1/2*s) + g (1/2*s), ?_, ?_⟩
  · have sc (f : ℝ → ℝ) (h : IntegrableOn f (Ioi 0)) :
        IntegrableOn (fun s => f (1/2*s)) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num)).mpr (by rwa [mul_zero])
    exact (sc f hf).add (sc g hg)
  · intro s hs
    have h := call_prodR_le p q a (1/2*s) (1/2*s)
    rw [show 1/2*s + 1/2*s = s by ring] at h
    rw [map_add]
    exact h.trans (add_le_add (bf _ (by positivity)) (bg _ (by positivity)))

lemma same_prodR (a : p.Accurate q) (b : p'.Accurate q')
    (h : Same p.lat p'.lat) (k : Same q.lat q'.lat) :
    Same (p.prodR q).lat (p'.prodR q').lat :=
  ⟨thin_prodR b h.1 k.1,thin_prodR a h.2 k.2⟩

end Rep

variable [Sound] [HasInterchange] {R S T : ThermalReg W.thermalScale}

namespace Cell

variable {x x' : Cell W R} {y : Cell W S}

lemma tensor_exists (x : Cell W R) (y : Cell W S) :
    ∃ z : Cell W (R.prod S), ∀ {p : Rep W R.bulk R} {q : Rep W S.bulk S},
      p.Accurate q → p.lat = x.val → q.lat = y.val → z.val = (p.prodR q).lat := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  have a := hp.accurate hq
  refine ⟨⟨⟨(p.prodR q).lat,?_⟩, (hp.prodR hq).lat⟩,
    fun {_ _} b h k => Rep.prodR_congr a b (ex.trans h.symm) (ey.trans k.symm)⟩
  rw [← Rep.prodR_origin]
  apply Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) a
  · rw [ex]; exact x.same
  · rw [ey]; exact y.same

/-- Tensor cells. -/
def tensor (x : Cell W R) (y : Cell W S) : Cell W (R.prod S) :=
  (tensor_exists x y).choose

lemma tensor_val_accurate {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (a : p.Accurate q) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  (tensor_exists x y).choose_spec a ex ey

lemma tensor_val {p : Rep W R.bulk R} {q : Rep W S.bulk S}
    (hp : p.Small) (hq : q.Small) (ex : p.lat = x.val) (ey : q.lat = y.val) :
    (x.tensor y).val = (p.prodR q).lat :=
  tensor_val_accurate (hp.accurate hq) ex ey

lemma cellO_tensor_cellO (W : Env ι) (R S : ThermalReg W.thermalScale) :
    (cellO W R).tensor (cellO W S) = cellO W (R.prod S) := by
  apply ext
  rw [tensor_val (Rep.small_origin ..) (Rep.small_origin ..) rfl rfl]
  exact Rep.prodR_origin ..

variable (x x' y)

lemma vol_tensor : vol (x.tensor y) = vol x + vol y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  rw [← liftH_inj (H := RealGerm W.U), map_add, liftH_vol, liftH_vol, liftH_vol,
    tensor_val hp hq ex ey, (hp.accurate hq).vol_prodR, ex, ey]

lemma shift_tensor (s : ℝ) :
    (shift x s).tensor y = shift (x.tensor y) s := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_shift, tensor_val hp hq ex ey, tensor_val (hp.shift s) hq _ ey]
  · exact Rep.prodR_shift ..
  · rw [Rep.shift_lat, ex, val_shift]

lemma inf_tensor :
    (x ⊓ x').tensor y = x.tensor y ⊓ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_inf, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.guardAlong hp' 1) hq _ ey]
  · exact Rep.prodR_inf ..
  · rw [Rep.guardAlong_lat, ex, ex', Lat.guardAlong_one, val_inf]

lemma sup_tensor :
    (x ⊔ x').tensor y = x.tensor y ⊔ x'.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨p',hp',ex'⟩ := x'.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply ext
  rw [val_sup, tensor_val hp hq ex ey, tensor_val hp' hq ex' ey,
    tensor_val (hp.merge hp' 1) hq _ ey]
  · exact Rep.prodR_sup p p' q (hp.accurate hq) (hp'.accurate hq)
      ((hp.guardAlong hp' 1).accurate hq) ((hp.merge hp' 1).accurate hq)
  · rw [Rep.merge_lat, ex, ex', Lat.merge_one, val_sup]

end Cell
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Isometry
section

/-!
# Shifted lattice isometry with a fixed generator
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

variable [Sound] {R S : Reg ι}

namespace Rep

lemma prodR_inf_right (p : Rep W R.bulk R) (q s : Rep W S.bulk S) :
    (p.prodR (q.guardAlong s 1)).lat = (p.prodR q).lat ⊓ (p.prodR s).lat := by
  have eq : (S.prod R).bulk = (R.prod S).bulk := by
    rw [S.bulk_prod, R.bulk_prod]
    apply Bulk.ext; intro i; simp [mul_comm]
  have r := Pace.fits_of_eq (P := W.toPace) eq
  let M : Mats (S.prod R) (R.prod S) := fun i => (Equiv.prodComm (R i) (S i)).pmat ℂ
  have swap (x : Lat W (R.prod S).bulk (R.prod S)) (q : Rep W S.bulk S) :
      x ≤ (p.prodR q).lat ↔ x.Arrow ((q.prodR p).rescale r).lat M := by
    have a (i : ι) : ((p.prodR q).pp i).Track (((q.prodR p).rescale r).pp i)
        (.prodComm _ _) := PP.track_swap _ _
    refine ⟨(lit_track a).lat_arrow.pre, fun h => ?_⟩
    simpa only [M, Equiv.pmat_symm_mul] using! ((lit_track (fun i => (a i).symm)).lat_arrow.comp h)

  have left (d : Bulk ι) (he : (S.prod R).bulk = d) :
      let t := Pace.fits_of_eq (P := W.toPace) he
      (((q.guardAlong s 1).prodR p).rescale t).lat =
        ((q.prodR p).rescale t).lat ⊓ ((s.prodR p).rescale t).lat := by
    subst d
    exact prodR_inf ..
  apply eq_of_forall_le_iff
  intro x
  rw [le_inf_iff, swap, swap x q, swap x s, left _ eq, Lat.arrow_inf]

lemma prodR_shift_right (p : Rep W R.bulk R) (q : Rep W S.bulk S) (c : ℝ) :
    (q.prodR (p.shift c)).lat = ShiftedLattice.shift (q.prodR p).lat c := by
  rw [Lat.shift_eq]
  let I : Mats (S.prod R) (S.prod R) := fun i => dilation (W.t i) (-c) _
  have fwd : p.Lit (p.shift c) (fun i => dilation (W.t i) c _) := p.lit_push ..
  have bwd : (p.shift c).Lit p (fun i => dilation (W.t i) (-c) _) := by
    rw [shift, push_lit]
    simpa only [dilation_comp, add_neg_cancel, dilation_zero] using! lit_one p
  have e a i :
      (1 : Matrix (S i) _ ℂ) ⊗ₖ dilation (W.t i) a (R i) =
      dilation (W.t i) a ((S.prod R) i) := by
    simp [dilation, kronecker_smul]
  refine le_antisymm ?_ (Lat.push_le.mpr ?_)
  · have b : (q.prodR (p.shift c)).lat.Arrow (q.prodR p).lat I := by
      simpa only [e] using!
        ((bwd.prod_right q).rescale (Pace.fits_of_eq (S.bulk_prod R).symm)).lat_arrow
    simpa only [I, dilation_comp, neg_add_cancel, dilation_zero] using!
      ((q.prodR p).lat.arrow_push _ _ (fun i => Surj.dilation (W.t i) c _)).comp b
  · simpa only [e] using!
      ((fwd.prod_right q).rescale (Pace.fits_of_eq (S.bulk_prod R).symm)).lat_arrow

variable [HasInterchange]

lemma call_prodR_gen_left (g : ∀ i, Gen (R i)) (q q' : Rep W S.bulk S) {hs hr} :
    call ((@ofGen ι W R.bulk R.toFrame g hs hr).prodR (R := R) q).lat
        ((@ofGen ι W R.bulk R.toFrame g hs hr).prodR (R := R) q').lat =
      call q.lat q'.lat := by
  ext s
  simp only [call, gap_eq_inf]
  rw [← prodR_shift_right, ← prodR_inf_right,
    (accurate_gen_left ..).vol_prodR, (accurate_gen_left ..).vol_prodR,
    guardAlong_lat, Lat.guardAlong_one, shift_lat, add_sub_add_left_eq_sub]

lemma call_prodR_gen_right (p p' : Rep W R.bulk R) (g : ∀ i, Gen (S i)) {hs hr} :
    call (p.prodR (S := S) (@ofGen ι W S.bulk S.toFrame g hs hr)).lat
        (p'.prodR (S := S) (@ofGen ι W S.bulk S.toFrame g hs hr)).lat =
      call p.lat p'.lat := by
  ext s
  simp only [call, gap_eq_inf]
  rw [← prodR_shift, ← prodR_inf,
    (accurate_gen_right ..).vol_prodR, (accurate_gen_right ..).vol_prodR,
    guardAlong_lat, Lat.guardAlong_one, shift_lat, add_sub_add_right_eq_sub]

end Rep
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGenerator
section

/-!
# Playing a generator for a cell
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}

/-- Generator representative at register scale. -/
abbrev Rep.song (W : Env ι) (R : Reg ι) (g : ∀ i, Gen (R i))
    (hr : W.Mild (fun i => (g i).portLayout.rad / W.eps i)) : Rep W R.bulk R :=
  @Rep.ofGen ι W R.bulk R.toFrame g (Rep.origin W R).dim hr

variable [Sound] {R S T : ThermalReg W.thermalScale}

namespace Cell

def Play (x : Cell W R) (g : ∀ i, Gen (R i)) : Prop :=
  ∃ hr, (Rep.song W R g hr).lat = x.val

variable {x : Cell W R} {y : Cell W S} {g : ∀ i, Gen (R i)} {k : ∀ i, Gen (S i)}

lemma Play.mild (h : Play x g) : W.Mild (fun i => (g i).portLayout.rad / W.eps i) := h.choose

lemma Play.lat (h : Play x g) : (Rep.song W R g h.mild).lat = x.val := h.choose_spec

lemma Play.unique {x' : Cell W R} (h : Play x g) (k : Play x' g) : x = x' :=
  ext (h.lat.symm.trans k.lat)

lemma play_cellO (W : Env ι) (R : ThermalReg W.thermalScale) :
    (cellO W R).Play (fun i => Gen.wire 0 (R i)) :=
  ⟨(Rep.origin W R).rad, rfl⟩

lemma Play.track (hx : x.Play g)
    (e : ∀ i, R i ≃ S i)
    (h : ∀ i, (g i).pp.Track (k i).pp (e i))
    {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ (fun i => (e i).pmat ℂ) hs = y.val) :
    y.Play k := by
  have mild : W.Mild (fun i => (k i).portLayout.rad / W.eps i) := by
    apply hx.mild.of_le
    intro i
    apply div_le_div_of_nonneg_right _ (W.eps_pos i).le
    obtain ⟨σ,hσ,_⟩ := (h i).symm
    exact PortLayout.rad_emb σ (fun _ _ _ => (hσ.rel_iff σ.injective ..).mp)
  refine ⟨mild, ?_⟩
  rw [← hy, ← hx.lat, ← Rep.rescale_lat]
  symm
  exact Rep.push_track h hs

variable {L : ∀ i, Layout ℝ (R i)} {K : ∀ i, Layout ℝ (S i)}

lemma Play.perm_pulse (hx : x.Play fun i => .pulse (L i))
    (e : ∀ i, R i ≃ S i)
    (h : ∀ i, (L i).Local (K i) (e i))
    {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ (fun i => (e i).pmat ℂ) hs = y.val) :
    y.Play fun i => .pulse (K i) :=
  hx.track e (fun i => PP.track_pulse _ (h i)) hy

lemma Play.transport (hx : x.Play g) {M : Mats S.toFrame R} {r : W.Fits R.bulk S.bulk} {hs}
    (hy : (x.val.rescale r).push _ M hs = y.val) :
    y.Play fun i => (g i).push _ (hs i) := by
  refine ⟨hx.mild, ?_⟩
  rw [← hy, ← hx.lat, ← Rep.rescale_lat, ← Rep.push_lat]
  refine Rep.eq_track (fun i => ?_)
  change (((g i).push _ (hs i)).pp).Track ((g i).pp.push _ (hs i)) _
  refine ⟨.refl _, fun _ _ _ => id, fun v z => ?_⟩
  simp only [PP.sol_push, PP.sol_pp]
  rw [exists_eq_left']
  exact Iff.of_eq (congrArg (· = z) (mulVec_mulVec ..).symm)

variable [HasInterchange]

lemma Play.prod (hx : x.Play g) (hy : y.Play k) :
    (x.tensor y).Play fun i => (g i).prod (k i) := by
  refine ⟨((Rep.song W R g hx.mild).prodR (Rep.song W S k hy.mild)).rad, ?_⟩
  rw [tensor_val_accurate (ex := hx.lat) (ey := hy.lat) (Rep.accurate_gen_left ..)]
  exact (Rep.eq_track (fun i => PP.track_gens (g i) (k i))).symm

lemma Play.prod_pulse (hx : x.Play fun i => .pulse (L i)) (hy : y.Play fun i => .pulse (K i)) :
    (x.tensor y).Play fun i => .pulse ((L i).prod (K i)) := by
  simpa only [Gen.pulse_prod] using! hx.prod hy

end Cell
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end
