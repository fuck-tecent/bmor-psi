import Conjectures.Legendre.RedAExactDivisorModel.Harmonic
import Mathlib
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

section PartProjectionLP

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- Fixed costs and coefficient tables for the projection inequalities. -/
structure ProjectionData where
  K : ℕ
  A : ℕ
  b : ℕ
  N : ℕ
  R : ℕ
  T : ℕ
  P : ℝ
  m : ℕ → ℕ → ℝ
  r : ℕ → ℕ → ℝ
  L : ℕ → ℕ → ℝ
  U : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  Q : ℕ → ℕ → ℕ → ℝ
  AbsQ : ℕ → ℕ → ℕ → ℝ

namespace ProjectionData

/-- Coordinates give low degree and cost, then high degree and cost. -/
def visible (p : ProjectionData) (i s h y : ℕ) : Prop :=
  i ≤ p.N ∧ i*p.b ≤ s ∧ s ≤ i*(p.A-1) ∧
    h*p.A ≤ y ∧ y ≤ h*(p.K-1) ∧ s+y < p.K

def pilot (p : ProjectionData) (j s : ℕ) : ℝ :=
  if j ≤ p.N ∧ s ≤ p.R then p.U j s else 0

/-- Change in value on the exact, nonvisible reserve. -/
def correction (p : ProjectionData) (j s h y : ℕ) : ℝ :=
  if j ≤ p.N ∧ p.K ≤ s+y ∧ s+y ≤ p.T then
    p.L (j+h) (s+y) * (p.Z j h (s+y) s - p.pilot j s)
  else 0

def extra (p : ProjectionData) (j s h y : ℕ) : ℝ :=
  ∑ f ∈ range (p.T/p.A+1), ∑ v ∈ range (p.T+1),
    p.W f v * p.correction j s (h+f) (y+v)

def projectedTerm (p : ProjectionData) (d : ℝ) (i s h y j a e x : ℕ) : ℝ :=
  let l := p.K-1-(s+y)-x
  let u := p.pilot (i+j) (s+a)
  let n := i+h+j+e
  let t := s+y+a+x
  p.W e x * ((-1:ℝ)^e * p.Q j a l * d *
    (p.m n t * u + p.extra (i+j) (s+a) (h+e) (y+x)) +
    p.AbsQ j a l * p.r n t * |u|)

/-- Initial projection with the adjustable visible reserve set to zero. -/
def row (p : ProjectionData) (d : ℝ) (i s h y : ℕ) : ℝ :=
  (∑ j ∈ range (p.N+1), ∑ a ∈ range (p.T+1),
    ∑ e ∈ range 3, ∑ x ∈ range (p.K-(s+y)), p.projectedTerm d i s h y j a e x) -
  (if i+h = 0 then 0 else d * p.L (i+h) (s+y) * p.pilot i s)

def limit (p : ProjectionData) (i s h y : ℕ) : ℝ :=
  if i+h = 0 then -2 * p.P else p.L (i+h) (s+y)

def direction (i h : ℕ) (d : ℝ) : Prop :=
  d = -1 ∨ (0 < i+h ∧ d = 1)

end ProjectionData

/-- Strict directed inequalities. At the empty label only the lower bound is needed. -/
def ProjectionLP (p : ProjectionData) : Prop :=
  ∀ i s h y, p.visible i s h y → ∀ d, ProjectionData.direction i h d →
    p.row d i s h y < p.limit i s h y

end

end LegendreFloor.RedA

end PartProjectionLP

section PartProjection

open Finset

namespace LegendreFloor.RedA
noncomputable section

/-- The signed mass of the rows whose label contains the test label. -/
def projectionMoment (I : Finset ℕ) (H : ℕ → Finset ℕ) (g : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  ∑ m ∈ I.filter (fun m => V ⊆ H m), g m

/-- The alternating transform of the moments on the visible family. -/
def mobiusProjection (I : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  ∑ D ∈ visible.filter (fun D => V ⊆ D), (-1 : ℝ) ^ (D \ V).card * projectionMoment I H g D

/-- The total amount of the reserve at an exact label. -/
def labelReserve (I : Finset ℕ) (H : ℕ → Finset ℕ) (ρ : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  ∑ m ∈ I.filter (fun m => H m = V), ρ m

private theorem sum_powerset_sign (S : Finset ℕ) :
    (∑ D ∈ S.powerset, (-1 : ℝ) ^ D.card) = if S = ∅ then 1 else 0 := by
  exact_mod_cast (sum_powerset_neg_one_pow_card (x := S))

private theorem sum_interval_sign {A C : Finset ℕ} (h : A ⊆ C) :
    (∑ D ∈ Icc A C, (-1 : ℝ) ^ (D \ A).card) = if A = C then 1 else 0 := by
  rw [Icc_eq_image_powerset h, sum_image]
  · calc
      _ = ∑ D ∈ (C \ A).powerset, (-1 : ℝ) ^ D.card := by
        refine sum_congr rfl fun D hD => ?_
        rw [union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right (mem_powerset.mp hD))]
      _ = _ := by
        rw [sum_powerset_sign]
        by_cases hAC : A = C
        · simp [hAC]
        · have hn : C \ A ≠ ∅ := fun he => hAC (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp he))
          simp [hAC, hn]
  · intro s hs t ht hst
    have hds := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hs)
    have hdt := disjoint_sdiff_self_right.mono_right (mem_powerset.mp ht)
    simpa only [union_sdiff_cancel_left hds, union_sdiff_cancel_left hdt] using
      congrArg (fun D : Finset ℕ => D \ A) hst

private theorem sum_interval_sign_reverse {A C : Finset ℕ} (h : A ⊆ C) :
    (∑ D ∈ Icc A C, (-1 : ℝ) ^ (C \ D).card) = if A = C then 1 else 0 := by
  rw [← sum_interval_sign h]
  refine sum_bij (fun D _ => A ∪ (C \ D)) ?_ ?_ ?_ ?_
  · intro D hD
    exact mem_Icc.mpr ⟨subset_union_left, union_subset h sdiff_subset⟩
  · intro D hD E hE hDE
    have hAD := (mem_Icc.mp hD).1
    have hAE := (mem_Icc.mp hE).1
    have hd : Disjoint A (C \ D) := disjoint_sdiff_self_right.mono_left hAD
    have he : Disjoint A (C \ E) := disjoint_sdiff_self_right.mono_left hAE
    have hh := congrArg (fun S : Finset ℕ => C \ (S \ A)) hDE
    simpa only [union_sdiff_cancel_left hd, union_sdiff_cancel_left he,
      Finset.sdiff_sdiff_eq_self (mem_Icc.mp hD).2, Finset.sdiff_sdiff_eq_self (mem_Icc.mp hE).2] using hh
  · intro D hD
    refine ⟨A ∪ (C \ D), mem_Icc.mpr ⟨subset_union_left, union_subset h sdiff_subset⟩, ?_⟩
    rw [sdiff_union_distrib, Finset.sdiff_sdiff_eq_self (mem_Icc.mp hD).2]
    ext i
    simp only [mem_union, mem_inter, mem_sdiff]
    have hAD : i ∈ A → i ∈ D := fun hi => (show A ⊆ D from (mem_Icc.mp hD).1) hi
    have hDC : i ∈ D → i ∈ C := fun hi => (show D ⊆ C from (mem_Icc.mp hD).2) hi
    tauto
  · intro D hD
    rw [union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_left (mem_Icc.mp hD).1)]

private theorem visible_interval {visible : Finset (Finset ℕ)} {A C : Finset ℕ}
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible) (hC : C ∈ visible) :
    visible.filter (fun D => A ⊆ D ∧ D ⊆ C) = Icc A C := by
  ext D
  simp only [mem_filter, mem_Icc]
  exact ⟨And.right, fun h => ⟨hdown hC h.2, h⟩⟩

/-- On a finite downset, summing its projected masses recovers each visible moment. -/
theorem projection_inversion (I : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g : ℕ → ℝ)
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible) (A : Finset ℕ) :
    (∑ V ∈ visible.filter (fun V => A ⊆ V), mobiusProjection I H visible g V) =
      if A ∈ visible then projectionMoment I H g A else 0 := by
  unfold mobiusProjection
  simp only [sum_filter]
  calc
    _ = ∑ V ∈ visible, ∑ D ∈ visible,
        (if A ⊆ V ∧ V ⊆ D then (-1 : ℝ) ^ (D \ V).card * projectionMoment I H g D else 0) := by
      refine sum_congr rfl fun V _ => ?_
      by_cases h : A ⊆ V <;> simp [h]
    _ = ∑ D ∈ visible, ∑ V ∈ visible,
        (if A ⊆ V ∧ V ⊆ D then (-1 : ℝ) ^ (D \ V).card * projectionMoment I H g D else 0) :=
      sum_comm
    _ = ∑ D ∈ visible, if D = A then projectionMoment I H g D else 0 := by
      refine sum_congr rfl fun D hD => ?_
      rw [← sum_filter, visible_interval hdown hD, ← sum_mul]
      by_cases hAD : A ⊆ D
      · rw [sum_interval_sign_reverse hAD]
        by_cases h : A = D <;> simp [h, eq_comm]
      · have hne : D ≠ A := fun he => hAD (he ▸ Subset.rfl)
        rw [ite_eq_right hne]
        exact mul_eq_zero_of_left (sum_eq_zero fun V hV => (hAD ((mem_Icc.mp hV).1.trans
          (mem_Icc.mp hV).2)).elim) _
    _ = _ := by rw [sum_ite_eq']

/-- The contribution of a row to a projection, expressed through its label. -/
def projectionKernel (visible : Finset (Finset ℕ)) (V C : Finset ℕ) : ℝ :=
  ∑ D ∈ visible.filter (fun D => V ⊆ D ∧ D ⊆ C), (-1 : ℝ) ^ (D \ V).card

theorem mobiusProjection_eq_sum (I : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g : ℕ → ℝ) (V : Finset ℕ) :
    mobiusProjection I H visible g V = ∑ m ∈ I, projectionKernel visible V (H m) * g m := by
  unfold mobiusProjection projectionMoment projectionKernel
  simp only [sum_filter]
  calc
    _ = ∑ D ∈ visible, ∑ m ∈ I,
        (if V ⊆ D ∧ D ⊆ H m then (-1 : ℝ) ^ (D \ V).card else 0) * g m := by
      refine sum_congr rfl fun D _ => ?_
      by_cases h : V ⊆ D
      · simp only [h, ite_true, true_and, mul_sum]
        refine sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      · simp [h]
    _ = ∑ m ∈ I, ∑ D ∈ visible,
        (if V ⊆ D ∧ D ⊆ H m then (-1 : ℝ) ^ (D \ V).card else 0) * g m := sum_comm
    _ = _ := by simp only [sum_mul]

theorem projectionKernel_visible {visible : Finset (Finset ℕ)}
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible)
    {C : Finset ℕ} (hC : C ∈ visible) (V : Finset ℕ) :
    projectionKernel visible V C = if V = C then 1 else 0 := by
  rw [projectionKernel, visible_interval hdown hC]
  by_cases h : V ⊆ C
  · exact sum_interval_sign h
  · have hne : V ≠ C := fun he => h (he ▸ Subset.rfl)
    rw [ite_eq_right hne]
    exact sum_eq_zero fun D hD => (h ((mem_Icc.mp hD).1.trans (mem_Icc.mp hD).2)).elim

/-- A simultaneous update on visible labels acts diagonally on the projections. -/
theorem mobiusProjection_adjust (I : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g ρ : ℕ → ℝ) (a : Finset ℕ → ℝ)
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible)
    (ha : ∀ V ∉ visible, a V = 0) (V : Finset ℕ) :
    mobiusProjection I H visible (fun m => g m + ρ m * a (H m)) V =
      mobiusProjection I H visible g V + labelReserve I H ρ V * a V := by
  simp only [mobiusProjection_eq_sum, mul_add, sum_add_distrib]
  congr 1
  rw [labelReserve, sum_mul, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  by_cases h : H m ∈ visible
  · rw [projectionKernel_visible hdown h]
    by_cases he : H m = V
    · simp [he]
    · simp [he, Ne.symm he]
  · have he (he : H m = V) : a V = 0 := he ▸ ha (H m) h
    by_cases hV : H m = V
    · simp [hV, he hV]
    · simp [ha (H m) h, hV]

/-- Reserves on exact nonempty visible labels can balance every nonempty
visible moment while preserving the empty projection as total mass. -/
theorem balance_visible
    (I : Finset ℕ) (H : ℕ → Finset ℕ) (visible : Finset (Finset ℕ)) (g ρ : ℕ → ℝ)
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible)
    (hEmpty : ∅ ∈ visible)
    (hcap : ∀ m ∈ I, 0 ≤ ρ m ∧ |g m| + ρ m ≤ 1)
    (hbudget : ∀ V ∈ visible, V ≠ ∅ →
      |mobiusProjection I H visible g V| ≤ labelReserve I H ρ V) :
    ∃ g' : ℕ → ℝ, (∀ m ∈ I, |g' m| ≤ 1) ∧
      (∀ m, ρ m = 0 ∨ H m = ∅ ∨ H m ∉ visible → g' m = g m) ∧
      (∀ V ∈ visible, V ≠ ∅ → projectionMoment I H g' V = 0) ∧
      (∑ m ∈ I, g' m) = mobiusProjection I H visible g ∅ := by
  let a (V : Finset ℕ) : ℝ := if V ∈ visible ∧ V ≠ ∅ then
    -mobiusProjection I H visible g V / labelReserve I H ρ V else 0
  let g' (m : ℕ) := g m + ρ m * a (H m)
  have hpair (V : Finset ℕ) (hV : V ∈ visible) (hne : V ≠ ∅) :
      |a V| ≤ 1 ∧ labelReserve I H ρ V * a V = -mobiusProjection I H visible g V := by
    have hp := hbudget V hV hne
    have hρ : 0 ≤ labelReserve I H ρ V := (abs_nonneg _).trans hp
    rcases hρ.eq_or_lt with hz | hpos
    · have hT : mobiusProjection I H visible g V = 0 := abs_eq_zero.mp (le_antisymm (hp.trans hz.symm.le) (abs_nonneg _))
      simp [a, hV, hne, hT]
    · have hn : labelReserve I H ρ V ≠ 0 := hpos.ne'
      have hupper := (div_le_one hpos).mpr hp
      refine ⟨?_, ?_⟩
      · simpa [a, hV, hne, abs_div, abs_of_pos hpos] using hupper
      · rw [show a V = -mobiusProjection I H visible g V / labelReserve I H ρ V by simp [a, hV, hne]]
        field_simp
  have hout (V : Finset ℕ) (hV : V ∉ visible) : a V = 0 := by simp [a, hV]
  have ha0 : a ∅ = 0 := by simp [a]
  have ha (V : Finset ℕ) : |a V| ≤ 1 := by
    by_cases hV : V ∈ visible
    · by_cases he : V = ∅
      · simp [he, ha0]
      · exact (hpair V hV he).1
    · simp [hout V hV]
  have hvan (V : Finset ℕ) (hV : V ∈ visible) (hne : V ≠ ∅) :
      mobiusProjection I H visible g' V = 0 := by
    unfold g'
    rw [mobiusProjection_adjust I H visible g ρ a hdown hout, (hpair V hV hne).2, add_neg_cancel]
  refine ⟨g', ?_, ?_, ?_, ?_⟩
  · intro m hm
    calc
      _ ≤ |g m| + |ρ m * a (H m)| := abs_add_le _ _
      _ ≤ |g m| + ρ m := by
        rw [abs_mul, abs_of_nonneg (hcap m hm).1]
        exact add_le_add_right (mul_le_of_le_one_right (hcap m hm).1 (ha _)) _
      _ ≤ _ := (hcap m hm).2
  · intro m hm
    rcases hm with h | h | h
    · simp [g', h]
    · simp [g', h, ha0]
    · simp [g', hout _ h]
  · intro V hV hne
    have hinv := projection_inversion I H visible g' hdown V
    rw [ite_eq_left hV] at hinv
    rw [← hinv]
    refine sum_eq_zero fun D hD => hvan D (mem_filter.mp hD).1 ?_
    intro he
    exact hne (subset_empty.mp (he ▸ (mem_filter.mp hD).2))
  · have hproj : mobiusProjection I H visible g' ∅ = mobiusProjection I H visible g ∅ := by
      unfold g'
      rw [mobiusProjection_adjust I H visible g ρ a hdown hout, ha0, mul_zero, add_zero]
    have hinv := projection_inversion I H visible g' hdown ∅
    simp only [empty_subset, filter_true, hEmpty, ite_true, projectionMoment] at hinv
    rw [← hinv, ← hproj]
    exact sum_eq_single_of_mem ∅ hEmpty fun V hV hne => hvan V hV hne

end
end LegendreFloor.RedA

end PartProjection

section PartProjectionWindow

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- A retained finite interval and the two disjoint families of tested primes. -/
structure ProjectionWindow where
  low : Finset ℕ
  high : Finset ℕ
  cost : ℕ → ℕ
  I : Finset ℕ
  σ : ℕ → Finset ℕ
  ρ : ℕ → ℝ
  B : ℝ

namespace ProjectionWindow

variable (w : ProjectionWindow) (p : ProjectionData)

def grade (D : Finset ℕ) : ℕ := gradeSum w.cost D

def lo (D : Finset ℕ) : Finset ℕ := D ∩ w.low

def hi (D : Finset ℕ) : Finset ℕ := D ∩ w.high

def visibleFamily : Finset (Finset ℕ) :=
  (w.low ∪ w.high).powerset.filter fun D => w.grade D < p.K

def refMass (D : Finset ℕ) : ℝ := w.B * signatureMass (fun q : ℕ => (q : ℝ)⁻¹) D

def selected (V C E : Finset ℕ) : ℝ :=
  if w.grade V + w.grade E < p.K then
    (-1 : ℝ)^E.card * toggleKernel w.cost C (p.K-1-w.grade V-w.grade E)
  else 0

def pilotCount (D : Finset ℕ) : ℝ :=
  ((w.I.filter (fun m => w.lo (w.σ m) = w.lo D ∧ D ⊆ w.σ m)).card : ℝ)

def reserve (D : Finset ℕ) : ℝ := labelReserve w.I w.σ w.ρ D

def usePilot (V D : Finset ℕ) : Prop :=
  (w.lo D).card ≤ p.N ∧ w.grade (w.lo D) ≤ p.R ∧
    w.grade V + w.grade (w.hi (D \ V)) < p.K

def useReserve (D : Finset ℕ) : Prop :=
  (w.lo D).card ≤ p.N ∧ w.grade D ≤ p.T ∧ D ≠ ∅

def pilotError (V : Finset ℕ) (M : Finset ℕ → ℝ) (D : Finset ℕ) : ℝ := by
  classical
  exact if w.usePilot p V D then |w.pilotCount D - w.refMass D * M D| else 0

def reserveError (D : Finset ℕ) : ℝ := by
  classical
  exact if w.useReserve p D then |w.reserve D - w.refMass D * p.L D.card (w.grade D)| else 0

def extensionSum (V : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ C ∈ (w.low \ V).powerset, ∑ F ∈ (w.high \ V).powerset, f (V ∪ C ∪ F)

/-- Local estimates after omission, with clipping allowed on the pilot count. -/
structure Approx (V : Finset ℕ) (M : Finset ℕ → ℝ) (ε : ℝ) : Prop where
  close : ∀ D, D ⊆ w.low ∪ w.high → V ⊆ D → w.usePilot p V D →
    |M D - p.m D.card (w.grade D)| ≤ p.r D.card (w.grade D)
  pilot : w.extensionSum V (w.pilotError p V M) ≤ ε * w.refMass V
  exactReserve : w.extensionSum V (w.reserveError p) ≤ ε * w.refMass V

end ProjectionWindow

end

end LegendreFloor.RedA

end PartProjectionWindow

section PartProjectionGroup

open Finset

namespace LegendreFloor.RedA.ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {p : ProjectionData} {V C F : Finset ℕ}

/-- Re-index a sum over extensions by their disjoint residual sets. -/
theorem sum_extension_residual {V M : Finset ℕ} (hV : V ⊆ M) (f : Finset ℕ → ℝ) :
    ∑ D ∈ Icc V M, f D = ∑ C ∈ (M \ V).powerset, f (V ∪ C) := by
  rw [Icc_eq_image_powerset hV, sum_image]
  intro C hC F hF he
  have hc := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hC)
  have hf := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hF)
  simpa only [union_sdiff_cancel_left hc, union_sdiff_cancel_left hf] using
    congrArg (fun D : Finset ℕ => D \ V) he

theorem extensionSum_eq_Icc (hLH : Disjoint w.low w.high) (hV : V ⊆ w.low ∪ w.high)
    (f : Finset ℕ → ℝ) :
    w.extensionSum V f = ∑ D ∈ Icc V (w.low ∪ w.high), f D := by
  have h : Disjoint (w.low \ V) (w.high \ V) := hLH.mono sdiff_subset sdiff_subset
  rw [sum_extension_residual hV, union_sdiff_distrib, sum_powerset_union h]
  simp only [extensionSum, union_assoc]

/-- Reverse the two choices of a set and a selected part of that set. -/
theorem sum_selected_residual (M : Finset ℕ) (f : Finset ℕ → Finset ℕ → ℝ) :
    ∑ F ∈ M.powerset, ∑ E ∈ F.powerset, f E F =
      ∑ E ∈ M.powerset, ∑ G ∈ (M \ E).powerset, f E (E ∪ G) := by
  calc
    _ = ∑ F ∈ M.powerset, ∑ E ∈ M.powerset, if E ⊆ F then f E F else 0 := by
      refine sum_congr rfl fun F hF => ?_
      rw [← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext E
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨h.trans (mem_powerset.mp hF), h⟩, And.right⟩
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun E hE => ?_
      rw [← sum_extension_residual (mem_powerset.mp hE) (f E), ← sum_filter]
      apply sum_congr _ fun _ _ => rfl
      ext F
      simp only [mem_filter, mem_powerset, mem_Icc, and_comm]

/-- Transform the kernel expansion while keeping the exact label mass arbitrary. -/
theorem sum_expanded_kernel (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ)
    (hsplit : ∀ C ⊆ w.low \ V, ∀ F ⊆ w.high \ V,
      projectionKernel (w.visibleFamily p) V (V ∪ C ∪ F) =
        ∑ E ∈ F.powerset, w.selected p V C E)
    (a : Finset ℕ → ℝ) :
    w.extensionSum V (fun D => projectionKernel (w.visibleFamily p) V D * a D) =
      ∑ C ∈ (w.low \ V).powerset, ∑ E ∈ (w.high \ V).powerset,
        w.selected p V C E * ∑ F ∈ ((w.high \ V) \ E).powerset, a (V ∪ C ∪ E ∪ F) := by
  unfold extensionSum
  refine sum_congr rfl fun C hC => ?_
  calc
    _ = ∑ F ∈ (w.high \ V).powerset, ∑ E ∈ F.powerset,
            w.selected p V C E * a (V ∪ C ∪ F) := by
      refine sum_congr rfl fun F hF => ?_
      dsimp only
      rw [hsplit C (mem_powerset.mp hC) F (mem_powerset.mp hF), sum_mul]
    _ = _ := by
      rw [sum_selected_residual (w.high \ V) (fun E F => w.selected p V C E * a (V ∪ C ∪ F))]
      simp only [mul_sum, union_assoc]

/-- Group a row weight by its full signature. -/
theorem projection_by_exact (hLH : Disjoint w.low w.high)
    (hs : ∀ m ∈ w.I, w.σ m ⊆ w.low ∪ w.high)
    (hV : V ⊆ w.low ∪ w.high) (p : ProjectionData) (g : ℕ → ℝ) :
    mobiusProjection w.I w.σ (w.visibleFamily p) g V =
      w.extensionSum V (fun D => projectionKernel (w.visibleFamily p) V D *
        labelReserve w.I w.σ g D) := by
  rw [mobiusProjection_eq_sum, extensionSum_eq_Icc hLH hV]
  simp only [labelReserve, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := Icc V (w.low ∪ w.high))]
  refine sum_congr rfl fun m hm => ?_
  by_cases h : V ⊆ w.σ m
  · have hmem : w.σ m ∈ Icc V (w.low ∪ w.high) := mem_Icc.mpr ⟨h, hs m hm⟩
    rw [sum_ite_eq, ite_eq_left hmem]
  · have hn : w.σ m ∉ Icc V (w.low ∪ w.high) := fun hc => h (mem_Icc.mp hc).1
    rw [sum_ite_eq, ite_eq_right hn]
    apply mul_eq_zero_of_left
    exact sum_eq_zero fun D hD => (h ((mem_filter.mp hD).2.1.trans (mem_filter.mp hD).2.2)).elim

theorem residual_high (hLH : Disjoint w.low w.high) (hC : C ⊆ w.low \ V) :
    w.high \ (V ∪ C ∪ F) = (w.high \ V) \ F := by
  ext x
  have hx : x ∈ w.high → x ∉ C := fun hx hc =>
    disjoint_left.mp hLH (mem_sdiff.mp (hC hc)).1 hx
  simp only [mem_sdiff, mem_union]
  tauto

/-- Forgetting the exact high part sums over the high residual of the label. -/
theorem sum_by_low (hLH : Disjoint w.low w.high)
    (hs : ∀ m ∈ w.I, w.σ m ⊆ w.low ∪ w.high) (D : Finset ℕ)
    (g : Finset ℕ → ℝ) :
    (∑ F ∈ (w.high \ D).powerset, labelReserve w.I w.σ (fun m => g (w.lo (w.σ m))) (D ∪ F)) =
      g (w.lo D) * w.pilotCount D := by
  simp only [labelReserve, sum_filter]
  rw [sum_comm]
  have hr : g (w.lo D) * w.pilotCount D =
      ∑ m ∈ w.I, if w.lo (w.σ m) = w.lo D ∧ D ⊆ w.σ m then g (w.lo D) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [hr]
  refine sum_congr rfl fun m hm => ?_
  have he (F : Finset ℕ) (hF : F ∈ (w.high \ D).powerset) (hu : w.σ m = D ∪ F) :
      w.lo (w.σ m) = w.lo D ∧ D ⊆ w.σ m ∧ F = w.σ m \ D := by
    have hsub := mem_powerset.mp hF
    have hd := disjoint_sdiff_self_right.mono_right hsub
    have hf := hLH.symm.mono_left (hsub.trans sdiff_subset)
    rw [hu, union_sdiff_cancel_left hd]
    refine ⟨?_, subset_union_left, rfl⟩
    rw [lo, lo, union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp hf, union_empty]
  split_ifs with h
  · have hmem : w.σ m \ D ∈ (w.high \ D).powerset := by
      apply mem_powerset.mpr
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨(mem_union.mp (hs m hm ha)).resolve_left ?_, hb⟩
      intro hx
      have he' : x ∈ w.lo (w.σ m) := mem_inter.mpr ⟨ha,hx⟩
      rw [h.1] at he'
      exact hb (mem_inter.mp he').1
    rw [sum_eq_single_of_mem _ hmem, union_sdiff_of_subset h.2, ite_eq_left rfl, h.1]
    exact fun F hF hn => ite_eq_right (fun hu => hn (he F hF hu).2.2)
  · exact sum_eq_zero fun F hF => ite_eq_right (fun hu =>
      h ⟨(he F hF hu).1, (he F hF hu).2.1⟩)

def pilotOf (w : ProjectionWindow) (p : ProjectionData) (D : Finset ℕ) : ℝ :=
  p.pilot (w.lo D).card (w.grade (w.lo D))

/-- The low signature count, with the low projection already summed. -/
theorem projection_pilot (hLH : Disjoint w.low w.high)
    (hs : ∀ m ∈ w.I, w.σ m ⊆ w.low ∪ w.high)
    (hV : V ⊆ w.low ∪ w.high)
    (hsplit : ∀ C ⊆ w.low \ V, ∀ F ⊆ w.high \ V,
      projectionKernel (w.visibleFamily p) V (V ∪ C ∪ F) =
        ∑ E ∈ F.powerset, w.selected p V C E) :
    mobiusProjection w.I w.σ (w.visibleFamily p) (fun m => w.pilotOf p (w.σ m)) V =
      ∑ C ∈ (w.low \ V).powerset, ∑ E ∈ (w.high \ V).powerset,
        w.selected p V C E * (w.pilotOf p (V ∪ C ∪ E) * w.pilotCount (V ∪ C ∪ E)) := by
  rw [projection_by_exact hLH hs hV, sum_expanded_kernel w p V hsplit]
  refine sum_congr rfl fun C hC => sum_congr rfl fun E _ => ?_
  rw [← residual_high hLH (mem_powerset.mp hC)]
  exact congrArg (w.selected p V C E * ·) (sum_by_low hLH hs (V ∪ C ∪ E)
    (fun A => p.pilot A.card (w.grade A)))

theorem projection_label (hLH : Disjoint w.low w.high)
    (hs : ∀ m ∈ w.I, w.σ m ⊆ w.low ∪ w.high)
    (hV : V ⊆ w.low ∪ w.high) (p : ProjectionData) (a : Finset ℕ → ℝ) :
    mobiusProjection w.I w.σ (w.visibleFamily p) (fun m => w.ρ m * a (w.σ m)) V =
      w.extensionSum V (fun D => projectionKernel (w.visibleFamily p) V D *
        (w.reserve D * a D)) := by
  rw [projection_by_exact hLH hs hV]
  congr 1
  funext D
  unfold reserve labelReserve
  rw [sum_mul]
  refine congrArg (_ * ·) (sum_congr rfl fun m hm => ?_)
  simp only [(mem_filter.mp hm).2]

theorem projection_add (w : ProjectionWindow) (p : ProjectionData) (V : Finset ℕ)
    (f g : ℕ → ℝ) :
    mobiusProjection w.I w.σ (w.visibleFamily p) (fun m => f m + g m) V =
      mobiusProjection w.I w.σ (w.visibleFamily p) f V +
        mobiusProjection w.I w.σ (w.visibleFamily p) g V := by
  simp only [mobiusProjection_eq_sum, mul_add, sum_add_distrib]

end

end LegendreFloor.RedA.ProjectionWindow

end PartProjectionGroup

section PartProjectionSplit

open Finset

namespace LegendreFloor.RedA.ProjectionWindow
noncomputable section

/-- Separate selected low and high labels in the alternating projection kernel. -/
theorem kernel_split {w : ProjectionWindow} {p : ProjectionData}
    {V C F : Finset ℕ} (hLH : Disjoint w.low w.high)
    (hV : V ∈ w.visibleFamily p) (hC : C ⊆ w.low \ V) (hF : F ⊆ w.high \ V) :
    projectionKernel (w.visibleFamily p) V (V ∪ C ∪ F) =
      ∑ E ∈ F.powerset, w.selected p V C E := by
  have hVbase : V ⊆ w.low ∪ w.high := mem_powerset.mp (mem_filter.mp hV).1
  have hCV : Disjoint C V := disjoint_sdiff_self_left.mono_left hC
  have hFV : Disjoint F V := disjoint_sdiff_self_left.mono_left hF
  have hCF : Disjoint C F := hLH.mono (hC.trans sdiff_subset) (hF.trans sdiff_subset)
  have hdisj : Disjoint (V ∪ C) F := disjoint_union_left.mpr ⟨hFV.symm, hCF⟩
  have hbase : V ∪ C ∪ F ⊆ w.low ∪ w.high :=
    union_subset (union_subset hVbase (hC.trans (sdiff_subset.trans subset_union_left)))
      (hF.trans (sdiff_subset.trans subset_union_right))
  let f (D : Finset ℕ) : ℝ := if w.grade D < p.K then (-1 : ℝ) ^ (D \ V).card else 0
  have hL : projectionKernel (w.visibleFamily p) V (V ∪ C ∪ F) =
      ∑ D ∈ Icc V (V ∪ C ∪ F), f D := by
    have he : (w.visibleFamily p).filter (fun D => V ⊆ D ∧ D ⊆ V ∪ C ∪ F) =
        (Icc V (V ∪ C ∪ F)).filter (fun D => w.grade D < p.K) := by
      ext D
      simp only [visibleFamily, mem_filter, mem_powerset, mem_Icc]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.2.trans hbase, h.2⟩, h.1⟩⟩
    rw [projectionKernel, he, sum_filter]
  have hdifference : (V ∪ C ∪ F) \ V = C ∪ F := by
    rw [union_sdiff_distrib, union_sdiff_cancel_left hCV.symm, sdiff_eq_left.mpr hFV]
  have hIcc : Icc V (V ∪ C ∪ F) = (C ∪ F).powerset.image (V ∪ ·) := by
    rw [Icc_eq_image_powerset (subset_union_left.trans subset_union_left), hdifference]
  rw [hL, hIcc, sum_image]
  · rw [sum_powerset_union hCF]
    rw [sum_comm]
    refine sum_congr rfl fun E hE => ?_
    have hEF := mem_powerset.mp hE
    have hVE : Disjoint V E := hFV.symm.mono_right hEF
    unfold selected
    by_cases he : w.grade V + w.grade E < p.K
    · rw [ite_eq_left he, toggleKernel, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      have hAC := mem_powerset.mp hA
      have hVA : Disjoint V A := hCV.symm.mono_right hAC
      have hAE : Disjoint A E := hCF.mono hAC hEF
      have hVEA : Disjoint V (A ∪ E) := disjoint_union_right.mpr ⟨hVA, hVE⟩
      have hgrade : w.grade (V ∪ (A ∪ E)) = w.grade V + w.grade A + w.grade E := by
        unfold grade
        rw [gradeSum_union w.cost hVEA, gradeSum_union w.cost hAE, add_assoc]
      have hcard : (A ∪ E).card = A.card + E.card := card_union_of_disjoint hAE
      have hdiff := union_sdiff_cancel_left hVEA
      dsimp only [f]
      rw [hgrade, hdiff, hcard, pow_add]
      by_cases hK : w.grade V + w.grade A + w.grade E < p.K
      · have hK' : gradeSum w.cost A ≤ p.K - 1 - w.grade V - w.grade E := by
          change w.grade A ≤ _; omega
        simp [hK, hK', mul_comm]
      · have hK' : ¬ gradeSum w.cost A ≤ p.K - 1 - w.grade V - w.grade E := by
          change ¬ w.grade A ≤ _; omega
        simp [hK, hK']
    · rw [ite_eq_right he]
      refine sum_eq_zero fun A hA => ?_
      have hAC := mem_powerset.mp hA
      have hVA : Disjoint V A := hCV.symm.mono_right hAC
      have hAE : Disjoint A E := hCF.mono hAC hEF
      have hVEA : Disjoint V (A ∪ E) := disjoint_union_right.mpr ⟨hVA, hVE⟩
      have hgrade : w.grade (V ∪ (A ∪ E)) = w.grade V + w.grade A + w.grade E := by
        unfold grade
        rw [gradeSum_union w.cost hVEA, gradeSum_union w.cost hAE, add_assoc]
      have hK : ¬ w.grade (V ∪ (A ∪ E)) < p.K := by rw [hgrade]; omega
      simp [f, hK]
  · intro D hD E hE hDE
    have hVD : Disjoint V D := (disjoint_union_left.mpr ⟨hCV, hFV⟩).symm.mono_right (mem_powerset.mp hD)
    have hVE : Disjoint V E := (disjoint_union_left.mpr ⟨hCV, hFV⟩).symm.mono_right (mem_powerset.mp hE)
    simpa only [union_sdiff_cancel_left hVD, union_sdiff_cancel_left hVE] using
      congrArg (fun S : Finset ℕ => S \ V) hDE

end
end LegendreFloor.RedA.ProjectionWindow

end PartProjectionSplit

section PartProjectionRules

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- Ranges and elementary bounds required of the finite tables. -/
structure ProjectionData.Rules (p : ProjectionData) : Prop where
  positive : 0 < p.b
  below : p.b < p.A
  split : p.A < p.K
  triple : p.K ≤ 3 * p.A
  pilotCut : p.R ≤ p.T
  reserveCut : p.K ≤ p.T
  empty : p.U 0 0 = 1
  capU : ∀ j s, j ≤ p.N → s ≤ p.R → |p.U j s| ≤ 1
  capZ : ∀ j h t s, j ≤ p.N → h ≤ p.T / p.A → p.K ≤ t → t ≤ p.T → s ≤ t →
    |p.Z j h t s| ≤ 1
  radius : ∀ n t, 0 ≤ p.r n t

namespace ProjectionWindow

variable (w : ProjectionWindow) (p : ProjectionData)

/-- Geometry of the graded primes, row support and reserve fractions. -/
structure Fits : Prop where
  sep : Disjoint w.low w.high
  lowRange : ∀ q ∈ w.low, p.b ≤ w.cost q ∧ w.cost q < p.A
  highRange : ∀ q ∈ w.high, p.A ≤ w.cost q ∧ w.cost q < p.K
  marks : ∀ q ∈ w.low ∪ w.high, 0 < q
  sig : ∀ m ∈ w.I, w.σ m ⊆ w.low ∪ w.high
  bounds : ∀ m ∈ w.I, 0 ≤ w.ρ m ∧ w.ρ m ≤ 1
  support : ∀ m ∈ w.I, w.ρ m ≠ 0 → w.useReserve p (w.σ m)
  scale : 0 < w.B

def outerDelta (D : Finset ℕ) : ℝ := by
  classical
  exact if w.useReserve p D ∧ p.K ≤ w.grade D then
    p.Z (w.lo D).card (w.hi D).card (w.grade D) (w.grade (w.lo D)) - w.pilotOf p D
  else 0

def internal (D : Finset ℕ) : ℝ :=
  if D ∈ w.visibleFamily p then -w.pilotOf p D else 0

def initialValue (m : ℕ) : ℝ :=
  w.pilotOf p (w.σ m) + w.ρ m * w.outerDelta p (w.σ m) + w.ρ m * w.internal p (w.σ m)

def adjustableReserve (m : ℕ) : ℝ :=
  if w.σ m ∈ w.visibleFamily p then w.ρ m else 0

variable {w p} {D : Finset ℕ}

theorem pilot_cap (hp : p.Rules) (i s : ℕ) : |p.pilot i s| ≤ 1 := by
  unfold ProjectionData.pilot
  split
  · rename_i h
    exact hp.capU i s h.1 h.2
  · norm_num

theorem low_range (hw : w.Fits p) (hD : D ⊆ w.low) :
    D.card * p.b ≤ w.grade D ∧ w.grade D ≤ D.card * (p.A-1) := by
  have h₁ : (∑ _ ∈ D, p.b) ≤ ∑ q ∈ D, w.cost q :=
    sum_le_sum fun q hq => (hw.lowRange q (hD hq)).1
  have h₂ : (∑ q ∈ D, w.cost q) ≤ ∑ _ ∈ D, (p.A-1) :=
    sum_le_sum fun q hq => Nat.le_sub_one_of_lt (hw.lowRange q (hD hq)).2
  simpa only [sum_const, smul_eq_mul, grade, gradeSum] using And.intro h₁ h₂

theorem high_range (hw : w.Fits p) (hD : D ⊆ w.high) :
    D.card * p.A ≤ w.grade D ∧ w.grade D ≤ D.card * (p.K-1) := by
  have h₁ : (∑ _ ∈ D, p.A) ≤ ∑ q ∈ D, w.cost q :=
    sum_le_sum fun q hq => (hw.highRange q (hD hq)).1
  have h₂ : (∑ q ∈ D, w.cost q) ≤ ∑ _ ∈ D, (p.K-1) :=
    sum_le_sum fun q hq => Nat.le_sub_one_of_lt (hw.highRange q (hD hq)).2
  simpa only [sum_const, smul_eq_mul, grade, gradeSum] using And.intro h₁ h₂

theorem split_label (w : ProjectionWindow) (hD : D ⊆ w.low ∪ w.high) :
    w.lo D ∪ w.hi D = D := by
  rw [lo, hi, ← inter_union_distrib_left, inter_eq_left.mpr hD]

theorem label_disjoint (hw : w.Fits p) (D : Finset ℕ) : Disjoint (w.lo D) (w.hi D) :=
  hw.sep.mono inter_subset_right inter_subset_right

theorem split_card (hw : w.Fits p) (hD : D ⊆ w.low ∪ w.high) :
    D.card = (w.lo D).card + (w.hi D).card :=
  (congrArg Finset.card (w.split_label hD)).symm.trans
    (card_union_of_disjoint (label_disjoint hw D))

theorem split_grade (hw : w.Fits p) (hD : D ⊆ w.low ∪ w.high) :
    w.grade D = w.grade (w.lo D) + w.grade (w.hi D) :=
  (congrArg w.grade (w.split_label hD)).symm.trans
    (gradeSum_union w.cost (label_disjoint hw D))

theorem card_le_grade (hp : p.Rules) (hw : w.Fits p) (hD : D ⊆ w.low ∪ w.high) :
    D.card ≤ w.grade D := by
  have h₁ : (∑ _ ∈ D, (1:ℕ)) ≤ ∑ q ∈ D, w.cost q := by
    apply sum_le_sum
    intro q hq
    rcases mem_union.mp (hD hq) with h | h
    · exact hp.positive.trans_le (hw.lowRange q h).1
    · exact (hp.positive.trans hp.below).trans_le (hw.highRange q h).1
  simpa only [sum_const, smul_eq_mul, mul_one, grade, gradeSum] using h₁

theorem outerDelta_cap (hp : p.Rules) (hw : w.Fits p) (hD : D ⊆ w.low ∪ w.high) :
    |w.outerDelta p D| ≤ 2 := by
  unfold outerDelta
  split
  · rename_i h
    have hs := split_grade hw hD
    have hcost := (high_range hw (D := w.hi D) inter_subset_right).1
    have hh : (w.hi D).card ≤ p.T / p.A :=
      (Nat.le_div_iff_mul_le (hp.positive.trans hp.below)).mpr
        (hcost.trans ((show w.grade (w.hi D) ≤ w.grade D by omega).trans h.1.2.1))
    have hz := hp.capZ _ _ _ (w.grade (w.lo D)) h.1.1 hh h.2 h.1.2.1 (by omega)
    apply (abs_sub _ _).trans
    exact (add_le_add hz (pilot_cap hp (w.lo D).card (w.grade (w.lo D)))).trans (by norm_num : (1:ℝ) + 1 ≤ 2)
  · norm_num

end ProjectionWindow

end

end LegendreFloor.RedA

end PartProjectionRules

section PartProjectionMoments

open Finset

namespace LegendreFloor.RedA

noncomputable section

/-- The high histogram, its disjoint pairs, and both low kernels. -/
structure ProjectionMoments where
  W : ℕ → ℕ → ℝ
  W2 : ℕ → ℕ → ℕ → ℕ → ℝ
  Q : ℕ → ℕ → ℕ → ℝ
  AbsQ : ℕ → ℕ → ℕ → ℝ

namespace ProjectionMoments

variable (a : ProjectionMoments) (p : ProjectionData)

/-- The nominal contribution for each low residual and each selected high set. -/
def pilotTerm (d : ℝ) (i s h y j u e x : ℕ) : ℝ :=
  let l := p.K-1-(s+y)-x
  let v := p.pilot (i+j) (s+u)
  let n := i+h+j+e
  let t := s+y+u+x
  a.W e x * ((-1:ℝ)^e * a.Q j u l * d * (p.m n t * v) +
    a.AbsQ j u l * p.r n t * |v|)

/-- Contribution of all nonvisible reserves with the selected high set fixed. -/
def extraTerm (d : ℝ) (i s h y j u e x : ℕ) : ℝ :=
  let l := p.K-1-(s+y)-x
  (-1:ℝ)^e * a.Q j u l * d *
    ∑ f ∈ range (p.T/p.A+1), ∑ v ∈ range (p.T+1),
      a.W2 e x f v * p.correction (i+j) (s+u) (h+e+f) (y+x+v)

def pilotSum (d : ℝ) (i s h y : ℕ) : ℝ :=
  ∑ j ∈ range (p.N+1), ∑ u ∈ range (p.T+1),
    ∑ e ∈ range 3, ∑ x ∈ range (p.K-(s+y)), a.pilotTerm p d i s h y j u e x

def extraSum (d : ℝ) (i s h y : ℕ) : ℝ :=
  ∑ j ∈ range (p.N+1), ∑ u ∈ range (p.T+1),
    ∑ e ∈ range 3, ∑ x ∈ range (p.K-(s+y)), a.extraTerm p d i s h y j u e x

def diagonal (p : ProjectionData) (d : ℝ) (i s h y : ℕ) : ℝ :=
  if i+h = 0 then 0 else d * p.L (i+h) (s+y) * p.pilot i s

def total (d : ℝ) (i s h y : ℕ) : ℝ :=
  a.pilotSum p d i s h y + a.extraSum p d i s h y - diagonal p d i s h y

/-- Only an upper bound on the unsigned kernel is needed. -/
structure Close (δ : ℝ) : Prop where
  high : ∀ e x, e ≤ 2 → x < p.K → 0 ≤ a.W e x ∧ |a.W e x - p.W e x| ≤ δ
  pairs : ∀ e x f v, e ≤ 2 → x < p.K → f ≤ p.T / p.A → v ≤ p.T →
    |a.W2 e x f v - p.W e x * p.W f v| ≤ δ
  signed : ∀ j u l, j ≤ p.N → u ≤ p.T → l < p.K → |a.Q j u l - p.Q j u l| ≤ δ
  major : ∀ j u l, j ≤ p.N → u ≤ p.T → l < p.K → a.AbsQ j u l ≤ p.AbsQ j u l + δ

end ProjectionMoments

end

end LegendreFloor.RedA

end PartProjectionMoments

section PartProjectionWeights

open Finset

namespace LegendreFloor.RedA
noncomputable section

/-- The prime and composite parts of a finite row set. -/
def primeRows (I : Finset ℕ) : Finset ℕ := I.filter Nat.Prime

def compositeRows (I : Finset ℕ) : Finset ℕ := I.filter (fun m => ¬ m.Prime)

/-- A test has either no retained multiple or a nonempty visible label
describing all its retained multiples. -/
def VisibleTests (R : Finset ℕ) (H : ℕ → Finset ℕ) (visible : Finset (Finset ℕ))
    (test : ℕ → Prop) : Prop :=
  ∀ d, 1 < d → test d →
    (∀ m ∈ R, ¬ d ∣ m) ∨
      ∃ V ∈ visible, V ≠ ∅ ∧ ∀ m ∈ R, (d ∣ m ↔ V ⊆ H m)

private theorem sum_filter_eq_sum_filter_subset {I R : Finset ℕ} (hRI : R ⊆ I)
    (g : ℕ → ℝ) (hzero : ∀ m ∈ I, m ∉ R → g m = 0)
    (p : ℕ → Prop) [DecidablePred p] :
    (∑ m ∈ I.filter p, g m) = ∑ m ∈ R.filter p, g m := by
  symm
  refine sum_subset (filter_subset_filter _ hRI) ?_
  intro m hm hnot
  obtain ⟨hmI, hp⟩ := mem_filter.mp hm
  exact hzero m hmI (fun hR => hnot (mem_filter.mpr ⟨hR, hp⟩))

private theorem corrected_test_zero {I R : Finset ℕ} {H : ℕ → Finset ℕ}
    {visible : Finset (Finset ℕ)} {test : ℕ → Prop} {g : ℕ → ℝ}
    (hRI : R ⊆ I) (hzero : ∀ m ∈ I, m ∉ R → g m = 0)
    (hvan : ∀ V ∈ visible, V ≠ ∅ → projectionMoment R H g V = 0)
    (hTest : VisibleTests R H visible test) {d : ℕ} (hd : 1 < d) (ht : test d) :
    (∑ m ∈ I.filter (fun m => d ∣ m), g m) = 0 := by
  rw [sum_filter_eq_sum_filter_subset hRI g hzero]
  rcases hTest d hd ht with h | ⟨V, hV, hne, hsig⟩
  · exact sum_eq_zero fun m hm => ((h m (mem_filter.mp hm).1) (mem_filter.mp hm).2).elim
  · have he : R.filter (fun m => d ∣ m) = R.filter (fun m => V ⊆ H m) := by
      refine filter_congr fun m hm => ?_
      exact hsig m hm
    rw [he]
    exact hvan V hV hne

/-- A balanced signed function gives bounded weights with exact test counts. -/
theorem exact_weights_of_balanced
    (I R U : Finset ℕ) (H : ℕ → Finset ℕ) (visible : Finset (Finset ℕ))
    (g : ℕ → ℝ) (test : ℕ → Prop) (δ b : ℝ)
    (hRI : R ⊆ I) (hUI : U ⊆ I)
    (hcap : ∀ m ∈ R, |g m| ≤ 1)
    (hvan : ∀ V ∈ visible, V ≠ ∅ → projectionMoment R H g V = 0)
    (hTest : VisibleTests R H visible test)
    (hPrimeTest : ∀ d, 1 < d → test d → ∀ m ∈ primeRows I, ¬ d ∣ m)
    (hδ : 0 < δ)
    (hG : 0 < ∑ m ∈ compositeRows R, g m)
    (hP : (primeRows I).card ≤ (1-δ) * ∑ m ∈ compositeRows R, g m)
    (hU : b ≤ δ * (compositeRows U).card) :
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ I, m.Prime → w m = 0) ∧
      (∀ d, 0 < d → test d →
        (∑ m ∈ I.filter (fun m => d ∣ m), w m) = (I.filter (fun m => d ∣ m)).card) ∧
      b ≤ ∑ m ∈ U, w m := by
  let G := ∑ m ∈ compositeRows R, g m
  let scale := ((primeRows I).card : ℝ) / G
  have hscale₀ : 0 ≤ scale := by dsimp [scale]; exact div_nonneg (Nat.cast_nonneg _) hG.le
  have hscaleδ : scale ≤ 1 - δ := (div_le_iff₀ hG).mpr hP
  have hscale₁ : scale ≤ 1 := by linarith only [hscaleδ, hδ]
  let g' : ℕ → ℝ := fun m => if m ∈ R then g m else 0
  have hzero' (m : ℕ) (_ : m ∈ I) (hmR : m ∉ R) : g' m = 0 := by simp [g', hmR]
  have hg' (m : ℕ) (_ : m ∈ I) : |g' m| ≤ 1 := by
    by_cases hm : m ∈ R
    · simpa [g', hm] using hcap m hm
    · simp [g', hm]
  have hvan' (V : Finset ℕ) (hV : V ∈ visible) (hVne : V ≠ ∅) :
      projectionMoment R H g' V = 0 := by
    unfold projectionMoment
    refine (sum_congr rfl (fun m hm => ?_)).trans (hvan V hV hVne)
    simp [g', (mem_filter.mp hm).1]
  have hG' : (∑ m ∈ compositeRows I, g' m) = G := by
    unfold compositeRows
    rw [sum_filter_eq_sum_filter_subset hRI g' hzero']
    exact sum_congr rfl fun m hm => by simp [g', (mem_filter.mp hm).1]
  let w (m : ℕ) : ℝ := if m ∈ I then if m.Prime then 0 else 1 + scale * g' m else 1
  have hcomp (m : ℕ) (hm : m ∈ I) (hn : ¬m.Prime) : w m = 1 + scale * g' m := by simp [w, hm, hn]
  have hp0 (m : ℕ) (hm : m ∈ I) (hp : m.Prime) : w m = 0 := by simp [w, hm, hp]
  have hlower (m : ℕ) (hm : m ∈ I) (hn : ¬m.Prime) : δ ≤ w m := by
    rw [hcomp m hm hn]
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (hg' m hm)).1 hscale₀
    linarith only [h, hscaleδ]
  have hnonneg (m : ℕ) : 0 ≤ w m ∧ w m ≤ 2 := by
    by_cases hm : m ∈ I
    · by_cases hp : m.Prime
      · rw [hp0 m hm hp]
        norm_num
      · refine ⟨hδ.le.trans (hlower m hm hp), ?_⟩
        rw [hcomp m hm hp]
        have h := mul_le_mul_of_nonneg_left (abs_le.mp (hg' m hm)).2 hscale₀
        linarith only [h, hscale₁]
    · simp [w, hm]
  have hsumComp (J : Finset ℕ) (hJI : J ⊆ I) (hcompJ : ∀ m ∈ J, ¬m.Prime) :
      (∑ m ∈ J, w m) = (J.card : ℝ) + scale * ∑ m ∈ J, g' m := by
    calc
      _ = ∑ m ∈ J, (1 + scale * g' m) := sum_congr rfl fun m hm => hcomp m (hJI hm) (hcompJ m hm)
      _ = _ := by simp [sum_add_distrib, mul_sum]
  have hsumAll : (∑ m ∈ I, w m) = (I.card : ℝ) := by
    have he := sum_filter_add_sum_filter_not (s := I) (p := Nat.Prime) (f := w)
    change (∑ m ∈ primeRows I, w m) + (∑ m ∈ compositeRows I, w m) = _ at he
    have hzeroPrime : (∑ m ∈ primeRows I, w m) = 0 :=
      sum_eq_zero (fun m hm => hp0 m (mem_filter.mp hm).1 (mem_filter.mp hm).2)
    rw [← he, hzeroPrime, zero_add, hsumComp (compositeRows I) (filter_subset _ _) (fun m hm => (mem_filter.mp hm).2), hG']
    have hcount : ((primeRows I).card : ℝ) + (compositeRows I).card = I.card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := I) (p := Nat.Prime))
    have hscaleG : scale * G = (primeRows I).card := by
      have hG₀ : G ≠ 0 := hG.ne'
      dsimp only [scale]
      exact div_mul_cancel₀ _ hG₀
    linarith only [hscaleG, hcount]
  refine ⟨w, hnonneg, hp0, ?_, ?_⟩
  · intro d hd htd
    by_cases h : d = 1
    · subst d
      simpa using hsumAll
    · have hd' : 1 < d := by omega
      let J := I.filter (fun m => d ∣ m)
      have hJL (m : ℕ) (hm : m ∈ J) : ¬m.Prime := fun hp =>
        (hPrimeTest d hd' htd m (mem_filter.mpr ⟨(mem_filter.mp hm).1, hp⟩)) (mem_filter.mp hm).2
      rw [hsumComp J (filter_subset _ _) hJL, corrected_test_zero hRI hzero' hvan' hTest hd' htd]
      ring
  · calc
      _ ≤ δ * (compositeRows U).card := hU
      _ = ∑ _m ∈ compositeRows U, δ := by simp; ring
      _ ≤ ∑ m ∈ compositeRows U, w m := sum_le_sum fun m hm =>
        hlower m (hUI (mem_filter.mp hm).1) (mem_filter.mp hm).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => (hnonneg m).1

/-- Exact signed-moment balancing yields bounded weights that kill all primes. -/
theorem exact_weights_of_reserves
    (I R U : Finset ℕ) (H : ℕ → Finset ℕ) (visible : Finset (Finset ℕ))
    (g ρ : ℕ → ℝ) (test : ℕ → Prop) (δ b : ℝ)
    (hRI : R ⊆ I) (hUI : U ⊆ I)
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible)
    (hEmpty : ∅ ∈ visible)
    (hcap : ∀ m ∈ I, 0 ≤ ρ m ∧ |g m| + ρ m ≤ 1)
    (hzero : ∀ m ∈ I, m ∉ R → g m = 0 ∧ ρ m = 0)
    (hprime : ∀ m ∈ primeRows I, H m = ∅)
    (hbudget : ∀ V ∈ visible, V ≠ ∅ →
      |mobiusProjection I H visible g V| ≤ labelReserve I H ρ V)
    (hTest : VisibleTests R H visible test)
    (hPrimeTest : ∀ d, 1 < d → test d → ∀ m ∈ primeRows I, ¬ d ∣ m)
    (hδ : 0 < δ)
    (hG : 0 < mobiusProjection I H visible g ∅ - ∑ m ∈ primeRows I, g m)
    (hP : (primeRows I).card ≤
      (1-δ) * (mobiusProjection I H visible g ∅ - ∑ m ∈ primeRows I, g m))
    (hU : b ≤ δ * (compositeRows U).card) :
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ I, m.Prime → w m = 0) ∧
      (∀ d, 0 < d → test d →
        (∑ m ∈ I.filter (fun m => d ∣ m), w m) = (I.filter (fun m => d ∣ m)).card) ∧
      b ≤ ∑ m ∈ U, w m := by
  obtain ⟨g', hg', hsame, hvan, htotal⟩ := balance_visible I H visible g ρ hdown hEmpty hcap hbudget

  have hzero' (m : ℕ) (hm : m ∈ I) (hmR : m ∉ R) : g' m = 0 := by
    rw [hsame m (Or.inl (hzero m hm hmR).2), (hzero m hm hmR).1]
  have hprimetotal : (∑ m ∈ primeRows I, g' m) = ∑ m ∈ primeRows I, g m :=
    sum_congr rfl fun m hm => hsame m (Or.inr (Or.inl (hprime m hm)))
  have hG' : (∑ m ∈ compositeRows R, g' m) =
      mobiusProjection I H visible g ∅ - ∑ m ∈ primeRows I, g m := by
    have he := sum_filter_add_sum_filter_not (s := I) (p := Nat.Prime) (f := g')
    change (∑ m ∈ primeRows I, g' m) + (∑ m ∈ compositeRows I, g' m) = _ at he
    rw [hprimetotal, htotal] at he
    change (∑ m ∈ primeRows I, g m) + (∑ m ∈ I.filter (fun m => ¬m.Prime), g' m) = _ at he
    rw [sum_filter_eq_sum_filter_subset hRI g' hzero'] at he
    change (∑ m ∈ primeRows I, g m) + (∑ m ∈ compositeRows R, g' m) = _ at he
    linarith only [he]
  refine exact_weights_of_balanced I R U H visible g' test δ b hRI hUI
    (fun m hm => hg' m (hRI hm)) ?_ hTest hPrimeTest hδ (by rwa [hG']) (by rwa [hG']) hU
  intro V hV hne
  have hh := hvan V hV hne
  unfold projectionMoment at *
  rwa [sum_filter_eq_sum_filter_subset hRI g' hzero'] at hh

/-- The problem's window of consecutive integers. -/
def modelWindow (n : ℕ) : Finset ℕ := Ioc (n^2) (n^2 + 2*n)

/-- The subset of the window used in the final positive mass condition. -/
def modelU (n : ℕ) : Finset ℕ :=
  (modelWindow n).filter (fun m => n ≤ m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 3)

theorem tested_lt_prime_window {n d m : ℕ} (hn : 3 ≤ n) (hd : 1 < d)
    (hD : d^5 ≤ (n+1)^2) (hm : m ∈ primeRows (modelWindow n)) : ¬ d ∣ m := by
  have hp : m.Prime := (mem_filter.mp hm).2
  have hmn : n^2 < m := (mem_Ioc.mp (mem_filter.mp hm).1).1
  have hdn : d ≤ n := by
    by_contra! hn'
    have h₁ : (n+1)^5 ≤ d^5 := Nat.pow_le_pow_left (by omega) _
    exact (Nat.pow_lt_pow_right (by omega : 1 < n+1) (by decide : 2 < 5)).not_ge (h₁.trans hD)
  intro hdiv
  rcases (Nat.dvd_prime hp).mp hdiv with rfl | rfl
  · omega
  · nlinarith

/-- Conditional finite form of the requested exact-divisor model. -/
theorem model_weights_of_reserves
    (n : ℕ) (hn : 3 ≤ n) (R : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g ρ : ℕ → ℝ) (δ c : ℝ)
    (hRI : R ⊆ modelWindow n)
    (hdown : ∀ ⦃V D⦄, V ∈ visible → D ⊆ V → D ∈ visible)
    (hEmpty : ∅ ∈ visible)
    (hcap : ∀ m ∈ modelWindow n, 0 ≤ ρ m ∧ |g m| + ρ m ≤ 1)
    (hzero : ∀ m ∈ modelWindow n, m ∉ R → g m = 0 ∧ ρ m = 0)
    (hprime : ∀ m ∈ primeRows (modelWindow n), H m = ∅)
    (hbudget : ∀ V ∈ visible, V ≠ ∅ →
      |mobiusProjection (modelWindow n) H visible g V| ≤ labelReserve (modelWindow n) H ρ V)
    (hTest : VisibleTests R H visible (fun d => d^5 ≤ (n+1)^2))
    (hδ : 0 < δ)
    (hG : 0 < mobiusProjection (modelWindow n) H visible g ∅ - ∑ m ∈ primeRows (modelWindow n), g m)
    (hP : (primeRows (modelWindow n)).card ≤ (1-δ) *
      (mobiusProjection (modelWindow n) H visible g ∅ - ∑ m ∈ primeRows (modelWindow n), g m))
    (hU : c * n / Real.log n ≤ δ * (compositeRows (modelU n)).card) :
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ modelWindow n, m.Prime → w m = 0) ∧
      (∀ d : ℕ, 0 < d → d^5 ≤ (n+1)^2 →
        (∑ m ∈ (modelWindow n).filter (fun m => d ∣ m), w m) =
          ((modelWindow n).filter (fun m => d ∣ m)).card) ∧
      c * n / Real.log n ≤ ∑ m ∈ modelU n, w m := by
  exact exact_weights_of_reserves (modelWindow n) R (modelU n) H visible g ρ
    (fun d => d^5 ≤ (n+1)^2) δ _ hRI (filter_subset _ _) hdown hEmpty hcap hzero hprime hbudget
    hTest (fun d hd hD m hm => tested_lt_prime_window hn hd hD hm) hδ hG hP hU

/-- A global prime bound and a strict signed-mass margin give the physical
weights directly from the balanced retained rows. -/
theorem model_weights_of_balanced
    (n : ℕ) (hn : 3 ≤ n) (R : Finset ℕ) (H : ℕ → Finset ℕ)
    (visible : Finset (Finset ℕ)) (g : ℕ → ℝ) (B P₀ P c : ℝ)
    (hRI : R ⊆ modelWindow n)
    (hcap : ∀ m ∈ R, |g m| ≤ 1)
    (hvan : ∀ V ∈ visible, V ≠ ∅ → projectionMoment R H g V = 0)
    (hTest : VisibleTests R H visible (fun d => d^5 ≤ (n+1)^2))
    (hB : 0 < B) (hP₀ : 0 ≤ P₀) (hP : P₀ < P)
    (hPrime : (primeRows (modelWindow n)).card ≤ P₀ * B)
    (hmass : 2 * P * B ≤ ∑ m ∈ R, g m)
    (hU : c * n / Real.log n ≤ (1 - P₀ / (2 * P - P₀)) * (compositeRows (modelU n)).card) :
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ modelWindow n, m.Prime → w m = 0) ∧
      (∀ d : ℕ, 0 < d → d^5 ≤ (n+1)^2 →
        (∑ m ∈ (modelWindow n).filter (fun m => d ∣ m), w m) =
          ((modelWindow n).filter (fun m => d ∣ m)).card) ∧
      c * n / Real.log n ≤ ∑ m ∈ modelU n, w m := by
  let δ : ℝ := 1 - P₀ / (2*P - P₀)
  let G := ∑ m ∈ compositeRows R, g m
  have hcoeff : 0 < 2*P - P₀ := by linarith only [hP, hP₀]
  have hδ : 0 < δ := by
    dsimp only [δ]
    rw [sub_pos, div_lt_one hcoeff]
    linarith only [hP]
  have hδ' : 0 ≤ 1 - δ := by
    dsimp only [δ]
    rw [sub_sub_cancel]
    positivity
  have hcard : (primeRows R).card ≤ (primeRows (modelWindow n)).card :=
    card_le_card (filter_subset_filter _ hRI)
  have hprimeR : (∑ m ∈ primeRows R, g m) ≤ P₀ * B := by
    calc
      _ ≤ ∑ _m ∈ primeRows R, (1 : ℝ) :=
        sum_le_sum fun m hm => (le_abs_self _).trans (hcap m (mem_filter.mp hm).1)
      _ = (primeRows R).card := by simp
      _ ≤ (primeRows (modelWindow n)).card := by exact_mod_cast hcard
      _ ≤ _ := hPrime
  have hsplit := sum_filter_add_sum_filter_not (s := R) (p := Nat.Prime) (f := g)
  change (∑ m ∈ primeRows R, g m) + G = _ at hsplit
  have hG : (2*P - P₀) * B ≤ G := by linarith only [hmass, hprimeR, hsplit]
  have hGpos : 0 < G := (mul_pos hcoeff hB).trans_le hG
  have hscale : (primeRows (modelWindow n)).card ≤ (1 - δ) * G := by
    refine hPrime.trans ?_
    calc
      _ = (1 - δ) * ((2*P - P₀) * B) := by
        dsimp only [δ]
        rw [sub_sub_cancel, ← mul_assoc, div_mul_cancel₀ _ hcoeff.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hG hδ'
  exact exact_weights_of_balanced (modelWindow n) R (modelU n) H visible g (fun d => d^5 ≤ (n+1)^2)
    δ _ hRI (filter_subset _ _) hcap hvan hTest
    (fun d hd hD m hm => tested_lt_prime_window hn hd hD hm) hδ hGpos hscale hU

end
end LegendreFloor.RedA

end PartProjectionWeights

section PartSignatureCounts

open Filter Finset
open scoped Topology

namespace LegendreFloor.RedA

noncomputable section

theorem interval_multiples_card_le {rows : Finset ℕ} {a H d : ℕ}
    (hrows : rows ⊆ Ioc a (a+H)) (hd : 0 < d) :
    ((rows.filter (d ∣ ·)).card : ℝ) ≤ (H : ℝ) / d + 1 := by
  let A := a / d
  let B := (a+H) / d
  have hcard : (rows.filter (d ∣ ·)).card ≤ B - A := by
    rw [← Nat.card_Ioc]
    apply card_le_card_of_injOn (fun m => m / d)
    · intro m hm
      obtain ⟨hm, hdiv⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (hrows hm)
      refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hhi⟩
      by_contra! h
      have hle := (Nat.mul_le_mul_right d h).trans (Nat.div_mul_le_self a d)
      rw [Nat.div_mul_cancel hdiv] at hle
      omega
    · intro x hx y hy he
      exact (Nat.div_mul_cancel (mem_filter.mp hx).2).symm.trans
        ((congrArg (fun z : ℕ => z * d) he).trans (Nat.div_mul_cancel (mem_filter.mp hy).2))
  have hbound : (B - A) * d ≤ H + d := by
    have hB := Nat.div_mul_le_self (a+H) d
    have hA := Nat.div_add_mod a d
    have hr := Nat.mod_lt a hd
    change B * d ≤ a + H at hB
    change d * A + a % d = a at hA
    rw [mul_comm d A] at hA
    rw [Nat.sub_mul]
    omega
  have hreal : ((B - A : ℕ) : ℝ) * d ≤ H + d := by exact_mod_cast hbound
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (H : ℝ) / d + 1 := by
      have hi := (le_div_iff₀ hd').mpr hreal
      rwa [add_div, div_self hd'.ne'] at hi

def omittedSquareRows (rows marked : Finset ℕ) : Finset ℕ :=
  rows.filter fun m => ∃ p ∈ marked, p^2 ∣ m

private theorem marked_inv_sq_sum_le {marked : Finset ℕ} {L U : ℕ}
    (hL : 2 ≤ L) (hP : marked ⊆ Icc L U) :
    (∑ p ∈ marked, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / ((L : ℝ)-1) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  by_cases hLU : L ≤ U
  · have hsub : marked ⊆ Ioc (L-1) U := by
      intro p hp
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hP hp)
      exact mem_Ioc.mpr ⟨by omega,hhi⟩
    calc
      _ ≤ ∑ p ∈ Ioc (L-1) U, (1 : ℝ) / (p : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 / ((L : ℝ)-1) := by
        have he := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := L - 1) (n := U)
          (by omega) (by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one] at he
        simp only [one_div]
        exact he.trans (sub_le_self _ (by positivity))
  · have hempty : marked = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hLU ((mem_Icc.mp (hP hp)).1.trans (mem_Icc.mp (hP hp)).2)
    simpa [hempty] using (show 0 ≤ (1 : ℝ) / ((L : ℝ)-1) by positivity)

theorem omittedSquareRows_card_le {rows marked : Finset ℕ} {a H L U : ℕ}
    (hrows : rows ⊆ Ioc a (a+H)) (hL : 2 ≤ L) (hP : marked ⊆ Icc L U) :
    ((omittedSquareRows rows marked).card : ℝ) ≤ (H : ℝ) / ((L : ℝ)-1) + U := by
  have hdecomp :
      omittedSquareRows rows marked = marked.biUnion (fun p => rows.filter (p^2 ∣ ·)) := by
    ext m
    constructor
    · intro hm
      obtain ⟨hw, p, hp, hd⟩ := mem_filter.mp hm
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hw,hd⟩⟩
    · intro hm
      obtain ⟨p,hp,hm⟩ := mem_biUnion.mp hm
      obtain ⟨hw,hd⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨hw,p,hp,hd⟩
  have hcount : marked.card ≤ U := by
    have hsub : marked ⊆ Ioc 0 U := by
      intro p hp
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hP hp)
      exact mem_Ioc.mpr ⟨by omega,hhi⟩
    simpa only [Nat.card_Ioc, Nat.sub_zero] using card_le_card hsub
  calc
    _ ≤ ∑ p ∈ marked, ((rows.filter (p^2 ∣ ·)).card : ℝ) := by
      rw [hdecomp]
      exact_mod_cast (card_biUnion_le (s := marked) (t := fun p => rows.filter (p^2 ∣ ·)))
    _ ≤ ∑ p ∈ marked, ((H : ℝ) / (p : ℝ)^2 + 1) := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_Icc.mp (hP hp)).1
      have hp0 : 0 < p := by omega
      simpa using interval_multiples_card_le hrows (pow_pos hp0 2)
    _ = (H : ℝ) * (∑ p ∈ marked, 1 / (p : ℝ)^2) + marked.card := by
      rw [sum_add_distrib, mul_sum]
      simp only [mul_one_div, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      rw [← mul_one_div]
      exact add_le_add (mul_le_mul_of_nonneg_left (marked_inv_sq_sum_le hL hP) (by positivity))
        (by exact_mod_cast hcount)

theorem log_div_rpow_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ => Real.log x / x^α) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero

theorem log_square_div_rpow_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ)^2) / ((n : ℝ)^2)^α) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_two] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact (log_div_rpow_tendsto hα).comp ht

theorem omittedSquareRows_card_le_power {rows marked : Finset ℕ} {n : ℕ} {α β : ℝ}
    (hlarge : 2 ≤ ((n : ℝ)^2)^α) (hrows : rows ⊆ Ioc (n^2) (n^2+2*n))
    (hP : ∀ p ∈ marked, ((n : ℝ)^2)^α ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ)^2)^β) :
    ((omittedSquareRows rows marked).card : ℝ) ≤
      4*(n : ℝ)/((n : ℝ)^2)^α + ((n : ℝ)^2)^β := by
  let X := (n : ℝ)^2
  let L := ⌈X^α⌉₊
  let U := ⌊X^β⌋₊
  have hLX : X^α ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 2 ≤ L := by
    exact_mod_cast hlarge.trans hLX
  have hP' : marked ⊆ Icc L U := by
    intro p hp
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hP p hp).1, Nat.le_floor (hP p hp).2⟩
  have hgap : X^α / 2 ≤ (L : ℝ)-1 := by linarith
  have hx : 0 < X^α / 2 := by linarith
  refine (omittedSquareRows_card_le hrows hL hP').trans ?_
  rw [Nat.cast_mul, Nat.cast_ofNat]
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤ 2*(n : ℝ) by positivity) hx hgap
  have hU : (U : ℝ) ≤ X^β := Nat.floor_le (Real.rpow_nonneg (sq_nonneg _) _)
  refine (add_le_add hdiv hU).trans (le_of_eq ?_)
  dsimp only [X]
  ring

theorem omittedSquareRows_negligible {α β ε : ℝ} (hα : 0 < α) (hβ : β < 1/2)
    (hε : 0 < ε) (rows marked : ℕ → Finset ℕ)
    (hwindow : ∀ᶠ n : ℕ in atTop, rows n ⊆ Ioc (n^2) (n^2+2*n))
    (hP : ∀ᶠ n : ℕ in atTop, ∀ p ∈ marked n,
      ((n : ℝ)^2)^α ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ)^2)^β) :
    ∀ᶠ n : ℕ in atTop,
      ((omittedSquareRows (rows n) (marked n)).card : ℝ) ≤ ε * ((n : ℝ)/Real.log n) := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^(2*α)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2*α)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog₁ := ((log_div_rpow_tendsto (by positivity : 0 < 2*α)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_lt_nhds (by linarith : (0 : ℝ) < ε/8))
  have hlog₂ := ((log_div_rpow_tendsto (by linarith : 0 < 1-2*β)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_lt_nhds (by linarith : (0 : ℝ) < ε/2))
  filter_upwards [hpow.eventually_ge_atTop 2, hwindow, hP,
    eventually_ge_atTop (2 : ℕ), hlog₁, hlog₂] with n hnα hw hp hn hl₁ hl₂
  let x := (n : ℝ)
  have hn' : 1 < x := by
    dsimp [x]
    exact_mod_cast (show 1 < n by omega)
  have hx : 0 < x := zero_lt_one.trans hn'
  have hlog : 0 < Real.log x := Real.log_pos hn'
  have hpow₁ : (x^2)^α = x^(2*α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
  have hpow₂ : (x^2)^β = x^(2*β) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hx.le]
  have hpow₃ : x^(2*β)*x^(1-2*β) = x := by
    rw [← Real.rpow_add hx, show 2*β+(1-2*β)=1 by ring, Real.rpow_one]
  have hupper : x^(2*β) * Real.log x = (Real.log x / x^(1-2*β))*x := by
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff (Real.rpow_pos_of_pos hx (1-2*β)).ne').mpr
    rw [mul_right_comm, hpow₃, mul_comm]
  have hlarge : 2 ≤ (x^2)^α := by rwa [hpow₁]
  have hcnt := omittedSquareRows_card_le_power hlarge hw hp
  change _ ≤ ε * (x / Real.log x)
  apply hcnt.trans
  change 4*x/(x^2)^α + (x^2)^β ≤ ε * (x / Real.log x)
  rw [hpow₁, hpow₂, ← mul_div_assoc, le_div_iff₀ hlog]
  change Real.log x / x^(2*α) < ε/8 at hl₁
  change Real.log x / x^(1-2*β) < ε/2 at hl₂
  calc
    (4*x/x^(2*α) + x^(2*β)) * Real.log x =
        (4*(Real.log x / x^(2*α)) + Real.log x / x^(1-2*β))*x := by
      rw [add_mul, add_mul, hupper]
      ring
    _ ≤ ε*x := mul_le_mul_of_nonneg_right (by linarith) hx.le

private theorem cast_card_filter_eq_sum {τ : Type*} (s : Finset τ) (p : τ → Prop)
    [DecidablePred p] : ((s.filter p).card : ℝ) = ∑ i ∈ s, if p i then (1 : ℝ) else 0 := by
  rw [← sum_filter]
  simp

/-- The total loss over labels is bounded by the number of labels a row can carry. -/
theorem signatureLoss_sum_le {κ : Type*} [DecidableEq κ] (rows : Finset ℕ)
    (A : Finset κ) (labels : ℕ → Finset κ) (M : ℕ)
    (hM : ∀ m ∈ rows, (labels m).card ≤ M) :
    (∑ a ∈ A, ((rows.filter (fun m => a ∈ labels m)).card : ℝ)) ≤ M * rows.card := by
  calc
    _ = ∑ m ∈ rows, ((A.filter (fun a => a ∈ labels m)).card : ℝ) := by
      simp only [cast_card_filter_eq_sum]
      exact sum_comm
    _ ≤ ∑ _m ∈ rows, (M : ℝ) := by
      apply sum_le_sum
      intro m hm
      exact_mod_cast (card_le_card (show A.filter (fun a => a ∈ labels m) ⊆ labels m from
        fun _ ha => (mem_filter.mp ha).2)).trans (hM m hm)
    _ = _ := by simp [mul_comm]

theorem weightedMarkov_filter_le {κ : Type*} (A : Finset κ)
    (weight loss : κ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hloss : ∀ a ∈ A, 0 ≤ loss a) :
    (∑ a ∈ A.filter (fun a => δ * weight a < loss a), weight a) ≤
      (∑ a ∈ A, loss a) / δ := by
  rw [le_div_iff₀ hδ, mul_comm, mul_sum]
  refine (sum_le_sum fun a ha => (mem_filter.mp ha).2.le).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a ha _ => hloss a ha)

/-- A label is exceptional if its row loss exceeds the specified multiple of its weight. -/
theorem signatureLoss_badMass_le {κ : Type*} [DecidableEq κ] (rows : Finset ℕ)
    (A : Finset κ) (labels : ℕ → Finset κ) (weight : κ → ℝ) (M : ℕ)
    (hM : ∀ m ∈ rows, (labels m).card ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    (∑ a ∈ A.filter (fun a => δ * weight a < ((rows.filter (fun m => a ∈ labels m)).card : ℝ)),
      weight a) ≤ (M : ℝ) * rows.card / δ :=
  (weightedMarkov_filter_le A weight _ hδ (fun _ _ => by positivity)).trans
    (div_le_div_of_nonneg_right (signatureLoss_sum_le rows A labels M hM) hδ.le)

end
end LegendreFloor.RedA

end PartSignatureCounts

section PartProjectionTests

open Finset Filter
open scoped Topology

namespace LegendreFloor.RedA
noncomputable section

/-- The marked prime divisors of a row. -/
def markedSignature (marked : Finset ℕ) (m : ℕ) : Finset ℕ := marked.filter (fun p => p ∣ m)

/-- Labels with total grade below the test threshold. -/
def visibleLabels (marked : Finset ℕ) (grade : ℕ → ℕ) (K : ℕ) : Finset (Finset ℕ) :=
  marked.powerset.filter (fun V => gradeSum grade V < K)

theorem visibleLabels_down {marked : Finset ℕ} {grade : ℕ → ℕ} {K : ℕ}
    {V D : Finset ℕ} (hV : V ∈ visibleLabels marked grade K) (hDV : D ⊆ V) :
    D ∈ visibleLabels marked grade K := by
  have h := mem_filter.mp hV
  refine mem_filter.mpr ⟨mem_powerset.mpr (hDV.trans (mem_powerset.mp h.1)), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hDV (fun _ _ _ => Nat.zero_le _)).trans_lt h.2

theorem empty_mem_visibleLabels (marked : Finset ℕ) (grade : ℕ → ℕ) {K : ℕ} (hK : 0 < K) :
    ∅ ∈ visibleLabels marked grade K := by simp [visibleLabels, hK]

theorem markedSignature_prime {marked : Finset ℕ} (hprime : ∀ p ∈ marked, p.Prime)
    {m : ℕ} (hm : m.Prime) (hnot : m ∉ marked) :
    markedSignature marked m = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hp' := mem_filter.mp hp
  rcases (Nat.dvd_prime hm).mp hp'.2 with h | rfl
  · exact (hprime p hp'.1).ne_one h
  · exact hnot hp'.1

private theorem label_exp_le {n K : ℕ} {grade : ℕ → ℕ}
    (V : Finset ℕ) (hgrade : ∀ p ∈ V, n ^ (2 * grade p) ≤ p ^ (5*K)) :
    n ^ (2 * gradeSum grade V) ≤ (∏ p ∈ V, p) ^ (5*K) := by
  unfold gradeSum
  rw [mul_sum, ← prod_pow_eq_pow_sum, ← prod_pow]
  exact prod_le_prod hgrade

/-- Deleting the cutoff band makes all retained tests exact visible-label tests. -/
theorem visibleTests_marked {n K : ℕ} {R marked : Finset ℕ} {grade : ℕ → ℕ}
    (hn : 3 ≤ n) (hK : 0 < K) (hR : R ⊆ modelWindow n)
    (hgrade : ∀ p ∈ marked, n ^ (2 * grade p) ≤ p ^ (5*K))
    (hmarks : ∀ m ∈ R, ∀ p, p.Prime → p ∣ m → p^5 ≤ (n+1)^2 → p ∈ marked)
    (hnoSquare : ∀ m ∈ R, ∀ p ∈ marked, ¬ p*p ∣ m)
    (hcut : ∀ m ∈ R, ∀ d, n^2 ≤ d^5 → d^5 ≤ (n+1)^2 → ¬ d ∣ m) :
    VisibleTests R (markedSignature marked) (visibleLabels marked grade K)
      (fun d => d^5 ≤ (n+1)^2) := by
  intro d hd htest
  by_cases h : ∀ m ∈ R, ¬ d ∣ m
  · exact Or.inl h
  · push Not at h
    obtain ⟨m₀, hm₀, hd₀⟩ := h
    have hdd : d ^ 5 < n ^ 2 := lt_of_not_ge fun hc => hcut m₀ hm₀ d hc htest hd₀
    have hvsub : d.primeFactors ⊆ marked := by
      intro p hp
      obtain ⟨hpP, hpD, _⟩ := Nat.mem_primeFactors.mp hp
      have hpLe : p ≤ d := Nat.le_of_dvd (by omega) hpD
      exact hmarks m₀ hm₀ p hpP (hpD.trans hd₀) ((Nat.pow_le_pow_left hpLe _).trans htest)
    have hsq : Squarefree d := by
      refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpd => ?_
      have hpm : p ∣ d := (dvd_mul_right p p).trans hpd
      have hmark := hvsub (hp.mem_primeFactors hpm (by omega))
      exact hnoSquare m₀ hm₀ p hmark (hpd.trans hd₀)
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    have hV : gradeSum grade d.primeFactors < K := by
      by_contra! he
      have hpower := label_exp_le d.primeFactors (fun p hp => hgrade p (hvsub hp))
      rw [hprod] at hpower
      have h11 : 1 < n := by omega
      have hge : (n^2)^K ≤ (d^5)^K := by
        rw [← pow_mul, ← pow_mul]
        exact (Nat.pow_le_pow_right h11.le (Nat.mul_le_mul_left 2 he)).trans hpower
      exact (Nat.pow_lt_pow_left hdd hK.ne').not_ge hge
    refine Or.inr ⟨d.primeFactors, mem_filter.mpr ⟨mem_powerset.mpr hvsub, hV⟩,
      fun he => (Nat.primeFactors_eq_empty.mp he).elim (by omega) (by omega), ?_⟩
    intro m hm
    have hm0 : m ≠ 0 := by have := (mem_Ioc.mp (hR hm)).1; omega
    have he : d ∣ m ↔ d.primeFactors ⊆ m.primeFactors := by
      simpa only [hprod] using (Nat.prod_primeFactors_dvd_iff (n := d) hm0)
    rw [he]
    constructor
    · exact fun hh p hp => mem_filter.mpr ⟨hvsub hp, Nat.dvd_of_mem_primeFactors (hh hp)⟩
    · intro hh p hp
      exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors (mem_filter.mp (hh hp)).2 hm0

/-- The narrow exact-cutoff band of potentially invisible tested divisors. -/
def cutoffBand (n : ℕ) : Finset ℕ :=
  (range (n+1)).filter (fun d => n^2 ≤ d^5 ∧ d^5 ≤ (n+1)^2)

theorem cutoffBand_card_le_one {n : ℕ} (hn : 3 ≤ n) : (cutoffBand n).card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  have h_ineq (a b : ℕ) (ha : a ∈ cutoffBand n) (hb : b ∈ cutoffBand n) (hab : a < b) : False := by
    have ha₁ := (mem_filter.mp ha).2.1
    have hb₂ := (mem_filter.mp hb).2.2
    have ha0 : 0 < a := by by_contra! h; interval_cases a; norm_num at ha₁; omega
    have h₄ : n ≤ a^4 := by
      by_contra! hlt
      have hh : a^8 < n^2 := by
        rw [show (8 : ℕ) = 4*2 by decide, pow_mul]
        exact Nat.pow_lt_pow_left hlt (by decide)
      have hh' : a^5 ≤ a^8 := Nat.pow_le_pow_right ha0 (by decide)
      omega
    have hsucc : (a+1)^5 ≤ b^5 := Nat.pow_le_pow_left hab _
    have hstep : a^5 + 5*a^4 ≤ (a+1)^5 := by
      have hval : (a+1)^5 = a^5 + 5*a^4 + (10*a^3+10*a^2+5*a+1) := by ring
      omega
    have heq : (n+1)^2 = n^2 + 2*n + 1 := by ring
    omega
  rcases lt_trichotomy d e with h | rfl | h
  · exact (h_ineq d e hd he h).elim
  · rfl
  · exact (h_ineq e d he hd h).elim

/-- Rows divisible by some member of the exact-cutoff band. -/
def cutoffRows (n : ℕ) : Finset ℕ :=
  (cutoffBand n).biUnion (fun d => (modelWindow n).filter (fun m => d ∣ m))

theorem cutoffRows_no_divisor {n m d : ℕ} (hn : 3 ≤ n) (hm : m ∈ modelWindow n)
    (hm' : m ∉ cutoffRows n) (hd : n^2 ≤ d^5) (hd' : d^5 ≤ (n+1)^2) : ¬ d ∣ m := by
  have hdn : d < n + 1 := by
    by_contra! hn'
    have h₁ := Nat.pow_le_pow_left hn' 5
    exact (Nat.pow_lt_pow_right (by omega : 1 < n+1) (by decide : 2 < 5)).not_ge (h₁.trans hd')
  intro hdiv
  exact hm' (mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_range.mpr hdn, hd, hd'⟩,
    mem_filter.mpr ⟨hm, hdiv⟩⟩)

theorem cutoffRows_card_le {n : ℕ} (hn : 3 ≤ n) :
    ((cutoffRows n).card : ℝ) ≤ 2 * (n : ℝ) / (n : ℝ)^((2 : ℝ)/5) + 1 := by
  have h := cutoffBand_card_le_one hn
  by_cases he : cutoffBand n = ∅
  · rw [cutoffRows, he, biUnion_empty, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨d, hd, hband⟩ : ∃ d ∈ cutoffBand n, cutoffBand n = {d} := by
    obtain ⟨d, hd⟩ := nonempty_iff_ne_empty.mpr he
    refine ⟨d, hd, ?_⟩
    ext e
    exact ⟨fun he => mem_singleton.mpr (card_le_one.mp h e he d hd),
      fun he => (mem_singleton.mp he).symm ▸ hd⟩
  have hd0 : 0 < d := by
    have hh := (mem_filter.mp hd).2.1
    by_contra! h'
    interval_cases d
    norm_num at hh
    omega
  have hnd : (n : ℝ)^((2 : ℝ)/5) ≤ d := by
    apply le_of_pow_le_pow_left₀ (n := 5) (by decide) (Nat.cast_nonneg d)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
    exact_mod_cast (mem_filter.mp hd).2.1
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdpos : 0 < (n : ℝ)^((2 : ℝ)/5) := Real.rpow_pos_of_pos hnpos _
  have hcount := interval_multiples_card_le (rows := modelWindow n) (d := d) Subset.rfl hd0
  rw [cutoffRows, hband, singleton_biUnion]
  refine hcount.trans ?_
  push_cast
  exact add_le_add_left (div_le_div_of_nonneg_left (show 0 ≤ 2 * (n : ℝ) by positivity) hdpos hnd) _

theorem cutoffRows_negligible {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((cutoffRows n).card : ℝ) ≤ ε * ((n : ℝ)/Real.log n) := by
  have h₁ := ((log_div_rpow_tendsto (by norm_num : (0 : ℝ) < 2/5)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_lt_nhds (show (0 : ℝ) < ε/4 by positivity))
  have h₂ := ((log_div_rpow_tendsto (by norm_num : (0 : ℝ) < 1)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_lt_nhds (show (0 : ℝ) < ε/2 by positivity))
  filter_upwards [eventually_ge_atTop 3, h₁, h₂] with n hn hn₁ hn₂
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnpos : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hlog := Real.log_pos hnR
  change Real.log (n : ℝ) / (n : ℝ)^((2 : ℝ)/5) < ε/4 at hn₁
  change Real.log (n : ℝ) / (n : ℝ) ^ (1 : ℝ) < ε/2 at hn₂
  rw [Real.rpow_one] at hn₂
  refine (cutoffRows_card_le hn).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  calc
    _ = (2 * (Real.log n / (n : ℝ)^((2 : ℝ)/5)) + Real.log n / n) * n := by
      field_simp [hnpos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hn₁, hn₂]) hnpos.le

end
end LegendreFloor.RedA

end PartProjectionTests

section PartProjectionBounds

open Finset

namespace LegendreFloor.RedA.ProjectionWindow
noncomputable section

/-- Each sign in a selected coefficient has magnitude at most one. -/
theorem selected_abs_le (w : ProjectionWindow) (p : ProjectionData) (V C E : Finset ℕ) :
    |w.selected p V C E| ≤ (2 : ℝ)^C.card := by
  unfold selected
  split_ifs with h
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, toggleKernel]
    calc
      _ ≤ ∑ A ∈ C.powerset, |if gradeSum w.cost A ≤ p.K - 1 - w.grade V - w.grade E then
          (-1 : ℝ)^A.card else 0| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _A ∈ C.powerset, (1 : ℝ) := by
        refine sum_le_sum fun A _ => ?_
        split_ifs <;> simp [abs_pow]
      _ = _ := by simp [card_powerset]
  · rw [abs_zero]
    positivity

/-- A kernel entry is bounded by the number of subsets of the row label. -/
theorem kernel_abs_le (w : ProjectionWindow) (p : ProjectionData) (V D : Finset ℕ) :
    |projectionKernel (w.visibleFamily p) V D| ≤ (2 : ℝ)^D.card := by
  let s := (w.visibleFamily p).filter (fun A => V ⊆ A ∧ A ⊆ D)
  have hsub : s ⊆ D.powerset := fun _ hA => mem_powerset.mpr (mem_filter.mp hA).2.2
  calc
    _ ≤ ∑ A ∈ s, |(-1 : ℝ)^((A \ V).card)| := abs_sum_le_sum_abs _ _
    _ = (s.card : ℝ) := by simp [abs_pow]
    _ ≤ (D.powerset.card : ℝ) := by exact_mod_cast card_le_card hsub
    _ = _ := by simp [card_powerset]

theorem visible_down (w : ProjectionWindow) (p : ProjectionData) :
    ∀ ⦃V D⦄, V ∈ w.visibleFamily p → D ⊆ V → D ∈ w.visibleFamily p := by
  intro V D hV hDV
  have h := mem_filter.mp hV
  refine mem_filter.mpr ⟨mem_powerset.mpr (hDV.trans (mem_powerset.mp h.1)), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg hDV (fun _ _ _ => Nat.zero_le _)).trans_lt h.2

end
end LegendreFloor.RedA.ProjectionWindow

end PartProjectionBounds

section PartProjectionFeasible

open Finset

namespace LegendreFloor.RedA.ProjectionWindow
noncomputable section

private theorem empty_visible {w : ProjectionWindow} {p : ProjectionData} (hp : p.Rules) :
    ∅ ∈ w.visibleFamily p := by
  have hK := (hp.positive.trans hp.below).trans hp.split
  simp [visibleFamily, grade, hK]

theorem initialValue_empty {w : ProjectionWindow} {p : ProjectionData} (hp : p.Rules)
    (hw : w.Fits p) {m : ℕ} (hm : m ∈ w.I) (hσ : w.σ m = ∅) :
    w.initialValue p m = 1 := by
  have hρ : w.ρ m = 0 := by
    by_contra h
    exact (hw.support m hm h).2.2 hσ
  simp [initialValue, hσ, hρ, pilotOf, lo, grade, ProjectionData.pilot, hp.empty]

theorem initialValue_cap {w : ProjectionWindow} {p : ProjectionData} (hp : p.Rules)
    (hw : w.Fits p) {m : ℕ} (hm : m ∈ w.I) :
    0 ≤ w.adjustableReserve p m ∧ |w.initialValue p m| + w.adjustableReserve p m ≤ 1 := by
  let D := w.σ m
  let u := w.pilotOf p D
  let r := w.ρ m
  let z := p.Z (w.lo D).card (w.hi D).card (w.grade D) (w.grade (w.lo D))
  have hu : |u| ≤ 1 := pilot_cap hp (w.lo D).card (w.grade (w.lo D))
  have hr := hw.bounds m hm
  change 0 ≤ r ∧ r ≤ 1 at hr
  by_cases hV : D ∈ w.visibleFamily p
  · have hK : ¬ p.K ≤ w.grade D := not_le_of_gt (mem_filter.mp hV).2
    change 0 ≤ (if D ∈ w.visibleFamily p then r else 0) ∧
      |u + r * w.outerDelta p D + r * w.internal p D| + (if D ∈ w.visibleFamily p then r else 0) ≤ 1
    simp only [hV, ite_true, outerDelta, hK, and_false, ite_false, internal, mul_zero, add_zero]
    refine ⟨hr.1, ?_⟩
    rw [show u + r * -w.pilotOf p D = (1-r)*u by change u + r * -u = _; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2)]
    have hh := mul_le_of_le_one_right (sub_nonneg.mpr hr.2) hu
    linarith only [hh]
  · change 0 ≤ (if D ∈ w.visibleFamily p then r else 0) ∧
      |u + r * w.outerDelta p D + r * w.internal p D| + (if D ∈ w.visibleFamily p then r else 0) ≤ 1
    simp only [hV, ite_false, internal, mul_zero, add_zero, le_refl, true_and]
    unfold outerDelta
    split_ifs with h
    · have hD : D ⊆ w.low ∪ w.high := hw.sig m hm
      have hs := split_grade hw hD
      have hcost := (high_range hw (D := w.hi D) inter_subset_right).1
      have hh : (w.hi D).card ≤ p.T / p.A :=
        (Nat.le_div_iff_mul_le (hp.positive.trans hp.below)).mpr
          (hcost.trans ((show w.grade (w.hi D) ≤ w.grade D by omega).trans h.1.2.1))
      have hz : |z| ≤ 1 := hp.capZ _ _ _ _ h.1.1 hh h.2 h.1.2.1 (by omega)
      change |u + r * (z-u)| ≤ 1
      rw [show u + r * (z-u) = (1-r)*u + r*z by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_of_nonneg hr.1]
      have h₁ := mul_le_of_le_one_right (sub_nonneg.mpr hr.2) hu
      have h₂ := mul_le_of_le_one_right hr.1 hz
      linarith only [h₁, h₂]
    · rw [mul_zero, add_zero]
      exact hu

private theorem initialValue_zero_of_large {w : ProjectionWindow} {p : ProjectionData}
    (hw : w.Fits p) {m : ℕ} (hm : m ∈ w.I) (hN : p.N < (w.lo (w.σ m)).card) :
    w.initialValue p m = 0 := by
  have hρ : w.ρ m = 0 := by
    by_contra h
    exact hN.not_ge (hw.support m hm h).1
  simp [initialValue, hρ, pilotOf, ProjectionData.pilot, hN.not_ge]

private theorem projection_zero_of_no_rows {w : ProjectionWindow} {p : ProjectionData} {V : Finset ℕ}
    (h : ¬ ∃ m ∈ w.I, V ⊆ w.σ m) :
    mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V = 0 := by
  rw [mobiusProjection_eq_sum]
  refine sum_eq_zero fun m hm => ?_
  have hk : projectionKernel (w.visibleFamily p) V (w.σ m) = 0 := by
    unfold projectionKernel
    exact sum_eq_zero fun D hD => (h ⟨m, hm, (mem_filter.mp hD).2.1.trans (mem_filter.mp hD).2.2⟩).elim
  rw [hk, zero_mul]

private theorem projection_zero_of_large {w : ProjectionWindow} {p : ProjectionData} {V : Finset ℕ}
    (hw : w.Fits p) (hN : p.N < (w.lo V).card) :
    mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V = 0 := by
  rw [mobiusProjection_eq_sum]
  refine sum_eq_zero fun m hm => ?_
  by_cases hVm : V ⊆ w.σ m
  · have hcard : (w.lo V).card ≤ (w.lo (w.σ m)).card := by
      apply card_le_card
      intro q hq
      exact mem_inter.mpr ⟨hVm (mem_inter.mp hq).1, (mem_inter.mp hq).2⟩
    rw [initialValue_zero_of_large hw hm (hN.trans_le hcard), mul_zero]
  · have hk : projectionKernel (w.visibleFamily p) V (w.σ m) = 0 := by
      unfold projectionKernel
      exact sum_eq_zero fun D hD => (hVm ((mem_filter.mp hD).2.1.trans (mem_filter.mp hD).2.2)).elim
    rw [hk, zero_mul]

private theorem adjustableReserve_label {w : ProjectionWindow} {p : ProjectionData} {V : Finset ℕ}
    (hV : V ∈ w.visibleFamily p) : labelReserve w.I w.σ (w.adjustableReserve p) V = w.reserve V := by
  unfold labelReserve reserve
  refine sum_congr rfl fun m hm => ?_
  simp [adjustableReserve, (mem_filter.mp hm).2, hV]

/-- Feasible initial projections give a bounded signed correction with the desired mass. -/
theorem balance_window {w : ProjectionWindow} {p : ProjectionData}
    (hp : p.Rules) (hw : w.Fits p)
    (h : ∀ V ∈ w.visibleFamily p, (w.lo V).card ≤ p.N → (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) →
      if V = ∅ then 2*p.P*w.B < mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V
      else |mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V| ≤ w.reserve V) :
    ∃ g' : ℕ → ℝ, (∀ m ∈ w.I, |g' m| ≤ 1) ∧
      (∀ m ∈ w.I, w.σ m = ∅ → g' m = 1) ∧
      (∀ V ∈ w.visibleFamily p, V ≠ ∅ → projectionMoment w.I w.σ g' V = 0) ∧
      2*p.P*w.B < ∑ m ∈ w.I, g' m := by
  have hEmpty := empty_visible (w := w) hp
  have hB (V : Finset ℕ) (hV : V ∈ w.visibleFamily p) (hVne : V ≠ ∅) :
      |mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V| ≤
        labelReserve w.I w.σ (w.adjustableReserve p) V := by
    rw [adjustableReserve_label hV]
    have hnonneg : 0 ≤ w.reserve V :=
      sum_nonneg fun m hm => (hw.bounds m (mem_filter.mp hm).1).1
    by_cases hN : (w.lo V).card ≤ p.N
    · by_cases hR : ∃ m ∈ w.I, V ⊆ w.σ m
      · simpa [hVne] using h V hV hN (Or.inr hR)
      · simpa [projection_zero_of_no_rows hR] using hnonneg
    · simpa [projection_zero_of_large hw (lt_of_not_ge hN)] using hnonneg
  obtain ⟨g', hg', hsame, hvan, hsum⟩ := balance_visible w.I w.σ (w.visibleFamily p)
    (w.initialValue p) (w.adjustableReserve p) (visible_down w p) hEmpty
    (fun _ hm => initialValue_cap hp hw hm) hB
  refine ⟨g', hg', ?_, hvan, ?_⟩
  · intro m hm hσ
    rw [hsame m (Or.inr (Or.inl hσ)), initialValue_empty hp hw hm hσ]
  · rw [hsum]
    have hzero : (w.lo ∅).card ≤ p.N := by simp [lo]
    simpa using h ∅ hEmpty hzero (Or.inl rfl)

end
end LegendreFloor.RedA.ProjectionWindow

end PartProjectionFeasible

section PartProjectionPhysical

open Finset

namespace LegendreFloor.RedA
noncomputable section

theorem gradePool_union (n K A b : ℕ) (hb : b ≤ A) (hA : A ≤ K) :
    gradePool K n (Ico b A) ∪ gradePool K n (Ico A K) = gradePool K n (Ico b K) := by
  unfold gradePool
  rw [← union_biUnion, Ico_union_Ico_eq_Ico hb hA]

theorem mem_gradePool_full {n K b p : ℕ} (hn : 2 ≤ n) (hbK : b < K) (hp : p.Prime)
    (hlo : gradeLower K b ≤ Sieve.size n p) (hhi : Sieve.size n p < 0.2001) :
    p ∈ gradePool K n (Ico b K) := by
  let J := (Ico b K).filter (fun i => gradeLower K i ≤ Sieve.size n p)
  have hb : b ∈ J := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, hbK⟩, hlo⟩
  obtain ⟨i, hi, himax⟩ := J.exists_max_image id ⟨b, hb⟩
  have hiJ := mem_filter.mp hi
  have hband : Sieve.size n p < gradeUpper K i := by
    by_cases htop : i+1 = K
    · simpa [gradeUpper, htop] using hhi
    · rw [gradeUpper, ite_eq_right htop]
      by_contra! h
      have hiK := (mem_Ico.mp hiJ.1).2
      have hib := (mem_Ico.mp hiJ.1).1
      have hmem : i+1 ∈ J := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, h⟩
      have he : i+1 ≤ i := himax _ hmem
      omega
  exact mem_biUnion.mpr ⟨i, hiJ.1, (mem_gradeBand_iff hn).mpr ⟨hp, hiJ.2, hband⟩⟩

private theorem gradeCost_exp {n K b p : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) (hK : 0 < K)
    (hp : p ∈ gradePool K n (Ico b K)) :
    n ^ (2 * gradeCost K n p) ≤ p ^ (5*K) := by
  obtain ⟨i, hi, hp⟩ := mem_biUnion.mp hp
  have hai := mem_Ico.mp hi
  have hcost := gradeCost_eq hn (mem_Ico.mpr ⟨hb.trans hai.1, hai.2⟩) hp
  have hband := (mem_gradeBand_iff hn).mp hp
  have hlo := hband.2.1
  have hX : 1 < X n := Sieve.x_gt hn
  have hr : X n ^ gradeLower K i ≤ (p : ℝ) := by
    rw [Sieve.x_size hn hband.1.ne_zero]
    exact Real.rpow_le_rpow_of_exponent_le hX.le hlo
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity : 0 ≤ X n) _) hr (5*K)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X n)] at hpow
  have he : gradeLower K i * ↑(5*K : ℕ) = (i : ℝ) := by
    unfold gradeLower
    push_cast
    have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  rw [he, Real.rpow_natCast, X, ← pow_mul] at hpow
  rw [hcost]
  exact_mod_cast hpow

private theorem tested_prime_size {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hb : p^5 < n^2) : Sieve.size n p < 0.2001 := by
  have hX : 1 < X n := Sieve.x_gt hn
  have he : (p : ℝ)^5 < X n := by unfold X; exact_mod_cast hb
  rw [Sieve.x_size hn hp.ne_zero, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ X n)] at he
  have hpow : X n ^ (Sieve.size n p * (5 : ℝ)) < X n ^ (1 : ℝ) := by
    simpa only [Real.rpow_one, Nat.cast_ofNat] using he
  have he := (Real.rpow_lt_rpow_left_iff hX).mp hpow
  linarith only [he]

/-- The actual graded prime pools encode all tested multiples remaining after
small-prime, marked-square and cutoff deletions. -/
theorem visibleTests_window {n : ℕ} {w : ProjectionWindow} {p : ProjectionData}
    (hn : 3 ≤ n) (hp : p.Rules) (hI : w.I ⊆ modelWindow n)
    (hl : w.low = gradePool p.K n (Ico p.b p.A))
    (hh : w.high = gradePool p.K n (Ico p.A p.K))
    (hc : w.cost = gradeCost p.K n)
    (hsig : w.σ = markedSignature (w.low ∪ w.high))
    (hsmall : ∀ m ∈ w.I, ∀ q, q.Prime → q ∣ m → gradeLower p.K p.b ≤ Sieve.size n q)
    (hsquare : ∀ m ∈ w.I, m ∉ omittedSquareRows (modelWindow n) (w.low ∪ w.high))
    (hcut : ∀ m ∈ w.I, m ∉ cutoffRows n) :
    VisibleTests w.I w.σ (w.visibleFamily p) (fun d => d^5 ≤ (n+1)^2) := by
  have hn₂ : 2 ≤ n := by omega
  have hbK := hp.below.trans hp.split
  have hunion : w.low ∪ w.high = gradePool p.K n (Ico p.b p.K) := by
    rw [hl, hh, gradePool_union n _ _ _ hp.below.le hp.split.le]
  have hV : w.visibleFamily p = visibleLabels (w.low ∪ w.high) w.cost p.K := rfl
  have hexcl : ∀ m ∈ w.I, ∀ d, n^2 ≤ d^5 → d^5 ≤ (n+1)^2 → ¬ d ∣ m :=
    fun m hm d hda hdb => cutoffRows_no_divisor hn (hI hm) (hcut m hm) hda hdb
  rw [hV, hsig]
  refine visibleTests_marked hn (hp.positive.trans hbK) hI ?_ ?_ ?_ hexcl
  · rw [hunion, hc]
    exact fun _ => gradeCost_exp hn₂ hp.positive (hp.positive.trans hbK)
  · intro m hm q hq hd htest
    rw [hunion]
    have hqtest : q^5 < n^2 := lt_of_not_ge fun hq' => hexcl m hm q hq' htest hd
    exact mem_gradePool_full hn₂ hbK hq (hsmall m hm q hq hd) (tested_prime_size hn₂ hq hqtest)
  · intro m hm q hq hd
    exact hsquare m hm (mem_filter.mpr ⟨hI hm, q, hq, by simpa [pow_two] using hd⟩)

/-- Combine the finite projection and the physical weighting argument. -/
theorem weights_of_window {n : ℕ} {w : ProjectionWindow} {p : ProjectionData}
    (hn : 3 ≤ n) (hp : p.Rules) (hw : w.Fits p)
    (hI : w.I ⊆ modelWindow n)
    (hTest : VisibleTests w.I w.σ (w.visibleFamily p) (fun d => d^5 ≤ (n+1)^2))
    (h : ∀ V ∈ w.visibleFamily p, (w.lo V).card ≤ p.N → (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) →
      if V = ∅ then 2*p.P*w.B < mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V
      else |mobiusProjection w.I w.σ (w.visibleFamily p) (w.initialValue p) V| ≤ w.reserve V)
    (P₀ c : ℝ) (hP₀ : 0 ≤ P₀) (hP : P₀ < p.P)
    (hPrime : (primeRows (modelWindow n)).card ≤ P₀ * w.B)
    (hU : c * n / Real.log n ≤ (1 - P₀ / (2 * p.P - P₀)) * (compositeRows (modelU n)).card) :
    ∃ g : ℕ → ℝ,
      (∀ m, 0 ≤ g m ∧ g m ≤ 2) ∧
      (∀ m ∈ modelWindow n, m.Prime → g m = 0) ∧
      (∀ d : ℕ, 0 < d → d^5 ≤ (n+1)^2 →
        (∑ m ∈ (modelWindow n).filter (fun m => d ∣ m), g m) =
          ((modelWindow n).filter (fun m => d ∣ m)).card) ∧
      c * n / Real.log n ≤ ∑ m ∈ modelU n, g m := by
  obtain ⟨g, hg, _, hvan, hmass⟩ := ProjectionWindow.balance_window hp hw h
  exact model_weights_of_balanced n hn w.I w.σ (w.visibleFamily p) g w.B P₀ p.P c hI hg hvan hTest
    hw.scale hP₀ hP hPrime hmass.le hU

end
end LegendreFloor.RedA

end PartProjectionPhysical

section PartProjectionApprox

open Finset

namespace LegendreFloor.RedA

noncomputable section

namespace ProjectionWindow

variable {w : ProjectionWindow} {p : ProjectionData}

def clippedValue (D : Finset ℕ) (x : ℝ) : ℝ :=
  max (p.m D.card (w.grade D)-p.r D.card (w.grade D))
    (min (p.m D.card (w.grade D)+p.r D.card (w.grade D)) x)

def clippedPilot (D : Finset ℕ) : ℝ := clippedValue (w:=w) (p:=p) D (w.pilotCount D/w.refMass D)

theorem clippedPilot_close (D : Finset ℕ) (h : 0 ≤ p.r D.card (w.grade D)) :
    |clippedPilot (w:=w) (p:=p) D-p.m D.card (w.grade D)| ≤ p.r D.card (w.grade D) := by
  unfold clippedPilot clippedValue
  apply abs_le.mpr
  constructor
  · linarith [le_max_left (p.m D.card (w.grade D)-p.r D.card (w.grade D))
      (min (p.m D.card (w.grade D)+p.r D.card (w.grade D)) (w.pilotCount D/w.refMass D))]
  · have hm := max_le (show p.m D.card (w.grade D)-p.r D.card (w.grade D) ≤
      p.m D.card (w.grade D)+p.r D.card (w.grade D) by linarith)
        (min_le_left (p.m D.card (w.grade D)+p.r D.card (w.grade D)) (w.pilotCount D/w.refMass D))
    linarith

def extensionFamily (V : Finset ℕ) : Finset (Finset ℕ) :=
  ((w.low \ V).powerset ×ˢ (w.high \ V).powerset).image fun pair => V ∪ pair.1 ∪ pair.2

theorem extensionFamily_sub {V D : Finset ℕ} (hV : V ⊆ w.low ∪ w.high)
    (hD : D ∈ w.extensionFamily V) : V ⊆ D ∧ D ⊆ w.low ∪ w.high := by
  obtain ⟨⟨C,F⟩, hc, rfl⟩ := mem_image.mp hD
  obtain ⟨hc,hf⟩ := mem_product.mp hc
  refine ⟨subset_union_left.trans subset_union_left, union_subset (union_subset hV ?_) ?_⟩
  · exact (mem_powerset.mp hc).trans (sdiff_subset.trans subset_union_left)
  · exact (mem_powerset.mp hf).trans (sdiff_subset.trans subset_union_right)

theorem extensionSum_eq_family (V : Finset ℕ) (hdisj : Disjoint w.low w.high)
    (f : Finset ℕ → ℝ) : w.extensionSum V f = ∑ D ∈ w.extensionFamily V, f D := by
  classical
  unfold extensionSum extensionFamily
  rw [← sum_product (f := fun pair : Finset ℕ × Finset ℕ => f (V ∪ pair.1 ∪ pair.2))]
  symm
  apply sum_image
  rintro ⟨C,F⟩ hCF ⟨C',F'⟩ hCF' eq
  have hD := Finset.disjoint_left.mp hdisj
  have hC : C ⊆ w.low \ V := mem_powerset.mp (mem_product.mp hCF).1
  have hF : F ⊆ w.high \ V := mem_powerset.mp (mem_product.mp hCF).2
  have hC' : C' ⊆ w.low \ V := mem_powerset.mp (mem_product.mp hCF').1
  have hF' : F' ⊆ w.high \ V := mem_powerset.mp (mem_product.mp hCF').2
  apply Prod.ext
  · have he := congrArg (fun U : Finset ℕ => (U \ V) ∩ w.low) eq
    have aux (c f : Finset ℕ) (hc : c ⊆ w.low \ V) (hf : f ⊆ w.high \ V) :
        ((V ∪ c ∪ f) \ V) ∩ w.low = c := by
      ext q
      have hc' : q ∈ c → q ∈ w.low ∧ q ∉ V := fun h => mem_sdiff.mp (hc h)
      have hf' : q ∈ f → q ∉ w.low := fun h v => hD v (mem_sdiff.mp (hf h)).1
      simp only [mem_inter,mem_sdiff,mem_union]
      tauto
    exact (aux C F hC hF).symm.trans (he.trans (aux C' F' hC' hF'))
  · have he := congrArg (fun U : Finset ℕ => (U \ V) ∩ w.high) eq
    have aux (c f : Finset ℕ) (hc : c ⊆ w.low \ V) (hf : f ⊆ w.high \ V) :
        ((V ∪ c ∪ f) \ V) ∩ w.high = f := by
      ext q
      have hc' : q ∈ c → q ∉ w.high := fun h v => hD (mem_sdiff.mp (hc h)).1 v
      have hf' : q ∈ f → q ∈ w.high ∧ q ∉ V := fun h => mem_sdiff.mp (hf h)
      simp only [mem_inter,mem_sdiff,mem_union]
      tauto
    exact (aux C F hC hF).symm.trans (he.trans (aux C' F' hC' hF'))

theorem approx_of_error_budget {V : Finset ℕ} {ε : ℝ}
    (hdisj : Disjoint w.low w.high)
    (hr : ∀ D, D ⊆ w.low ∪ w.high → V ⊆ D → w.usePilot p V D → 0 ≤ p.r D.card (w.grade D))
    (hp : ∑ D ∈ w.extensionFamily V, w.pilotError p V (clippedPilot (w:=w) (p:=p)) D ≤ ε*w.refMass V)
    (hres : ∑ D ∈ w.extensionFamily V, w.reserveError p D ≤ ε*w.refMass V) :
    ∃ M, w.Approx p V M ε := by
  refine ⟨clippedPilot (w:=w) (p:=p), ⟨?_,?_,?_⟩⟩
  · intro D hd hV huse
    exact clippedPilot_close D (hr D hd hV huse)
  · rwa [extensionSum_eq_family V hdisj]
  · rwa [extensionSum_eq_family V hdisj]

theorem clippedPilot_error_le (D : Finset ℕ) (h : 0 ≤ p.r D.card (w.grade D))
    (hD : 0 < w.refMass D) {x ε : ℝ} (hε : 0 ≤ ε)
    (hbox : p.m D.card (w.grade D)-p.r D.card (w.grade D)-ε ≤ x ∧
      x ≤ p.m D.card (w.grade D)+p.r D.card (w.grade D)+ε)
    (hc : |w.pilotCount D-w.refMass D*x| ≤ ε*w.refMass D) :
    |w.pilotCount D-w.refMass D*clippedPilot (w:=w) (p:=p) D| ≤ 2*ε*w.refMass D := by
  let m := p.m D.card (w.grade D)
  let r := p.r D.card (w.grade D)
  let a := w.pilotCount D / w.refMass D
  have hr : 0 ≤ r := h
  have ht : w.pilotCount D = w.refMass D*a := by dsimp [a]; field_simp
  rw [ht,← mul_sub,abs_mul,abs_of_pos hD] at hc
  have hl : |a-x| ≤ ε := by
    exact le_of_mul_le_mul_left (by simpa [mul_comm] using hc) hD
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  have ha : m-r-2*ε ≤ a ∧ a ≤ m+r+2*ε := ⟨by linarith [hbox.1],by linarith [hbox.2]⟩
  have hx : |a-max (m-r) (min (m+r) a)| ≤ 2*ε := by
    apply abs_le.mpr
    constructor
    · rcases max_choice (m-r) (min (m+r) a) with hp | hp
      · rw [hp]; linarith [ha.1]
      · rw [hp]; linarith [min_le_right (m+r) a]
    · rcases min_choice (m+r) a with hp | hp
      · rw [hp,max_eq_right (show m-r ≤ m+r by linarith)]
        linarith [ha.2]
      · rw [hp]; linarith [le_max_right (m-r) a]
  change |w.pilotCount D-w.refMass D*max (m-r) (min (m+r) a)| ≤ _
  rw [ht,← mul_sub,abs_mul,abs_of_pos hD,mul_comm (2*ε)]
  exact mul_le_mul_of_nonneg_left hx hD.le

theorem abs_clippedValue_le (D : Finset ℕ) (h : 0 ≤ p.r D.card (w.grade D))
    {C x : ℝ} (hC : |p.m D.card (w.grade D)| + p.r D.card (w.grade D) ≤ C) :
    |clippedValue (w:=w) (p:=p) D x| ≤ C := by
  let m := p.m D.card (w.grade D)
  let r := p.r D.card (w.grade D)
  have hl : m-r ≤ max (m-r) (min (m+r) x) := le_max_left _ _
  have hu : max (m-r) (min (m+r) x) ≤ m+r := max_le (by dsimp [r]; linarith) (min_le_left _ _)
  have ha := le_abs_self m
  have hb := neg_abs_le m
  change |max (m-r) (min (m+r) x)| ≤ C
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem clippedPilot_error_le_of_upper (D : Finset ℕ) (h : 0 ≤ p.r D.card (w.grade D))
    {C C' : ℝ} (hD : 0 ≤ w.refMass D)
    (hC : |p.m D.card (w.grade D)| + p.r D.card (w.grade D) ≤ C)
    (hu : w.pilotCount D ≤ C' * w.refMass D) :
    |w.pilotCount D-w.refMass D*clippedPilot (w:=w) (p:=p) D| ≤ (C+C')*w.refMass D := by
  have hp : 0 ≤ w.pilotCount D := Nat.cast_nonneg _
  calc
    _ ≤ |w.pilotCount D| + |w.refMass D*clippedPilot (w:=w) (p:=p) D| := abs_sub _ _
    _ ≤ C'*w.refMass D + w.refMass D*C := by
      rw [abs_of_nonneg hp, abs_mul, abs_of_nonneg hD]
      exact add_le_add hu (mul_le_mul_of_nonneg_left (abs_clippedValue_le D h hC) hD)
    _ = _ := by ring

theorem reserve_error_le {D : Finset ℕ} {x η : ℝ} (hD : 0 ≤ w.refMass D)
    (hx : p.L D.card (w.grade D)-η ≤ x)
    (hc : w.refMass D*x - η*w.refMass D ≤ w.reserve D)
    (hu : w.reserve D ≤ w.refMass D * p.L D.card (w.grade D)) :
    |w.reserve D-w.refMass D*p.L D.card (w.grade D)| ≤ 2*η*w.refMass D := by
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  linarith [mul_le_mul_of_nonneg_left hx hD]

private theorem weighted_error_sum {κ : Type*} [DecidableEq κ] {F G : Finset κ}
    {f h : κ → ℝ} {η C A D M : ℝ} (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hall : ∑ B ∈ F,h B ≤ A*M) (hbad : ∑ B ∈ F ∩ G,h B ≤ D*M)
    (hh : ∀ B ∈ F, 0 ≤ h B)
    (hu : ∀ B ∈ F, f B ≤ if B ∈ G then C*h B else η*h B) :
    ∑ B ∈ F,f B ≤ (η*A+C*D)*M := by
  classical
  calc
    _ ≤ ∑ B ∈ F, if B ∈ G then C*h B else η*h B := sum_le_sum hu
    _ ≤ ∑ B ∈ F, ((if B ∈ G then C*h B else 0) + η*h B) := by
      apply sum_le_sum
      intro B hB
      split_ifs
      · exact le_add_of_nonneg_right (mul_nonneg hη (hh B hB))
      · simp
    _ = C*(∑ B ∈ F ∩ G,h B) + η*(∑ B ∈ F,h B) := by
      rw [sum_add_distrib]
      rw [← sum_filter (p := fun B => B ∈ G) (f := fun B => C * h B)]
      rw [filter_mem_eq_inter,mul_sum,mul_sum]
    _ ≤ C*(D*M) + η*(A*M) := add_le_add (mul_le_mul_of_nonneg_left hbad hC)
      (mul_le_mul_of_nonneg_left hall hη)
    _ = _ := by ring

theorem approx_of_local_error {V : Finset ℕ} {ε η C A D : ℝ} (G : Finset (Finset ℕ))
    (hdisj : Disjoint w.low w.high)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hM : 0 ≤ w.refMass V)
    (hall : ∑ B ∈ w.extensionFamily V, w.refMass B ≤ A*w.refMass V)
    (hbad : ∑ B ∈ w.extensionFamily V ∩ G, w.refMass B ≤ D*w.refMass V)
    (hh : ∀ B ∈ w.extensionFamily V, 0 ≤ w.refMass B)
    (hε : η*A+C*D ≤ ε)
    (hr : ∀ B, B ⊆ w.low ∪ w.high → V ⊆ B → w.usePilot p V B → 0 ≤ p.r B.card (w.grade B))
    (hu : ∀ B ∈ w.extensionFamily V, w.usePilot p V B →
      |w.pilotCount B - w.refMass B * clippedPilot (w:=w) (p:=p) B| ≤
        if B ∈ G then C*w.refMass B else η*w.refMass B)
    (hl : ∀ B ∈ w.extensionFamily V, w.useReserve p B →
      |w.reserve B - w.refMass B * p.L B.card (w.grade B)| ≤
        if B ∈ G then C*w.refMass B else η*w.refMass B) :
    ∃ M, w.Approx p V M ε := by
  classical
  apply approx_of_error_budget hdisj hr
  · refine (weighted_error_sum hη hC hall hbad hh ?_).trans
      (mul_le_mul_of_nonneg_right hε hM)
    intro B hB
    unfold pilotError
    split
    · exact hu B hB ‹_›
    · split
      · exact mul_nonneg hC (hh B hB)
      · exact mul_nonneg hη (hh B hB)
  · refine (weighted_error_sum hη hC hall hbad hh ?_).trans
      (mul_le_mul_of_nonneg_right hε hM)
    intro B hB
    unfold reserveError
    split
    · exact hl B hB ‹_›
    · split
      · exact mul_nonneg hC (hh B hB)
      · exact mul_nonneg hη (hh B hB)

end ProjectionWindow

end

end LegendreFloor.RedA

end PartProjectionApprox

section PartProjectionOmissions

open Finset

namespace LegendreFloor.RedA

noncomputable section

namespace ProjectionWindow

variable {w : ProjectionWindow} {p : ProjectionData}

def pilotRows (R : Finset ℕ) (D : Finset ℕ) : Finset ℕ :=
  R.filter fun m => w.lo (w.σ m) = w.lo D ∧ D ⊆ w.σ m

def exactRows (R : Finset ℕ) (D : Finset ℕ) : Finset ℕ :=
  R.filter fun m => w.σ m = D

theorem pilotRows_subset (R D : Finset ℕ) : w.pilotRows R D ⊆ matchingRows R w.σ D := by
  intro x hx
  have hm := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm.1,hm.2.2⟩

theorem exactRows_subset (R D : Finset ℕ) : w.exactRows R D ⊆ matchingRows R w.σ D := by
  intro x hx
  have hm := mem_filter.mp hx
  exact mem_filter.mpr ⟨hm.1,hm.2.ge⟩

private theorem matchingSubset {R F : Finset ℕ} (hF : F ⊆ R)
    {φ : ℕ → Prop} [DecidablePred φ] :
    (R.filter φ) ∩ F = F.filter φ := by
  ext x
  simp only [mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hF h.1,h.2⟩,h.1⟩⟩

theorem first_and_late_omission {Raw R Lost : Finset ℕ} {cut B F : Finset (Finset ℕ)}
    {δ C η : ℝ} {H : ℕ} (hδ : 0 ≤ δ) (hB : B ⊆ cut) (hH : ∀ D ∈ cut,D.card ≤ H)
    (hC : 0 ≤ C) (hF : F ⊆ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hI : w.I = keptRows R w.σ F) (D : Finset ℕ) (hsub : ∀ W ⊆ D,W ∈ cut)
    (hgood : ∀ W ⊆ D,W ∉ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hLost : Raw \ R ⊆ matchingRows Lost w.σ D)
    (hRaw : Raw ∩ R ⊆ matchingRows R w.σ D)
    (hfirst : ((matchingRows Lost w.σ D).card:ℝ) ≤ η*w.refMass D)
    (hc : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ C*w.refMass (D ∪ A))
    (hBpos : 0 ≤ w.B) :
    (Raw.card:ℝ)-(Raw ∩ w.I).card ≤ (η + C * (2^D.card:ℝ) * δ)*w.refMass D := by
  let h : ℕ → ℝ := fun q => (q:ℝ)⁻¹
  have hw (q : ℕ) : 0 ≤ h q := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hcount : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ (C*w.B)*signatureMass h (D ∪ A) := by
    intro A hA
    simpa only [refMass, mul_assoc,h] using hc A hA
  have hl := omitted_signatureRows_le_of_subset hw hδ hB hH (mul_nonneg hC hBpos)
    D hsub hgood (Raw ∩ R) hRaw hF hcount
  have hI' : w.I ⊆ R := by rw [hI]; exact filter_subset _ _
  have hid : (Raw ∩ R) ∩ keptRows R w.σ F = Raw ∩ w.I := by
    rw [← hI,inter_assoc,inter_eq_right.mpr hI']
  rw [hid] at hl
  have hsplit : ((Raw \ R).card:ℝ)+(Raw ∩ R).card=Raw.card := by
    exact_mod_cast card_sdiff_add_card_inter Raw R
  have hf : ((Raw \ R).card:ℝ) ≤ η*w.refMass D := by
    apply le_trans _ hfirst
    exact_mod_cast card_le_card hLost
  have hmul : (C*w.B)*(2^D.card:ℝ)*δ*signatureMass h D =
      C*(2^D.card:ℝ)*δ*w.refMass D := by unfold refMass; ring
  rw [hmul] at hl
  rw [add_mul]
  linarith

theorem pilotRows_omission {R : Finset ℕ} {cut B : Finset (Finset ℕ)} {δ C : ℝ} {H : ℕ}
    (hδ : 0 ≤ δ) (hB : B ⊆ cut) (hH : ∀ D ∈ cut,D.card ≤ H)
    (hC : 0 ≤ C) {F : Finset (Finset ℕ)}
    (hF : F ⊆ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hI : w.I = keptRows R w.σ F)
    (D : Finset ℕ) (hsub : ∀ W ⊆ D,W ∈ cut)
    (hgood : ∀ W ⊆ D,W ∉ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hc : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ C*w.refMass (D ∪ A))
    (hBpos : 0 ≤ w.B) :
    |((w.pilotRows R D).card:ℝ)-w.pilotCount D| ≤ (C * (2^D.card:ℝ) * δ) * w.refMass D := by
  let h : ℕ → ℝ := fun q => (q:ℝ)⁻¹
  have hw (q : ℕ) : 0 ≤ h q := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hcount : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ (C*w.B)*signatureMass h (D ∪ A) := by
    intro A hA
    simpa only [refMass, mul_assoc, h] using hc A hA
  have hl := omitted_signatureRows_le_of_subset hw hδ hB hH (mul_nonneg hC hBpos)
    D hsub hgood (w.pilotRows R D) (pilotRows_subset ..) hF hcount
  have hset : w.pilotRows R D ∩ keptRows R w.σ F = w.pilotRows w.I D := by
    rw [hI]
    exact matchingSubset (filter_subset _ _)
  rw [hset] at hl
  have hr : (w.pilotRows w.I D).card ≤ (w.pilotRows R D).card := by
    apply card_le_card
    rw [← hset]
    exact inter_subset_left
  have hre : (w.pilotCount D) ≤ (w.pilotRows R D).card := by
    change ((w.pilotRows w.I D).card:ℝ) ≤ _
    exact_mod_cast hr
  rw [abs_of_nonneg (sub_nonneg.mpr hre)]
  apply hl.trans_eq
  unfold refMass
  ring

theorem exactRows_omission {R : Finset ℕ} {cut B : Finset (Finset ℕ)} {δ C : ℝ} {H : ℕ}
    (hδ : 0 ≤ δ) (hB : B ⊆ cut) (hH : ∀ D ∈ cut,D.card ≤ H)
    (hC : 0 ≤ C) {F : Finset (Finset ℕ)}
    (hF : F ⊆ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hI : w.I = keptRows R w.σ F)
    (D : Finset ℕ) (hsub : ∀ W ⊆ D,W ∈ cut)
    (hgood : ∀ W ⊆ D,W ∉ badStages (fun q : ℕ => (q:ℝ)⁻¹) cut B δ H)
    (hc : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ C*w.refMass (D ∪ A))
    (hBpos : 0 ≤ w.B) :
    ((w.exactRows R D).card:ℝ)-(w.exactRows w.I D).card ≤ (C * (2^D.card:ℝ) * δ) * w.refMass D := by
  let h : ℕ → ℝ := fun q => (q:ℝ)⁻¹
  have hw (q : ℕ) : 0 ≤ h q := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hcount : ∀ A ∈ F, ((matchingRows R w.σ (D ∪ A)).card:ℝ) ≤ (C*w.B)*signatureMass h (D ∪ A) := by
    intro A hA
    simpa only [refMass, mul_assoc,h] using hc A hA
  have hl := omitted_signatureRows_le_of_subset hw hδ hB hH (mul_nonneg hC hBpos)
    D hsub hgood (w.exactRows R D) (exactRows_subset ..) hF hcount
  have hset : w.exactRows R D ∩ keptRows R w.σ F = w.exactRows w.I D := by
    rw [hI]
    exact matchingSubset (filter_subset _ _)
  rw [hset] at hl
  apply hl.trans_eq
  unfold refMass
  ring

theorem insufficient_reserve_of_error {D : Finset ℕ} {η : ℝ}
    (hη : 0 ≤ η) (hMass : 0 ≤ w.refMass D)
    {raw : ℝ} (hraw : (p.L D.card (w.grade D)-η) * w.refMass D ≤ raw)
    (hrows : raw - ((w.exactRows w.I D).card:ℝ) ≤ η*w.refMass D)
    (heq : w.reserve D = min ((w.exactRows w.I D).card:ℝ) (w.refMass D*p.L D.card (w.grade D))) :
    |w.reserve D-w.refMass D*p.L D.card (w.grade D)| ≤ 2*η*w.refMass D := by
  refine reserve_error_le hMass (x := p.L D.card (w.grade D)-η) le_rfl ?_ ?_
  · rw [heq]
    apply le_min
    · linarith only [hraw,hrows,show w.refMass D * (p.L D.card (w.grade D)-η) =
        (p.L D.card (w.grade D)-η) * w.refMass D by ring]
    · nlinarith only [mul_nonneg hη hMass]
  · rw [heq]
    exact min_le_right _ _

end ProjectionWindow

end

end LegendreFloor.RedA

end PartProjectionOmissions
