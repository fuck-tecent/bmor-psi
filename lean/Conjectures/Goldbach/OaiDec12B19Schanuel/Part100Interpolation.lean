import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Mathlib.Analysis.SumIntegralComparisons
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part093ModeTail

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.Maximum
section

/-!
# Maximum principle for volume

First we transfer the principle for generators (MH §B1) to a PP
presentation with varying output. Then we derive several disk
maximum principles at the cloud ultrafilter level.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk
open Filter Metric Presentation ShiftedLattice

section
variable {X Y : Type} [Fintype X]

theorem cond_push (p : PP X) (M : Matrix Y X ℂ) (h : Surj M) :
    (p.push M h).cond = p.cond := by
  classical
  unfold PP.cond PP.push Gen.push Gen.rows
  congr 1
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem diff_mul {I K L : Type} [Fintype K] {s : Set ℂ}
    {M : ℂ → Matrix I K ℂ} {N : ℂ → Matrix K L ℂ}
    (hM : ∀ i k, DiffContOnCl ℂ (fun z => M z i k) s)
    (hN : ∀ k l, DiffContOnCl ℂ (fun z => N z k l) s) (i l) :
    DiffContOnCl ℂ (fun z => (M z * N z) i l) s where
  differentiableOn := DifferentiableOn.fun_sum (fun _ _ => (hM _ _).1.mul (hN _ _).1)
  continuousOn := continuousOn_finsetSum _ (fun _ _ => (hM _ _).2.mul (hN _ _).2)

variable [Fintype Y]

/-- Subharmonic volume of a PP presentation with holomorphic output matrix.
Requires continuous dependence on the closed disk, holomorphic on the
interior, no loss of surjectivity. See also `exists_subharmonicLimit_push` for the version
not requiring surjectivity outside the disk. -/
theorem subharmonicLimit_push (p : PP X) (b : VolumeData) {r : ℝ} (hr : 0 < r)
    {M : ℂ → Matrix Y X ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => M z i j) (ball 0 r))
    (hs : ∀ z, Surj (M z)) :
    SubharmonicLimit (fun z => (p.push (M z) (hs z)).total b) (closedBall 0 r) := by
  simp only [PP.total, cond_push, sub_eq_add_neg]
  have h : ∀ (i : p.K ⊕ Y) (j : p.portLayout.port),
      DiffContOnCl ℂ (fun z => (p.push (M z) (hs z)).gen.mat i j) (ball 0 r) := by
    classical
    refine diff_mul (N := fun _ => p.gen.mat)
      (M := fun z => Matrix.fromBlocks 1 0 0 (M z)) ?_ (fun _ _ => diffContOnCl_const)
    rintro (_|_) (_|_) <;> first | exact diffContOnCl_const | exact hd _ _
  refine SubharmonicLimit.add_const ?_ (-(p.cond.total b))
  refine Gen.dsh_total (X := p.K ⊕ Y) b p.portLayout
    (M := fun z => (p.push (M z) (hs z)).gen.mat)
    (fun z => (p.push (M z) (hs z)).gen.surj)
    (fun i j => (h i j).continuousOn_ball) ?_
  rw [interior_closedBall _ hr.ne']
  exact fun i j => (h i j).differentiableOn

/-- Return a SubharmonicLimit function giving volume on the disk (no outside assumptions). -/
theorem exists_subharmonicLimit_push (p : PP X) (b : VolumeData) {r : ℝ} (hr : 0 < r)
    {M : ℂ → Matrix Y X ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => M z i j) (ball 0 r))
    (hs : ∀ z, ‖z‖ ≤ r → Surj (M z)) :
    ∃ f, SubharmonicLimit f (closedBall 0 r) ∧
      ∀ z (hz : ‖z‖ ≤ r), f z = (p.push (M z) (hs z hz)).total b := by
  classical
  let N (z : ℂ) := if ‖z‖ ≤ r then M z else M 0
  have hn z : Surj (N z) := by
    unfold N; split
    · exact hs _ ‹_›
    · exact hs _ (by simpa using hr.le)
  have he : Set.EqOn N M (closedBall 0 r) :=
    fun _ hz => ite_eq_left (mem_closedBall_zero_iff.mp hz)
  have hd' (i j) : DiffContOnCl ℂ (fun z => N z i j) (ball 0 r) :=
    DiffContOnCl.mk_ball
      ((hd i j).1.congr (fun _ hz => by rw [he (ball_subset_closedBall hz)]))
      ((hd i j).continuousOn_ball.congr (fun _ hz => by rw [he hz]))
  refine ⟨_, subharmonicLimit_push p b hr hd' hn, fun z hz => ?_⟩
  congr 2
  exact ite_eq_left hz

end

variable {ι : Type} [Sound] {W : Env ι} {d : Bulk ι} {X Y : Frame ι}
    {r : ι → ℝ}

/-- Presentation lattice pushforward volume represented by SubharmonicLimit functions.
Volume is a trimmed class; in particular a real limit if finite. -/
theorem exists_subharmonicLimit_trim (hr : ∀ i, 0 < r i)
    (x : Lat W d X) (Y : Frame ι)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (hs : ∀ i z, ‖z‖ ≤ r i → Surj (M i z)) :
    ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) (closedBall 0 (r i))) ∧
      ∀ z : ι → ℂ, ∀ hz : ∀ i, ‖z i‖ ≤ r i,
        trim W.U (fun i => f i (z i)) =
          vol (x.push Y _ (fun i => hs i _ (hz i))) := by
  choose g h k using fun i => exists_subharmonicLimit_push (x.rep.pp i) (W.bell i) (hr i) (hd i) (hs i)
  refine ⟨fun i z => g i z / d i, fun i => (h i).div_nonneg (d.pos i).le, fun z hz => ?_⟩
  simp only [k _ _ (hz _), Lat.push, Rep.vol_lat, Rep.vol, Rep.push_pp]

omit [Sound] in
theorem subharmonicLimit_max {s : ℝ} (hs : 0 < s) {f : ℂ → ℝ} (hf : SubharmonicLimit f (closedBall 0 s)) :
    ∃ z, ‖z‖ = s ∧ ∀ y, ‖y‖ ≤ s → f y ≤ f z := by
  obtain ⟨z,hz,h⟩ :=
    (hf.upperSemicontinuousOn.mono sphere_subset_closedBall).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr hs.le) (isCompact_sphere ..)
  exact ⟨z, mem_sphere_zero_iff_norm.mp hz, fun y hy =>
    hf.le_const_closedBall hs (fun _ ha => h ha) y (mem_closedBall_zero_iff.mpr hy)⟩

/-- The volume of the pushforward lattice along holomorphic output matrices
is maximized somewhere on the circle. -/
theorem max_push (hr : ∀ i, 0 < r i)
    (x : Lat W d X) (Y : Frame ι)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (hs : ∀ i z, ‖z‖ ≤ r i → Surj (M i z)) :
    ∃ z : ι → ℂ, ∃ hz : ∀ i, ‖z i‖ = r i,
      ∀ y : ι → ℂ, ∀ hy : ∀ i, ‖y i‖ ≤ r i,
        vol (x.push Y _ (fun i => hs i _ (hy i))) ≤
          vol (x.push Y _ (fun i => hs i _ (hz i).le)) := by
  obtain ⟨f,hf,e⟩ := exists_subharmonicLimit_trim hr x Y hd hs
  choose z hz h using fun i => subharmonicLimit_max (hr i) (hf i)
  refine ⟨z,hz, fun y hy => ?_⟩
  rw [← e y hy, ← e z (fun i => (hz i).le)]
  exact trim_mono (Eventually.of_forall fun i => h i _ (hy i))

theorem max_merge (hr : ∀ i, 0 < r i) (x : Lat W d X) (y : Lat W d Y)
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i))) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = r i) ∧
      ∀ w : ι → ℂ, (∀ i, ‖w i‖ ≤ r i) →
        vol (x.merge y (fun i => M i (w i))) ≤ vol (x.merge y (fun i => M i (z i))) := by
  have h (i : ι) (j : Y i) (k : X i ⊕ Y i) :
      DiffContOnCl ℂ (fun z => Matrix.fromCols (M i z) 1 j k) (ball 0 (r i)) := by
    cases k
    · exact hd _ _ _
    · exact diffContOnCl_const
  obtain ⟨z,hz,h⟩ := max_push hr (x.sum y) Y h (fun _ _ _ => Surj.codiag _)
  exact ⟨z,hz,h⟩

/-- If holomorphic matrices give arrows at the boundary, they also do
throughout the disk. No cost bound or regularity of the volume required. -/
theorem max_arrow (hr : ∀ i, 0 < r i) {x : Lat W d X} {y : Lat W d Y}
    {M : ∀ i, ℂ → Matrix (Y i) (X i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → x.Arrow y (fun i => M i (z i)))
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ r i) :
    x.Arrow y (fun i => M i (w i)) := by
  obtain ⟨z,hz,k⟩ := max_merge hr x y hd
  exact Lat.arrow_iff_merge_vol.mpr (le_antisymm
    ((k w hw).trans_eq (Lat.arrow_iff_merge_vol.mp (h z hz)))
    (vol_mono (Lat.merge_le.mp le_rfl).2))

variable {A B : ThermalReg W.thermalScale}

theorem max_sends (hr : ∀ i, 0 < r i) {x : Cell W A} {y : Cell W B}
    {M : ∀ i, ℂ → Matrix (B i) (A i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 (r i)))
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = r i) → Sends x y (fun i => M i (z i)))
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ ≤ r i) :
    Sends x y (fun i => M i (w i)) := by
  have hp := (h (fun i => r i) (by simp [fun i => abs_of_pos (hr i)])).peer
  refine ⟨hp, max_arrow hr hd ?_ hw⟩
  intro z hz
  exact (h z hz).arrow

namespace Pad
open Topology

/-- The pad volume, evaluated even on moving inputs, is given by the limit
of a family of subharmonic functions. -/
theorem exists_subharmonicLimit (S : Pad W A) :
    ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) (closedBall 0 1)) ∧
      ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) →
        Tendsto (fun i => f i (z i)) W.U (𝓝 (vol (S z))) := by
  obtain ⟨f,h,e⟩ := exists_subharmonicLimit_trim (fun _ => one_pos)
    (S.x.val.rescale S.peer.fits) A S.diff_entry (fun i _ => S.surj i)
  refine ⟨f,h, fun z hz => trim_tendsto_iff.mp ?_⟩
  rw [e z hz, (S.pushes z hz).push, ← Cell.liftH_vol, liftH_ht]

/-- A pad has maximal volume somewhere on the circle. -/
theorem vol_max (S : Pad W A) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (h : ∀ i, r i ≤ 1) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ = r i) ∧
      ∀ y : ι → ℂ, (∀ i, ‖y i‖ ≤ r i) → vol (S y) ≤ vol (S z) := by
  obtain ⟨f,hf,e⟩ := S.exists_subharmonicLimit
  choose z hz k using fun i => subharmonicLimit_max (hr i)
    ((hf i).mono (closedBall_subset_closedBall (h i)))
  exact ⟨z,hz, fun y hy =>
    le_of_tendsto_of_tendsto'
      (e y (fun i => (hy i).trans (h i))) (e z (fun i => (hz i).le.trans (h i)))
      (fun i => k i _ (hy i))⟩

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.Submean
section

/-!
# Submean cone on ultralimits of circles

One-sided comparisons by limits of subharmonic functions. The boundary data
needn't be continuous or even measurable; they can depend on full families
of boundary arguments. We obtain mean inequalities using any continuous
majorants that depend only on the limiting boundary argument.

Includes transfer from calls to distance for lattice metric spaces.
-/

noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

variable {ι : Type} {U : Ultrafilter ι}

/-- Center or boundary arguments. -/
inductive Menu (U : Ultrafilter ι)
  | mid
  | edge (z : ι → Circle)

namespace Menu

def arg : Menu U → ι → ℂ
  | mid => 0
  | edge z => fun i => z i

@[simp] theorem arg_mid : (mid (U := U)).arg = 0 := rfl
@[simp] theorem arg_edge (z) : (edge (U := U) z).arg = fun i => (z i : ℂ) := rfl

theorem norm_le (m : Menu U) (i) : ‖m.arg i‖ ≤ 1 := by cases m <;> simp

theorem mem (m : Menu U) (i) : m.arg i ∈ (closedBall (0 : ℂ) 1) := mem_closedBall_zero_iff.mpr (m.norm_le i)

end Menu
open Menu

/-- Standard part of circle arguments. -/
def st (U : Ultrafilter ι) (z : ι → Circle) : Circle := (U.map z).lim

theorem tendsto_st (U : Ultrafilter ι) (z : ι → Circle) :
    Tendsto z U (𝓝 (st U z)) :=
  (U.map z).le_nhds_lim

@[simp] theorem st_const (U : Ultrafilter ι) (z : Circle) : st U (fun _ => z) = z :=
  tendsto_nhds_unique (tendsto_st ..) tendsto_const_nhds

/-- Assemble menu data from a candidate center and boundary values. -/
def plate {X : Type*} (x : X) (u : Circle → X) : Menu U → X
  | mid => x
  | edge z => u (st U z)

@[simp] theorem plate_mid {X : Type*} (x : X) (u : Circle → X) :
    plate (U := U) x u mid = x := rfl

@[simp] theorem plate_edge {X : Type*} (x : X) (u : Circle → X) (z) :
    plate (U := U) x u (edge z) = u (st U z) := rfl

def Menu.loc (m : Menu U) : ℂ := plate 0 (fun z : Circle => (z : ℂ)) m

theorem Menu.mem_loc (m : Menu U) : m.loc ∈ (Metric.closedBall (0 : ℂ) 1) := by
  cases m <;> simp [Menu.loc]

theorem Menu.tendsto_loc (m : Menu U) : Tendsto m.arg U (𝓝 m.loc) := by
  cases m with
  | mid => exact tendsto_const_nhds
  | edge z => exact (continuous_subtype_val.tendsto _).comp (tendsto_st U z)

/-- Submean comparison. At center allow smaller; at boundary, larger. -/
def Subm (v : Menu U → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ f : ι → ℂ → ℝ, (∀ i, SubharmonicLimit (f i) (Metric.closedBall (0 : ℂ) 1)) ∧
    (∀ᶠ i in U, v mid ≤ f i 0 + ε) ∧
    ∀ z : ι → Circle, ∀ᶠ i in U, f i (z i) ≤ v (edge z) + ε

variable {v w : Menu U → ℝ}

namespace Subm

theorem of_subharmonicLimit {f : ι → ℂ → ℝ} (hf : ∀ i, SubharmonicLimit (f i) (Metric.closedBall (0 : ℂ) 1))
    (hv : ∀ m, Tendsto (fun i => f i (m.arg i)) U (𝓝 (v m))) : Subm v := by
  intro ε hε
  refine ⟨f,hf, ?_, fun z => (hv (edge z)).eventually (ge_mem_nhds (by linarith))⟩
  exact ((hv mid).add_const ε).eventually (le_mem_nhds (by linarith))

theorem approx
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : Menu U → ℝ, Subm w ∧ v mid ≤ w mid + ε ∧
      ∀ z, w (edge z) ≤ v (edge z) + ε) :
    Subm v := by
  intro ε hε
  obtain ⟨w,hw,h₀,h₁⟩ := h _ (half_pos hε)
  obtain ⟨f,hf,hf₀,hf₁⟩ := hw _ (half_pos hε)
  exact ⟨f,hf,hf₀.mono (fun i hi => by linarith), fun z =>
    (hf₁ z).mono (fun i hi => by linarith [h₁ z])⟩

theorem congr (hv : Subm v) (h : ∀ m, v m = w m) : Subm w :=
  (funext h : v = w) ▸ hv

theorem const (c : ℝ) : Subm (fun _ : Menu U => c) :=
  of_subharmonicLimit (fun _ => SubharmonicLimit.const c) (fun _ => tendsto_const_nhds)

theorem add (hv : Subm v) (hw : Subm w) : Subm (fun m => v m + w m) := by
  intro ε hε
  obtain ⟨f,hf,h,k⟩ := hv _ (half_pos hε)
  obtain ⟨g,hg,h',k'⟩ := hw _ (half_pos hε)
  refine ⟨_, fun i => (hf i).add (hg i), ?_, fun z => ?_⟩
  · filter_upwards [h,h'] with i hi hi'
    linarith
  · filter_upwards [k z,k' z] with i hi hi'
    linarith

theorem mul (hv : Subm v) {c : ℝ} (hc : 0 < c) : Subm (fun m => c * v m) := by
  intro ε hε
  obtain ⟨f,hf,h,k⟩ := hv _ (div_pos hε hc)
  refine ⟨_, fun i => (hf i).nonneg_mul hc.le, ?_, fun z => ?_⟩
  · filter_upwards [h] with i hi
    simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hi hc.le
  · filter_upwards [k z] with i hi
    simpa only [mul_add, mul_div_cancel₀ _ hc.ne'] using mul_le_mul_of_nonneg_left hi hc.le

/-- The maximum principle holds without regularity hypotheses on the data. -/
theorem le_const (hv : Subm v) {c : ℝ} (h : ∀ z, v (edge z) ≤ c) :
    v mid ≤ c := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  obtain ⟨f,hf,h₀,h₁⟩ := hv _ (half_pos hε)
  choose z hz k using fun i => subharmonicLimit_max one_pos (hf i)
  let a (i) : Circle := ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  obtain ⟨i,hi,hi'⟩ := (h₀.and (h₁ a)).exists
  change f i (z i) ≤ _ at hi'
  linarith [k i 0 (by simp), h a]

theorem tsum {β : Type*} {f : Menu U → β → ℝ} (hf : ∀ j, Subm (fun m => f m j))
    (hs : ∀ m, Summable (f m)) (hn : ∀ m j, 0 ≤ f m j) :
    Subm (fun m => ∑' j, f m j) := by
  classical
  have h (s : Finset β) : Subm (fun m => ∑ j ∈ s, f m j) := by
    induction s using Finset.induction_on with
    | empty => simpa using Subm.const (U := U) 0
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j).add ih
  refine approx fun ε hε => ?_
  obtain ⟨s,h₀⟩ := ((hs mid).hasSum.eventually (le_mem_nhds
    (sub_lt_self _ hε))).exists
  exact ⟨_,h s, sub_le_iff_le_add.mp h₀, fun z =>
    le_add_of_le_of_nonneg ((hs _).sum_le_tsum _ (fun _ _ => hn _ _)) hε.le⟩

/-- Integral transfer by Riemann sums from below. No uniform tail control
needed as only the center needs approximation from below. -/
theorem integral {f : Menu U → ℝ → ℝ}
    (hf : ∀ t, Subm (fun m => f m t))
    (hi : ∀ m, IntegrableOn (f m) (Set.Ioi 0))
    (hn : ∀ m t, 0 ≤ f m t) (ha : ∀ m, Antitone (f m)) :
    Subm (fun m => ∫ t in Set.Ioi 0, f m t) := by
  refine approx fun ε hε => ?_
  obtain ⟨d,hd,h₀⟩ := exists_pos_mul_lt hε (f mid 0)
  let g m t := f m (d*t)
  have anti m : AntitoneOn (g m) (Set.Ici 0) :=
    fun _ _ _ _ h => ha m (mul_le_mul_of_nonneg_left h hd.le)
  have int m : IntegrableOn (g m) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff _ _ hd).mpr (by rw [mul_zero]; exact hi m)
  have sum m : Summable (fun n : ℕ => g m n) :=
    (anti m).summable_of_integrableOn_Ioi_zero (int m) (fun _ _ => hn _ _)
  have sub : Subm (fun m => ∑' n : ℕ, g m (n+1 : ℕ)) :=
    tsum (fun _ => hf _) (fun m => (summable_nat_add_iff (f := fun n => g m n) 1).mpr (sum m))
      (fun _ _ => hn _ _)
  have eq m : (∫ t in Set.Ioi 0, f m t) = d * ∫ t in Set.Ioi 0, g m t := by
    simp [g, integral_comp_mul_left_Ioi _ _ hd, mul_inv_cancel_left₀ hd.ne']
  refine ⟨_, sub.mul hd, ?_, fun z => ?_⟩
  · rw [eq mid]
    refine (mul_le_mul_of_nonneg_left ((anti mid).integral_le_tsum (sum mid)
      (fun _ _ => hn _ _)) hd.le).trans ?_
    rw [(sum mid).tsum_eq_zero_add, mul_add]
    rw [add_comm _ ε]
    exact add_le_add (by simpa [g, mul_comm] using h₀.le) le_rfl
  · rw [eq (edge z)]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left ((anti _).tsum_add_one_le_integral
        (int _) (fun _ _ => hn _ _)) hd.le) hε.le

end Subm

/-- Continuous real boundary data with mean as center. -/
def Mean (v : Menu U → ℝ) : Prop :=
  ∃ u : Circle → ℝ, Continuous u ∧
    v mid = (∫ z, u z ∂circleMeasure) ∧ ∀ z, v (edge z) = u (st U z)

private theorem loopInt {u : Circle → ℝ} (hu : Continuous u) :
    Integrable u circleMeasure :=
  hu.integrable_of_hasCompactSupport (.of_compactSpace _)

namespace Mean

theorem const (c : ℝ) : Mean (fun _ : Menu U => c) :=
  ⟨fun _ => c, continuous_const, by simp, fun _ => rfl⟩

theorem add (hv : Mean v) (hw : Mean w) : Mean (fun m => v m + w m) := by
  obtain ⟨f,hf,h,k⟩ := hv
  obtain ⟨g,hg,h',k'⟩ := hw
  exact ⟨fun z => f z + g z, hf.add hg,
    by simp only [integral_add (loopInt hf) (loopInt hg), h,h'],
    fun z => by simp only [k,k']⟩

theorem neg (hv : Mean v) : Mean (fun m => - v m) := by
  obtain ⟨f,hf,h,k⟩ := hv
  exact ⟨fun z => - f z, hf.neg, by simp only [integral_neg,h], fun z => by simp only [k]⟩

theorem mul (hv : Mean v) (c : ℝ) : Mean (fun m => v m * c) := by
  obtain ⟨f,hf,h,k⟩ := hv
  exact ⟨fun z => f z * c, hf.mul continuous_const, by simp only [integral_mul_const,h],
    fun z => by simp only [k]⟩

theorem exists_poisson (hv : Mean v) :
    ∃ f : ℂ → ℝ, ContinuousOn f (sphere 0 1) ∧ ∀ m, v m = poisson f 0 1 m.loc := by
  obtain ⟨u,hu,h,k⟩ := hv
  let f := Function.extend (fun z : Circle => (z : ℂ)) u 0
  have e (z : Circle) : f z = u z := Subtype.val_injective.extend_apply _ _ _
  have hc : ContinuousOn f (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hu.congr (fun z => (e z).symm)
  refine ⟨f,hc,?_⟩
  rintro (_|z)
  · simp only [loc, plate_mid, poisson.center hc one_pos, avg_eq_integral_one, e, h]
  · simp only [loc, plate_edge, poisson.of_sphere (st U z).property, k, e]

theorem exists_analytic (hv : Mean v) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1) ∧ ∀ m, |(f m.loc).re - v m| ≤ ε := by
  obtain ⟨g,hg,e⟩ := hv.exists_poisson
  obtain ⟨f,hf,k⟩ := poisson.exists_analytic_closedBall one_pos hg hε
  refine ⟨f,hf, fun m => ?_⟩
  obtain ⟨hl,hr⟩ := k _ m.mem_loc
  exact abs_le.mpr ⟨by linarith [e m], by linarith [e m]⟩

theorem subm (hv : Mean v) : Subm v := by
  obtain ⟨f,hc,e⟩ := hv.exists_poisson
  have hp := poisson.continuousOn hc
  refine Subm.of_subharmonicLimit (fun _ => SubharmonicLimit.of_subharmonic (Subharmonic.harmonic hp ?_)) (fun m => ?_)
  · rw [interior_closedBall _ one_ne_zero]
    exact poisson.harmonic hc
  · rw [e]
    exact (hp _ m.mem_loc).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨m.tendsto_loc, Eventually.of_forall m.mem⟩)

end Mean

def meanPlate (U : Ultrafilter ι) (u : Circle → ℝ) : Menu U → ℝ :=
  plate (∫ z, u z ∂circleMeasure) u

theorem mean_mk {u : Circle → ℝ} (hu : Continuous u) :
    Mean (meanPlate U u) :=
  ⟨_,hu,rfl, fun _ => rfl⟩

namespace Subm

theorem le (hv : Subm v) (hw : Mean w) (h : ∀ z, v (edge z) ≤ w (edge z)) :
    v mid ≤ w mid :=
  sub_nonpos.mp ((hv.add hw.neg.subm).le_const (fun z => sub_nonpos.mpr (h z)))

theorem le_integral (hv : Subm v) {u : Circle → ℝ} (hu : Continuous u)
    (h : ∀ z, v (edge z) ≤ u (st U z)) :
    v mid ≤ ∫ z, u z ∂circleMeasure :=
  hv.le (mean_mk hu) h

end Subm

section Distance

variable {X : Type*} [Lattice X] [Book X]
variable {x y : Menu U → X}

/-- ShiftedLattice comparison at continuous real strikes. -/
def Tested (x y : Menu U → X) : Prop :=
  ∀ s : Menu U → ℝ, Mean s → Subm (fun m => call (x m) (y m) (s m))

namespace Tested

variable [MetricSpace X] [Priced X]

theorem tail_div (h : Tested x y) (hv : Mean v) (hp : ∀ m, 0 < v m) :
    Subm (fun m => tail (x m) (y m) 0 ^ 2 / v m) := by
  have hs : Subm (fun m => ∫ t in Set.Ioi 0, call (x m) (y m) (v m * t)) :=
    Subm.integral (fun t => h _ (hv.mul t))
      (fun m => (integrableOn_Ioi_comp_mul_left_iff _ _ (hp m)).mpr (integrable_call_Ioi ..))
      (fun _ _ => call_nonneg ..)
      (fun m _ _ ha => call_anti _ _ (mul_le_mul_of_nonneg_left ha (hp m).le))
  refine (hs.mul zero_lt_two).congr (fun m => ?_)
  rw [← tail_sq_scaling _ _ _ (hp m), mul_zero]

theorem dist_div (h : Tested x y) (k : Tested y x) (hv : Mean v) (hp : ∀ m, 0 < v m) :
    Subm (fun m => dist (x m) (y m) ^ 2 / v m) := by
  simp_rw [dist_sq_tail, add_div]
  exact (h.tail_div hv hp).add (k.tail_div hv hp)

/-- Upgrade the comparisons for calls in both directions to a comparison
principle for distance itself. -/
theorem dist_le (h : Tested x y) (k : Tested y x) (hv : Mean v)
    (he : ∀ z, dist (x (edge z)) (y (edge z)) ≤ v (edge z)) :
    dist (x mid) (y mid) ≤ v mid := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hn z := dist_nonneg.trans (he z)
  have hn₀ : 0 ≤ v mid := (Subm.const 0).le hv hn
  have hp (m) : 0 < v m + ε := by
    cases m with
    | mid => exact add_pos_of_nonneg_of_pos hn₀ hε
    | edge z => exact add_pos_of_nonneg_of_pos (hn z) hε
  have hw := hv.add (Mean.const ε)
  refine le_of_sq_le_sq ?_ (hp mid).le
  rw [sq (v mid + ε), ← div_le_iff₀ (hp mid)]
  refine (h.dist_div k hw hp).le hw (fun z => ?_)
  rw [div_le_iff₀ (hp _), ← sq]
  exact pow_le_pow_left₀ dist_nonneg (le_add_of_le_of_nonneg (he z) hε.le) _

theorem dist_le_integral (h : Tested x y) (k : Tested y x)
    {u : Circle → ℝ} (hu : Continuous u)
    (he : ∀ z, dist (x (edge z)) (y (edge z)) ≤ u (st U z)) :
    dist (x mid) (y mid) ≤ ∫ z, u z ∂circleMeasure :=
  h.dist_le k (mean_mk hu) he

end Tested
end Distance

end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.HolomorphicFamilies
section

/-!
# Holomorphic ribbons

Like pads but without cost restriction. Thus even fixed doors of unbounded
operator cost (involving diagonal scores) can act without the need for
approximations, and we still have good closure properties and volume
comparisons.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

open Menu Presentation Circuit

variable {ι : Type} [Sound] {W : Env ι}
variable {A B : ThermalReg W.thermalScale}

def Ribbon (s : (ι → ℂ) → Cell W A) : Prop :=
  ∃ (X : ThermalReg W.thermalScale) (x : Cell W X)
    (M : ∀ i, ℂ → Matrix (A i) (X i) ℂ),
    (∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) (closedBall (0 : ℂ) 1)) ∧
    ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (s z) (fun i => M i (z i))

theorem Pad.ribbon (S : Pad W A) : Ribbon S :=
  ⟨S.src,S.x,S.mat,S.hol,S.pushes⟩

open scoped Kronecker Matrix.Norms.L2Operator

namespace Ribbon

variable {s : (ι → ℂ) → Cell W A}

theorem eq_of_eventuallyEq (hs : Ribbon s)
    {z w : ι → ℂ} (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (h : z =ᶠ[W.U] w) : s z = s w := by
  obtain ⟨_,_,_,_,p⟩ := hs
  exact ((p z hz).congr' (p w hw).surj (h.mono fun _ => congrArg _)).unique (p w hw)

theorem const (a : Cell W A) : Ribbon (fun _ => a) :=
  ⟨_,a,fun _ _ => 1, fun _ _ _ => analyticOnNhd_const, fun _ _ => .refl _⟩

theorem comp (hs : Ribbon s) {f : ι → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (closedBall (0 : ℂ) 1)) (hm : ∀ i, Set.MapsTo (f i) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1)) :
    Ribbon (fun z => s (fun i => f i (z i))) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  exact ⟨X,x,fun i z => M i (f i z), fun i j k => (h i j k).comp (hf i) (hm i),
    fun _ hz => p _ (fun i => mem_closedBall_zero_iff.mp (hm i
      (mem_closedBall_zero_iff.mpr (hz i))))⟩

theorem push (hs : Ribbon s) {M : ∀ i, ℂ → Matrix (B i) (A i) ℂ}
    (hM : ∀ i j k, AnalyticOnNhd ℂ (fun z => M i z j k) (closedBall (0 : ℂ) 1))
    {t : (ι → ℂ) → Cell W B}
    (p : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes (s z) (t z) (fun i => M i (z i))) :
    Ribbon t := by
  obtain ⟨X,x,N,hN,p'⟩ := hs
  exact ⟨X,x,fun i z => M i z * N i z,
    fun i j k z hz => analyticAt_matrix_mul (M i) (N i)
      (fun _ _ => hM i _ _ z hz) (fun _ _ => hN i _ _ z hz) j k,
    fun z hz => (p' z hz).trans (p z hz)⟩

theorem gate [HasCellAction] (hs : Ribbon s) (g : (GateSystem.Gate A B)) :
    Ribbon (fun z => run g (s z)) :=
  hs.push (M := fun i _ => g.mat i) (fun _ _ _ => analyticOnNhd_const)
    (fun _ _ => Cell.pushes_run ..)

theorem tensor [HasCellAction] [HasInterchange] (hs : Ribbon s)
    {t : (ι → ℂ) → Cell W B} (ht : Ribbon t) :
    Ribbon (fun z => (Wiring.pack (s z) (t z))) := by
  obtain ⟨X,x,M,h,p⟩ := hs
  obtain ⟨Y,y,N,k,q⟩ := ht
  exact ⟨_,(Wiring.pack x y), fun i z => M i z ⊗ₖ N i z, fun _ _ _ => (h _ _ _).mul (k _ _ _),
    fun z hz => (p z hz).pack (q z hz)⟩

/-- An exponential scalar matrix acts exactly by shift in a cloud. -/
theorem pushes_shift (x : Cell W A)
    {c : ι → ℂ} {r : ℝ} (hc : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
    Pushes x (ShiftedLattice.shift x r) (fun i => Complex.exp (c i / W.t i) • 1) := by
  have toll {c : ι → ℂ} {r : ℝ} (h : Tendsto (fun i => (c i).re) W.U (𝓝 r)) :
      Toll W.thermalScale (fun i => ‖Complex.exp (c i / W.t i)‖) r := by
    intro a ha
    filter_upwards [h.eventually (ge_mem_nhds ha)] with i hi
    rw [Complex.norm_exp, Complex.div_ofReal_re]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hi (W.t_pos i).le)
  refine Pushes.of_inverse (U := fun i => Complex.exp ((-c i) / W.t i) • 1)
    ?_ ((Sends.refl x).smul (toll hc))
    (shift_sends.mpr ((Sends.refl x).smul (toll hc.neg)))
  intro i
  rw [smul_mul_assoc, Matrix.one_mul, smul_smul, neg_div, ← Complex.exp_add]
  simp

theorem vary (hs : Ribbon s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    Ribbon (fun z => shift (s z) (f (limUnder W.U z)).re) := by
  refine hs.push (M := fun i z => Complex.exp (f z / W.t i) • 1)
    (fun _ _ _ => hf.div_const.cexp.mul analyticOnNhd_const)
    (fun z hz => pushes_shift _ ?_)
  have hz' : ∀ᶠ i in W.U, z i ∈ (closedBall (0 : ℂ) 1) :=
    Eventually.of_forall fun i => mem_closedBall_zero_iff.mpr (hz i)
  obtain ⟨ζ,hζ,k⟩ := (isCompact_closedBall ..).ultrafilter_le_nhds' (W.U.map z) hz'
  change Tendsto z W.U (𝓝 ζ) at k
  rw [k.limUnder_eq]
  exact (Complex.continuous_re.tendsto _).comp
    ((hf.continuousOn ζ hζ).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨k,hz'⟩))

end Ribbon

section
omit [Sound]
variable {w : ThermalScale ι} {X : ThermalReg w}

/-- Doors at menu points given by holomorphic matrices on the disk.
Require neither invertibility nor cost bounds elsewhere. -/
def HolGate (g : Menu w.U → ((GateSystem.Gate X X))) : Prop :=
  ∃ f : ∀ i, ℂ → Matrix (X i) (X i) ℂ,
    (∀ i j k, DiffContOnCl ℂ (fun z => f i z j k) (ball 0 1)) ∧
    ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)

theorem HolGate.const (g : (GateSystem.Gate X X)) : HolGate (fun _ => g) :=
  ⟨fun i _ => g.mat i, fun _ _ _ => diffContOnCl_const,
    fun _ => Eventually.of_forall fun _ => rfl⟩

theorem HolGate.par_id {g : Menu w.U → ((GateSystem.Gate X X))} (hg : HolGate g) (Y : ThermalReg w) :
    HolGate (fun m => (GateSystem.par (g m) ((idG : (GateSystem.Gate Y Y))))) := by
  obtain ⟨f,hf,e⟩ := hg
  exact ⟨fun i z => f i z ⊗ₖ 1, fun _ _ _ => (hf _ _ _).smul diffContOnCl_const,
    fun m => (e m).mono fun i hi => by rw [MatrixIso.mat_par, MatrixIso.mat_idG, hi]⟩

theorem HolGate.of_eventually {g : Menu w.U → ((GateSystem.Gate X X))} {f : ∀ i, ℂ → Matrix (X i) (X i) ℂ}
    (hf : ∀ᶠ i in w.U, ContinuousOn (f i) (Metric.closedBall (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ (f i) (ball 0 1))
    (h : ∀ m, ∀ᶠ i in w.U, (g m).mat i = f i (m.arg i)) :
    HolGate g := by
  classical
  have k : ∀ᶠ i in w.U, DiffContOnCl ℂ (f i) (ball 0 1) :=
    hf.mono fun _ hi => .mk_ball hi.2.differentiableOn hi.1
  refine ⟨fun i => if DiffContOnCl ℂ (f i) (ball 0 1) then f i else fun _ => 0,
    fun i j l => ?_, fun m => ?_⟩
  · dsimp only; split
    · rename_i hi
      exact (Matrix.entryLinearMap ℂ ℂ j l).toContinuousLinearMap.differentiable
        |>.comp_diffContOnCl hi
    · exact diffContOnCl_const
  · filter_upwards [k,h m] with i hi e
    rw [ite_eq_left hi, e]

end

/-- Volume transfer for menu data given by a holomorphic output.
We require full rank throughout, but identity as a cell only on the menu. -/
theorem subm_vol (s : Menu W.U → Cell W A)
    (x : Cell W B) {M : ∀ i, ℂ → Matrix (A i) (B i) ℂ}
    (hd : ∀ i j k, DiffContOnCl ℂ (fun z => M i z j k) (ball 0 1))
    (hs : ∀ i z, ‖z‖ ≤ 1 → Surj (M i z))
    (p : ∀ m, Pushes x (s m) (fun i => M i (m.arg i))) :
    Subm (fun m => vol (s m)) := by
  obtain ⟨f,hf,h⟩ := exists_subharmonicLimit_trim (fun _ => one_pos)
    (x.val.rescale (p mid).peer.fits) A hd hs
  refine Subm.of_subharmonicLimit hf (fun m => OAI.Analysis.trim_tendsto_iff.mp ?_)
  rw [h _ m.norm_le, (p m).push, ← Cell.liftH_vol, liftH_ht]

/-- Volume comparison when acting by a holomorphic gate and adjoining to
another ribbon. The joined output matrix always has full rank, even if the
gate matrix is singular off the menu. -/
theorem Ribbon.subm_join [HasCellAction]
    {s t : (ι → ℂ) → Cell W A} (hs : Ribbon s) (ht : Ribbon t)
    {g : Menu W.U → ((GateSystem.Gate A A))} (hg : HolGate (X := A) g) :
    Subm (fun m => vol (run (g m) (s m.arg) ⊔ t m.arg)) := by
  obtain ⟨X,x,M,hM,p⟩ := hs
  obtain ⟨Y,y,N,hN,q⟩ := ht
  obtain ⟨f,hf,e⟩ := hg
  have hpeer := (p 0 (by simp)).peer.trans (q 0 (by simp)).peer.symm
  let L i z := Matrix.fromCols (f i z * M i z) (N i z)
  have sur i z (hz : ‖z‖ ≤ 1) : Surj (L i z) := by
    obtain ⟨R,hR⟩ := ((q (fun _ => z) (fun _ => hz)).surj i).right
    refine Surj.of_right (N := Matrix.fromRows 0 R) ?_
    rw [Matrix.fromCols_mul_fromRows, hR, Matrix.mul_zero, zero_add]
  refine subm_vol _ (x.plus y hpeer) ?_ sur (fun m => ?_)
  · rintro i j (k|k)
    · exact diff_mul (hf i)
        (fun _ _ => (hM i _ _).differentiableOn.diffContOnCl_ball Set.Subset.rfl) j k
    · exact (hN i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl
  · exact (((p _ m.norm_le).trans (Cell.pushes_run (g m) _)).cols (q _ m.norm_le)).congr'
      (fun i => sur _ _ (m.norm_le i))
      ((e m).mono fun i hi => by simp only [hi, L])

/-! ## Permuting pads -/

section
omit [Sound]
variable {w : ThermalScale ι}

theorem boundedSurj_perm (X Y : ThermalReg w) (e : ∀ i, X i ≃ Y i) :
    BoundedSurj w X Y (MatrixIso.perm (X := X) (Y := Y) e).mat 0 := by
  let g : (GateSystem.Gate X Y) := MatrixIso.perm e
  refine ⟨g.peer, Fare.of_bound ?_, g.back, g.forward, Fare.of_bound ?_⟩ <;>
    exact Eventually.of_forall fun i => by rw [zero_div, Real.exp_zero]; exact Equiv.norm_pmat_le _

theorem boundedSurj_swap (X Y : ThermalReg w) :
    BoundedSurj w ((GateSystem.pair X Y)).toReg ((GateSystem.pair Y X)).toReg (swapG : (GateSystem.Gate (GateSystem.pair X Y) _)).mat 0 :=
  boundedSurj_perm ..

theorem boundedSurj_assoc (X Y Z : ThermalReg w) :
    BoundedSurj w ((GateSystem.pair (((GateSystem.pair X Y))) Z)).toReg ((GateSystem.pair X (((GateSystem.pair Y Z))))).toReg
      (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair X Y))) Z) _)).mat 0 :=
  boundedSurj_perm ..

end

namespace Pad

def gate [HasCellAction] (S : Pad W A) (g : (GateSystem.Gate A B)) {r : ℝ}
    (h : BoundedSurj W.thermalScale A B g.mat r) :
    Pad W B where
  val z := run g (S z)
  src := S.src
  x := S.x
  mat i z := g.mat i * S.mat i z
  hol i j k z hz := analyticAt_matrix_mul (fun _ => g.mat i) (S.mat i)
    (fun _ _ => analyticAt_const) (fun _ _ => S.hol i _ _ z hz) j k
  cost := S.cost + r
  boundedSurj _ hz := (S.boundedSurj _ hz).trans h
  pushes _ hz := (S.pushes _ hz).trans (Cell.pushes_run ..)

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Disk.Interpolation
section

/-!
# Disk interpolation for Schanuel

This file proves the existence of a stabilized disk interpolation system.

* Supports; joint comparison; full menus and W structure.
* Construction from seeds: crossing and splitting.
* Restriction and disk support result.
* Seeds from windows; conclusion.
-/

noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Disk

open Filter Topology Metric MeasureTheory ShiftedLattice

open CAT

/-- Squared distance control with errors in strip bases. -/
theorem sq_le {X : Type*} [Lattice X] [Book X] [MetricSpace X] [Priced X] [Space X]
    {x y a b : X} {L : ℝ} (h : Strip x a L) (k : Strip y b L) :
    dist x y ^ 2 ≤ 4 * L * (gap x y + gap y x) + dist a b ^ 2 := by
  have h₁ := h.sq_sub y x
  have h₂ := k.sq_sub x y
  rw [dist_self, dist_comm y x] at h₁
  rw [dist_self] at h₂
  have h₃ := cross_le x y a b
  unfold cross at h₃
  linarith [sq_nonneg (dist x y - dist a b)]

section

open Menu Presentation Circuit

variable {ι : Type} [Sound] {W : Env ι}
variable {A B : ThermalReg W.thermalScale}

open LatticeAction
variable [HasCellAction] [Stabilize.{1,1}]
-- Avoid using `(Stable (Cell W))`, `(Menu W.U)` in `variable` binders (hygiene)

section

/-!
## Supported menus

One-sided approximate support by ribbons, allowing stabilization, and
comparison principles.
-/

variable {x y : Menu W.U → Stable (Cell W) A} {ε δ : ℝ}

/-- Direct approximation, not yet allowing spectators. -/
def Approx (x : (Menu W.U) → (Stable (Cell W)) A) (ε : ℝ) : Prop :=
  ∃ s : (ι → ℂ) → Cell W A, Ribbon s ∧
    gap (x mid) (Stable.pure (s 0)) ≤ ε ∧
    ∀ z, gap (Stable.pure (s (edge z : (Menu W.U)).arg)) (x (edge z)) ≤ ε

theorem Ribbon.approx {s : (ι → ℂ) → Cell W A} (hs : Ribbon s) (hε : 0 ≤ ε) :
    Approx (fun m => Stable.pure (s m.arg)) ε :=
  ⟨s,hs,by simpa, fun z => by simpa⟩

namespace Approx

theorem gate (hx : Approx x ε) (g : (GateSystem.Gate A B)) :
    Approx (fun m => run g (x m)) ε := by
  obtain ⟨s,hs,h,k⟩ := hx
  refine ⟨_, hs.gate g, ?_, fun z => ?_⟩
  · rwa [Stable.pure_run, gap_run]
  · rw [Stable.pure_run, gap_run]
    apply k

theorem tensor [HasInterchange] (hx : Approx x ε)
    {u : (Menu W.U) → (Stable (Cell W)) B} (hu : Approx u δ) :
    Approx (fun m => (Wiring.pack (x m) (u m))) (ε + δ) := by
  obtain ⟨s,hs,h,k⟩ := hx
  obtain ⟨t,ht,h',k'⟩ := hu
  refine ⟨_, hs.tensor ht, ?_, fun z => ?_⟩
  · rw [Stable.pure_pack]
    exact (gap_pack_le ..).trans (add_le_add h h')
  · rw [Stable.pure_pack]
    exact (gap_pack_le ..).trans (add_le_add (k z) (k' z))

theorem pad [HasInterchange] (hx : Approx x ε) (b : Cell W B) :
    Approx (fun m => (Wiring.pack (x m) (Stable.pure b))) ε := by
  simpa only [add_zero] using hx.tensor ((Ribbon.const b).approx le_rfl)

theorem vary (hx : Approx x ε)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    Approx (fun m => shift (x m) (f m.loc).re) ε := by
  obtain ⟨s,hs,h,k⟩ := hx
  refine ⟨_, hs.vary hf, ?_, fun z => ?_⟩
  · dsimp only
    rw [Stable.pure_shift, ← mid.tendsto_loc.limUnder_eq, arg_mid, gap_shift]
    exact h
  · rw [Stable.pure_shift, (edge z).tendsto_loc.limUnder_eq, gap_shift]
    exact k z

end Approx

/-- One-sided approximation after stabilization. -/
def Supported (x : (Menu W.U) → (Stable (Cell W)) A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : ThermalReg W.thermalScale) (b : Cell W B),
    Approx (fun m => (Wiring.pack (x m) (Stable.pure b))) ε

theorem Ribbon.supported [HasInterchange] {s : (ι → ℂ) → Cell W A} (hs : Ribbon s) :
    Supported (fun m => Stable.pure (s m.arg)) :=
  fun _ hε => ⟨_, vac, (hs.approx hε.le).pad vac⟩

namespace Supported

theorem const (a : (Stable (Cell W)) A) : Supported (fun _ => a) := by
  intro ε hε
  obtain ⟨B,b,t,h⟩ := Stable.dense a hε
  exact ⟨B,b,_, Ribbon.const t, (gap_le_dist ..).trans h.le, fun _ =>
    (gap_le_dist ..).trans ((dist_comm ..).trans_le h.le)⟩

theorem limit (h : ∀ ε : ℝ, 0 < ε → ∃ y : (Menu W.U) → (Stable (Cell W)) A,
    Supported y ∧ ∀ m, dist (x m) (y m) ≤ ε) : Supported x := by
  intro ε hε
  obtain ⟨y,hy,d⟩ := h _ (half_pos hε)
  obtain ⟨B,b,s,hs,hc,he⟩ := hy _ (half_pos hε)
  refine ⟨B,b,s,hs, ?_, fun z => ?_⟩
  · apply (gap_triangle _ ((Wiring.pack (y mid) (Stable.pure b))) _).trans
    rw [gap_pack_right]
    exact (add_le_add ((gap_le_dist ..).trans (d mid)) hc).trans (by simp)
  · apply (gap_triangle _ ((Wiring.pack (y (edge z)) (Stable.pure b))) _).trans
    rw [gap_pack_right]
    have d' := (dist_comm ..).trans_le (d (edge z))
    exact (add_le_add (he z) ((gap_le_dist ..).trans d')).trans (by simp)

theorem gate (hx : Supported x) (g : (GateSystem.Gate A B)) :
    Supported (fun m => run g (x m)) := by
  intro ε hε
  obtain ⟨C,c,h⟩ := hx _ hε
  refine ⟨C,c,?_⟩
  simpa -index only [run_par, run_id] using h.gate ((GateSystem.par g idG))

theorem tensor [HasInterchange] (hx : Supported x)
    {u : (Menu W.U) → (Stable (Cell W)) B} (hu : Supported u) :
    Supported (fun m => (Wiring.pack (x m) (u m))) := by
  intro ε hε
  obtain ⟨C,c,h⟩ := hx _ (half_pos hε)
  obtain ⟨D,d,k⟩ := hu _ (half_pos hε)
  refine ⟨_, (Wiring.pack c d), ?_⟩
  simpa -index only [Stable.pure_pack, run_seq, run_assoc, run_par, run_id,
    run_inv_assoc, run_swap, add_halves] using
    (h.tensor k).gate ((GateSystem.seq assocG (GateSystem.seq (GateSystem.par idG (((GateSystem.seq (invG assocG) (GateSystem.seq (GateSystem.par swapG idG) assocG))))) (invG assocG))))

theorem vary (hx : Supported x) {v : (Menu W.U) → ℝ} (hv : Mean v) :
    Supported (fun m => shift (x m) (v m)) := by
  refine limit fun δ hδ => ?_
  obtain ⟨f,hf,k⟩ := hv.exists_analytic hδ
  refine ⟨fun m => shift (x m) (f m.loc).re, fun ε hε => ?_, fun m => ?_⟩
  · obtain ⟨B,b,h⟩ := hx _ hε
    refine ⟨B,b,?_⟩
    simpa only [shift_pack] using h.vary hf
  · rw [dist_comm, dist_shift_left]
    exact k m

variable [HasInterchange]

/-- Simultaneous approximation with the same spectator. -/
theorem common (hx : Supported x) (hy : Supported y) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B),
      Approx (fun m => (Wiring.pack (x m) (Stable.pure b))) ε ∧
      Approx (fun m => (Wiring.pack (y m) (Stable.pure b))) ε := by
  obtain ⟨C,c,h⟩ := hx _ hε
  obtain ⟨D,d,k⟩ := hy _ hε
  refine ⟨_, (Wiring.pack c d), ?_, ?_⟩
  · simpa -index only [run_assoc, Stable.pure_pack] using (h.pad d).gate assocG
  · simpa -index only [run_seq, run_assoc, run_par, run_id, run_swap, Stable.pure_pack] using
      (k.pad c).gate ((GateSystem.seq assocG (GateSystem.par idG swapG)))

omit [HasInterchange] in
private theorem step (g : (GateSystem.Gate A A)) {a b c d : (Stable (Cell W)) A}
    (h : gap a c ≤ ε / 2) (k : gap b d ≤ ε / 2) :
    vol (run g a ⊔ b) - vol (run g c ⊔ d) ≤ ε := by
  refine (vol_sub_le_gap ..).trans ((gap_sup_le ..).trans ?_)
  rw [gap_run]
  exact (add_le_add h k).trans_eq (add_halves ε)

/-- Fundamental submean comparison for joins, allowing gauges. -/
theorem gated (hx : Supported x) (hy : Supported y)
    {g : (Menu W.U) → ((GateSystem.Gate A A))} (hg : HolGate (X := A) g) :
    Subm (fun m => vol (run (g m) (x m) ⊔ y m)) := by
  refine Subm.approx fun ε hε => ?_
  obtain ⟨B,b,⟨s,hs,h,k⟩,t,ht,h',k'⟩ := hx.common hy (half_pos hε)
  refine ⟨_, (hs.subm_join ht (hg.par_id B)).add (Subm.const (- vol b)), ?_, fun z => ?_⟩
  · have d := step ((GateSystem.par (g mid) idG)) h h'
    rw [run_par, run_id, ← sup_pack, vol_pack, ← Stable.pure_run,
      ← Stable.pure_sup, Stable.vol_pure, Stable.vol_pure] at d
    dsimp only [arg_mid]
    linarith
  · have d := step ((GateSystem.par (g (edge z)) idG)) (k z) (k' z)
    rw [run_par, run_id, ← sup_pack, vol_pack, ← Stable.pure_run,
      ← Stable.pure_sup, Stable.vol_pure, Stable.vol_pure] at d
    linarith

theorem join (hx : Supported x) (hy : Supported y) :
    Subm (fun m => vol (x m ⊔ y m)) :=
  (hx.gated hy (HolGate.const idG)).congr fun _ => by rw [run_id]

theorem volume (hx : Supported x) :
    Subm (fun m => vol (x m)) :=
  (hx.join hx).congr fun _ => by rw [sup_idem]

end Supported

/-- Supported menus with negative volume also in the submean cone. -/
structure Full (x : (Menu W.U) → (Stable (Cell W)) A) : Prop where
  suppt : Supported x
  supervol : Subm (fun m => - vol (x m))

namespace Full

theorem congr (hx : Full x) (h : ∀ m, x m = y m) : Full y :=
  (funext h : x = y) ▸ hx

theorem const (a : (Stable (Cell W)) A) : Full (fun _ => a) :=
  ⟨Supported.const a, Subm.const _⟩

theorem gate (hx : Full x) (g : (GateSystem.Gate A B)) : Full (fun m => run g (x m)) :=
  ⟨hx.suppt.gate g, by simpa only [vol_run] using hx.supervol⟩

theorem vary (hx : Full x) {v : (Menu W.U) → ℝ} (hv : Mean v) :
    Full (fun m => shift (x m) (v m)) :=
  ⟨hx.suppt.vary hv, by simpa only [vol_shift, neg_add] using hx.supervol.add hv.neg.subm⟩

theorem limit (h : ∀ ε : ℝ, 0 < ε → ∃ y : (Menu W.U) → (Stable (Cell W)) A,
    Full y ∧ ∀ m, dist (x m) (y m) ≤ ε) : Full x := by
  constructor
  · refine Supported.limit fun ε hε => ?_
    obtain ⟨y,hy,d⟩ := h _ hε
    exact ⟨y,hy.suppt,d⟩
  · refine Subm.approx fun ε hε => ?_
    obtain ⟨y,hy,d⟩ := h _ hε
    refine ⟨_,hy.supervol, ?_, fun z => ?_⟩
    · linarith [(vol_sub_le_gap ..).trans ((gap_le_dist ..).trans
        ((dist_comm ..).trans_le (d mid)))]
    · linarith [(vol_sub_le_gap ..).trans ((gap_le_dist ..).trans (d (edge z)))]

variable [HasInterchange]

theorem tensor (hx : Full x) {u : (Menu W.U) → (Stable (Cell W)) B} (hu : Full u) :
    Full (fun m => (Wiring.pack (x m) (u m))) :=
  ⟨hx.suppt.tensor hu.suppt, by simpa only [vol_pack, neg_add] using hx.supervol.add hu.supervol⟩

theorem gap_to (hy : Full y) (hx : Supported x) : Subm (fun m => gap (x m) (y m)) :=
  (hx.join hy.suppt).add hy.supervol

theorem mono (hy : Full y) (hx : Supported x)
    (h : ∀ z, x (edge z) ≤ y (edge z)) : x mid ≤ y mid :=
  gap_eq_zero.mp (le_antisymm
    ((hy.gap_to hx).le_const (fun z => (gap_eq_zero.mpr (h z)).le))
    (gap_nonneg ..))

theorem unique (hx : Full x) (hy : Full y)
    (h : ∀ z, x (edge z) = y (edge z)) : x mid = y mid :=
  le_antisymm (hy.mono hx.suppt (fun z => (h z).le))
    (hx.mono hy.suppt (fun z => (h z).ge))

theorem tests (hx : Full x) (hy : Full y)
    {g : (Menu W.U) → ((GateSystem.Gate A A))} (hg : HolGate (X := A) g) :
    Tested (fun m => run (g m) (x m)) y ∧ Tested y (fun m => run (g m) (x m)) := by
  constructor
  · intro v hv
    have hk := hx.vary hv
    refine ((hk.suppt.gated hy.suppt hg).add hk.supervol).congr (fun m => ?_)
    rw [call, gap, ← run_shift, vol_run, sup_comm]
    rfl
  · intro v hv
    have hk := hy.vary hv
    exact (hx.suppt.gated hk.suppt hg).add hk.supervol

theorem tested (hx : Full x) (hy : Full y) : Tested x y := by
  simpa -index only [run_id] using (hx.tests hy (HolGate.const idG)).1

theorem dist_le (hx : Full x) (hy : Full y) {c : ℝ}
    (h : ∀ z, dist (x (edge z)) (y (edge z)) ≤ c) :
    dist (x mid) (y mid) ≤ c :=
  (hx.tested hy).dist_le (hy.tested hx) (Mean.const c) h

end Full

/-! ## Constructing W centers from fullness -/

variable [HasInterchange]

/-- Existence of full menus suffices on a dense family of loops. -/
theorem isClosed_full :
    IsClosed {u : C(Circle, (Stable (Cell W)) A) | ∃ a, Full (plate a u)} := by
  refine IsSeqClosed.isClosed ?_
  intro u v hu hv
  change ∀ n, ∃ a, Full (plate a (u n)) at hu
  choose a ha using hu
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨n,hn⟩ := Metric.cauchySeq_iff.mp hv.cauchySeq _ hε
    exact ⟨n,fun i hi j hj => lt_of_le_of_lt ((ha i).dist_le (ha j)
      (fun _ => ContinuousMap.dist_apply_le_dist _)) (hn i hi j hj)⟩
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨b, Full.limit fun ε hε => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp hv _ hε).and
    (Metric.tendsto_nhds.mp hb _ hε)).exists
  refine ⟨_, ha n, ?_⟩
  rintro (_|z) <;> rw [dist_comm]
  · exact h₂.le
  · exact (ContinuousMap.dist_apply_le_dist _).trans h₁.le

/-- W centers give full menus. -/
class Ripe (W : Env ι) [∀ A, WSpace (Stable (Cell W) A)] : Prop where
  full_center {A : ThermalReg W.thermalScale} (u : C(Circle, Stable (Cell W) A)) :
    Full (plate (wCenter u) u)

export Ripe (full_center)

theorem exists_ripe
    (H : ∀ (A : ThermalReg W.thermalScale) (u : C(Circle, (Stable (Cell W)) A)), ∃ a, Full (plate a u)) :
    ∃ _ : ∀ A, WSpace ((Stable (Cell W)) A), Ripe W := by
  choose c hc using H
  let : ∀ A, WSpace ((Stable (Cell W)) A) := fun A => {
    wCenter := c A
    wCenter_const := fun x =>
      (hc _ _).unique (Full.const x) (fun _ => rfl)
    dist_wCenter_le := fun u v =>
      ((hc A u).tested (hc A v)).dist_le_integral ((hc A v).tested (hc A u))
        (u.continuous.dist v.continuous) (fun _ => le_rfl)
  }
  exact ⟨inferInstance, ⟨fun u => hc _ u⟩⟩

variable [∀ A, WSpace (Stable (Cell W) A)] [Ripe W]

theorem wOrder : WOrder ((Stable (Cell W)) A) where
  wCenter_mono {u v} h :=
    (full_center v).mono (full_center u).suppt (fun _ => h _)

theorem wet : PreservesInterpolation (Stable (Cell W)) where
  wMap_run g :=
    ⟨continuous_run g, fun u v h => ((full_center u).gate g).unique (full_center v) (fun _ => h _)⟩
  wMap_pack :=
    ⟨continuous_pack, fun u v w h =>
      ((full_center u).tensor (full_center v)).unique (full_center w) (fun _ => h _)⟩

theorem gauge : Gauge (Stable (Cell W)) where
  major {A} f hf g hg u v c h := by
    have hg' : HolGate (X := A) (fun m => g m.arg) := by
      refine HolGate.of_eventually hf (fun m => hg m.arg ?_)
      cases m with
      | mid => exact .inl rfl
      | edge z => exact .inr (fun i => Circle.norm_coe _)
    obtain ⟨h₁,h₂⟩ := (full_center u).tests (full_center v) hg'
    exact h₁.dist_le_integral h₂ c.continuous fun z => h z _ (tendsto_st ..)

end

section

/-!
## Existence of full centers from seeds

Center convergence by crossing and testing for splitting.
-/

def script (u : C(Circle, (Stable (Cell W)) A)) : (Menu W.U) → ℝ :=
  meanPlate W.U (fun z => vol (u z))

theorem script_mean (u : C(Circle, (Stable (Cell W)) A)) : Mean (script u) :=
  mean_mk (continuous_vol.comp u.continuous)

/-- A seed for a stable loop. The loop is intended to be bounded by shifts
±`L` from `a`. Three requirements: strip control with nearby base, boundary
constraint, center volume. -/
structure Seed (u : C(Circle, (Stable (Cell W)) A)) (a : (Stable (Cell W)) A) (L ε : ℝ) where
  B : ThermalReg W.thermalScale
  b : Cell W B
  pad : Pad W ((GateSystem.pair A B))
  F : Cell W ((GateSystem.pair A B))
  close : dist (Stable.pure F) ((Wiring.pack a (Stable.pure b))) ≤ ε
  bounded (z) : (∀ i, ‖z i‖ ≤ 1) → Strip (pad z) F (2 * L)
  bound (z) : gap (Stable.pure (pad (edge z : (Menu W.U)).arg)) ((Wiring.pack (u (st W.U z)) (Stable.pure b))) ≤ ε
  volume : script u mid + vol b ≤ vol (pad 0) + ε

/-- Seed existence hypothesis. -/
class Seeds (W : Env ι) : Prop where
  seeds {A : ThermalReg W.thermalScale} (u : C(Circle, Stable (Cell W) A)) (a : Stable (Cell W) A)
    {L ε : ℝ} (hL : 1 ≤ L) (hu : ∀ z, Strip (u z) a L) (hε : 0 < ε) :
    Nonempty (Seed u a L ε)

variable {u : C(Circle, Stable (Cell W) A)} {a : Stable (Cell W) A} {L ε δ : ℝ}

namespace Seed

variable (s : Seed u a L ε) (t : Seed u a L δ)

/-- Cross error modulus. -/
def err (L d : ℝ) := Real.sqrt (24 * L * d + d ^ 2)

private abbrev b' : (Stable (Cell W)) s.B := Stable.pure s.b
private abbrev val (m : (Menu W.U)) : (Stable (Cell W)) ((GateSystem.pair A s.B)) := Stable.pure (s.pad m.arg)
private abbrev base : (Stable (Cell W)) ((GateSystem.pair A s.B)) := Stable.pure s.F

private theorem vol_le : script u mid + vol s.b' ≤ vol (s.val mid) + ε := by
  simpa only [b', val, arg_mid, Stable.vol_pure] using s.volume

private theorem strip : Strip (s.val mid) s.base (2 * L) :=
  (Stable.strip_pure ..).mpr (s.bounded _ mid.norm_le)

private def wake : (GateSystem.Gate (((GateSystem.pair (((GateSystem.pair A t.B))) s.B))) (((GateSystem.pair (((GateSystem.pair A s.B))) t.B)))) :=
  (GateSystem.seq assocG (GateSystem.seq (((GateSystem.par idG swapG))) (invG assocG)))

private theorem wake_apply (x : (Stable (Cell W)) A) :
    run (s.wake t) ((Wiring.pack (((Wiring.pack x t.b'))) s.b')) = (Wiring.pack (((Wiring.pack x s.b'))) t.b') := by
  rw [wake, run_seq, run_assoc, run_seq, run_par, run_id, run_swap, run_inv_assoc]

private theorem split_result :
    ∃ p : (Stable (Cell W)) A, dist (s.val mid) ((Wiring.pack p s.b')) ≤
      dist ((Wiring.pack (s.val mid) s.b')) (run (s.wake s) ((Wiring.pack (s.val mid) s.b'))) :=
  Saturated.split _ _

def point : (Stable (Cell W)) A := s.split_result.choose

variable [HasInterchange]

private theorem supported : Supported s.val :=
  s.pad.ribbon.supported

private theorem budget :
    vol (((Wiring.pack (s.val mid) t.b')) ⊔ run (s.wake t) ((Wiring.pack (t.val mid) s.b'))) ≤
      script u mid + (vol s.b' + vol t.b' + ε + δ) := by
  have h := s.supported.tensor (Supported.const t.b')
  have k := (t.supported.tensor (Supported.const s.b')).gate (s.wake t)
  refine (h.join k).le ((script_mean u).add (Mean.const _)) fun z => ?_
  have one :
      gap ((Wiring.pack (s.val (edge z)) t.b')) ((Wiring.pack (((Wiring.pack (u (st W.U z)) s.b'))) t.b')) ≤ ε := by
    rw [gap_pack_right]
    exact s.bound z
  have two :
      gap (run (s.wake t) ((Wiring.pack (t.val (edge z)) s.b'))) ((Wiring.pack (((Wiring.pack (u (st W.U z)) s.b'))) t.b')) ≤ δ := by
    rw [← wake_apply, gap_run, gap_pack_right]
    exact t.bound z
  have hle := (vol_sub_le_gap ..).trans ((gap_sup_le ..).trans (add_le_add one two))
  rw [sup_idem, vol_pack, vol_pack] at hle
  rw [script, meanPlate, plate_edge]
  linarith only [hle]

/-- Cross the seeds: pad with the other's spectator and align the registers.
Center distance is small because join volume is sub and both seeds use up
its budget. -/
private theorem comparison (hL : 1 ≤ L) :
    dist ((Wiring.pack (s.val mid) t.b')) (run (s.wake t) ((Wiring.pack (t.val mid) s.b'))) ≤ err L (ε + δ) := by
  have bases :
      dist ((Wiring.pack s.base t.b')) (run (s.wake t) ((Wiring.pack t.base s.b'))) ≤ ε + δ := by
    apply (dist_triangle _ ((Wiring.pack (((Wiring.pack a s.b'))) t.b')) _).trans
    rw [dist_pack_right, ← wake_apply, dist_run, dist_pack_right, dist_comm _ t.base]
    exact add_le_add s.close t.close
  have gaps :
      gap ((Wiring.pack (s.val mid) t.b')) (run (s.wake t) ((Wiring.pack (t.val mid) s.b'))) +
      gap (run (s.wake t) ((Wiring.pack (t.val mid) s.b'))) ((Wiring.pack (s.val mid) t.b')) ≤ 3 * (ε + δ) := by
    rw [gap, gap, sup_comm (run ..), vol_run, vol_pack, vol_pack]
    linarith only [s.budget t, s.vol_le, t.vol_le]
  refine Real.le_sqrt_of_sq_le ((sq_le ((strip_pack_right ..).mpr s.strip)
    ((strip_run ..).mpr ((strip_pack_right ..).mpr t.strip))).trans ?_)
  rw [show 24 * L * (ε + δ) = 4 * (2 * L) * (3 * (ε + δ)) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left gaps (by linarith))
    (pow_le_pow_left₀ dist_nonneg bases _)

/-- Split by crossing a seed with itself. -/
private theorem split (hL : 1 ≤ L) :
    dist (s.val mid) ((Wiring.pack s.point s.b')) ≤ err L (ε + ε) :=
  s.split_result.choose_spec.trans (s.comparison s hL)

theorem dist_point (hL : 1 ≤ L) :
    dist s.point t.point ≤ err L (ε + ε) + err L (ε + δ) + err L (δ + δ) := by
  rw [← dist_pack_right _ _ s.b', ← dist_pack_right _ _ t.b']
  apply (dist_triangle4 _ ((Wiring.pack (s.val mid) t.b')) (run (s.wake t) ((Wiring.pack (t.val mid) s.b'))) _).trans
  refine add_le_add (add_le_add ?_ (s.comparison t hL)) ?_
  · rw [dist_pack_right, dist_comm]
    exact s.split hL
  · rw [← wake_apply, dist_run, dist_pack_right]
    exact t.split hL

variable {e : ℕ → ℝ}

omit [HasInterchange] [Sound] [HasCellAction] [Stabilize] in
private theorem err_limit {α : Type} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => err L (f i + g i)) l (𝓝 0) := by
  have hc : Continuous (err L) := by unfold err; fun_prop
  simpa [Function.comp_def, err] using (hc.tendsto _).comp (hf.add hg)

theorem cauchy (hL : 1 ≤ L) (seeds : ∀ n, Seed u a L (e n))
    (he : Tendsto e atTop (𝓝 0)) :
    CauchySeq (fun n => (seeds n).point) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0, ← prod_atTop_atTop_eq]
  refine squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_point _ _ hL) ?_
  have h := he.comp (tendsto_fst (g := (atTop : Filter ℕ)))
  have k := he.comp (tendsto_snd (f := (atTop : Filter ℕ)))
  simpa using ((err_limit (L := L) h h).add (err_limit (L := L) h k)).add
    (err_limit (L := L) k k)

/-- Take a Cauchy limit in the *original* register. The seeds already
witness support, and also yield fullness by the lower volume bounds. -/
theorem exists_full (hL : 1 ≤ L) (seeds : ∀ n, Seed u a L (e n))
    (he : Tendsto e atTop (𝓝 0)) :
    ∃ p, Full (plate p u) := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (cauchy hL seeds he)
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ n, e n ≤ ε ∧ dist ((seeds n).val mid) ((Wiring.pack p ((seeds n).b'))) ≤ ε := by
    have h := err_limit (L := L) he he
    obtain ⟨n,h₁,h₂,h₃⟩ := ((he.eventually (ge_mem_nhds hε)).and
      ((h.eventually (ge_mem_nhds (half_pos hε))).and
        (Metric.tendsto_nhds.mp hp _ (half_pos hε)))).exists
    refine ⟨n,h₁,(dist_triangle _ ((Wiring.pack ((seeds n).point) ((seeds n).b'))) _).trans ?_⟩
    rw [dist_pack_right]
    exact (add_le_add (((seeds n).split hL).trans h₂) h₃.le).trans_eq (add_halves ε)
  refine ⟨p, fun ε hε => ?_, Subm.approx fun ε hε => ?_⟩
  · obtain ⟨n,h₁,h₂⟩ := small ε hε
    exact ⟨_,(seeds n).b,_,(seeds n).pad.ribbon,
      (gap_le_dist ..).trans ((dist_comm ..).trans_le h₂),
      fun z => ((seeds n).bound z).trans h₁⟩
  · obtain ⟨n,h₁,h₂⟩ := small _ (half_pos hε)
    refine ⟨_, (script_mean u).neg.subm, ?_, fun _ => le_add_of_nonneg_right hε.le⟩
    have h := (vol_sub_le_gap ..).trans ((gap_le_dist ..).trans h₂)
    rw [vol_pack] at h
    simp only [plate_mid]
    linarith only [h,h₁,(seeds n).vol_le]

end Seed

theorem ripe [HasInterchange] [Seeds W] :
    ∃ _ : ∀ A, WSpace ((Stable (Cell W)) A), Ripe W := by
  refine exists_ripe fun A u => ?_
  refine closure_minimal ?_ isClosed_full (dense_strip_loops (u 1) u)
  rintro v ⟨L,-,hv⟩
  obtain ⟨e,-,he,h⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hL := le_max_left 1 L
  exact Seed.exists_full hL (fun n => (Seeds.seeds v (u 1) hL
    (fun z => (hv z).mono (le_max_right ..)) (he n)).some) h

end

/-!
## Disk restrictions

Supports extend to the interior by comparison on the boundary. This gives
the disk law, since filled volume already does harmonic interpolation.
We also obtain the one-sided distance comparison with volume defect for K.4.
-/

variable [HasInterchange]

section
variable [∀ A, WSpace (Stable (Cell W) A)] [Ripe W]
variable (u : C(Circle, Stable (Cell W) A))
variable {s : (ι → ℂ) → Cell W ((GateSystem.pair A B))}

section
variable (b : Stable (Cell W) B) (hs : Ribbon s) {ε : ℝ}
variable (h : ∀ z, gap (Stable.pure (s (edge z : Menu W.U).arg)) ((Wiring.pack (u (st W.U z)) b)) ≤ ε)
include hs h

private theorem interior_aux (w : ι → ℂ) (hw : ∀ i, w i ∈ (ball (0 : ℂ) 1))
    {ζ} (hζ : ζ ∈ (ball (0 : ℂ) 1)) (k : Tendsto w W.U (𝓝 ζ)) :
    gap (Stable.pure (s w)) ((Wiring.pack (fill u ζ) b)) ≤ ε := by
  have t := (hs.comp (fun i => discMove.analytic (hw i))
    (fun i => discMove.maps_closedBall (hw i))).supported
  let v := u.comp (discMove.circle ζ hζ)
  have sub := ((full_center v).tensor (Full.const b)).gap_to t
  rw [fill_eq hζ, show w = fun i => discMove (w i) 0 by simp]
  refine sub.le_const fun z => ?_
  let z' (i) := discMove.circle _ (hw i) (z i)
  have kw : Tendsto (fun i => (⟨w i,hw i⟩ : (ball (0 : ℂ) 1))) W.U (𝓝 ⟨ζ,hζ⟩) :=
    tendsto_subtype_rng.mpr k
  have hz' : Tendsto z' W.U (𝓝 (discMove.circle ζ hζ (st W.U z))) :=
    ((discMove.continuous_circle.tendsto _).comp kw).eval (tendsto_st ..)
  have hm := h z'
  rw [tendsto_nhds_unique (tendsto_st ..) hz'] at hm
  exact hm

/-- If a ribbon is approximately below a stable loop with spectator,
it stays so for any coordinate family converging to an interior point. -/
theorem gap_fill_le (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    {ζ} (hζ : ζ ∈ (ball (0 : ℂ) 1)) (k : Tendsto w W.U (𝓝 ζ)) :
    gap (Stable.pure (s w)) ((Wiring.pack (fill u ζ) b)) ≤ ε := by
  classical
  let v i := if w i ∈ (ball (0 : ℂ) 1) then w i else ζ
  have e : w =ᶠ[W.U] v :=
    (k.eventually (isOpen_ball.mem_nhds hζ)).mono fun i hi => (ite_eq_left hi).symm
  have hv i : v i ∈ (ball (0 : ℂ) 1) := by unfold v; split <;> assumption
  rw [hs.eq_of_eventuallyEq hw (fun i => (mem_ball_zero_iff.mp (hv i)).le) e]
  exact interior_aux u b hs h v hv hζ (k.congr' e)

end

omit [HasInterchange] in
/-- Obtain approximate support for evaluation at a given point,
by a change of center. -/
theorem support_fill {a} (ha : a ∈ (Metric.ball (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (s : (ι → ℂ) → Cell W ((GateSystem.pair A B))),
      Ribbon s ∧
      gap ((Wiring.pack (fill u a) (Stable.pure b))) (Stable.pure (s (fun _ => a))) ≤ ε ∧
      ∀ z, gap (Stable.pure (s (edge z : (Menu W.U)).arg)) ((Wiring.pack (u (st W.U z)) (Stable.pure b))) ≤ ε := by
  let v := u.comp (discMove.circle a ha)
  obtain ⟨B,b,t,ht,h,k⟩ := (full_center v).suppt _ hε
  have hn : -a ∈ (Metric.ball (0 : ℂ) 1) := by simpa using ha
  refine ⟨B,b,_, ht.comp (fun _ => discMove.analytic hn)
    (fun _ => discMove.maps_closedBall hn), ?_, fun z => ?_⟩
  · have e : discMove (-a) a = 0 := by
      simpa using discMove.inv ha (mem_closedBall_self zero_le_one)
    simp only [fill_eq ha, e]
    exact h
  · let n := discMove.circle (-a) hn
    let z' := n ∘ z
    have e : discMove.circle a ha (st W.U z') = st W.U z := by
      rw [tendsto_nhds_unique (tendsto_st ..) ((n.continuous.tendsto _).comp (tendsto_st W.U z))]
      apply Subtype.ext
      simpa [n] using discMove.inv hn (sphere_subset_closedBall (st W.U z).property)
    rw [← e]
    exact k z'

theorem full_pull {φ : ℂ → ℂ} (hf : AnalyticOnNhd ℂ φ (Metric.closedBall (0 : ℂ) 1)) (hm : Set.MapsTo φ (Metric.closedBall (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    Full (fun m => fill u (φ m.loc)) := by
  have km := hm.mono_right ball_subset_closedBall
  have tend (m : (Menu W.U)) : Tendsto m.arg W.U (𝓝[(Metric.closedBall (0 : ℂ) 1)] m.loc) :=
    tendsto_nhdsWithin_iff.mpr ⟨m.tendsto_loc, Eventually.of_forall m.mem⟩
  constructor
  · intro ε hε
    obtain ⟨B,b,t,ht,h,k⟩ := support_fill u (hm (mem_closedBall_self zero_le_one)) hε
    refine ⟨B,b,_, ht.comp (fun _ => hf) (fun _ => km), h, fun z => ?_⟩
    let m : (Menu W.U) := edge z
    exact gap_fill_le u _ ht k (φ ∘ m.arg) (fun i =>
      (mem_ball_zero_iff.mp (hm (m.mem i))).le) (hm m.mem_loc)
      ((hf.continuousOn _ m.mem_loc).tendsto.comp (tend m))
  · have h : Subharmonic (fun z => - vol (fill u z)) (Metric.closedBall (0 : ℂ) 1) := by
      have hk := (harmonic_fill u).neg
      apply Subharmonic.harmonic
      · rw [← closure_ball _ one_ne_zero]
        exact hk.2
      · rw [interior_closedBall _ one_ne_zero]
        exact hk.1
    have k := h.comp_analytic hf km
    exact Subm.of_subharmonicLimit (fun _ => SubharmonicLimit.of_subharmonic k) (fun m =>
      (k.continuousOn _ m.mem_loc).tendsto.comp (tend m))

theorem diskSpace : DiskSpace ((Stable (Cell W)) A) := by
  refine DiskSpace.iff.mpr fun u => WHolo.of_interior (continuousOn_fill u) ?_
  rw [interior_closedBall _ one_ne_zero]
  exact fun φ hf hm v hv =>
    (full_center v).unique (full_pull u hf hm) (fun _ => hv _)

/-! ## Pad comparison for K.4 -/

theorem Seed.comparison_le {a : (Stable (Cell W)) A} {L ε : ℝ} (hL : 1 ≤ L)
    (t : Seed u a L ε) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    {ζ} (hζ : ζ ∈ (Metric.ball (0 : ℂ) 1)) (k : Tendsto w W.U (𝓝 ζ))
    (hu : Strip (fill u ζ) a L) :
    dist (Stable.pure (t.pad w)) ((Wiring.pack (fill u ζ) (Stable.pure t.b))) ^ 2 ≤
      8 * L * (vol ((Wiring.pack (fill u ζ) (Stable.pure t.b))) - vol (t.pad w)) +
      (16 * L * ε + ε ^ 2) := by
  have h := gap_fill_le u _ t.pad.ribbon t.bound w hw hζ k
  apply (sq_le ((Stable.strip_pure ..).mpr (t.bounded _ hw))
    ((strip_pack_right ..).mpr (hu.mono (by linarith)))).trans
  rw [gap, gap, sup_comm ((Wiring.pack (fill u ζ) _)), Stable.vol_pure]
  rw [gap] at h
  have hp : 0 ≤ L := by linarith
  linarith only [mul_le_mul_of_nonneg_left h hp, pow_le_pow_left₀ dist_nonneg t.close 2]

theorem hasPads [Seeds W] : HasPads W where
  obtain_pad {A g} hg {d L} hL hd {ε} hε := by
    have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ ε ∧ 16 * L * δ + δ^2 ≤ ε := by
      have hc : Continuous (fun δ => 16 * L * δ + δ^2) := by fun_prop
      exact Eventually.and self_mem_nhdsWithin (Eventually.and
        (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hε))
        ((hc.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually (ge_mem_nhds (by simpa))))
    obtain ⟨δ,hδ,hd₁,hd₂⟩ := h.exists
    let u : C(Circle, (Stable (Cell W)) A) := ⟨fun z => g z,
      hg.continuousOn.comp_continuous continuous_subtype_val
        (fun z => sphere_subset_closedBall z.property)⟩
    have e := hg.eq_fill u (fun _ => rfl)
    obtain ⟨t⟩ := Seeds.seeds u d hL (fun z => hd _ (sphere_subset_closedBall z.property)) hδ
    refine ⟨_,t.b,t.pad,t.F,t.bounded, ?_, fun w hw ζ hz k => ?_⟩
    · rw [e (mem_closedBall_self zero_le_one), fill_zero, vol_pack, Stable.vol_pure,
          vol_wCenter, sub_le_iff_le_add]
      exact t.volume.trans (add_le_add le_rfl hd₁)
    · have hz' := mem_ball_zero_iff.mpr hz
      have hu := hd ζ (ball_subset_closedBall hz')
      rw [e (ball_subset_closedBall hz')] at hu ⊢
      exact (t.comparison_le u hL _ hw hz' k hu).trans (add_le_add le_rfl hd₂)

end

theorem nonempty_system [Seeds W] : Nonempty (PlaceSystem W) := by
  obtain ⟨_,_⟩ := ripe (W := W)
  exact ⟨{
    disk := fun _ => diskSpace
    order := fun _ => wOrder
    wet := wet
    gauge := gauge
    pads := hasPads
  }⟩

end

/-!
## Seeds by windows

Apply the finite sample support theorem to get the support result for
loops in a cell; descend along a retraction to unstabilized states.
-/

open Presentation Circuit LatticeAction Menu Window

section
variable {ι : Type} [Sound] [HasCellAction] [Supports] {W : Env ι}
variable {A : ThermalReg W.thermalScale}

theorem cell_loop (u : C(Circle, Cell W A)) (a : Cell W A)
    {L ε : ℝ} (hL : 1 ≤ L) (hu : ∀ z, Strip (u z) a L) (hε : 0 < ε) :
    ∃ (B : ThermalReg W.thermalScale) (b : Cell W B) (S : Pad W ((GateSystem.pair A B))),
      (∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Strip (S z) ((Wiring.pack a b)) (2 * L)) ∧
      (∫ z, vol (u z) ∂circleMeasure) + vol b ≤ vol (S 0) + ε ∧
      ∀ z, gap (S (edge z : Menu W.U).arg) ((Wiring.pack (u (st W.U z)) b)) ≤ ε := by
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show 0 < min L (ε/3) from
    lt_min (by linarith) (by positivity))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hδ'
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) δ hδ
  have f : Continuous (fun z => vol (u z)) := continuous_vol.comp u.continuous
  obtain ⟨n,hn,hnr,hv⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hr) : ∀ᶠ n : ℕ in atTop, 10/(n : ℝ) < r).and
    ((sample_mean f).eventually (le_mem_nhds (sub_lt_self _ hδ))))).exists
  obtain ⟨B,S,hs,h₀,he⟩ := Supports.exists_pad hn (fun i => u (sample i)) a (fun _ => hu _) hδ
  refine ⟨B,cellO W B,S.gate swapG (boundedSurj_swap ..), fun z hz => ?_, ?_, fun z => ?_⟩
  · rw [← run_swap]
    exact (strip_run ..).mpr ((hs z hz).mono (by linarith))
  · change _ ≤ vol (run _ (S _)) + _
    rw [vol_cellO, vol_run]
    linarith
  · obtain ⟨i,j,hi,hj,hij⟩ := he _ _ (tendsto_st W.U z)
    rw [← run_swap]
    change gap (run _ (S _)) _ ≤ _
    rw [gap_run]
    apply (gap_mono_left hij _).trans
    refine (gap_le_dist ..).trans ((dist_triangle _
      ((Wiring.pack (cellO W B) ((u (sample i) ⊔ u (sample j))))) _).trans ?_)
    rw [dist_shift_self, abs_of_pos hδ, dist_pack_left]
    have d := (ShiftedLattice.dist_sup_le ..).trans (add_le_add
      (h (hi.trans_lt hnr)).le (h (hj.trans_lt hnr)).le)
    rw [sup_idem] at d
    linarith only [hd₂, d]

variable [Stabilize.{1,1}]

theorem seeds : Seeds W where
  seeds {A} u a {L ε} hL hu hε := by
    -- Make base point and loop approximately pure, with a single spectator.
    obtain ⟨B,b,h⟩ := Stable.dense_retract
      ((isCompact_range u.continuous).insert a).totallyBounded (half_pos hε)
    let v : C(Circle, Cell W ((GateSystem.pair A B))) :=
      ⟨fun z => Stable.retract ((Wiring.pack (u z) (Stable.pure b))), Stable.continuous_retract.comp ((isometry_pack_right _).continuous.comp u.continuous)⟩
    let p := Stable.retract ((Wiring.pack a (Stable.pure b)))
    have hp : dist ((Wiring.pack a (Stable.pure b))) (Stable.pure p) ≤ ε/2 :=
      (h a (Set.mem_insert ..)).le
    have hv (z) : dist ((Wiring.pack (u z) (Stable.pure b))) (Stable.pure (v z)) ≤ ε/2 :=
      (h (u z) (Set.mem_insert_of_mem _ (Set.mem_range_self _))).le
    have hvol z : vol (v z) = vol (u z) + vol b := by
      simp [v]
    -- Apply the unstabilized result and transport the bounds.
    obtain ⟨C,c,S,hs,h₀,he⟩ := cell_loop v p hL
      (fun z => Stable.strip_retract ((strip_pack_right ..).mpr (hu z))) (half_pos hε)
    refine ⟨⟨_,(Wiring.pack b c),S.gate assocG (boundedSurj_assoc ..),run assocG ((Wiring.pack p c)),
      ?_,fun z hz => (strip_run ..).mpr (hs z hz),fun z => ?_,?_⟩⟩
    · rw [Stable.pure_run, Stable.pure_pack, Stable.pure_pack, ← run_assoc,
          dist_run, dist_pack_right, dist_comm]
      exact hp.trans (by linarith)
    · change gap (Stable.pure (run _ (S _))) _ ≤ _
      rw [Stable.pure_run, Stable.pure_pack, ← run_assoc, gap_run]
      apply (gap_triangle _ (Stable.pure ((Wiring.pack (v (st W.U z)) c))) _).trans
      rw [Stable.gap_pure, Stable.pure_pack, gap_pack_right]
      have k := (gap_le_dist ..).trans ((dist_comm ..).trans_le (hv (st W.U z)))
      exact (add_le_add (he z) k).trans_eq (add_halves ε)
    · change _ ≤ vol (run _ (S _)) + _
      rw [vol_pack, vol_run, script, meanPlate, plate_mid]
      simp_rw [hvol] at h₀
      have hcont : Continuous (fun z => vol (u z)) := continuous_vol.comp u.continuous
      rw [integral_add (CAT.loop_integrable hcont)
        (integrable_const _), integral_const, probReal_univ, one_smul] at h₀
      linarith only [h₀,hε]

end

/-- The actual construction does not need the heat-regime assumption
of the public instance interface. -/
theorem exists_system {ι : Type} [HasInterchange] [Supports] [Sound] [HasCellAction]
    [Stabilize.{1,1}] (W : Env ι) :
    Nonempty (PlaceSystem W) :=
  letI : Seeds W := seeds
  nonempty_system

theorem HasSystem.of_estimates : HasInterchange → Supports → HasSystem := by
  intro _ _
  constructor
  intro _ _ _ _ W _
  exact Disk.exists_system W

end OAI.NumberTheory.Transcendence.Schanuel.Disk

end
end
