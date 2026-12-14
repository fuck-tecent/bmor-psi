import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part073Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part081Stabilization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part085CoreTail
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Layout
section

/-!
# Prescribed layout controls

Layout families for pairing. `BoundedLayout` asks for small cloud radius (according
to calibration budget), boundedly many occupied sites. It doesn't include any
realization in the cloud cell.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation Calibration Tensor

abbrev LayoutFamily (X : Rack) := ∀ n b, Layout ℝ (X n b)

structure BoundedLayout (p : Plan) (X : Rack) (ℓ : LayoutFamily X) : Prop where
  rad : p.Budget (fun n b => (Gen.pulse (ℓ n b)).portLayout.rad)
  count : p.Bounded (fun n b => (Gen.pulse (ℓ n b)).portLayout.sites.card)

variable {p : Plan} {X Y : Rack}

private lemma sites_atom (y : ℝ) (A : Type) [Fintype A] [Nonempty A] :
    (PortLayout.atom y A).sites.card ≤ 2 := by
  calc
    _ ≤ ({0, y} : Finset ℝ).card := Finset.card_le_card (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ((PortLayout.mem_sites ..).mp hz).imp_right (fun h => Layout.supp_atom y A h))
    _ ≤ 2 := Finset.card_le_two

lemma BoundedLayout.atom (a : ℕ → ℕ → ℝ) (ha : p.Budget (fun n b => |a n b|)) :
    BoundedLayout p X (fun n b => .atom (a n b) _) where
  rad := ha.mono (.of_forall fun _ => .of_forall fun _ => PortLayout.rad_atom_le ..)
  count := ⟨2, .of_forall fun n => .of_forall fun b => by
    dsimp only
    exact_mod_cast sites_atom (a n b) (X n b)⟩

private lemma sites_prod (m n : PortLayout) :
    (m.prod n).sites.card ≤ m.sites.card + n.sites.card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le m.sites n.sites)
  intro z hz
  rcases (PortLayout.mem_sites ..).mp hz with rfl | hz
  · simp
  rw [Finset.mem_union, PortLayout.mem_sites, PortLayout.mem_sites]
  exact (Layout.supp_prod _ _ hz).imp Or.inr Or.inr

lemma BoundedLayout.prod {ℓ : LayoutFamily X} {t : LayoutFamily Y} (h : BoundedLayout p X ℓ) (k : BoundedLayout p Y t) :
    BoundedLayout p (X.prod Y) (fun n b => (ℓ n b).prod (t n b)) where
  rad := (h.rad.add k.rad).mono (.of_forall fun n => .of_forall fun b =>
    (PortLayout.rad_prod_le (Gen.pulse (ℓ n b)).portLayout (Gen.pulse (t n b)).portLayout).trans
      (max_le (le_add_of_nonneg_right (PortLayout.rad_nonneg _)) (le_add_of_nonneg_left (PortLayout.rad_nonneg _))))
  count := (h.count.add k.count).mono (.of_forall fun n => .of_forall fun b => by
    exact_mod_cast sites_prod (Gen.pulse (ℓ n b)).portLayout (Gen.pulse (t n b)).portLayout)

lemma BoundedLayout.comap {ℓ : LayoutFamily X} (h : BoundedLayout p X ℓ) (e : ∀ n b, Y n b ≃ X n b) :
    BoundedLayout p Y (fun n b => (ℓ n b).comap (e n b)) := by
  have eq (n b : ℕ) : (Gen.pulse ((ℓ n b).comap (e n b))).portLayout.sites =
      (Gen.pulse (ℓ n b)).portLayout.sites := by
    ext z
    simp only [PortLayout.mem_sites, Gen.pulse, Layout.supp_comap]
  constructor
  · exact h.rad.mono (.of_forall fun n => .of_forall fun b => by
      rw [PortLayout.rad_le_iff, eq, ← PortLayout.rad_le_iff])
  · exact h.count.mono (.of_forall fun n => .of_forall fun b => by rw [eq])

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Balance
section

/-!
# Balancing criterion

The span and origin inequalities together with the market structure
suffice to deduce that every matrix isomorphism scales sublinearly under amplification
of copies (Anchor requirement). Indeed this property composes; for a
scored diagonal, the distance-square upper bound scales additively by
independence, whereas the self-pairing scales quadratically.

This handles scores whose second moments exhibit escape of mass, without
needing a truncation argument.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

private lemma doubled (A : ThermalReg w)
    {s} (h : Admissible w.U A.toFrame s) {c : ℝ}
    (l : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 c)) :
    let t : ∀ i, ((GateSystem.pair A A)) i → ℝ := fun i j => s i j.1 + s i j.2
    ∃ k : Admissible w.U ((GateSystem.pair A A)).toFrame t,
      (show (GateSystem.Gate (GateSystem.pair A A) (GateSystem.pair A A)) from (GateSystem.par (dial A h) (dial A h))) = (dial ((GateSystem.pair A A)) k : MatrixIso _ _) ∧
      Tendsto (fun i => 𝔼 j, (t i j)^2) w.U (𝓝 (c+c)) := by
  intro t
  have a := h.fst A.toReg
  have b := h.snd A.toReg
  have L : Tendsto (fun i => 𝔼 j, (t i j)^2) w.U (𝓝 (c+c)) := by
    change Tendsto (fun i => 𝔼 j : A i × A i, (s i j.1 + s i j.2)^2) w.U (𝓝 (c+c))
    simpa [t, add_sq, ← Finset.univ_product_univ, Finset.expect_product,
      Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.expect_mul]
      using ((l.add ((h.center.const_mul 2).mul h.center)).add l)
  have k : Admissible w.U ((GateSystem.pair A A)).toFrame t :=
    ⟨by simpa [t, Finset.expect_add_distrib] using! a.center.add b.center,
     _, L.eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨k, ?_, L⟩
  apply ext; funext i
  rw [mat_par, mat_dial, mat_dial, expDiag, expDiag, diagonal_kronecker_diagonal]
  simp [t, add_div, Real.exp_add]

/-- Induction on matrix isomorphisms at a fixed thermal scale. -/
lemma induction
    {motive : ∀ (A B : ThermalReg w), MatrixIso A B → Prop}
    (d : MatrixIso A B)
    (tight : ∀ {A B : ThermalReg w} (g : MatrixIso A B),
      Tight w.U w.temp g.mat → Tight w.U w.temp g.back → motive A B g)
    (diag : ∀ (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s),
      motive A A (dial A h))
    (seq : ∀ {A B C : ThermalReg w} (g : (GateSystem.Gate A B)) (k : (GateSystem.Gate B C)),
      motive A B g → motive B C k → motive A C ((GateSystem.seq g k))) :
    motive A B d := by
  suffices ∀ {X Y M N} (h : OK w.U w.temp X Y M N),
      motive (X.post w) (Y.post w) ⟨M,N,h⟩ from this d.ok
  intro X Y M N h
  induction h with
  | tight _ _ a b => exact tight _ a b
  | diag h => exact diag _ h
  | seq _ _ a b => exact seq _ _ a b

variable (X : ThermalReg w → Type*) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]
    [∀ a, CAT.Space (X a)] (o : ∀ a, X a)
    (span : SpanLaw X) (ho : OriginLaw X o)
    (pair : ∀ A B, o ((GateSystem.pair A B)) = (Wiring.pack (o A) (o B)))

include span ho pair

private lemma pair_decay (n : ℕ) (A : ThermalReg w) {s} (h : Admissible w.U A.toFrame s)
    {c : ℝ} (l : Tendsto (fun i => 𝔼 j, (s i j)^2) w.U (𝓝 c)) :
    pairing (o A) (run (dial A h) (o A)) (o A) (run (dial A h) (o A)) ≤ c / 2^n := by
  let : IsometricGates X := LatticeAction.rig
  induction n generalizing A c with
  | zero =>
    rw [pow_zero, div_one]
    refine (pairing_le ..).trans ?_
    rw [← sq]
    exact (ho.phaseInvariant A).dist_sq_le_of_span span h
      (fun _ e => l.eventually (ge_mem_nhds (by linarith)))
  | succ n ih =>
    obtain ⟨k,e,m⟩ := doubled A h l
    have b := ih _ k m
    rw [pair, ← e, run_par, pairing_double, add_div] at b
    rw [pow_succ, ← div_div]
    linarith

lemma balanced (d : MatrixIso A B) : Balanced (o B) (run d (o A)) := by
  let : IsometricGates X := LatticeAction.rig
  induction d using MatrixIso.induction with
  | tight g h _ => rw [ho.of_tight g h]; exact Balanced.refl _
  | diag A h =>
    rw [balanced_iff]
    obtain ⟨l,k⟩ := (ho.phaseInvariant A).hinges span h
    have m := l.tendsto_second k
    exact le_antisymm (ge_of_tendsto'
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)))
      (fun n => pair_decay X o span ho pair n A h m)) (pairing_nonneg ..)
  | seq _ _ ih ik =>
    rw [run_seq]
    exact ik.trans (ih.run _)

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Index
section

/-!
# Instance indexing convenience for cell spaces

Search for e.g. `Wires (Cell W)` can miss the ordinary instance
when W is a reducible constructor (such as a calibration
environment); avoid indexing on the post type derived from W.
These are low-priority aliases, definitionally the same instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex

open Circuit Presentation

variable {ι : Type} (W : Env ι) [Sound] [HasCellAction]

instance (priority := low) wires :
    Wires (R := no_index (ThermalReg W.thermalScale)) (Cell W) := HasCellAction.wires W

instance (priority := low) anchor :
    Anchor (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) rig :
    IsometricGates (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) market :
    LatticeAction (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixAction
section

/-!
# The action on cells

First work on the entire thermal floor of a register. The volume change
vanishes: on tight gates use origin invariance together with contraction
of gaps; on scored diagonals, use the exact determinant rule.
Moreover the action preserves the finite-distance component. Again the
only challenge is scored diagonals: by phase matching the call is exactly
the ultralimit of hinges, hence is integrable.
-/

section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {W : Env ι} {A B C : ThermalReg W.thermalScale} [Sound]

lemma vol_act_dial {s} (h : Admissible W.U A.toFrame s) (x : Floor W A) :
    vol ((dial A h).act x) = vol x := by
  rw [act, Lat.rescale_self, Lat.vol_gl, add_eq_left]
  apply trim_zero
  refine h.center.congr fun i => ?_
  rw [mat_dial, expDiag, det_diagonal, norm_prod]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Real.log_prod (fun _ _ => (Real.exp_pos _).ne'), Finset.mul_sum,
    Finset.expect_eq_sum_div_card, Finset.card_univ]
  simp only [Real.log_exp]
  change _ = (∑ j, W.t i * (s i j / W.t i)) / _
  simp only [mul_div_cancel₀ _ (W.t_pos i).ne']
  rfl

lemma act_id (x : Floor W A) : (idG : (GateSystem.Gate A A)).act x = x := by
  rw [act, Lat.rescale_self]
  exact x.push_one

lemma act_seq (d : (GateSystem.Gate A B)) (e : (GateSystem.Gate B C)) (x : Floor W A) :
    ((GateSystem.seq d e)).act x = e.act (d.act x) := by
  unfold act
  rw [Lat.rescale_push, Lat.rescale_rescale, Lat.push_push]
  rfl

lemma act_shift (d : (GateSystem.Gate A B)) (x : Floor W A) (r : ℝ) :
    d.act (shift x r) = shift (d.act x) r := by
  unfold act
  rw [Lat.rescale_shift, Lat.push_shift]

lemma gap_act_le (d : (GateSystem.Gate A B)) (x y : Floor W A) :
    gap (d.act x) (d.act y) ≤ gap x y := by
  unfold act
  refine (Lat.gap_push ..).trans ?_
  suffices ∀ (d e : Bulk ι) (f : W.Fits d e), d = e → ∀ x y : Lat W d A.toFrame,
      gap (x.rescale f) (y.rescale f) ≤ gap x y from this _ _ _ d.bulk_eq x y
  rintro _ _ _ rfl _ _
  simp

lemma act_origin_le (d : (GateSystem.Gate A B)) (r : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in W.U, ‖d.mat i‖ ≤ Real.exp ((r + ε) / W.t i)) :
    d.act (origin W A) ≤ shift (origin W B) r := by
  apply Lat.push_le.mpr
  refine Floor.arrow_origin (W := W) A B _ ?_
  intro s hs
  simpa only [add_sub_cancel] using h (s-r) (by linarith)

lemma act_scalar (d : (GateSystem.Gate A B)) (x : Floor W A) (r : ℝ) (α : ι → ℂ)
    (h : ∀ᶠ i in W.U, ‖α i‖ ≤ Real.exp (r / W.t i)) :
    (x.rescale (Pace.fits_of_eq d.bulk_eq)).Arrow (shift (d.act x) r)
      (fun i => α i • d.mat i) := by
  exact (Lat.arrow_push _ _ d.mat d.surj).smul (h.mono fun _ hi => ⟨_,hi,rfl⟩)

lemma act_span (d g h k : (GateSystem.Gate A B)) (r s t : ℝ)
    (H : ∀ᶠ i in W.U, ∃ α β γ : ℂ,
      ‖α‖ ≤ Real.exp (r / W.t i) ∧
      ‖β‖ ≤ Real.exp (s / W.t i) ∧
      ‖γ‖ ≤ Real.exp (t / W.t i) ∧
      d.mat i = α • g.mat i + β • h.mat i + γ • k.mat i)
    (x : Floor W A) :
    d.act x ≤ shift (g.act x) r ⊔ shift (h.act x) s ⊔ shift (k.act x) t := by
  obtain ⟨I,m,H⟩ := eventually_iff_exists_mem.mp H
  choose! α β γ ha hb hc e using H
  have a := act_scalar g x r α (mem_of_superset m (fun _ => ha _))
  have b := act_scalar h x s β (mem_of_superset m (fun _ => hb _))
  have c := act_scalar k x t γ (mem_of_superset m (fun _ => hc _))
  exact Lat.push_le.mpr ((((a.post le_sup_left).add (b.post le_sup_right)).post le_sup_left).add
    (c.post le_sup_right) |>.congr (mem_of_superset m fun _ hi => (e _ hi).symm))

lemma act_inv (d : (GateSystem.Gate A B)) (x : Floor W A) :
    (invG d).act (d.act x) = x := by
  rw [← act_seq, self_seq_inv, act_id]

lemma act_inv' (d : (GateSystem.Gate A B)) (x : Floor W B) :
    d.act ((invG d).act x) = x := by
  rw [← act_seq, inv_seq_self, act_id]

lemma gap_act (d : (GateSystem.Gate A B)) (x y : Floor W A) :
    gap (d.act x) (d.act y) = gap x y := by
  refine (gap_act_le ..).antisymm ?_
  simpa only [act_inv] using gap_act_le (invG d) (d.act x) (d.act y)

lemma call_act (d : (GateSystem.Gate A B)) (x y : Floor W A) (r : ℝ) :
    call (d.act x) (d.act y) r = call x y r := by
  rw [call, ← act_shift, gap_act, call]

lemma act_le_act_iff (d : (GateSystem.Gate A B)) (x y : Floor W A) :
    d.act x ≤ d.act y ↔ x ≤ y := by
  rw [← gap_eq_zero, ← gap_eq_zero, gap_act]

lemma act_origin_tight_le (d : (GateSystem.Gate A B)) (h : Tight W.U W.t d.mat) :
    d.act (origin W A) ≤ origin W B := by
  simpa only [shift_zero] using act_origin_le d 0 (by simpa [Tight] using h)

lemma act_origin_tight (d : (GateSystem.Gate A B))
    (h : Tight W.U W.t d.mat) (k : Tight W.U W.t d.back) :
    d.act (origin W A) = origin W B := by
  refine (act_origin_tight_le d h).antisymm ?_
  rw [← act_le_act_iff (invG d), act_inv]
  exact act_origin_tight_le _ k

lemma vol_act (d : MatrixIso A B) (x : Floor W A) :
    vol (d.act x) = vol x := by
  induction d using MatrixIso.induction with
  | @tight A B d h k =>
    have v := gap_sub_gap (d.act x) (d.act (origin W A))
    rwa [gap_act, gap_act, gap_sub_gap, act_origin_tight d h k,
      vol_origin, vol_origin, sub_zero, sub_zero, eq_comm] at v
  | diag A h => exact vol_act_dial h x
  | seq d e ih ik => rw [act_seq, ik, ih]

lemma matching_origin (A : ThermalReg W.thermalScale) :
    Matching (fun d : (GateSystem.Gate A A) => d.act (origin W A)) where
  phases f h g := by
    rw [act_seq, eq_of_le_of_vol
      (act_origin_tight_le (phase A f h) (.unitary _ _ (phase_rot A f h))) (vol_act ..).ge]
  add d g h s t e := (act_span d g h h s t t (.of_forall fun i =>
    ⟨_,_,0, by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
      by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
      by rw [norm_zero]; exact (Real.exp_pos _).le,
      (e i).trans (by rw [zero_smul, add_zero])⟩) _).trans (sup_le le_rfl le_sup_right)

lemma thin_dial {s} (h : Admissible W.U A.toFrame s) :
    Thin (origin W A) ((dial A h).act (origin W A)) := by
  have hlim (r : ℝ) : ∃ x : ℝ,
      Tendsto (fun i => 𝔼 j, max (s i j - r) 0) W.U (𝓝 x) ∧
      call (origin W A) ((dial A h).act (origin W A)) r = liftH x := by
    obtain ⟨c,k,l,e⟩ := (matching_origin A).floor h r
    rw [act_id] at e
    refine ⟨c-r,l,?_⟩
    rw [call, gap, e, Floor.vol_shift, Floor.vol_shift, vol_act, add_sub_add_left_eq_sub, liftH_ht, map_sub]

  choose f l e using hlim
  have hl : HingeLaw W.U s f := ⟨l,h.bdd⟩
  exact ⟨f, hl.integrable 0, fun r _ => (e r).le⟩

lemma thin_act (d : (GateSystem.Gate A B)) {x y : Floor W A} (h : Thin x y) :
    Thin (d.act x) (d.act y) := by
  simpa [Thin, call_act]

lemma thin_origin (d : MatrixIso A B) :
    Thin (origin W B) (d.act (origin W A)) := by
  induction d using MatrixIso.induction with
  | tight d h _ => exact .of_le (act_origin_tight_le d h)
  | diag _ h => exact thin_dial h
  | seq d e ih ik =>
    rw [act_seq]
    exact ik.trans (thin_act _ ih)

lemma same_origin (d : (GateSystem.Gate A B)) :
    Same (origin W B) (d.act (origin W A)) := by
  refine ⟨thin_origin d, ?_⟩
  simpa only [act_inv'] using thin_act d (thin_origin (invG d))

/-- Restrict the action of matrix isomorphisms to cells. -/
def enter (d : (GateSystem.Gate A B)) (x : Cell W A) : Cell W B where
  point := ⟨d.act x.val,
    (same_origin d).trans ⟨thin_act d x.same.1, thin_act d x.same.2⟩⟩
  small := (x.small.rescale _).push _ _ _

lemma enter_val (d : (GateSystem.Gate A B)) (x : Cell W A) : (d.enter x).val = d.act x.val := rfl

lemma vol_enter (d : (GateSystem.Gate A B)) (x : Cell W A) : vol (d.enter x) = vol x := by
  rw [← liftH_inj (H := RealGerm W.U), Cell.liftH_vol, enter_val, vol_act, Cell.liftH_vol]

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Disk
section

/-!
# Disk instances in calibration clouds

`atHeat` applies to the environment at each selected calibration scale.
As in `CellIndex`, also supply low-priority instance aliases for
environments made with reducible constructors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Presentation Circuit ShiftedLattice Calibration CAT

instance (priority := low) atHeat {p : Plan} (f : SelectedScales p) (i : f.I) (s : p.P) :
    Disk.AtHeat (f.env i s) :=
  ⟨rfl⟩

namespace CellIndex
variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type} {W : Env ι} [Disk.AtHeat W] {A : ThermalReg W.thermalScale}

instance (priority := low) wSpace :
    WSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) wOrder :
    WOrder (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) diskSpace :
    DiskSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) wet :
    PreservesInterpolation (R := no_index (ThermalReg W.thermalScale))
      (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W)) := by infer_instance

instance (priority := low) gauge :
    Disk.Gauge (w := no_index W.thermalScale)
      (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W)) := by infer_instance

end CellIndex

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct
section

/-!
# Wiring and tensoring
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell

open Circuit

variable {ι : Type} {W : Env ι} {A B : ThermalReg W.thermalScale} [Sound] [HasInterchange] [HasCellAction]

omit [HasCellAction] in
lemma tensor_val' (x : Cell W A) (y : Cell W B)
    {p : Rep W A.bulk A.toFrame} {q : Rep W B.bulk B.toFrame}
    (hp : p.Small) (hq : q.Small) (ex : x.val = p.lat) (ey : y.val = q.lat) :
    (x.tensor y).val = (p.prod q).lat.rescale (Pace.fits_of_eq (Reg.bulk_prod _ _).symm) :=
  (tensor_val hp hq ex.symm ey.symm).trans (Rep.rescale_lat ..)

lemma pack_eq_tensor (x : Cell W A) (y : Cell W B) : (Wiring.pack x y) = x.tensor y := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  apply Cell.ext
  rw [pack_val x y hp hq ex.symm ey.symm]
  exact (tensor_val' x y hp hq ex.symm ey.symm).symm

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Coherence
section

/-!
# Coherence of cell tensoring
-/

noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice
variable {ι : Type} {W : Env ι} {d e : Bulk ι} {X Y Z : Frame ι}
variable [Sound] [HasInterchange] {R S T : ThermalReg W.thermalScale}

open Circuit

namespace Cell

lemma push_swap (x : Cell W R) (y : Cell W S)
    (r : W.Fits (R.prod S).bulk (S.prod R).bulk) (h) :
    ((x.tensor y).val.rescale r).push _ (swapG : (GateSystem.Gate (GateSystem.pair R S) _)).mat h = (y.tensor x).val := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  rw [tensor_val hp hq ex ey, tensor_val hq hp ey ex, ← Rep.rescale_lat]
  exact Rep.push_track (fun i => PP.track_swap (p.pp i) (q.pp i)) h

lemma push_left (x : Cell W R)
    (r : W.Fits ((GateSystem.pair unitR R)).bulk R.bulk) (h) :
    (((cellO W unitR).tensor x).val.rescale r).push _ (leftG : (GateSystem.Gate _ R)).mat h = x.val := by
  obtain ⟨p,hp,ex⟩ := x.small
  rw [tensor_val (Rep.small_origin ..) hp rfl ex, ← Rep.rescale_lat, ← show p.lat = x.val from ex]
  exact Rep.push_track (fun i => PP.track_unit_left (p.pp i) 0) h

lemma push_right (x : Cell W R)
    (r : W.Fits ((GateSystem.pair R unitR)).bulk R.bulk) (h) :
    ((x.tensor (cellO W unitR)).val.rescale r).push _ (rightG : (GateSystem.Gate _ R)).mat h = x.val := by
  obtain ⟨p,hp,ex⟩ := x.small
  rw [tensor_val hp (Rep.small_origin ..) ex rfl, ← Rep.rescale_lat, ← show p.lat = x.val from ex]
  exact Rep.push_track (fun i => PP.track_unit_right (p.pp i) 0) h

lemma push_assoc (x : Cell W R) (y : Cell W S) (z : Cell W T)
    (r : W.Fits ((GateSystem.pair (((GateSystem.pair R S))) T)).bulk ((GateSystem.pair R (((GateSystem.pair S T))))).bulk) (h) :
    (((x.tensor y).tensor z).val.rescale r).push _ (assocG : (GateSystem.Gate (GateSystem.pair (((GateSystem.pair R S))) T) _)).mat h =
      (x.tensor (y.tensor z)).val := by
  obtain ⟨p,hp,ex⟩ := x.small
  obtain ⟨q,hq,ey⟩ := y.small
  obtain ⟨s,hs,ez⟩ := z.small
  rw [tensor_val (hp.prodR hq) hs (tensor_val hp hq ex ey).symm ez,
    tensor_val hp (hq.prodR hs) ex (tensor_val hq hs ey ez).symm, ← Rep.rescale_lat]
  exact Rep.push_track (fun i => PP.track_assoc (p.pp i) (q.pp i) (s.pp i)) h

end Cell
end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.CoreStates
section

/-!
# Realizing the thermal engine

Starting with a GHZ template system (`PlaceSystem`) on thermal cells,
we form the `ThermalSystem`: it has GHZ via embedding, and also is
saturated, centered and has disk interpolation by construction.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PlaceSystem

open Circuit Presentation

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction]
  (T : PlaceSystem W) {X Y : ThermalReg W.thermalScale}

theorem play_wire (hX : X.Warm) (a : ℝ) :
    (T.ghz X a a).Play (fun i => .pulse (.atom (a * W.eps i) (X i))) := by
  simp only [← Gen.wire_pulse]
  exact ⟨(Rep.wire W X _ (mildPos W a)).rad, (T.val_wire hX a).symm⟩

theorem ghz_unit {b t : ℝ} (h : b ≤ t) : T.ghz unitR b t = vac := by
  have d := T.dist_ghz_sq ThermalReg.warm_unit h (le_refl 0)
  rw [T.ghz_zero, ThermalReg.hasRate_unit.rate, zero_div, zero_mul] at d
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp d)

variable [Stabilize.{1,1}]

/-- The stabilized GHZ, as a core state. -/
def coreGHZ (X : ThermalReg W.thermalScale) (b t : ℝ) :
    CoreState (Stable (Cell W)) X :=
  ⟨Stable.pure (T.ghz X b t), by
    rw [← Stable.pure_basePt, Stable.balanced_pure]
    exact T.balanced_ghz ..⟩

theorem val_coreGHZ (X : ThermalReg W.thermalScale) (b t : ℝ) :
    (T.coreGHZ X b t).val = Stable.pure (T.ghz X b t) := rfl

variable [Disk.HasSystem] [Disk.AtHeat W]

open CoreState

/-- The thermal engine based on a template system.
Its states are definitionally `CoreState (Stable (Cell W))`;
see also `PlaceSystem.embed` for their embedding. -/
def motor : ThermalSystem W.thermalScale where
  state := CoreState (Stable (Cell W))
  run_congr h x := val_injective (MatrixIso.run_congr _ _ h x.val)
  perm_small e h x := val_injective (MatrixIso.perm_small e h x.val)
  ghz := T.coreGHZ
  cold := origin _
  pack_cold X Y := (origin_pair X Y).symm
  run_cold e := val_injective (MatrixIso.run_perm_base (Stable (Cell W)) e)
  cold_unit := origin_unit
  ghz_zero X := by
    apply CoreState.ext
    rw [val_coreGHZ, T.ghz_zero, val_origin, ← Stable.pure_basePt]
    rfl
  ghz_unit h := by
    apply CoreState.ext
    rw [val_coreGHZ, T.ghz_unit h, val_vac, Stable.pure_vac]
  pack_ghz hX hY _ _ h := by
    apply CoreState.ext
    simp only [val_pack, val_coreGHZ, ← Stable.pure_pack, T.pack_ghz hX hY h]
  dist_ghz_sq hX _ _ _ _ h h' := by
    rw [← dist_val, val_coreGHZ, val_coreGHZ, Stable.dist_pure, T.dist_ghz_sq hX h h']
  run_ghz e hX _ _ h := by
    apply CoreState.ext
    rw [val_run, val_coreGHZ, val_coreGHZ, ← Stable.pure_run, T.run_ghz e hX h]
  ghz_ctrl e he hX hY _ _ _ _ ha hb hc := by
    apply CoreState.ext
    simp only [val_run, val_pack, val_coreGHZ, ← Stable.pure_pack,
      ← Stable.pure_run, T.ghz_ctrl e he hX hY ha hb hc]
  ghz_unitary g he hX b := by
    apply CoreState.ext
    rw [val_run, val_coreGHZ, ← Stable.pure_run, T.ghz_unitary g he hX b]

/-- The natural map to stabilized cells. -/
def embed : T.motor X → Stable (Cell W) X :=
  CoreState.val

theorem isometry_embed : Isometry (T.embed (X := X)) :=
  CoreState.isometry_val

theorem injective_embed : Function.Injective (T.embed (X := X)) :=
  T.isometry_embed.injective

@[simp] theorem dist_embed (x y : T.motor X) :
    dist (T.embed x) (T.embed y) = dist x y := rfl

theorem wMap_embed : CAT.WMap (T.embed (X := X)) :=
  CoreState.wMap_val

theorem embed_chord (x y : T.motor X) (t) :
    T.embed (CAT.chord x y t) = CAT.chord (T.embed x) (T.embed y) t :=
  T.isometry_embed.map_chord ..

theorem embed_vac : T.embed vac = vac := rfl

theorem embed_pack (x : T.motor X) (y : T.motor Y) :
    T.embed ((Wiring.pack x y)) = (Wiring.pack (T.embed x) (T.embed y)) := rfl

theorem embed_run (d : (GateSystem.Gate X Y)) (x : T.motor X) :
    T.embed (run d x) = run d (T.embed x) := rfl

theorem embed_cold (X : ThermalReg W.thermalScale) :
    T.embed (T.motor.cold X) = basePt X := rfl

theorem embed_ghz (X : ThermalReg W.thermalScale) (b t : ℝ) :
    T.embed (T.motor.ghz X b t) = Stable.pure (T.ghz X b t) := rfl

theorem mem_range_embed (x : Stable (Cell W) X) :
    x ∈ Set.range T.embed ↔ Balanced (basePt X) x :=
  CoreState.mem_range

theorem motor_unitCtrl : T.motor.UnitCtrl := by
  intro X Y hX hY a b c ha hb g hu hz
  apply T.injective_embed
  simp only [embed_run, embed_pack, embed_ghz, ← Stable.pure_pack, ← Stable.pure_run,
    T.unit_ctrl hX hY ha hb g hu hz]

theorem motor_dialLaw : MatrixIso.DiagonalLaw T.motor :=
  MatrixIso.dialLaw_core (Stable (Cell W))

theorem motor_gauge : Disk.Gauge T.motor :=
  inferInstanceAs (Disk.Gauge (CoreState (Stable (Cell W))))

theorem rigidity (d : (GateSystem.Gate X Y)) (h : MatrixIso.Tight W.thermalScale.U W.thermalScale.temp d.mat) :
    run d (T.motor.cold X) = T.motor.cold Y :=
  T.injective_embed (MatrixIso.run_base_of_tight (Stable (Cell W)) d h)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PlaceSystem

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Cell
section

/-!
# Bounding a tagged cell

One generator handles both branches of the tagged matrix.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Presentation ShiftedLattice Circuit Matrix Filter
open scoped Classical

section Pin
variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

lemma pin (t : ℝ) (net : Layout ℝ X) (y : ℝ) (B A : Matrix X X ℂ)
    (hA : A = 1 ∨ A = B) :
    ∃ E, Cost t (Gen.pulse net).pp.portLayout (packet net y B).pp.portLayout E 0 ∧
      (Gen.pulse net).pp.Action (packet net y B).pp A E := by
  have H : ∃ b : Bool, (packet net y B).mat.submatrix id (fun x => (x,b)) = A := by
    rcases hA with rfl|rfl
    · exact ⟨false, by ext; simp [packet,switch,Matrix.one_apply]⟩
    · exact ⟨true, by ext; simp [packet,switch]⟩
  obtain ⟨b,hb⟩ := H
  refine ⟨(probe (fun x => (x,b)))ᵀ, ?_, ?_⟩
  · apply Cost.transpose
    exact Cost.probe t (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ _ e => ⟨e,fun _ => rfl⟩)
  · intro v x h
    rw [PP.sol_pp] at h ⊢
    rw [mulVec_mulVec, mul_probe, ← h]
    exact (congrArg (fun M : Matrix X X ℂ => M *ᵥ v) hb).trans
      (congrArg (fun w => A *ᵥ w) (Matrix.one_mulVec (v : X → ℂ)).symm)

lemma packet_rad (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) :
    (packet net y B).portLayout.rad ≤ max (Gen.pulse net).portLayout.rad |y| :=
  le_trans (PortLayout.rad_prod_le (Gen.pulse net).portLayout (PortLayout.atom y Bool))
    (max_le_max le_rfl (PortLayout.rad_atom_le ..))

end Pin

variable {ι : Type} {W : Env ι} [Sound]

lemma vol_song {R : Reg ι} (g : ∀ i, Gen (R i)) (hr) :
    vol (Rep.song W R g hr).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  rw [vol_floor_lat]
  congr 1
  funext i
  change (g i).pp.vol _ = _
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀]
  positivity

variable {R : ThermalReg W.thermalScale} {net : ∀ i, Layout ℝ (R i)}
variable {x : Cell W R}

private lemma lat_packet
    (hx : x.Play (fun i => Gen.pulse (net i)))
    (y : ι → ℝ) (B A : Mats R.toFrame R.toFrame)
    (hA : ∀ i, A i = 1 ∨ A i = B i) (hr) :
    x.val.Arrow (Rep.song W R (fun i => packet (net i) (y i) (B i)) hr).lat A := by
  rw [← hx.lat]
  exact Rep.Lit.lat_arrow ⟨fun _ => 0, by simpa using W.mild_const 0,
    Eventually.of_forall (fun i => pin _ _ _ _ _ (hA i))⟩

lemma packet_call [HasCellAction]
    (hx : x.Play (fun i => Gen.pulse (net i)))
    {y : ι → ℝ} (hy : W.Mild (fun i => |y i| / W.eps i))
    (g : (GateSystem.Gate R R)) (s : ℝ) {a : ℝ}
    (h : ∀ᶠ i in W.U,
      (packet (net i) (y i) ((Real.exp (-s / W.t i) : ℂ) • g.mat i)).vol (W.bell i) -
        (Gen.pulse (net i)).vol (W.bell i) ≤ a) :
    call x (run g x) s ≤ a := by
  let B : Mats R.toFrame R.toFrame := fun i =>
    (Real.exp (-s / W.t i) : ℂ) • g.mat i
  let G := fun i => packet (net i) (y i) (B i)
  have hr : W.Mild (fun i => (G i).portLayout.rad / W.eps i) :=
    (hx.mild.max hy).of_le fun i => by
      rw [max_div_div_right (W.eps_pos i).le]
      exact div_le_div_of_nonneg_right (packet_rad ..) (W.eps_pos i).le

  let z := (Rep.song W R G hr).lat
  have hd : x.val ≤ z := (Lat.arrow_one_iff _ _).mp
    (lat_packet hx y B 1 (fun _ => Or.inl rfl) hr)
  have hf : shift (run g x).val (-s) ≤ z := by
    rw [Cell.run_val, MatrixIso.act, Lat.rescale_self, Lat.shift_eq, Lat.push_push, Lat.push_le]
    refine lat_packet hx y B _ (fun i => Or.inr ?_) hr
    rw [dilation, Matrix.smul_mul, Matrix.one_mul]
  have u : call x.val (run g x).val s ≤ algebraMap ℝ _ a := by
    rw [call_eq_gap]
    apply (gap_mono_left hf _).trans
    rw [gap_eq_sub hd, ← hx.lat]
    dsimp only [z]
    rw [vol_song, vol_song, ← trim_sub, ← trim_const]
    exact trim_mono h
  rw [← Cell.liftH_call] at u
  exact (liftH_le (H := RealGerm W.U)).mp u

open MeasureTheory

private lemma tail_bound {u v : Cell W R} {h : ℝ} (hh : 0 < h)
    (hb : ∀ s, 0 ≤ s → call u v s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    tail u v 0 ^ 2 ≤ 240 * h^2 := by
  have ha : -1 / (8*h) < 0 := by rw [neg_div]; simp; positivity
  calc
    _ ≤ 2 * ∫ s in Set.Ioi 0, 15*h * Real.exp ((-1 / (8*h)) * s) := by
      rw [tail_sq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply setIntegral_mono_on (integrable_call_Ioi ..)
        ((integrableOn_exp_mul_Ioi ha 0).integrable.const_mul _)
        measurableSet_Ioi
      intro s hs
      rw [div_mul_eq_mul_div, neg_one_mul, mul_assoc]
      exact hb s (le_of_lt hs)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero,
        div_div_eq_mul_div]
      ring

lemma dist_bound [HasCellAction] (x : Cell W R) (g : (GateSystem.Gate R R)) {h : ℝ} (hh : 0 < h)
    (h₁ : ∀ s, 0 ≤ s → call x (run g x) s ≤ 15 * (h * Real.exp (-s / (8*h))))
    (h₂ : ∀ s, 0 ≤ s → call x (run (invG g) x) s ≤ 15 * (h * Real.exp (-s / (8*h)))) :
    dist (run g x) x ≤ 128 * h := by
  have e : call (run g x) x = call x (run (invG g) x) := by
    rw [← LatticeAction.call_run (invG g) (run g x) x, run_inv g x]
  rw [← e] at h₂
  nlinarith [tail_bound hh h₁, tail_bound hh h₂, dist_sq_tail (run g x) x]

end OAI.NumberTheory.Transcendence.Schanuel.Shear

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Approximation
section

/-!
# Pairing by arithmetic approximation

Arithmetic expressions. Approximation in stable cells.
Detection assuming a reading property for pairs of expressions.
-/

section
noncomputable section

open scoped OAI.Analysis.Harmonic

/-!
## Arithmetic atoms

Leaves of term expressions. Layout and program are prescribed.
The layout input is realized in the cell with no phase dependence;
the program acts, realized at actual phases in the cloud. The
eventuality conditions are for realizing a term at sufficiently
good indices; we work with total families for convenience.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation ShiftedLattice Circuit Calibration

variable {p : Plan} [Sound] [HasCellAction]

abbrev Plays (f : SelectedScales p) (X : Rack) (ℓ : LayoutFamily X) (i : f.I) (s : p.P)
    (x : Cell (f.env i s) (X.post p (f.n i))) :=
  x.Play (fun b => .pulse (ℓ (f.n i) b))

structure Atom (f : SelectedScales p) (w : Waist p) (X : Rack) where
  lay : LayoutFamily X
  snug : BoundedLayout p X lay
  input (i : f.I) (s : p.P) : Cell (f.env i s) (X.post p (f.n i))
  plays : ∀ᶠ i in f.V, ∀ s, Plays f X lay i s (input i s)
  bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (input i s) (basePt _) ≤ B
  gate : Program X
  act : Act f X X
  binds : Binds f w X gate act

variable {f : SelectedScales p} {w : Waist p} {X Y : Rack}

namespace Atom

def val (a : Atom f w X) (i : f.I) (s : p.P) (θ : Phases) : Cell (f.env i s) (X.post p (f.n i)) :=
  run (a.act i s θ) (a.input i s)

def wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (x i s))
    (bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (x i s) (basePt _) ≤ B) :
    Atom f w X :=
  ⟨ℓ, h, x, plays, bound, _, _, Binds.id⟩

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Atom f w X :=
  wire (fun _ _ => .atom 0 _)
    (.atom (fun _ _ => 0) (by simpa using Plan.Budget.zero))
    (fun _ _ => basePt _)
    (.of_forall fun i s => by
      unfold Plays; simp_rw [←Gen.wire_pulse]
      exact Cell.play_cellO (f.env i s) (X.post p (f.n i)))
    ⟨0, .of_forall fun _ _ => (dist_self _).le⟩

lemma val_base (i s θ) : (base f w X).val i s θ = basePt _ :=
  run_id (basePt _ : Cell (f.env i s) (X.post p (f.n i)))

lemma val_wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays) (bound) (i s θ) :
    (wire (w := w) ℓ h x plays bound).val i s θ = x i s :=
  run_id (x i s)

abbrev door (e : Perm X Y) (i : f.I) :
    (GateSystem.Gate (X.post p (f.n i)) (Y.post p (f.n i))) :=
  MatrixIso.perm (e (f.n i))

def perm (e : Perm X Y) (a : Atom f w X) : Atom f w Y where
  lay := fun n b => (a.lay n b).comap (e n b).symm
  snug := a.snug.comap e.symm
  input i s := run (door e i) (a.input i s)
  plays := a.plays.mono fun i hi s =>
    Cell.Play.perm_pulse (hi s) (e (f.n i))
      (fun b => (a.lay _ _).local_comap_symm (e _ b).symm)
      (r := Pace.fits_of_eq (door e i).bulk_eq) (hs := (door e i).surj)
      (by simpa only [MatrixIso.act] using (Cell.run_val (door e i) (a.input i s)).symm)
  bound := a.bound.imp fun _ h => h.mono fun i hi s => by
    rw [←MatrixIso.run_perm_base _ (A := X.post p (f.n i)) (e (f.n i))]
    exact (dist_run (door e i) _ _).trans_le (hi s)
  gate := _
  act := _
  binds := a.binds.reindex e

lemma val_perm (e : Perm X Y) (a : Atom f w X) (i s θ) :
    (a.perm e).val i s θ = run (e.act f i s θ) (a.val i s θ) := by
  change run ((GateSystem.seq (invG (door e i)) (GateSystem.seq (a.act i s θ) (door e i))))
      (run (door e i) (a.input i s)) = _
  rw [run_seq, run_seq, run_inv]
  rfl

def push {g : Program X} {d : Act f X X} (h : Binds f w X g d) (a : Atom f w X) :
    Atom f w X :=
  ⟨_, a.snug, _, a.plays, a.bound, _, _, a.binds.seq h⟩

lemma val_push {g : Program X} {d : Act f X X} (h : Binds f w X g d)
    (a : Atom f w X) (i s θ) :
    (a.push h).val i s θ = run (d i s θ) (a.val i s θ) :=
  run_seq (a.act i s θ) (d i s θ) (a.input i s)

end Atom

/-- Arithmetic expression ending in a clip at base. -/
structure Expr (f : SelectedScales p) (w : Waist p) (X : Rack) where
  term : Term (Atom f w X)
  width : ℝ
  sealed : term.Sealed (.base f w X) width

namespace Expr

def use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) : Expr f w X :=
  ⟨(Term.leaf a 0).guard _ M, M, Term.sealed_guard h⟩

def sample (u : Expr f w X) (i : f.I) (s : p.P) (θ : Phases) :
    Cell (f.env i s) (X.post p (f.n i)) :=
  u.term.read (fun a => a.val i s θ)

lemma strip_sample (u : Expr f w X) (i s θ) :
    Strip (u.sample i s θ) (basePt _) u.width := by
  simpa only [sample, Atom.val_base] using u.sealed.strip (fun a => a.val i s θ)

lemma sample_use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) (i s θ) :
    (use a M h).sample i s θ = clip (a.val i s θ) (basePt _) M := by
  change clip (shift (a.val i s θ) 0) ((Atom.base f w X).val i s θ) M = _
  rw [Atom.val_base, shift_zero]

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Expr f w X :=
  use (.base f w X) 0 le_rfl

lemma sample_base (i s θ) : (base f w X).sample i s θ = basePt _ := by
  rw [base, sample_use, Atom.val_base]
  exact (Strip.refl _ le_rfl).clip_eq

def blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) :
    Expr f w X :=
  ⟨_, _, u.sealed.blend v.sealed hd t⟩

lemma sample_blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) (i s θ) :
    dist ((u.blend v t δ hd).sample i s θ) (CAT.chord (u.sample i s θ) (v.sample i s θ) t) ≤ δ :=
  Term.dist_read_blend u.sealed v.sealed hd t (fun a => a.val i s θ)

-- Avoid expensive unfolding of cells inside a term.

private lemma viaAct (d : Act f X Y) (g : Atom f w X → Atom f w Y)
    (hg : ∀ a i s θ, (g a).val i s θ = run (d i s θ) (a.val i s θ))
    (hs : ∀ᶠ i in f.V, ∀ s θ, Strip
      (run (d i s θ) (basePt _) : Cell (f.env i s) (Y.post p (f.n i))) (basePt _) 1)
    (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ) := by
  refine ⟨⟨(u.term.map g).guard _ (u.width + 1), _,
    Term.sealed_guard (add_nonneg u.sealed.1 zero_le_one)⟩,
    hs.mono fun i hi s θ => ?_⟩
  refine Term.read_guard_map_run (S := Cell (f.env i s)) (A := X.post p (f.n i))
    (B := Y.post p (f.n i)) (o' := Atom.base f w Y) (N := 1) u.sealed (d i s θ)
    (fun a => a.val i s θ) (fun a => a.val i s θ) ?_ g (fun a => (hg a i s θ).symm)
  simpa only [Atom.val_base] using hi s θ

lemma exists_perm (e : Perm X Y) (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (e.act f i s θ) (u.sample i s θ) := by
  refine viaAct _ _ (Atom.val_perm e) (.of_forall fun i s θ => ?_) u
  rw [Perm.act, MatrixIso.run_perm_base]
  exact .refl _ zero_le_one

lemma exists_driven (d : Act f X X) (hd : Drives f w X d) (hf : f.Focus)
    (u : Expr f w X) :
    ∃ v : Expr f w X, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (d i s θ) (u.sample i s θ) := by
  have h := hd.norm hf
  obtain ⟨g, bind⟩ := hd
  refine viaAct _ _ (Atom.val_push bind) (h.mono fun i hi s θ => ?_) u
  apply MatrixIso.strip_base
  · exact fun _ he => (hi s θ).mono fun b hb => hb.1.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le
  · exact fun _ he => (hi s θ).mono fun b hb => hb.2.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le

end Expr

variable [HasInterchange]

def Atom.pack (a : Atom f w X) (b : Atom f w Y) : Atom f w (X.prod Y) where
  lay := fun n j => (a.lay n j).prod (b.lay n j)
  snug := a.snug.prod b.snug
  input i s := (Wiring.pack (a.input i s) (b.input i s))
  plays := (a.plays.and b.plays).mono fun i hi s => by
    rw [Cell.pack_eq_tensor (a.input i s) (b.input i s)]
    exact Cell.Play.prod_pulse (hi.1 s) (hi.2 s)
  bound := by
    obtain ⟨A, hA⟩ := a.bound
    obtain ⟨B, hB⟩ := b.bound
    refine ⟨A + B, (hA.and hB).mono fun i hi s => ?_⟩
    erw [Anchor.base_pair (X.post p (f.n i)) (Y.post p (f.n i))]
    exact (dist_pack_le ..).trans (add_le_add (hi.1 s) (hi.2 s))
  gate := _
  act := _
  binds := a.binds.par b.binds

lemma Atom.val_pack (a : Atom f w X) (b : Atom f w Y) (i s θ) :
    (a.pack b).val i s θ = (Wiring.pack (a.val i s θ) (b.val i s θ)) :=
  run_par (a.act i s θ) (b.act i s θ) (a.input i s) (b.input i s)

def Expr.pack (u : Expr f w X) (v : Expr f w Y) : Expr f w (X.prod Y) :=
  ⟨(u.term.bi Atom.pack v.term).guard _ (u.width + v.width), _,
    Term.sealed_guard (add_nonneg u.sealed.1 v.sealed.1)⟩

lemma Expr.sample_pack (u : Expr f w X) (v : Expr f w Y) (i s θ) :
    (u.pack v).sample i s θ = (Wiring.pack (u.sample i s θ) (v.sample i s θ)) := by
  refine Term.read_guard_bi_pack (S := Cell (f.env i s)) (A := X.post p (f.n i))
    (B := Y.post p (f.n i)) (o'' := Atom.base f w (X.prod Y)) u.sealed v.sealed
    (fun a => a.val i s θ) (fun a => a.val i s θ) (fun a => a.val i s θ) ?_
    Atom.pack (fun a b => (a.val_pack b i s θ).symm)
  rw [Atom.val_base, Atom.val_base, Atom.val_base]
  exact (Anchor.base_pair ..).symm

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## ExprApprox families

A `Seat` embeds a thermal system into stabilized cells by a monoidal
W-isometry. The condition `ExprApprox` requires approximation of the
limit states by arithmetic expressions in the cells to any precision.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type}

structure Seat (W : Env ι) [Disk.AtHeat W] (E : ThermalSystem W.thermalScale) where
  sit {A} : E A → Stable (Cell W) A
  isometry {A} : Isometry (sit (A := A))
  wMap {A} : WMap (sit (A := A))
  pack {A B} (x : E A) (y : E B) : sit ((Wiring.pack x y)) = (Wiring.pack (sit x) (sit y))
  gate {A B} (g : (GateSystem.Gate A B)) (x : E A) : sit (run g x) = run g (sit x)
  cold (A) : sit (E.cold A) = basePt _

namespace Seat

variable {W : Env ι} [Disk.AtHeat W] {E : ThermalSystem W.thermalScale}
variable (e : Seat W E) {A B : ThermalReg W.thermalScale}

abbrev On (δ : ℝ) (x : StateLimit E A) (y : Stable (Cell W) A) :=
  Near (StateLimit.pure E) e.sit δ x y

lemma on_cold (A) : e.On 0 (StateLimit.cold E A) (basePt _) := by
  rw [← e.cold]
  exact Near.zero _ _ (E.cold A)

variable {e} {x : StateLimit E A} {y : Stable (Cell W) A} {δ ε : ℝ}

lemma On.pack (h : e.On δ x y) {x' : StateLimit E B} {y' : Stable (Cell W) B}
    (h' : e.On ε x' y') :
    e.On (δ + ε) ((Wiring.pack x x')) ((Wiring.pack y y')) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨(Wiring.pack a b), ?_⟩
  rw [StateLimit.pure_pack, e.pack]
  apply (add_le_add (dist_pack_le ..) (dist_pack_le ..)).trans
  exact (add_add_add_comm ..).trans_le (add_le_add ha hb)

lemma On.run (h : e.On δ x y) (g : (GateSystem.Gate A B)) :
    e.On δ (run g x) (run g y) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Circuit.Wiring.run g a, ?_⟩
  rw [StateLimit.pure_run, e.gate, dist_run, dist_run]
  exact ha

lemma On.compare (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist (dist x x') (dist y y') ≤ δ + ε :=
  Near.compare h h' (StateLimit.isometry_pure E) e.isometry

lemma On.left_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist x x' ≤ δ + ε + dist y y' :=
  Near.left_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.right_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist y y' ≤ δ + ε + dist x x' :=
  Near.right_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.chord (h : e.On δ x y) {x' y'} (h' : e.On δ x' y') (t) :
    e.On δ (chord x x' t) (chord y y' t) :=
  Near.chord h h' (StateLimit.isometry_pure E) e.isometry t

end Seat

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

abbrev Seats (f : SelectedScales p) (E : StateFamily f) :=
  ∀ i s, Seat (f.env i s) (E i s)

def Shadow (e : Seats f E) (u : Expr f w X) (δ : ℝ) (x : Family f E X) : Prop :=
  ∀ᶠ i in f.V, ∀ s θ, (e i s).On δ (x i s θ) (Stable.pure (u.sample i s θ))

structure ExprApprox (e : Seats f E) (w : Waist p) (X : Rack) (x : Family f E X) : Prop where
  sized : p.Sized X
  approx (δ : ℝ) (hd : 0 < δ) : ∃ u : Expr f w X, Shadow e u δ x

variable {e : Seats f E} {x : Family f E X}

namespace Shadow

variable {u : Expr f w X} {δ ε : ℝ}

lemma weaken (h : Shadow e u δ x) (hle : δ ≤ ε) :
    Shadow e u ε x :=
  h.mono fun _ hi s θ => (hi s θ).weaken hle

lemma left (h : Shadow e u δ x) {x'} (k : Close ε x' x) :
    Shadow e u (ε + δ) x' :=
  (h.and k).mono fun _ hi s θ => (hi.1 s θ).left (hi.2 s θ)

lemma bounded (h : Shadow e u δ x) : Close (δ + u.width) x (.cold f E X) :=
  h.mono fun i hi s θ => by
    apply ((hi s θ).left_le ((e i s).on_cold _)).trans
    rw [add_zero, ←Stable.pure_basePt, Stable.dist_pure]
    exact add_le_add le_rfl (u.strip_sample i s θ).dist_le

lemma run (h : Shadow e u δ x) (d : Act f X Y) {v : Expr f w Y}
    (hv : ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ)) :
    Shadow e v δ (x.run d) :=
  (h.and hv).mono fun i hi s θ => by
    rw [hi.2, Stable.pure_run]
    exact (hi.1 s θ).run (d i s θ)

lemma pack [HasInterchange] (h : Shadow e u δ x) {v : Expr f w Y} {y : Family f E Y}
    (k : Shadow e v ε y) :
    Shadow e (u.pack v) (δ + ε) (x.pack y) :=
  (h.and k).mono fun i hi s θ => by
    rw [Expr.sample_pack, Stable.pure_pack]
    exact (hi.1 s θ).pack (hi.2 s θ)

lemma chord (h : Shadow e u δ x) {v : Expr f w X} {y : Family f E X}
    (k : Shadow e v δ y) (t) (hε : 0 < ε) :
    Shadow e (u.blend v t ε hε) (δ + ε) (x.chord y t) :=
  (h.and k).mono fun i hi s θ => by
    refine ((hi.1 s θ).chord (hi.2 s θ) t).right ?_
    rw [←Stable.pure_chord, Stable.dist_pure, dist_comm]
    exact u.sample_blend v t ε hε i s θ

end Shadow

/-- First stage of pairing. -/
def exprPairs [HasInterchange] (e : Seats f E) (w : Waist p) (hf : f.Focus) :
    PairClass f w E where
  admissiblePair := ExprApprox e w
  sized := ExprApprox.sized
  bounded h := (h.approx 1 zero_lt_one).elim fun _ k => ⟨_, k.bounded⟩
  cold hx := ⟨hx, fun δ hd => ⟨.base f w _, .of_forall fun i s θ => by
    rw [Expr.sample_base, Stable.pure_basePt]
    exact ((e i s).on_cold _).weaken hd.le⟩⟩
  pack hx hy := ⟨hx.sized.prod hy.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.pack hv).weaken (add_halves _).le⟩⟩
  perm g _ hx := ⟨g.sized hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_perm g
    ⟨_, hu.run _ hv⟩⟩
  run h hx := ⟨hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_driven _ h hf
    ⟨_, hu.run _ hv⟩⟩
  chord hx hy t := ⟨hx.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.chord hv t (half_pos hd)).weaken (add_halves _).le⟩⟩

section
variable [HasInterchange] {hf : f.Focus}

lemma PairClass.Thick.shadow {δ} (hd : 0 < δ)
    (h : (exprPairs e w hf).Thick (δ/2) x) :
    ∃ u : Expr f w X, Shadow e u δ x := by
  obtain ⟨y, hy, near⟩ := h
  obtain ⟨u, k⟩ := (show ExprApprox e w X y from hy).approx _ (half_pos hd)
  exact ⟨u, (k.left near).weaken (add_halves _).le⟩

lemma PairClass.Pairs.shadow {y : Family f E X}
    (hx : (exprPairs e w hf).Pairs X x) (hy : (exprPairs e w hf).Pairs X y)
    {δ} (hd : 0 < δ) :
    ∃ Z : Rack, p.Sized (X.prod Z) ∧ ∃ u v : Expr f w (X.prod Z),
      Shadow e u δ (x.pack (.cold f E Z)) ∧ Shadow e v δ (y.pack (.cold f E Z)) := by
  obtain ⟨Z, hx, hy⟩ := hx.both hy (half_pos hd)
  obtain ⟨u, hu⟩ := hx.shadow hd
  obtain ⟨v, hv⟩ := hy.shadow hd
  exact ⟨Z, hx.sized, u, v, hu, hv⟩
end

/-- Single-layout source of `exprPairs` families, with a uniform tail condition. -/
lemma ExprApprox.of_layout
    (sz : p.Sized X)
    (y : ∀ i s, (E i s) (X.post p (f.n i)))
    (c : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (eq : ∀ᶠ i in f.V, ∀ s, (e i s).sit (y i s) = Stable.pure (c i s))
    {ℓ : LayoutFamily X} (snug : BoundedLayout p X ℓ)
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (c i s))
    (tail : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ i in f.V, ∀ s, dist (c i s) (clip (c i s) (basePt _) M) ≤ δ) :
    ExprApprox e w X (fun i s _ => StateLimit.pure _ (y i s)) := by
  refine ⟨sz, fun δ hd => ?_⟩
  obtain ⟨M, hm, t⟩ := tail δ hd
  have b : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (c i s) (basePt _) ≤ B :=
    ⟨_, t.mono fun _ hi s =>
      (dist_triangle _ _ _).trans (add_le_add (hi s) (clip_strip _ _ hm).dist_le)⟩
  refine ⟨.use (.wire ℓ snug c plays b) M hm,
    (eq.and t).mono fun i hi s θ => ⟨y i s, ?_⟩⟩
  rw [hi.1, Expr.sample_use, Atom.val_wire, dist_self, zero_add, Stable.dist_pure]
  exact hi.2 s

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## From arithmetic disk readers to detection

Goal for the window construction: a numerical reading on each
pair of expressions, comparing across packets and approximating
central distances on any pair of disks fitted to these expressions.
This reduction uses disks in the stabilized cell space, bounded
in strips by the width of the expression. It asks to fit at actual
cloud phases through the family/shadow convention.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Metric Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

/-- A disk fitted to the expression, stable within radius `exp(-v)`. -/
structure Fit (u : Expr f w X) (ε v : ℝ) (i : f.I) (s : p.P)
    (G : ℂ → Stable (Cell (f.env i s)) (X.post p (f.n i))) : Prop where
  hol : WHolo G (closedBall 0 1)
  strip z : Strip (G z) (basePt _) u.width
  sample (θ : Phases) :
    dist (G (Phase.shrink (w.S (f.n i)) θ.tip)) (Stable.pure (u.sample i s θ)) ≤ ε
  calm z : ‖z‖ ≤ Real.exp (-v) → dist (G z) (G 0) ≤ ε

/-- Packet comparison to o(1). -/
def Sync (f : SelectedScales p) (r : f.I → p.P → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s t, dist (r i s) (r i t) ≤ ε

/-- Reading the centers, to tolerance with an absolute constant. -/
def Reads (u v : Expr f w X) (r : f.I → p.P → ℝ) :=
  ∀ (ε c : ℝ), 0 < ε → ε ≤ 1 → 1 ≤ c →
    ∀ᶠ i in f.V, ∀ s G H, Fit u ε (c * p.K (f.n i)) i s G → Fit v ε (c * p.K (f.n i)) i s H →
      dist (dist (G 0) (H 0)) (r i s) ≤ 2000 * ε

def Readers (f : SelectedScales p) (w : Waist p) :=
  ∀ (X : Rack), p.Sized X → ∀ u v : Expr f w X, ∃ r, Sync f r ∧ Reads u v r

variable {δ : ℝ}

/-- From an afterglow disk approximated at phases, obtain a fit. -/
lemma Seat.exists_fit {i : f.I} {s : p.P} (e : Seat (f.env i s) (E i s))
    {u : Expr f w X} (hd : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v)
    {D : ℂ → StateLimit (E i s) (X.post p (f.n i))}
    (hol : WHolo D (closedBall 0 1))
    (near : ∀ θ : Phases, e.On δ (D (Phase.shrink (w.S (f.n i)) θ.tip))
      (Stable.pure (u.sample i s θ)))
    (calm : ∀ z, ‖z‖ ≤ Real.exp (-v) → dist (D z) (D 0) ≤ δ) :
    ∃ G, Fit u (7*δ) v i s G ∧ e.On (3*δ) (D 0) (G 0) := by
  have h (z : Circle) : ∃ y, Strip y (basePt _) u.width ∧ e.On δ (D z) y := by
    have hn := near (fun _ => (false, z))
    rw [Phases.tip_const, Phase.shrink_false] at hn
    exact ⟨_, (Stable.strip_pure ..).mpr (u.strip_sample ..), hn⟩
  obtain ⟨G, g, b, r⟩ := relay (StateLimit.isometry_pure (E i s)) (StateLimit.wMap_pure _)
    e.isometry e.wMap hd u.sealed.1 hol h
  replace r : ∀ z ∈ closedBall 0 1, e.On (3*δ) (D z) (G z) := r
  have r0 := r 0 (mem_closedBall_self zero_le_one)
  refine ⟨G, ⟨g, b, fun θ => ?_, fun z hz => ?_⟩, r0⟩
  · have hn := Phase.norm_shrink_le_one (w.S_pos (f.n i)).le θ.tip
    apply ((r _ (mem_closedBall_zero_iff.mpr hn)).right_le (near θ)).trans
    rw [dist_self]
    linarith only [hd]
  · have h1 := hz.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
    exact ((r _ (mem_closedBall_zero_iff.mpr h1)).right_le r0).trans
      ((add_le_add le_rfl (calm z hz)).trans_eq (by ring))

open ClosedPairs

variable {e : Seats f E} {H : ClosedPairs f w E}
variable {d d' : DiskFamily f E X} {u v : Expr f w (X.prod Y)}

private lemma findsFit (hd : 0 < δ) (nd : H.NiceDisk d)
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y))) :
    ∀ᶠ c in atTop, ∀ᶠ i in f.V, ∀ s, ∃ G,
      Fit u (7*δ) (c * p.K (f.n i)) i s G ∧
      (e i s).On (3*δ) ((Wiring.pack (d i s 0) (StateLimit.cold (E i s) (Y.post p (f.n i))))) (G 0) := by
  obtain ⟨C, hC, still⟩ := nd.stable δ hd
  filter_upwards [eventually_ge_atTop C] with c hc
  filter_upwards [still, h] with i hi ki
  intro s
  have pos := p.K_pos (f.n i)
  refine (e i s).exists_fit hd.le (mul_nonneg (hC.le.trans hc) pos.le)
    ((nd.hol i s).map₂ (.const _ _) PreservesInterpolation.wMap_pack) (ki s) ?_
  intro z hz
  rw [dist_pack_right]
  refine hi s z (hz.trans (Real.exp_le_exp.mpr ?_))
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc pos.le)

private lemma tracks {r : f.I → p.P → ℝ} (reader : Reads u v r) (hd : 0 < δ) (h1 : 7*δ ≤ 1)
    (nd : H.NiceDisk d) (nd' : H.NiceDisk d')
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y)))
    (h' : Shadow e v δ ((stills w d').pack (.cold f E Y))) :
    ∀ᶠ i in f.V, ∀ s,
      dist (dist (d i s 0) (d' i s 0)) (r i s) ≤ 14006 * δ := by
  obtain ⟨c, hc, k, l⟩ := ((eventually_ge_atTop 1).and
    ((findsFit hd nd h).and (findsFit hd nd' h'))).exists
  filter_upwards [k, l, reader _ _ (by positivity) h1 hc] with i ki li read s
  obtain ⟨G, g, near⟩ := ki s
  obtain ⟨F, n, near'⟩ := li s
  have cmp := near.compare near'
  rw [dist_pack_right] at cmp
  exact (dist_triangle _ _ _).trans ((add_le_add cmp (read s G F g n)).trans_eq (by ring))

theorem Readers.detect [HasInterchange] (reader : Readers f w)
    {hf : f.Focus} (b : (exprPairs e w hf).PairsDyadic) :
    ((exprPairs e w hf).closePairs b).Detect := by
  intro X d d' nd nd' ε hε
  let δ := min (ε/28013) (1/7)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have small : 7 * δ ≤ 1 := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  obtain ⟨Y, size, u, v, h, h'⟩ :=
    PairClass.Pairs.shadow (e:=e) (w:=w) (hf:=hf) nd.admissiblePair nd'.admissiblePair hd
  obtain ⟨_, sync, read⟩ := reader _ size u v
  filter_upwards [tracks read hd small nd nd' h h', sync δ hd] with i est agree s t
  rw [←Real.dist_eq]
  exact (dist_triangle4 ..).trans <| (add_le_add (add_le_add (est s) (agree s t))
    ((dist_comm ..).trans_le (est t))).trans <| (show _ = 28013 * δ by ring).trans_le
      ((le_div_iff₀' (by norm_num)).mp (min_le_left ..))

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Presentation.Action
section

/-!
# Wiring the thermal cells

Combine the action of matrix isomorphisms with literal tensor products.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Filter Circuit ShiftedLattice

namespace MatrixIso

variable {ι : Type} {W : Env ι} {A B C D : ThermalReg W.thermalScale}
variable [Sound] [HasInterchange]

private def iso (g : (GateSystem.Gate A B)) : Cell W A ≃o Cell W B where
  toFun := g.enter
  invFun := (invG g).enter
  left_inv x := Cell.ext (act_inv g x.val)
  right_inv x := Cell.ext (act_inv' g x.val)
  map_rel_iff' := act_le_act_iff g _ _

private lemma enter_par (g : (GateSystem.Gate A C)) (h : (GateSystem.Gate B D)) (x : Cell W A) (y : Cell W B) :
    ((GateSystem.par g h)).enter (x.tensor y) = (g.enter x).tensor (h.enter y) := by
  apply eq_of_le_of_vol
  · obtain ⟨p,hp,ex⟩ := x.small
    obtain ⟨q,hq,ey⟩ := y.small
    have f := (hp.rescale (Pace.fits_of_eq g.bulk_eq)).push _ _ g.surj
    have k := (hq.rescale (Pace.fits_of_eq h.bulk_eq)).push _ _ h.surj
    rw [← Cell.val_le, enter_val, Cell.tensor_val hp hq ex ey, act, ← Rep.rescale_lat,
      Cell.tensor_val f k]
    · apply Lat.push_le.mpr
      apply Rep.Lit.lat_arrow
      exact (Rep.lit_push (p.rescale (Pace.fits_of_eq g.bulk_eq)) _ _ g.surj).prod
        (Rep.lit_push (q.rescale (Pace.fits_of_eq h.bulk_eq)) _ _ h.surj)
    · rw [Rep.push_lat, Rep.rescale_lat, ex, enter_val]; rfl
    · rw [Rep.push_lat, Rep.rescale_lat, ey, enter_val]; rfl
  · rw [vol_enter]
    exact le_of_eq ((Cell.vol_tensor (g.enter x) (h.enter y)).trans
      ((congrArg₂ (· + ·) (vol_enter g x) (vol_enter h y)).trans (Cell.vol_tensor x y).symm))

local instance : Wires (Cell W) where
  vac := cellO W unitR
  run := enter
  pack := Cell.tensor
  run_id x := Cell.ext (act_id x.val)
  run_seq g h x := Cell.ext (act_seq g h x.val)
  run_inv g := (iso g).left_inv
  run_inv' g := (iso g).right_inv
  run_par := enter_par
  run_swap x y := Cell.ext (Cell.push_swap x y _ _)
  run_assoc x y z := Cell.ext (Cell.push_assoc x y z _ _)
  run_left x := Cell.ext (Cell.push_left x _ _)
  run_right x := Cell.ext (Cell.push_right x _ _)

local instance : LatticeAction (Cell W) where
  vol_run := vol_enter
  run_sup g := (iso g).map_sup
  run_inf g := (iso g).map_inf
  run_shift g x r := Cell.ext (act_shift g x.val r)
  vol_pack := Cell.vol_tensor
  sup_pack := Cell.sup_tensor
  inf_pack := Cell.inf_tensor
  shift_pack x s y := Cell.shift_tensor x y s

private lemma has : ∃ _ : Wires (Cell W), CellActionLaws W := by
  have span : SpanLaw (Cell W) := fun d g h k r s t hm x =>
    act_span d g h k r s t hm x.val
  have orig : OriginLaw (Cell W) (cellO W) := fun d r h =>
    act_origin_le d r h
  have pair (A B : ThermalReg W.thermalScale) : cellO W ((GateSystem.pair A B)) = (Wiring.pack (cellO W A) (cellO W B)) :=
    (Cell.cellO_tensor_cellO W A B).symm
  exact ⟨inferInstance,
    { market := inferInstance
      vacuum := rfl
      base_pair := pair
      balanced := balanced (Cell W) (cellO W) span orig pair
      span := span
      origin := orig
      run_val := enter_val
      pack_val := Cell.tensor_val' }⟩

end MatrixIso

theorem HasCellAction.of_estimates [HasInterchange] : HasCellAction where
  exists_wired _ := MatrixIso.has

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Pairing.Criterion
section

/-!
# Detection in calibration

This assertion packages arithmetic detection of disk centers for the calibration
system and engines.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Calibration Presentation Circuit GHZ

/-- Family of thermal systems supplied by the template. -/
abbrev canonical [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    {p : Plan} (f : SelectedScales p) (T : ∀ i s, PlaceSystem (f.env i s)) : StateFamily f :=
  fun i s => (T i s).motor

def ClosedPairs.Universal : Prop :=
  ∀ [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    (p : Plan) (f : SelectedScales p), f.Focus → ModeTests.Matched f →
  ∀ (T : ∀ i s, PlaceSystem (f.env i s)) (w : Waist p),
    ∃ H : ClosedPairs f w (canonical f T), H.Detect

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.TailBounds
section

/-!
# Tail estimates for thermal systems

The templates' exponential call estimates imply decay of fees;
we use the fees themselves, not the underlying lattice,
for abstract transport.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PlaceSystem
open CAT
open scoped unitInterval

open Presentation ShiftedLattice Circuit

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]
    [Disk.HasSystem] [Disk.AtHeat W] (T : PlaceSystem W)

abbrev buffered : T.motor.Buffered where
  tail X := CoreState.coreFee (X := Stable (Cell W)) (A := X)
  wTail X := CoreState.wFee
  massTail := CoreState.massFee
  tailNorm_ghz {X} hw {b t b' t'} h h' s := by
    let x := Stable.pure (T.ghz X b t)
    let y := Stable.pure (T.ghz X b' t')
    change s * dist x (clip x y (max s 0)) ≤ 100 * dist x y ^ 2
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      (decay_clip ?_ ?_ _)
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h h'
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h' h
  dist_run_close d _ hs h x :=
    CoreState.dist_run_close d hs h x

lemma exists_rowMaps :
    letI := T.buffered
    ∃ P : Leakage.RowMaps T.motor.cold, P.Tailed (fun x y t => tailNorm x y t) :=
  CoreState.rowMapFee (X := Stable (Cell W))

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PlaceSystem

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Sample
section

/-!
# The single-sample bound for a shear
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear

open Tensor Presentation Circuit GHZ Filter Topology
open scoped Classical

/-- Single-sample estimate. -/
def SampleBound : Prop :=
  ∀ (r : Tune) {v : Tensor.Flat.Profile}, v.Tight → PeriodRelations.Score.Conic v →
  ∀ (p : Places.Sample v r.t) (c : ℂ), ‖c‖ ≤ Real.exp (-r.a*r.k) →
  (r.shearPacket c (Real.exp (-r.s / r.t))).vol ⟨_, p.P, r.side⟩ ≤ 15*r.tail

private lemma packet_vol_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    [Nonempty X] (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) (b : VolumeData) :
    (letI := F; letI := d; (packet net y B).vol b) =
      (letI := F'; letI := d'; (packet net y B).vol b) := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  rfl

private lemma inverse_inst {X : Type} (F F' : Fintype X) (d d' : DecidableEq X)
    (A B C : Matrix X X ℂ)
    (h : letI := F; letI := d; A * B = 1)
    (k : letI := F'; letI := d'; C * A = 1) :
    B = C := by
  obtain rfl : F = F' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  let := F
  let := d
  exact (left_inv_eq_right_inv k h).symm

lemma vol_pulse_pair {X Y : Type}
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y z : ℝ) (b : VolumeData) :
    (Gen.pulse ((Layout.atom y X).prod (Layout.atom z Y))).vol b = 0 := by
  rw [← Gen.pulse_prod, ← Gen.wire_pulse, ← Gen.wire_pulse, Gen.vol_prod,
    Gen.vol_wire, Gen.vol_wire, add_zero]

variable {ι : Type} {W : Env ι}

namespace Lantern

variable (P : Pattern W.thermalScale)

abbrev post : ThermalReg W.thermalScale := (GateSystem.pair (P.block Quart) (P.block Bit))
abbrev n (i : ι) : ℕ := 2 ^ P.bits i

def wave (r : OffDiagonal) (i : ι) (c : ℂ) :
    Matrix (post P i) (post P i) ℂ := r.wave (n P i) c

lemma wave_back (r : OffDiagonal) (g : (GateSystem.Gate (post P) (post P))) (i : ι) (c : ℂ)
    (h : g.mat i = wave P r i c) :
    (invG g).mat i = wave P r i (-c) := by
  rw [MatrixIso.mat_invG]
  have hf := g.forward i
  rw [h] at hf
  have hk : r.wave (n P i) (-c) * r.wave (n P i) c = 1 := by
    rw [OffDiagonal.wave_mul, neg_add_cancel, OffDiagonal.wave_zero]
  exact inverse_inst _ _ _ _ _ _ _ hf hk

def y (u : ℝ) (i : ι) := P.k * u * W.eps i

def shore (u v : ℝ) (i : ι) : Layout ℝ (post P i) :=
  (Layout.atom (y P u i) (P.block Quart i)).prod (.atom (y P v i) (P.block Bit i))

lemma gap (te : W.t = W.eps) {u v : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (i : ι) :
    |y P u i - y P v i| ≤ 4*P.k*W.t i := by
  have := P.pos
  have := W.eps_pos i
  rw [y,y,← sub_mul,← mul_sub,abs_mul,abs_mul,
    abs_of_pos P.pos, abs_of_pos (W.eps_pos i), te, mul_comm P.k]
  gcongr
  exact (abs_sub _ _).trans (by linarith)

lemma good (te : W.t = W.eps) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ i in W.U, Good P.k a (W.t i) (n P i) := by
  apply eventually_good P.one_lt ha W.t_pos (fun _ => Nat.cast_nonneg _) W.t_zero
  rw [te]
  simp only [n, Nat.cast_pow, Nat.cast_ofNat]
  exact P.law

variable [Sound] [HasCellAction] (T : PlaceSystem W)

def beam (u v : ℝ) : Cell W (post P) :=
  (Wiring.pack (T.ghz (P.block Quart) (P.k*u) (P.k*u)) (T.ghz (P.block Bit) (P.k*v) (P.k*v)))

private lemma ghz_pulse {X : ThermalReg W.thermalScale} (hX : X.Warm) (a : ℝ) :
    (T.ghz X a a).Play (fun i => Gen.pulse (.atom (a * W.eps i) (X i))) := by
  simp_rw [← Gen.wire_pulse]
  exact ⟨(Rep.wire W X _ (mildPos W a)).rad, (T.val_wire hX a).symm⟩

variable [HasInterchange]

lemma play (u v : ℝ) :
    (beam P T u v).Play (fun i => Gen.pulse (shore P u v i)) := by
  unfold beam; rw [Cell.pack_eq_tensor]
  exact (ghz_pulse T (P.warm_block Quart) (P.k*u)).prod_pulse
    (ghz_pulse T (P.warm_block Bit) (P.k*v))

lemma bound (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    {c : ℂ} (hc : ‖c‖ ≤ Real.exp (-a*P.k))
    (g : (GateSystem.Gate (post P) (post P))) (hg : ∀ i, g.mat i = wave P r i c)
    (s : ℝ) (hs : 0 ≤ s) :
    ShiftedLattice.call (beam P T u v) (run (X := Cell W) g (beam P T u v)) s ≤
      15 * (span P.k a * Real.exp (-s / (8*span P.k a))) := by
  apply packet_call (play P T u v) (mildPos W (P.k*u))
  obtain ⟨prof,ht,hcon,hp⟩ := T.sampled
  filter_upwards [good P te ha] with i hi
  have hpulse : (Gen.pulse (shore P u v i)).vol (W.bell i) = 0 :=
    vol_pulse_pair (X := P.block Quart i) (Y := P.block Bit i) _ _ _
  rw [hpulse, sub_zero, hg]
  obtain ⟨p,pe⟩ := hp i
  let r' : Tune := {
    toOffDiagonal := r, n := n P i, k := P.k, a := a, t := W.t i, s := s
    y := y P u i, z := y P v i, side := W.side i
    good := hi, strike := hs, gap := gap P te hu hv i
  }
  have hv' : (r'.shearPacket c (Real.exp (-s / W.t i))).vol (W.bell i) ≤ 15*r'.tail := by
    rw [Env.bell, ← pe]
    exact lum r' ht hcon p c hc
  exact le_trans (le_of_eq (packet_vol_inst _ _ _ _ _ _ _ _)) hv'

/-- The thermal two-wire bound, in the cell model. -/
lemma flame (lum : SampleBound) (te : W.t = W.eps)
    (r : OffDiagonal) {u v a : ℝ} (hu : |u| ≤ 2) (hv : |v| ≤ 2) (ha : 0 ≤ a)
    (g : (GateSystem.Gate (post P) (post P))) (hg : ∀ i, g.mat i = wave P r i (Real.exp (-a*P.k))) :
    dist (run (X := Cell W) g (beam P T u v)) (beam P T u v) * arc P.k ≤
      ThermalSystem.peak * Real.exp (-a / ThermalSystem.peak) := by
  apply le_trans _ (span_pay P.one_lt ha)
  apply mul_le_mul_of_nonneg_right _ (arc_pos P.one_lt).le
  have hc : ‖(Real.exp (-a*P.k) : ℂ)‖ ≤ Real.exp (-a*P.k) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact dist_bound _ _ (span_pos P.one_lt a)
    (bound P T lum te r hu hv ha hc g hg)
    (bound P T lum te r hu hv ha (by rw [norm_neg]; exact hc) (invG g)
      (fun i => wave_back P r g i _ (hg i)))

end Lantern

end OAI.NumberTheory.Transcendence.Schanuel.Shear

end
end
