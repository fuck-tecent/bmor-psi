import Conjectures.Goldbach.OaiDec12B19Schanuel.Part010Upgrade
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part036Transfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part038Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part041LatticeMaps
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part045CellGenerator
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part080Interchange
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part092AxialTests

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.EndpointControl
section

/-!
# Unitary control at GHZ endpoints

On the product of
* a positively oriented GHZ (label X),
* a wire at **either** endpoint of its temperature interval (label Y),

we can run, preserving the value in the lattice, any unitary on X,Y
controlled by X. Run the matrix locally at the corresponding port.
The other port's X label is consistent by the control condition.

This module also records unitary invariance at any wire.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Matrix Circuit
open scoped Kronecker Matrix.Norms.L2Operator

/-- Run visibly on a row probe. Group all the data slots into a
working port equal to the row plus some redundant data; matrix only
mixes rows with the same redundancy. -/
private lemma control_matrix {A B P : Type} [Fintype A] [Fintype P] [DecidableEq B]
    (f : A → P) (tag : A → B) (slots : P → A × B)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0) :
    probe f * (G ⊗ₖ (1 : Matrix B B ℂ)).submatrix slots slots = G * probe f := by
  classical
  rw [probe_mul]
  ext i p
  rw [submatrix_apply, submatrix_apply, id_eq, ok]
  obtain ⟨j, t, e⟩ : ∃ j t, slots p = (j, t) := ⟨_, _, rfl⟩
  rw [e, kroneckerMap_apply, Matrix.one_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [probe_apply, ← inj.eq_iff, ok, e]
    by_cases h : tag i = tag j
    · simp [h]
    · simp [hz i j h]
  · intro k _ hk
    rw [probe_apply, ← inj.eq_iff, ok, e]
    simp [hk]
  · simp

private lemma cost_submatrix (t : ℝ) {m n : PortLayout} (slots : m.port → n.port)
    (inj : Function.Injective slots) (hl : m.net.Local n.net slots)
    {K : Matrix n.port n.port ℂ} (h : Cost t n n K 0) :
    Cost t m m (K.submatrix slots slots) 0 := by
  have hp := Cost.probe t inj hl
  simpa only [mul_probe, probe_mul, submatrix_submatrix, Function.id_comp, Function.comp_id, add_zero] using (hp.mul h).mul hp.transpose

private def Free {A : Type} [Fintype A] (t : ℝ) (g : Gen A) (G : Matrix A A ℂ) :=
  ∃ K, Cost t g.portLayout g.portLayout K 0 ∧ g.pp.Action g.pp G K

private lemma control_free {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (t : ℝ) (g : Gen A) (c : ℂ)
    (f : A → g.portLayout.port) (hg : g.mat = c • probe f)
    (b : ℝ) (n : PortLayout) (tag : A → n.port) (slots : g.portLayout.port → A × n.port)
    (inj : Function.Injective slots) (ok : ∀ i, slots (f i) = (i, tag i))
    (hl : g.portLayout.net.Local ((PortLayout.atom b A).prod n).net slots)
    (G : Matrix A A ℂ) (hz : ∀ i j, tag i ≠ tag j → G i j = 0)
    (hu : ‖G‖ ≤ 1) : Free t g G := by
  classical
  have h := (Cost.atom t b hu).kron (Cost.one t n)
  rw [add_zero] at h
  refine ⟨_, cost_submatrix t _ inj hl h, ?_⟩
  intro v x hx
  rw [PP.sol_pp] at hx ⊢
  rw [← hx, mulVec_mulVec, mulVec_mulVec, hg, smul_mul, Matrix.mul_smul,
    control_matrix f tag slots inj ok G hz]

private lemma unitary_bound {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    {G : Matrix A A ℂ} (h : Gᴴ * G = 1) : ‖G‖ ≤ 1 :=
  (CStarRing.norm_of_mem_unitary (U := G) ⟨h, mul_eq_one_comm.mp h⟩).le

section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private lemma curtain_probe (a b d t : ℝ) :
    let p := (Tile.curtain X a d).prod (Tile.wire Y b)
    (p.player t).mat =
      p.factor t • probe (fun (x, y) => ((x,x),y)) := by
  classical
  intro p
  suffices p.gen.mat = probe (fun (x, y) => ((x,x),y)) from congrArg (p.factor t • ·) this
  ext ⟨x, y⟩ ⟨z, v⟩
  change (Tile.curtain X a d).gen.mat x z * (Gen.wire b Y).mat y v = _
  rw [Tile.curtain_mat, Gen.wire_mat, Matrix.one_apply, probe_apply]
  simp only [Prod.mk.injEq]
  by_cases hx : z = (x,x)
  · rw [ite_eq_left hx, one_mul]
    subst z
    by_cases hy : y = v
    · subst v; simp
    · rw [if_neg hy, if_neg (fun he => hy (congrArg Prod.snd he))]
  · rw [ite_eq_right hx, zero_mul, ite_eq_right (fun he => hx (congrArg Prod.fst he).symm)]


private lemma endpoint_free [DecidableEq (X × Y)] (t : ℝ) (c : Config X)
    {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d)
    {G : Matrix (X × Y) (X × Y) ℂ} (hu : Gᴴ * G = 1)
    (hz : ∀ i j : X × Y, i.1 ≠ j.1 → G i j = 0) :
    Free t (((Tile.signed c a d).prod (Tile.wire Y b)).player t) G := by
  rw [Tile.signed, ite_eq_left had]
  rcases h with rfl | rfl
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom d X) Prod.fst
      (fun ((x,z),y) => ((x,y),z)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((x,y),z) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.1 e) (h.2 e), h.1.2⟩
  · refine control_free t _ _ _ (curtain_probe ..) b (.atom a X) Prod.fst
      (fun ((x,z),y) => ((z,y),x)) ?_ (fun _ => rfl) ?_ G hz (unitary_bound hu)
    · exact Function.LeftInverse.injective (g := fun ((z,y),x) => ((x,z),y)) fun _ => rfl
    · exact fun _ _ _ h => ⟨fun e => Prod.ext (h.1.2 e) (h.2 e), h.1.1⟩

end

variable [Sound] {ι : Type}

private lemma fixed {W : Env ι} {X : ThermalReg W.thermalScale}
    {p : Rep W X.bulk X.toFrame} {g : (GateSystem.Gate X X)}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1) (h : p.Lit p g.mat) :
    g.act (W := W) p.lat = p.lat := by
  rw [MatrixIso.act, Lat.rescale_self]
  refine ShiftedLattice.eq_of_le_of_vol (Lat.push_le.mpr h.lat_arrow) ?_
  exact (Lat.vol_push_unitary _ _ _ _ (fun i => mul_eq_one_comm.mp (hu i)) hu).ge

theorem fixed_wire {W : Env ι} {X : ThermalReg W.thermalScale} {g : (GateSystem.Gate X X)}
    (hu : ∀ i, (g.mat i)ᴴ * g.mat i = 1)
    {z : ι → ℝ} (hz : W.Mild (fun i => |z i| / W.eps i)) :
    g.act (Rep.wire W X z hz).lat = (Rep.wire W X z hz).lat := by
  apply fixed hu
  exact Rep.wire_contraction X X (M := g.mat) hz (Pace.fits_of_eq rfl)
    (.of_forall fun i => unitary_bound (A := X i) (G := g.mat i) (hu i))

theorem fixed_endpoint {s : Season ι} {m : Model s} {X Y : ThermalReg s.thermalScale}
    {g : (GateSystem.Gate (m.post ((GateSystem.pair X Y))) (m.post ((GateSystem.pair X Y))))}
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0)
    (c : ∀ i, Config (X i)) {a b d : ℝ} (had : a ≤ d) (h : b = a ∨ b = d) :
    let x := ((Series.signed c a d).prod (Series.wire Y b)).lat m
    g.act x = x := by
  apply fixed hu
  apply Rep.lit_of_cost_zero
  intro j
  exact endpoint_free (m.W.t j) (c (m.ix j))
    (mul_le_mul_of_nonneg_right had (s.eps_pos (m.ix j)).le)
    (h.imp (congrArg (· * s.eps (m.ix j))) (congrArg (· * s.eps (m.ix j))))
    (hu j) (hz j)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Series
section

/-!
# Series and gates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Matrix ShiftedLattice

lemma gen_ext {X : Type} {a b : Gen X} (h : a.portLayout = b.portLayout)
    (k : HEq a.mat b.mat) : a = b :=
  (Gen.mk.injEq ..).mpr ⟨h, k⟩

lemma pp_push {X Y : Type} [Fintype X] (g : Gen X) (M : Matrix Y X ℂ)
    (hs : Surj M) :
    (g.push M hs).pp = g.pp.push M hs := by
  unfold Gen.pp PP.push
  congr 1
  refine gen_ext rfl ?_
  apply heq_of_eq
  apply Matrix.ext
  rintro (e | y) p
  · cases e
  change (M * g.mat) y p = (fromBlocks (_ : Matrix Empty Empty ℂ) 0 0 M *
    (show Matrix (Empty ⊕ X) g.portLayout.port ℂ from g.pp.gen.mat)) (.inr y) p
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [fromBlocks_apply₂₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    fromBlocks_apply₂₂]
  rfl

namespace Tile
variable {X Y : Type} (a : Tile X)

lemma player_eq (h : a.pay = 0) (t : ℝ) : a.player t = a.gen := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  change a.factor t • a.gen.mat = _
  simp [factor, h]

lemma player_push [Fintype X] (M : Matrix Y X ℂ) (hs : Surj M) (t : ℝ) :
    (a.push M hs).player t = (a.player t).push M hs := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  exact (Matrix.mul_smul ..).symm

lemma rows_eq_push [Fintype X] [DecidableEq X] (e : X ≃ Y) (hs : Surj (e.pmat ℂ)) :
    a.rows e.symm = a.push (e.pmat ℂ) hs := by
  unfold rows push
  congr 1
  refine gen_ext rfl ?_
  exact heq_of_eq (e.pmat_mul _).symm

end Tile

variable {ι : Type} {s : Season ι} (m : Model s)

namespace Series
variable {X Y : ThermalReg s.thermalScale} (p : Series s X)

abbrev broadcast (p : Series s X) (m : Model s) (j : m.κ) : Gen ((m.post X) j) :=
  (p.tile (m.ix j)).player (m.W.t j)

lemma rep_pp (j) : (p.rep m).pp j = (p.broadcast m j).pp := rfl

lemma rep_wire (a : ℝ) :
    ((wire X a).rep m) = Rep.wire m.W (m.post X) _ (mildPos m.W a) := by
  apply Rep.ext; intro j
  rw [rep_pp, Rep.wire_pp, m.eps, broadcast, Tile.player_eq _ rfl]


lemma lat_wire (a : ℝ) :
    (wire X a).lat m = (Rep.wire m.W (m.post X) _ (mildPos m.W a)).lat := by
  rw [lat, rep_wire]

lemma lat_wire_zero : (wire X 0).lat m = origin m.W (m.post X) := by
  rw [lat_wire]
  change _ = (Rep.origin _ _).lat
  congr 1
  apply Rep.ext; intro j
  rw [Rep.wire_pp, zero_mul]


lemma small_wire (a : ℝ) : ((wire X a).lat m).Small := by
  rw [lat_wire]
  exact (Rep.small_wire ..).lat

variable [Sound]

lemma lat_gate (q : Series s Y) (d : (GateSystem.Gate (m.post X) (m.post Y)))
    (h : ∀ j, q.tile (m.ix j) = (p.tile (m.ix j)).push (d.mat j) (d.surj j)) :
    q.lat m = d.act (p.lat m) := by
  rw [MatrixIso.act, lat, lat, ← Rep.rescale_lat, ← Rep.push_lat]
  congr 1
  apply Rep.ext; intro j
  rw [rep_pp, Rep.push_pp, Rep.rescale_pp, rep_pp,
    broadcast, broadcast, h, Tile.player_push, pp_push]

lemma lat_relabel (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).lat m =
      (MatrixIso.perm (fun j => e (m.ix j)) : (GateSystem.Gate (m.post X) (m.post Y))).act (p.lat m) :=
  lat_gate m p _ _ fun _ => Tile.rows_eq_push ..

lemma lat_wing (c : ∀ i, Config (X i)) :
    (p.wing c).lat m =
      (GHZ.wing (m.post X) (fun j => c (m.ix j))).act (p.lat m) :=
  lat_gate m p _ _ fun _ => rfl

end Series

section
variable [Sound] {W : Env ι} {A B : ThermalReg W.thermalScale}

lemma call_bulk {X : Frame ι} {d e : Bulk ι}
    (x x' : Lat W d X) (h : d = e) :
    call (x.rescale (Pace.fits_of_eq h)) (x'.rescale (Pace.fits_of_eq h)) = call x x' := by
  subst e; rw [Lat.rescale_self, Lat.rescale_self]

lemma call_gate_le (d : (GateSystem.Gate A B)) (x x' : Floor W A) :
    call (d.act x) (d.act x') ≤ call x x' := by
  intro r
  rw [← call_bulk x x' d.bulk_eq]
  exact Lat.call_push ..

lemma gate_inverse (d : (GateSystem.Gate A B)) (x : Floor W A) :
    (invG d).act (d.act x) = x := by
  rw [MatrixIso.act, MatrixIso.act, Lat.rescale_push, Lat.rescale_rescale,
    Lat.rescale_self, Lat.push_push]
  exact (Lat.push_congr x (.of_forall fun i => d.backward i)).trans x.push_one

lemma call_gate (d : (GateSystem.Gate A B)) (x x' : Floor W A) :
    call (d.act x) (d.act x') = call x x' :=
  le_antisymm (call_gate_le d x x') (by
    have h := call_gate_le (invG d) (d.act x) (d.act x')
    rwa [gate_inverse, gate_inverse] at h)

lemma same_gate [HasCellAction] {x : Floor W A} (h : Same (origin W A) x) (d : (GateSystem.Gate A B)) :
    Same (origin W B) (d.act x) := by
  have h₀ := (run d (cellO W A)).same
  rw [Cell.run_val, val_cellO] at h₀
  apply h₀.trans
  simpa only [Same, Thin, call_gate] using h

end

namespace Tile
open scoped Kronecker
variable {X X' Y Y' : Type}

lemma player_prod (a : Tile X) (b : Tile Y) (t : ℝ) :
    (a.prod b).player t = (a.player t).prod (b.player t) := by
  refine gen_ext rfl ?_
  apply heq_of_eq
  change (a.prod b).factor t • (a.gen.mat ⊗ₖ b.gen.mat) =
    (a.factor t • a.gen.mat) ⊗ₖ (b.factor t • b.gen.mat)
  rw [smul_kronecker, kronecker_smul, smul_smul]
  have h : (a.prod b).factor t = a.factor t * b.factor t := by
    simp only [factor, prod, add_div, Real.exp_add, Complex.ofReal_mul]
  rw [h]

lemma push_one [Fintype X] [DecidableEq X] (a : Tile X) : a.push 1 Surj.one = a := by
  cases a
  unfold push
  congr 1
  exact gen_ext rfl (heq_of_eq (Matrix.one_mul ..))

lemma prod_push [Fintype X] [Fintype Y] (a : Tile X) (b : Tile Y)
    (m : Matrix X' X ℂ) (n : Matrix Y' Y ℂ) hm hn h :
    (a.push m hm).prod (b.push n hn) = (a.prod b).push (m ⊗ₖ n) h := by
  unfold prod push
  congr 1
  exact gen_ext rfl (heq_of_eq (Matrix.mul_kronecker_mul ..))

end Tile

namespace Series
variable {X Y : ThermalReg s.thermalScale} (p : Series s X) (q : Series s Y)

lemma broadcast_prod (j) :
    (p.prod q).broadcast m j = (p.broadcast m j).prod (q.broadcast m j) :=
  Tile.player_prod ..

lemma relabel_prod {X' Y' : ThermalReg s.thermalScale} (e : ∀ i, X i ≃ X' i) (f : ∀ i, Y i ≃ Y' i) :
    ((p.prod q).relabel (fun i => (e i).prodCongr (f i))) =
      (p.relabel e).prod (q.relabel f) := rfl

variable [Sound]

lemma lat_prod_wing (c : ∀ i, Config (Y i)) :
    (p.prod (q.wing c)).lat m =
      ((GateSystem.par ((idG : (GateSystem.Gate (m.post X) (m.post X)))) (GHZ.wing (m.post Y) (fun j => c (m.ix j))))).act
      ((p.prod q).lat m) := by
  apply lat_gate
  intro j
  exact (congrArg (fun t => Tile.prod t _) (Tile.push_one _).symm).trans (Tile.prod_push ..)

lemma lat_wing_prod (c : ∀ i, Config (X i)) :
    ((p.wing c).prod q).lat m =
      ((GateSystem.par (GHZ.wing (m.post X) (fun j => c (m.ix j))) ((idG : (GateSystem.Gate (m.post Y) (m.post Y)))))).act
      ((p.prod q).lat m) := by
  apply lat_gate
  intro j
  exact (congrArg (Tile.prod _) (Tile.push_one _).symm).trans (Tile.prod_push ..)

lemma relabel_lat_congr {p p' : Series s X} (h : p.lat m = p'.lat m) (e : ∀ i, X i ≃ Y i) :
    (p.relabel e).lat m = (p'.relabel e).lat m := by
  rw [lat_relabel, lat_relabel, h]

lemma wing_lat_congr {p p' : Series s X} (h : p.lat m = p'.lat m) (c : ∀ i, Config (X i)) :
    (p.wing c).lat m = (p'.wing c).lat m := by
  rw [lat_wing, lat_wing, h]

lemma lat_wing_wing (c : ∀ i, Config (X i)) :
    ((p.wing c).wing c).lat m = p.lat m := by
  rw [lat_wing, lat_wing]
  exact gate_inverse _ _

lemma call_relabel (p' : Series s X) (e : ∀ i, X i ≃ Y i) :
    call ((p.relabel e).lat m) ((p'.relabel e).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_relabel, lat_relabel, call_gate]

lemma call_wing (p' : Series s X) (c : ∀ i, Config (X i)) :
    call ((p.wing c).lat m) ((p'.wing c).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_wing, lat_wing, call_gate]

end Series

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Ridges
section

/-!
# Reading the GHZ system off a ridge

In a model over any season, the GHZ points of a ridge as balanced cells.
Triangle interpolation-upgrade of endpoint controls; crossing formula;
translation-invariant call estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

open Presentation Circuit ShiftedLattice Figure
open scoped unitInterval Matrix

variable [Sound] [Frames] [HasCellAction] {ι : Type} {s : Season ι}
variable {m : Model s} (r : Ridge m) {X Y : ThermalReg s.thermalScale}

def xyz (hX : X.Warm) (i : ι) : Config (X i) :=
  (hX.dyadic.nonempty_config i).some

open Classical in
/-- GHZ cells with an arbitrary choice of bit coordinates; default
at non-warm registers. -/
def shape (r : Ridge m) (X : ThermalReg s.thermalScale) (a b : ℝ) : Cell m.W (m.post X) :=
  if hX : X.Warm then (r.signed_core hX (xyz hX) a b).choose else cellO _ _

lemma balanced (X : ThermalReg s.thermalScale) (a b : ℝ) : Balanced (cellO _ _) (shape r X a b) := by
  unfold shape
  split
  · rename_i hX
    exact (r.signed_core hX (xyz hX) a b).choose_spec.2
  · exact .refl _

lemma pt_shape (hX : X.Warm) (a b : ℝ) :
    (signed hX (xyz hX) a b).pt m = (shape r X a b).point := by
  rw [shape, dite_eq_left hX]
  exact (r.signed_core hX (xyz hX) a b).choose_spec.1

lemma dist_shape_sq (hX : X.Warm) (a b a' b' : ℝ) :
    dist (shape r X a b) (shape r X a' b') ^ 2 =
      X.rate / 2 * ((a - a') ^ 2 + (b - b') ^ 2) := by
  rw [← Cell.dist_point, ← pt_shape r hX, ← pt_shape r hX, r.dist_signed_sq]

lemma chord_shape (hX : X.Warm) (a b a' b' : ℝ) (p : I) :
    CAT.chord (shape r X a b) (shape r X a' b') p =
      shape r X (ray a a' p) (ray b b' p) := by
  apply Cell.point_injective
  simp only [Cell.point_chord, ← pt_shape r hX, r.chord_signed]

variable [Basic m]

lemma pt_shape_le (hX : X.Warm) (c : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    (signed hX c a b).pt m = (shape r X a b).point :=
  (Basic.pt_signed_le hX _ _ h).trans (pt_shape ..)

lemma pt_shape_wire (hX : X.Warm) (a : ℝ) :
    (Figure.wire hX a).pt m = (shape r X a a).point :=
  (Basic.pt_signed_diag hX _ _).symm.trans (pt_shape ..)

lemma shape_zero (X : ThermalReg s.thermalScale) : shape r X 0 0 = cellO _ _ := by
  by_cases hX : X.Warm
  · exact Cell.point_injective ((pt_shape_wire r hX _).symm.trans (Basic.pt_wire_zero hX))
  · rw [shape, dite_eq_right hX]

lemma pack_shape (hX : X.Warm) (hY : Y.Warm) {a b : ℝ} (h : a ≤ b) :
    (Wiring.pack (shape r X a b) (shape r Y a b)) = shape r ((GateSystem.pair X Y)) a b := by
  apply Cell.point_injective
  rw [← Basic.pt_cell_prod (pt_shape r hX a b) (pt_shape r hY a b),
    Basic.pt_prod_signed]
  exact pt_shape_le r (hX.pair hY) _ h

abbrev perm (m : Model s) (e : ∀ i, X i ≃ Y i) : (GateSystem.Gate (m.post X) (m.post Y)) :=
  MatrixIso.perm (fun j => e (m.ix j))

lemma run_shape (e : ∀ i, X i ≃ Y i) (hX : X.Warm) {a b : ℝ} (h : a ≤ b) :
    run (perm m e) (shape r X a b) = shape r Y a b := by
  apply Cell.point_injective
  exact (Basic.pt_cell_relabel (pt_shape r hX a b) e).symm.trans
    ((Basic.pt_relabel_signed hX (hX.equiv e) _ _ e h).trans (pt_shape ..))

omit [Basic m] in
private lemma call_base (hX : X.Warm) (a b u v z : ℝ) :
    call (shape r X a b) (shape r X u v) z ≤
      call (shape r X 0 0) (shape r X (u-a) (v-b)) z := by
  let p : I := ⟨1/2, by constructor <;> norm_num⟩
  have h := call_chord_le (shape r X (2*a) (2*b)) (shape r X 0 0)
    (shape r X (2*a) (2*b)) (shape r X (2*(u-a)) (2*(v-b))) 0 (2*z) p
  rw [← call_to_chord] at h
  simp only [chord_shape r hX, ray, p, mul_zero, call_zero, gap_self, zero_add] at h
  ring_nf at h ⊢
  exact h

lemma shape_decay (hX : X.Warm) (a b u v : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    call (shape r X a b) (shape r X u v) z ≤
      let d := dist (shape r X a b) (shape r X u v)
      2 * d * Real.exp (-z / d) := by
  apply (call_base r hX ..).trans
  rw [← Cell.call_point, shape_zero, point_cellO, ← pt_shape r hX, dist_comm,
    ← Real.sqrt_sq dist_nonneg, dist_shape_sq r hX]
  exact Basic.call_signed_decay hX _ _ _ hz

omit [Sound] [Frames] [HasCellAction] in
private lemma ray_self (x : ℝ) (p : I) : ray x x p = x := by unfold ray; ring

lemma shear_chord (hX : X.Warm) (c : ∀ i, Config (X i))
    {a b : ℝ} (h : a ≤ b) (p : I) (hp : (p:ℝ) ≤ 1/2) :
    CAT.chord ((Wiring.pack (shape r X a a) (shape r X b b)))
      (run (shear (m.post X) (fun j => c (m.ix j))) ((Wiring.pack (shape r X a a) (shape r X b b)))) p =
    (Wiring.pack (shape r X a (a + p * (b-a)))
      (run (GHZ.wing (m.post X) (fun j => c (m.ix j))) (shape r X (b - p * (b-a)) b))) := by
  have w : (west hX c a b a b).pt m = ((Wiring.pack (shape r X a a) (shape r X b b))).point :=
    Basic.pt_cell_prod (pt_shape_le _ _ _ le_rfl) (pt_shape_le _ _ _ le_rfl)
  have start : (chart hX c a b a b).pt m = ((Wiring.pack (shape r X a a) (shape r X b b))).point := by
    rw [chart, ite_eq_left h]
    exact w
  have finish : (chart hX c a b b a).pt m = (east hX c a b b a).pt m := by
    unfold chart
    split
    · rename_i h'
      obtain rfl := h.antisymm h'
      exact r.tie _ _ h _
    · rfl
  have rel := Basic.pt_cell_relabel (Y := (GateSystem.pair X X)) w (fun i => (c i).shear)
  have finish' : (chart hX c a b b a).pt m =
      (run (shear (m.post X) (fun j => c (m.ix j))) ((Wiring.pack (shape r X a a) (shape r X b b)))).point :=
    finish.trans rel
  apply Cell.point_injective
  rw [Cell.point_chord, ← start, ← finish', r.chord_chart _ _ h h]
  have hu : 0 ≤ p * (b-a) := mul_nonneg p.prop.1 (sub_nonneg.mpr h)
  have hv : a + p * (b-a) ≤ b - p * (b-a) := by
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]
  rw [ray_self, ray_self,
    show ray a b p = a + p * (b-a) by unfold ray; ring,
    show ray b a p = b - p * (b-a) by unfold ray; ring,
    chart, ite_eq_left hv]
  apply Basic.pt_cell_prod (pt_shape_le _ _ _ (le_add_of_nonneg_right hu))
  rw [← Basic.pt_wing_signed]
  exact Basic.pt_cell_wing (pt_shape_le _ _ _ (sub_le_self _ hu)) _

omit [Sound] [Frames] [HasCellAction] in
private lemma exists_ray {a b c : ℝ} (h : a ≤ b) (k : b ≤ c) :
    ∃ p, ray a c p = b := by
  have : b ∈ Set.Icc a c := ⟨h, k⟩
  rw [← segment_eq_Icc (h.trans k), segment_eq_image] at this
  obtain ⟨p, hp, e⟩ := this
  exact ⟨⟨p, hp⟩, e⟩

variable {g : (GateSystem.Gate (((GateSystem.pair (m.post X) (m.post Y)))) (((GateSystem.pair (m.post X) (m.post Y)))))}

omit [Basic m] in
private lemma interpolate (x : Cell m.W (m.post X)) (hY : Y.Warm)
    {a b a' b' : ℝ} (p : I)
    (h : run g ((Wiring.pack x (shape r Y a b))) = (Wiring.pack x (shape r Y a b)))
    (h' : run g ((Wiring.pack x (shape r Y a' b'))) = (Wiring.pack x (shape r Y a' b'))) :
    run g ((Wiring.pack x (shape r Y (ray a a' p) (ray b b' p)))) =
      (Wiring.pack x (shape r Y (ray a a' p) (ray b b' p))) := by
  rw [← chord_shape r hY, pack_chord_left, (isometry_run g).map_chord, h, h']

lemma unit_ctrl (ok : m.OK) (hX : X.Warm) (hY : Y.Warm)
    {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hu : ∀ j, (g.mat j)ᴴ * g.mat j = 1)
    (hz : ∀ j (p q : X (m.ix j) × Y (m.ix j)), p.1 ≠ q.1 → g.mat j p q = 0) :
    run g ((Wiring.pack (shape r X a c) (shape r Y b b))) = (Wiring.pack (shape r X a c) (shape r Y b b)) := by
  have edge {u} (h : u = a ∨ u = c) :
      run g ((Wiring.pack (shape r X a c) (shape r Y u u))) = (Wiring.pack (shape r X a c) (shape r Y u u)) := by
    apply Cell.ext
    rw [Cell.run_val, Cell.val, ← Basic.pt_cell_prod (pt_shape r hX a c) (pt_shape_wire r hY u),
      Figure.val_pt _ _ ok]
    exact fixed_endpoint (Y := Y) (m := m) (g := g) hu hz (xyz hX) (ha.trans hb) h
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  exact interpolate r _ hY p (edge (.inl rfl)) (edge (.inr rfl))

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_unitary (m : Model s) (e : ∀ i, X i ≃ X i) (j) :
    ((perm m e).mat j)ᴴ * (perm m e).mat j = 1 := by
  simp

omit [Sound] [Frames] [HasCellAction] [Basic m] in
lemma perm_control (m : Model s) (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (j) (p q : X (m.ix j) × Y (m.ix j)) (ne : p.1 ≠ q.1) :
    (perm m (X := (GateSystem.pair X Y)) (Y := (GateSystem.pair X Y)) e).mat j p q = 0 := by
  rw [perm, MatrixIso.mat_perm, Equiv.pmat_apply', ite_eq_right]
  rintro rfl
  exact ne (he _ _)

lemma ghz_ctrl (ok : m.OK)
    (e : ∀ i, X i × Y i ≃ X i × Y i)
    (he : ∀ i p, (e i p).1 = p.1) (hX : X.Warm) (hY : Y.Warm)
    {a b c d : ℝ} (ha : a ≤ b) (hb : b ≤ c) (hc : c ≤ d) :
    run (perm m (X := (GateSystem.pair X Y)) (Y := (GateSystem.pair X Y)) e) ((Wiring.pack (shape r X a d) (shape r Y b c))) =
      (Wiring.pack (shape r X a d) (shape r Y b c)) := by
  let g : (GateSystem.Gate (((GateSystem.pair (m.post X) (m.post Y)))) (((GateSystem.pair (m.post X) (m.post Y))))) := perm m (X := (GateSystem.pair X Y)) (Y := (GateSystem.pair X Y)) e
  let P x y := run g ((Wiring.pack (shape r X a d) (shape r Y x y))) = (Wiring.pack (shape r X a d) (shape r Y x y))
  have ac := ha.trans hb
  have ad := ac.trans hc
  have diag {x} (hx : a ≤ x) (hd : x ≤ d) : P x x :=
    unit_ctrl r ok hX hY hx hd (perm_unitary m (X := (GateSystem.pair X Y)) e) (perm_control m e he)
  have corner : P a d := by
    unfold P
    rw [pack_shape r hX hY ad]
    exact run_shape (Y := (GateSystem.pair X Y)) r e (hX.pair hY) ad
  have edge : P a c := by
    obtain ⟨p, rfl⟩ := exists_ray ac hc
    simpa only [ray_self] using interpolate r _ hY p (diag le_rfl ad) corner
  obtain ⟨p, rfl⟩ := exists_ray ha hb
  simpa only [ray_self] using interpolate r _ hY p edge (diag ac hc)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.Width

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Pairs
section

/-!
# Series pair arithmetic
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open ShiftedLattice

variable {ι : Type} {s : Season ι} (m : Model s)

namespace Series
variable {X Y Z : ThermalReg s.thermalScale} (p p' : Series s X) (q q' : Series s Y)
  (r : Series s Z)

variable [Sound]

lemma lat_prod :
    (p.prod q).lat m = ((p.rep m).prodR (q.rep m)).lat := by
  symm
  refine Rep.eq_track (fun j => ?_)
  change ((p.broadcast m j).pp.prod (q.broadcast m j).pp).Track
    ((p.prod q).broadcast m j).pp _
  rw [broadcast_prod]
  exact PP.track_gens ..

lemma lat_swap :
    ((p.prod q).relabel (fun _ => .prodComm ..)).lat m = (q.prod p).lat m := by
  rw [lat_relabel, lat_prod, lat_prod, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_swap ..) _

lemma lat_unit_right (a : ℝ) :
    ((p.prod (wire unitR a)).relabel (fun _ => .prodPUnit ..)).lat m = p.lat m := by
  rw [lat_relabel, lat_prod, MatrixIso.act, ← Rep.rescale_lat, rep_wire, lat]
  exact Rep.push_track (fun _ => PP.track_unit_right ..) _

variable [HasInterchange]

lemma lat_assoc :
    (((p.prod q).prod r).relabel (fun _ => .prodAssoc ..)).lat m =
    (p.prod (q.prod r)).lat m := by
  have l : ((p.prod q).prod r).lat m =
      (((p.rep m).prodR (q.rep m)).prodR (r.rep m)).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_right ..) (Rep.accurate_gen_right ..)
      (lat_prod m p q) rfl
  have k : (p.prod (q.prod r)).lat m =
      ((p.rep m).prodR ((q.rep m).prodR (r.rep m))).lat := by
    rw [lat_prod]
    exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..)
      rfl (lat_prod m q r)
  rw [lat_relabel, l, k, MatrixIso.act, ← Rep.rescale_lat]
  exact Rep.push_track (fun _ => PP.track_assoc ..) _

lemma call_prod_left :
    call ((p.prod q).lat m) ((p.prod q').lat m) = call (q.lat m) (q'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_left ..

lemma call_prod_right :
    call ((p.prod q).lat m) ((p'.prod q).lat m) = call (p.lat m) (p'.lat m) := by
  rw [lat_prod, lat_prod]
  exact Rep.call_prodR_gen_right ..

lemma same_prod_right :
    Same ((p.prod q).lat m) ((p'.prod q).lat m) ↔ Same (p.lat m) (p'.lat m) := by
  unfold Same Thin
  rw [call_prod_right, call_prod_right]

variable {m p p' q q'}

lemma prod_lat_congr (h : p.lat m = p'.lat m) (k : q.lat m = q'.lat m) :
    (p.prod q).lat m = (p'.prod q').lat m := by
  rw [lat_prod, lat_prod]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (Rep.accurate_gen_left ..) h k

lemma same_prod (h : Same (origin m.W (m.post X)) (p.lat m))
    (k : Same (origin m.W (m.post Y)) (q.lat m)) :
    Same (origin m.W (m.post ((GateSystem.pair X Y)))) ((p.prod q).lat m) := by
  rw [lat_prod]
  change Same (origin _ ((m.post X).toReg.prod (m.post Y).toReg)) _
  rw [← Rep.prodR_origin]
  exact Rep.same_prodR ((Rep.small_origin ..).accurate (Rep.small_origin ..)) (Rep.accurate_gen_left ..) h k

lemma lat_cell_prod [HasCellAction] {x : Cell m.W (m.post X)} {y : Cell m.W (m.post Y)}
    (hx : p.lat m = x.val) (hy : q.lat m = y.val) :
    (p.prod q).lat m = ((Wiring.pack x y)).val := by
  obtain ⟨p', hp, ex⟩ := x.small
  obtain ⟨q', hq, ey⟩ := y.small
  rw [lat_prod, Cell.pack_val _ _ hp hq ex.symm ey.symm, ← Rep.rescale_lat]
  exact Rep.prodR_congr (Rep.accurate_gen_left ..) (hp.accurate hq)
    (hx.trans ex.symm) (hy.trans ey.symm)

end Series

/-! ## Changing taps at finite level -/

open Matrix

/-- Send a generator to the network for a second, implementing
the first as right-multiple of the second. -/
def Routes {X : Type} (t c : ℝ) (g h : Gen X) : Prop :=
  ∃ E : Matrix h.portLayout.port g.portLayout.port ℂ,
    Cost t g.portLayout h.portLayout E c ∧ h.mat * E = g.mat

namespace Tile
variable {X Y : Type}

/-- Two-way zero-cost conversion. -/
def Echo (p q : Tile X) : Prop :=
  p.pay = q.pay ∧ ∀ t, Routes t 0 p.gen q.gen ∧ Routes t 0 q.gen p.gen

lemma play_routes {p q : Tile X} {t c : ℝ} (hp : p.pay = q.pay)
    (h : Routes t c p.gen q.gen) : Routes t c (p.player t) (q.player t) := by
  obtain ⟨e, he, hx⟩ := h
  refine ⟨e, he, ?_⟩
  change (q.factor t • q.gen.mat) * e = p.factor t • p.gen.mat
  rw [Matrix.smul_mul, hx, factor, factor, hp]

lemma Echo.symm {p q : Tile X} (h : p.Echo q) : q.Echo p :=
  ⟨h.1.symm, fun t => (h.2 t).symm⟩

lemma echo_iso (p q : Tile X)
    (e : p.gen.portLayout.port ≃ q.gen.portLayout.port)
    (hl : p.gen.portLayout.net.Local q.gen.portLayout.net e)
    (hp : p.pay = q.pay)
    (hm : ∀ x i, q.gen.mat x (e i) = p.gen.mat x i) :
    p.Echo q := by
  classical
  refine ⟨hp, fun t => ?_⟩
  have hc := Cost.probe t e.injective hl
  constructor
  · exact ⟨_, hc.transpose, (mul_probe ..).trans (Matrix.ext hm)⟩
  · refine ⟨_, hc, ?_⟩
    apply Matrix.ext
    intro x j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [Matrix.mul_apply, probe_apply, hm]

lemma Echo.wing [Fintype X] {p q : Tile X} (h : p.Echo q) (c : Config X) :
    (p.wing c).Echo (q.wing c) := by
  have step {p q : Tile X} {t : ℝ} (hr : Routes t 0 p.gen q.gen) :
      Routes t 0 (p.wing c).gen (q.wing c).gen := by
    obtain ⟨e, he, hx⟩ := hr
    refine ⟨e, he, ?_⟩
    change (c.walsh * q.gen.mat) * e = c.walsh * p.gen.mat
    rw [Matrix.mul_assoc, hx]
  exact ⟨h.1, fun t => (h.2 t).imp step step⟩

variable [Fintype X] [Nonempty X]

lemma echo_diag (c : Config X) (a : ℝ) : (signed c a a).Echo (wire X a) := by
  rw [signed, ite_eq_left le_rfl]
  classical
  refine ⟨by simp [curtain, wire], fun t => ?_⟩
  have hc := Cost.probe t (m := (wire X a).gen.portLayout) (n := (curtain X a a).gen.portLayout)
    (f := fun x => (x,x)) (fun _ _ h => congrArg Prod.fst h) (fun _ _ _ h => ⟨h,h⟩)
  change Routes t 0 _ (Gen.wire a X) ∧ Routes t 0 (Gen.wire a X) _
  constructor
  · refine ⟨_, hc, ?_⟩
    rw [Gen.wire_mat, Matrix.one_mul]
    exact Matrix.ext fun x p => by
      rw [probe_apply, curtain_mat]; split_ifs with h k k
      · rfl
      · exact (k h.symm).elim
      · exact (h k.symm).elim
      · rfl
  · refine ⟨_, hc.transpose, ?_⟩
    rw [mul_probe, Gen.wire_mat]
    apply Matrix.ext
    intro x y
    simp [curtain_mat, Matrix.one_apply, eq_comm]

lemma echo_wing_wire (c : Config X) (a : ℝ) : ((wire X a).wing c).Echo (wire X a) := by
  classical
  refine ⟨rfl, fun t => ?_⟩
  have hc := Cost.atom t a (c.walsh_norm_le)
  constructor
  · refine ⟨_, hc, ?_⟩
    exact (Matrix.one_mul c.walsh).trans (Matrix.mul_one c.walsh).symm
  · refine ⟨_, hc, ?_⟩
    exact (congrArg (· * c.walsh) (Matrix.mul_one c.walsh)).trans c.walsh_mul

variable [Fintype Y] [Nonempty Y]

lemma echo_curtain_rows (e : X ≃ Y) (a b : ℝ) :
    ((curtain X a b).rows e.symm).Echo (curtain Y a b) := by
  classical
  refine echo_iso _ _ (e.prodCongr e)
    (fun _ _ _ h => ⟨fun k => congrArg e (h.1 k), fun k => congrArg e (h.2 k)⟩) ?_ ?_
  · simp only [rows, curtain, Fintype.card_congr e]
  · intro y p
    obtain ⟨x, rfl⟩ := e.surjective y
    change _ = (curtain X a b).gen.mat (e.symm (e x)) p
    rw [e.symm_apply_apply, curtain_mat, curtain_mat]
    change (if (e.prodCongr e) p = (e.prodCongr e) (x,x) then _ else _) = _
    simp only [EmbeddingLike.apply_eq_iff_eq]

omit [Nonempty X] [Nonempty Y] in
lemma rows_wing (p : Tile X) (c : Config X) (d : Config Y) (e : X ≃ Y)
    (he : ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    (p.wing c).rows e.symm = (p.rows e.symm).wing d := by
  unfold wing rows push
  congr 1
  refine gen_ext rfl ?_
  apply heq_of_eq
  apply Matrix.ext
  intro y i
  change (c.walsh * p.gen.mat) (e.symm y) i =
    (d.walsh * p.gen.mat.submatrix e.symm id) y i
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e (fun z : Y => d.walsh y z * _)]
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [he]

lemma echo_signed_rows (c : Config X) (d : Config Y) (e : X ≃ Y)
    (a b : ℝ) (he : b < a → ∀ x y, d.walsh (e x) (e y) = c.walsh x y) :
    ((signed c a b).rows e.symm).Echo (signed d a b) := by
  unfold signed
  split
  · exact echo_curtain_rows ..
  · next h =>
      rw [rows_wing _ c d e (he (not_le.mp h))]
      exact (echo_curtain_rows ..).wing _

lemma echo_prod_curtain (a b : ℝ) :
    ((curtain X a b).prod (curtain Y a b)).Echo (curtain (X × Y) a b) := by
  classical
  refine echo_iso _ _ (.prodProdProdComm X X Y Y)
    (fun _ _ _ h => ⟨fun k => Prod.ext (h.1.1 k) (h.2.1 k),
      fun k => Prod.ext (h.1.2 k) (h.2.2 k)⟩) ?_ ?_
  · simp only [prod, curtain, Fintype.card_prod, Nat.cast_mul,
      Real.log_mul (by positivity : (Fintype.card X : ℝ) ≠ 0)
        (by positivity : (Fintype.card Y : ℝ) ≠ 0)]
    ring
  · rintro ⟨x,y⟩ ⟨⟨u,w⟩,v,z⟩
    change X at u w; change Y at v z
    change (curtain (X × Y) a b).gen.mat _ ((u,v),(w,z)) =
      (curtain X a b).gen.mat x _ * (curtain Y a b).gen.mat y _
    simp [curtain_mat]
    split_ifs <;> grind

omit [Nonempty X] [Nonempty Y] in
lemma wing_prod (p : Tile X) (q : Tile Y) (c : Config X) (d : Config Y) :
    (p.prod q).wing (c.prod d) = (p.wing c).prod (q.wing d) := by
  unfold wing
  generalize_proofs h
  revert h
  rw [Config.walsh_prod]
  intro h
  exact (prod_push ..).symm

lemma echo_prod_signed (c : Config X) (d : Config Y) (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).Echo (signed (c.prod d) a b) := by
  unfold signed
  split
  · exact echo_prod_curtain ..
  · rw [← wing_prod]
    exact (echo_prod_curtain ..).wing _

end Tile

lemma routes_lit {W : Env ι} {X : Reg ι} {g h : ∀ i, Gen (X i)}
    {dg rg dh rh} {c : ι → ℝ} (hc : W.Mild (fun i => c i / W.eps i))
    (hr : ∀ᶠ i in W.U, Routes (W.t i) (c i) (g i) (h i)) :
    (Rep.ofGen (d := X.bulk) (W := W) X g dg rg).Lit (Rep.ofGen X h dh rh) 1 := by
  refine ⟨c, hc, hr.mono fun i hi => ?_⟩
  obtain ⟨e, he, hx⟩ := hi
  refine ⟨e, he, ?_⟩
  change (g i).pp.Action (h i).pp 1 e
  intro v x hv
  rw [PP.sol_pp, Matrix.one_mulVec, Matrix.mulVec_mulVec, hx]
  exact (PP.sol_pp ..).mp hv

namespace Series
variable [Sound] {X Y : ThermalReg s.thermalScale}

lemma lat_le_of_routes {p q : Series s X}
    {c : m.κ → ℝ} (hc : m.W.Mild (fun j => c j / m.W.eps j))
    (h : ∀ᶠ j in m.W.U, Routes (m.W.t j) (c j) (p.broadcast m j) (q.broadcast m j)) :
    p.lat m ≤ q.lat m :=
  (routes_lit hc h).lat_le

lemma lat_echo {p q : Series s X}
    (h : ∀ i, (p.tile i).Echo (q.tile i)) : p.lat m = q.lat m := by
  have step {p q : Series s X} (h : ∀ i, (p.tile i).Echo (q.tile i)) :
      p.lat m ≤ q.lat m := by
    refine lat_le_of_routes m (c := fun _ => 0) ?_ (.of_forall fun j => ?_)
    · simpa using m.W.mild_const 0
    exact Tile.play_routes (h _).1 ((h _).2 _).1
  exact le_antisymm (step h) (step fun i => (h i).symm)

variable (c : ∀ i, Config (X i)) (d : ∀ i, Config (Y i))

lemma lat_diag (a : ℝ) : (signed c a a).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_diag ..

lemma lat_prod_signed (a b : ℝ) :
    ((signed c a b).prod (signed d a b)).lat m =
    (signed (fun i => (c i).prod (d i)) a b).lat m :=
  lat_echo m fun _ => Tile.echo_prod_signed ..

lemma lat_wing_wire (a : ℝ) : ((wire X a).wing c).lat m = (wire X a).lat m :=
  lat_echo m fun _ => Tile.echo_wing_wire ..

omit [Sound] in
lemma signed_tile_le {a b : ℝ} (h : a ≤ b) (i) :
    (signed c a b).tile i = Tile.curtain (X i) (a * s.eps i) (b * s.eps i) :=
  ite_eq_left (mul_le_mul_of_nonneg_right h (s.eps_pos i).le)

omit [Sound] in
lemma signed_le (c' : ∀ i, Config (X i)) {a b : ℝ} (h : a ≤ b) :
    signed c a b = signed c' a b :=
  ext' fun i => (signed_tile_le c h i).trans (signed_tile_le c' h i).symm

omit [Sound] in
lemma wing_signed {a b : ℝ} (h : a < b) : (signed c a b).wing c = signed c b a := by
  refine ext' fun i => ?_
  change ((signed c a b).tile i).wing _ = _
  rw [signed_tile_le c h.le]
  symm
  exact ite_eq_right (mul_lt_mul_of_pos_right h (s.eps_pos i)).not_ge

lemma lat_wing_signed (a b : ℝ) :
    ((signed c a b).wing c).lat m = (signed c b a).lat m := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [wing_signed c h]
  · rw [wing_lat_congr m (lat_diag m c _) c, lat_diag, lat_wing_wire]
  · rw [← wing_signed c h, lat_wing_wing]

lemma lat_relabel_signed (e : ∀ i, X i ≃ Y i) {a b : ℝ}
    (he : b < a → ∀ i x y, (d i).walsh (e i x) (e i y) = (c i).walsh x y) :
    ((signed c a b).relabel e).lat m = (signed d a b).lat m :=
  lat_echo m fun i => Tile.echo_signed_rows _ _ _ _ _ fun h =>
    he ((mul_lt_mul_iff_left₀ (s.eps_pos i)).mp h) i

end Series

lemma walsh_reindex {X Y : Type} [Fintype X] [Fintype Y]
    (c : Config X) (d : Config Y) (h : c.n = d.n) :
    ∃ e : X ≃ Y, ∀ x y, d.walsh (e x) (e y) = c.walsh x y := by
  obtain ⟨n,f⟩ := c; obtain ⟨n',g⟩ := d
  change n = n' at h; subst n'
  refine ⟨f.trans g.symm, fun x y => ?_⟩
  rw [← (Config.mk n g).walsh_bits, ← (Config.mk n f).walsh_bits]
  simp

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Panels
section

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Presentation Tensor Tensor.Flat PeriodRelations.Score Filter Topology

variable {X : Type}

structure Bin (l r : PortLayout) where
  dst : PortLayout
  inL : l.port → dst.port
  inR : r.port → dst.port
  injL : Function.Injective inL
  injR : Function.Injective inR
  localL : l.net.Local dst.net inL
  localR : r.net.Local dst.net inR
  y : ℝ
  tag : dst.port → Bool
  tagAt : dst.net.At y tag
  tagL (x) : tag (inL x) = false
  tagR (x) : tag (inR x) = true

namespace Bin

open Matrix

abbrev std (l r : PortLayout) (y : ℝ) : Bin l r where
  dst := (l.prod r).prod (.atom y Bool)
  inL x := ((x, Classical.ofNonempty), false)
  inR x := ((Classical.ofNonempty, x), true)
  injL _ _ h := congrArg Prod.fst (congrArg Prod.fst h)
  injR _ _ h := congrArg Prod.snd (congrArg Prod.fst h)
  localL _ _ _ h := ⟨⟨h, r.net.refl ..⟩, fun _ => rfl⟩
  localR _ _ _ h := ⟨⟨l.net.refl .., h⟩, fun _ => rfl⟩
  y := y
  tag := Prod.snd
  tagAt _ _ h := h.2 rfl
  tagL _ := rfl
  tagR _ := rfl

abbrev trim (l : PortLayout) (y : ℝ) : Bin l l where
  dst := l.prod (.atom y Bool)
  inL x := (x, false)
  inR x := (x, true)
  injL _ _ h := congrArg Prod.fst h
  injR _ _ h := congrArg Prod.fst h
  localL _ _ _ h := ⟨h, fun _ => rfl⟩
  localR _ _ _ h := ⟨h, fun _ => rfl⟩
  y := y
  tag := Prod.snd
  tagAt _ _ h := h.2 rfl
  tagL _ := rfl
  tagR _ := rfl

lemma rad_std (l r : PortLayout) (y : ℝ) :
    (std l r y).dst.rad ≤ max (max l.rad r.rad) |y| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max (PortLayout.rad_prod_le ..) (PortLayout.rad_atom_le ..))

lemma rad_trim (l : PortLayout) (y : ℝ) :
    (trim l y).dst.rad ≤ max l.rad |y| :=
  (PortLayout.rad_prod_le ..).trans (max_le_max le_rfl (PortLayout.rad_atom_le ..))

section

variable {l r : PortLayout} (b : Bin l r)

lemma cost_inL (t : ℝ) : Cost t b.dst l (probe b.inL) 0 :=
  Cost.probe t b.injL b.localL

lemma cost_inR (t : ℝ) : Cost t b.dst r (probe b.inR) 0 :=
  Cost.probe t b.injR b.localR

def ports : l.port ⊕ r.port → b.dst.port := Sum.elim b.inL b.inR

lemma inL_ne_inR (i j) : b.inL i ≠ b.inR j := by
  intro h
  simpa [tagL, tagR] using congrArg b.tag h

lemma ports_injective : Function.Injective b.ports := by
  rintro (i|i) (j|j) h
  · exact congrArg _ (b.injL h)
  · exact (b.inL_ne_inR i j h).elim
  · exact (b.inL_ne_inR j i h.symm).elim
  · exact congrArg _ (b.injR h)

variable (A : Matrix X l.port ℂ) (B : Matrix X r.port ℂ)

def fill : Matrix X b.dst.port ℂ := A * probe b.inL + B * probe b.inR

lemma fill_inL (x : X) (i) : b.fill A B x (b.inL i) = A x i := by
  classical
  simp [fill, Matrix.mul_apply, probe_apply, b.injL.eq_iff, Ne.symm (b.inL_ne_inR _ _)]

lemma fill_inR (x : X) (i) : b.fill A B x (b.inR i) = B x i := by
  classical
  simp [fill, Matrix.mul_apply, probe_apply, b.injR.eq_iff, b.inL_ne_inR]

lemma fill_void (x : X) {i} (hi : i ∉ Set.range b.ports) : b.fill A B x i = 0 := by
  classical
  have hl (j) : b.inL j ≠ i := fun h => hi ⟨.inl j, h⟩
  have hr (j) : b.inR j ≠ i := fun h => hi ⟨.inr j, h⟩
  simp [fill, Matrix.mul_apply, probe_apply, hl, hr]

lemma mul_inL : b.fill A B * (probe b.inL)ᵀ = A := by
  rw [mul_probe]
  exact Matrix.ext (b.fill_inL A B)

lemma mul_inR : b.fill A B * (probe b.inR)ᵀ = B := by
  rw [mul_probe]
  exact Matrix.ext (b.fill_inR A B)

end

variable (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout) (s t : ℝ)

abbrev gen : Gen X where
  portLayout := b.dst
  mat := b.fill p.gen.mat q.gen.mat
  surj v := by
    obtain ⟨u,hu⟩ := p.gen.surj v
    exact ⟨(probe b.inL)ᵀ *ᵥ u, by rw [mulVec_mulVec, mul_inL]; exact hu⟩

def score (i : b.dst.port) : ℝ :=
  bif b.tag i then q.pay + -s else p.pay

abbrev thaw : Gen X :=
  (b.gen p q).thaw t (b.score p q s)

lemma thaw_fill :
    (b.thaw p q s t).mat =
      b.fill (p.player t).mat ((q.shift (-s)).player t).mat := by
  ext x i
  change (Real.exp (b.score p q s i / t) : ℂ) * b.fill p.gen.mat q.gen.mat x i = _
  by_cases hi : i ∈ Set.range b.ports
  · rcases hi with ⟨(i|i), rfl⟩
    · rw [show b.ports (.inl i) = b.inL i from rfl, fill_inL, fill_inL, score, tagL]; rfl
    · rw [show b.ports (.inr i) = b.inR i from rfl, fill_inR, fill_inR, score, tagR]; rfl
  rw [b.fill_void _ _ x hi, b.fill_void _ _ x hi, mul_zero]

lemma thaw_mat :
    (b.thaw p q s t).mat =
      (show Matrix X p.gen.portLayout.port ℂ from (p.player t).mat) * probe b.inL +
        (show Matrix X q.gen.portLayout.port ℂ from ((q.shift (-s)).player t).mat) * probe b.inR :=
  b.thaw_fill p q s t

lemma thaw_mul_inL :
    (show Matrix X b.dst.port ℂ from (b.thaw p q s t).mat) * (probe b.inL)ᵀ =
      (p.player t).mat := by
  rw [thaw_fill, mul_inL]

lemma thaw_mul_inR :
    (show Matrix X b.dst.port ℂ from (b.thaw p q s t).mat) * (probe b.inR)ᵀ =
      ((q.shift (-s)).player t).mat := by
  rw [thaw_fill, mul_inR]

lemma isScore : IsScore b.dst.net (b.score p q s) :=
  (IsScore.atom b.y (fun a => bif a then q.pay + -s else p.pay)).pull b.tagAt.local_atom

lemma firm (hp : p.Uniform) (hq : q.Uniform) : (b.gen p q).Firm := by
  intro σ
  obtain ⟨zl,hl,el⟩ := hp σ
  obtain ⟨zr,hr,er⟩ := hq σ
  let d (a : Bool) := bif a then zr else zl
  refine ⟨_, (b.tagAt.then_apply d).pure,
    fun j => by cases b.tag j; exact hl; exact hr, ?_⟩
  intro x j
  change σ (b.fill _ _ x j) = _ * b.fill _ _ x j
  by_cases hj : j ∈ Set.range b.ports
  · rcases hj with ⟨(i|i), rfl⟩
    · simpa [d, ports, fill_inL, tagL] using el x i
    · simpa [d, ports, fill_inR, tagR] using er x i
  simp [b.fill_void _ _ x hj]

variable [Fintype X]

lemma eu_sq :
    ThermalPrice.eu (ThermalPrice.vec (b.gen p q).mat) ^ 2 =
      ThermalPrice.eu (ThermalPrice.vec p.gen.mat) ^ 2 + ThermalPrice.eu (ThermalPrice.vec q.gen.mat) ^ 2 := by
  simp only [ThermalPrice.eu_sq, ThermalPrice.vec, Fintype.sum_prod_type, ← Finset.sum_add_distrib, gen]
  refine Finset.sum_congr rfl fun x _ => ?_
  let g i := ‖b.fill p.gen.mat q.gen.mat x i‖ ^ 2
  refine ((Fintype.sum_of_injective _ b.ports_injective
    (fun i => g (b.ports i)) g (by
      intro i hi; simp [g, b.fill_void _ _ x hi]) (fun _ => rfl)).symm).trans ?_
  simp [Fintype.sum_sum_type, g, ports, fill_inL, fill_inR]

def ice (v : Profile) (side : Side) : ℝ :=
  (b.gen p q).coldVolume v side (b.score p q s)

def heat (c : VolumeData) : ℝ :=
  (b.thaw p q s c.t).vol c

variable {v : Profile}

lemma snow_heat (n : ColdLimit v) (hp : p.Uniform) (hq : q.Uniform) (side : Side) :
    Tendsto (fun i => b.heat p q s ⟨_, n.price i, side⟩)
      n.U (𝓝 (b.ice p q s v side)) :=
  n.vol _ (b.firm p q hp hq) (b.isScore p q s) side

lemma heat_le [Nonempty X] (hv : v.Tight)
    (hp : p.Gem) (hq : q.Gem) {t} (a : Places.Sample v t) (side : Side) :
    b.heat p q s ⟨_, a.P, side⟩ ≤ b.ice p q s v side + t * Real.log 2 := by
  apply ((b.firm p q hp.uniform hq.uniform).vol_le hv (b.isScore p q s) a side).trans
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ a.P.tpos.le)
  have : ThermalPrice.eu (ThermalPrice.vec (b.gen p q).mat) ^ 2 = 2 * Fintype.card X := by
    rw [eu_sq, hp.eu, hq.eu, two_mul]
  have h := congrArg Real.log this
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h
  norm_num at h
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]

end Bin

namespace Tile

abbrev box (p q : Tile X) (y : ℝ) : Bin p.gen.portLayout q.gen.portLayout :=
  .std _ _ y

def ice [Fintype X] (p q : Tile X) (y s : ℝ) (v : Profile) (side : Side) : ℝ :=
  (p.box q y).ice p q s v side

def heat [Fintype X] (p q : Tile X) (y s : ℝ) (c : VolumeData) : ℝ :=
  (p.box q y).heat p q s c

end Tile

namespace Patch

variable (p q : Patch X) (y s : Legs)

private abbrev Port := (p.port × q.port) × Bool

private def map : Layout (Option Legs) (X × Port p q) :=
  (.prod (.atom none _) (((p.net.prod q.net).prod (.atom y Bool)).map some))

private def score (t : ℝ) (j : X × Port p q) : ℝ :=
  bif j.2.2 then mix t q.pay + -(mix t s) else mix t p.pay

private lemma isScore (t : ℝ) : IsScore (map p q y) (score p q s t) := by
  have h : (map p q y).At (some y) (fun j => j.2.2) := fun _ _ h => (h.2 y rfl).2 rfl
  exact (IsScore.atom (some y)
    (fun a => bif a then mix t q.pay + -(mix t s) else mix t p.pay)).pull h.local_atom

private def pos (z : Plane) (t : ℝ) : Option Legs → Plane :=
  Option.elim' z (wall ∘ mix t)

private abbrev bin (t : ℝ) := (p.tile t).box (q.tile t) (mix t y)

private lemma map_pos (z : Plane) (t : ℝ) :
    (map p q y).map (pos z t) = (bin p q y t).dst.scene z X := by
  unfold map
  change _ = (Layout.prod (.atom z X)
    ((((p.net.map (mix t)).prod (q.net.map (mix t))).prod (.atom (mix t y) Bool)).map wall))
  simp only [Layout.map_prod, Layout.map_atom, ← Layout.map_comp]
  rfl

private def entry : X × Port p q → ℂ :=
  ThermalPrice.vec ((bin p q 0 0).gen (p.tile 0) (q.tile 0)).mat

variable [Fintype X] [Nonempty X] {v : Profile}

private lemma fee_limit (hv : v.Tight) (side : Side) (t : ℝ) :
    Tendsto (fun h =>
      fee v ((map p q y).map (pos (side.hub h) t)) (entry p q) (score p q s t) -
        h * Real.log (Fintype.card X))
      atTop (𝓝 ((p.tile t).ice (q.tile t) (mix t y) (mix t s) v side)) := by
  simp only [map_pos]
  exact ((bin p q y t).gen (p.tile t) (q.tile t)).tendsto_coldVolume hv
    ((bin p q y t).isScore (p.tile t) (q.tile t) (mix t s)) side

theorem ice_tile (hv : v.Tight) (hc : Conic v) (side : Side)
    {t} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (p.tile t).ice (q.tile t) (mix t y) (mix t s) v side ≤
      (1-t) * (p.tile 0).ice (q.tile 0) (mix 0 y) (mix 0 s) v side +
        t * (p.tile 1).ice (q.tile 1) (mix 1 y) (mix 1 s) v side := by
  have H := fee_limit p q y s hv side
  refine le_of_tendsto_of_tendsto' (H t) (((H 0).const_mul _).add ((H 1).const_mul _)) fun h => ?_
  have hpos (z : Plane) : (fun j => (1-t) • pos z 0 j + t • pos z 1 j) = pos z t := by
    funext j
    cases j <;> ext k <;> fin_cases k <;> simp [pos, mix] <;> ring
  have hs : (fun j => (1-t) * score p q s 0 j + t * score p q s 1 j) = score p q s t := by
    ext j
    unfold score
    cases j.2.2 <;> simp [mix]
    ring
  have hfee := hc.fee_joint (isScore p q y s 0) (isScore p q y s 1)
    (entry p q) (pos (side.hub h) 0) (pos (side.hub h) 1) (sub_nonneg.mpr ht.2) ht.1
  rw [hpos, hs] at hfee
  linear_combination hfee

end Patch

namespace Tile

/-- Add a vertical translation at fixed generator data. -/
abbrev slide (p : Tile X) (k : ℝ) : Tile X where
  gen := { p.gen with portLayout := { p.gen.portLayout with net := p.gen.portLayout.net.map (k + ·) } }
  pay := p.pay

variable (p q : Tile X) (k y s : ℝ)

lemma slide_signed [Fintype X] [Nonempty X] (c : Config X) (a b : ℝ) :
    (signed c a b).slide k = signed c (k+a) (k+b) := by
  have h (a b) : (curtain X a b).slide k = curtain X (k+a) (k+b) := by
    simp [curtain, slide, showGen, PortLayout.prod, PortLayout.atom]
    erw [Layout.map_prod, Layout.map_atom, Layout.map_atom]
  unfold signed
  simp only [add_le_add_iff_left]
  split
  · exact h ..
  · rw [← h]

private abbrev shifted := (p.slide k).box (q.slide k) (k + y)

private lemma slide_scene (side : Side) (h : ℝ) :
    ((p.box q y).dst.scene (side.hub h) X).map (wall k + ·) =
      (shifted p q k y).dst.scene (loc (side.sign * h) k) X := by
  have hw (a) : wall k + wall a = wall (k + a) := by ext i; fin_cases i <;> simp
  have hl : wall k + side.hub h = loc (side.sign * h) k := by ext i; fin_cases i <;> simp
  simp [PortLayout.scene, PortLayout.bank, Bin.std, PortLayout.prod, PortLayout.atom, slide,
    Layout.map_prod, Layout.map_atom, ← Layout.map_comp, hl, hw, Function.comp_def]

variable [Fintype X] [Nonempty X] {v : Profile}

theorem heat_slide {μ : Places.Law} {t} (β : Places.JointMean μ v t)
    (a : Places.Sample v t) (side : Side) :
    (p.slide k).heat (q.slide k) (k + y) s ⟨t, a.P, side⟩ =
      p.heat q y s ⟨t, (β.slide (wall k) a).P, side⟩ := by
  unfold heat Bin.heat
  apply tendsto_nhds_unique _ (Gen.tends_fee ..)
  apply (Gen.tends_offset _ _ k).congr
  intro h
  rw [Gen.fee_eq, Gen.offset]
  unfold ThermalPrice.Thermal.log
  -- translated price evaluates the translated scene, including the hub
  change _ = Real.log ((β.slide (wall k) a).P.ρ
    ((p.box q y).dst.scene (side.hub h) X) _) - _
  rw [β.slide_ρ, slide_scene]
  rfl

private lemma offset_unique (side : Side) (f : Plane → ℝ) (d : ℝ)
    (hf : ∀ z w, f z ≤ dist z w * d + f w) {l r : ℝ}
    (hl : Tendsto (fun h => f (side.hub h) - h*d) atTop (𝓝 l))
    (hr : Tendsto (fun h => f (loc (side.sign*h) k) - h*d) atTop (𝓝 r)) :
    l = r := by
  have h2 : Tendsto (fun h : ℝ => 2*h) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h0 := (side.tends_hub_wall k).mul_const d
  apply le_antisymm
  · rw [← add_zero r, ← zero_mul d]
    refine le_of_tendsto_of_tendsto' (hl.comp h2) (hr.add h0) ?_
    intro h
    simp only [Function.comp_apply]
    have e : dist (side.hub (2*h)) (loc (side.sign*h) k) = dist (side.hub h) (wall k) := by
      rw [Side.dist_hub_loc, Side.dist_hub_wall]
      ring_nf
    linear_combination hf (side.hub (2*h)) (loc (side.sign*h) k) + d*e
  · rw [← add_zero l, ← zero_mul d]
    refine le_of_tendsto_of_tendsto' (hr.comp h2) (hl.add h0) ?_
    intro h
    simp only [Function.comp_apply]
    have e : dist (loc (side.sign*(2*h)) k) (side.hub h) = dist (side.hub h) (wall k) := by
      rw [dist_comm, Side.dist_hub_loc, Side.dist_hub_wall]
      ring_nf
    linear_combination hf (loc (side.sign*(2*h)) k) (side.hub h) + d*e

private lemma lip (hv : v.Tight) (g : Gen X) {sc} (hs : IsScore g.portLayout.net sc) (z w : Plane) :
    fee v (g.portLayout.scene z X) (ThermalPrice.vec g.mat) (fun j => sc j.2) ≤
      dist z w * Real.log (Fintype.card X) +
        fee v (g.portLayout.scene w X) (ThermalPrice.vec g.mat) (fun j => sc j.2) := by
  classical
  rw [← hv, ← fee_one]
  nth_rw 1 [← Matrix.one_mul g.mat]
  exact fee_mat v (IsScore.zero _) (g.portLayout.score_scene hs w X)
    (by rw [Matrix.one_mul]; exact fun e => g.vec_ne (by rw [e]; rfl)) (fun _ _ _ _ _ => by simp)

theorem ice_slide (hv : v.Tight) (hc : Conic v) (side : Side) :
    (p.slide k).ice (q.slide k) (k + y) s v side =
      p.ice q y s v side := by
  have h := (shifted p q k y).isScore _ _ s
  refine offset_unique k side _
    _ (lip hv ((shifted p q k y).gen _ _) h) (Gen.tendsto_coldVolume _ hv h side) ?_
  refine (((p.box q y).gen _ _).tendsto_coldVolume hv ((p.box q y).isScore p q s) side).congr fun h => ?_
  have he := hc.fee_translate
    ((p.box q y).dst.score_scene ((p.box q y).isScore p q s) (side.hub h) X)
    (ThermalPrice.vec ((p.box q y).gen p q).mat) id (wall k)
  rw [Layout.map_id, show (fun z => id z + wall k) = _ from funext fun z => add_comm z (wall k),
    slide_scene] at he
  exact congrArg (· - _) he.symm

end Tile

/-! ## Gem certification

In particular, signed curtains are gems: a Walsh wing acquires at most
a unit sign under conjugation, and the shared-label structure computes
the fee exactly.
-/

namespace Tile

open ThermalPrice
open Matrix hiding vec

variable {Y : Type} {p : Tile X} {q : Tile Y}

lemma Uniform.rows (hp : p.Uniform) (e : Y ≃ X) : (p.rows e).Uniform := by
  intro σ
  obtain ⟨z,hz,hm⟩ := hp σ
  exact ⟨z,hz, fun x i => hm _ i⟩

lemma Uniform.prod (hp : p.Uniform) (hq : q.Uniform) : (p.prod q).Uniform := by
  intro σ
  obtain ⟨z,hz,f⟩ := hp σ
  obtain ⟨w,hw,g⟩ := hq σ
  refine ⟨z*w, by simp [hz, hw], ?_⟩
  rintro ⟨x,y⟩ ⟨i,j⟩
  change σ (p.gen.mat x i * q.gen.mat y j) = _ * (_ * _)
  rw [map_mul, f, g, mul_mul_mul_comm]

variable [Fintype X]

private lemma walsh_uniform (c : Config X) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y, σ (c.walsh x y) = z * c.walsh x y := by
  let d : ℂ := Real.sqrt (Fintype.card X)
  have hd : d ^ 2 = Fintype.card X := by
    unfold d
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Fintype.card X))
  have hs : (σ d)^2 = d^2 := by rw [← map_pow, hd, map_natCast]
  change ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x y, σ (c.phase x y / d) = z * (c.phase x y / d)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · refine ⟨1, by simp, fun x y => ?_⟩
    rcases c.phase_sign x y with e | e <;> simp [e, h]
  · refine ⟨-1, by simp, fun x y => ?_⟩
    rcases c.phase_sign x y with e | e <;> simp [e, h, div_eq_mul_inv]

lemma Uniform.wing (hp : p.Uniform) (c : Config X) : (p.wing c).Uniform := by
  intro σ
  obtain ⟨z,hz,f⟩ := walsh_uniform c σ
  obtain ⟨w,hw,g⟩ := hp σ
  refine ⟨z*w, by simp [hz, hw], fun x i => ?_⟩
  change σ ((c.walsh * p.gen.mat) x i) = _ * ((c.walsh * p.gen.mat) x i)
  rw [Matrix.mul_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, f, g, mul_mul_mul_comm]

lemma Gem.rows [Fintype Y] (hp : p.Gem) (e : Y ≃ X) : (p.rows e).Gem where
  uniform := hp.uniform.rows e
  eu := by
    rw [Fintype.card_congr e, ← hp.eu, ← eu_comp_equiv (vec p.gen.mat) (e.prodCongr (.refl _))]
    rfl
  vol b := by
    change (p.gen.rows _ e.injective).vol b + p.pay = 0
    rw [Gen.vol_reindex, hp.vol]

lemma Gem.prod [Fintype Y] [Nonempty X] [Nonempty Y]
    (hp : p.Gem) (hq : q.Gem) : (p.prod q).Gem where
  uniform := hp.uniform.prod hq.uniform
  eu := by
    have h := (eu_comp_equiv (tmul (vec p.gen.mat) (vec q.gen.mat))
      (Equiv.prodProdProdComm ..)).trans (eu_tmul ..)
    rw [Fintype.card_prod, Nat.cast_mul, ← hp.eu, ← hq.eu, ← mul_pow, ← h]
    rfl
  vol b := by
    change (p.gen.prod q.gen).vol b + (p.pay + q.pay) = 0
    rw [Gen.vol_prod, add_add_add_comm, hp.vol, hq.vol, add_zero]

lemma fee_wing (p : Tile X) (c : Config X) (b : VolumeData) (h : ℝ) :
    (p.wing c).gen.fee b h = p.gen.fee b h := by
  classical
  exact Gen.fee_of_unitary _ (p.wing c).gen.surj p.gen.surj
    (U := c.walsh) (by simp) rfl b h

open scoped Kronecker in
lemma Gem.wing (hp : p.Gem) (c : Config X) : (p.wing c).Gem where
  uniform := hp.uniform.wing c
  eu := by
    classical
    let D := p.gen.portLayout.port
    have hop : Op c.walsh 1 := (op_iff ..).mpr c.walsh_norm_le
    have h (A : Matrix X D ℂ) : ThermalPrice.eu (vec (c.walsh * A)) ≤ ThermalPrice.eu (vec A) := by
      have e : vec (c.walsh * A) = (c.walsh ⊗ₖ (1 : Matrix D D ℂ)) *ᵥ vec A := by
        ext ⟨x,d⟩
        rw [kronecker_one_mulVec]; rfl
      rw [e]
      simpa using hop.kronecker_one.2 (vec A)
    have hb := h (c.walsh * p.gen.mat)
    rw [← Matrix.mul_assoc, c.walsh_mul, Matrix.one_mul] at hb
    change ThermalPrice.eu (vec (c.walsh * p.gen.mat)) ^ 2 = _
    rw [le_antisymm (h _) hb, hp.eu]
  vol b := by
    have h : (p.wing c).gen.vol b = p.gen.vol b :=
      iInf_congr (p.fee_wing c b)
    rw [h]; exact hp.vol _

variable [Nonempty X]

lemma gem_wire (y : ℝ) : (wire X y).Gem where
  uniform := by
    classical
    intro σ
    exact ⟨1, by simp, fun _ _ => by simp [wire, Gen.wire_mat, Matrix.one_apply]⟩
  eu := by
    classical
    rw [eu_sq, Fintype.sum_prod_type]
    simp [wire, vec, Gen.wire_mat, Matrix.one_apply,
      apply_ite (‖·‖), ite_pow]
  vol b := by simp [wire, Gen.vol_wire]

private lemma curtain_tagged (a b : ℝ) :
    (curtain X a b).gen.Tagged {a,b}
      (fun x => ((Equiv.sigmaUnique X (fun _ => Unit)).symm x).1) where
  nonempty := by simp
  supp := by
    intro y hy
    rcases Layout.supp_prod _ _ hy with h | h
    · have : y = a := Layout.supp_atom _ _ h
      simp [this]
    · have : y = b := Layout.supp_atom _ _ h
      simp [this]
  sep := by
    classical
    intro y hy x x' p q h hp hq
    simp [curtain_mat] at hp hq
    subst p; subst q
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with e|e
    · exact h.1 e
    · exact h.2 e

private lemma curtain_slice (a b : ℝ) (x : X) (c : VolumeData) (h : ℝ) :
    ((curtain X a b).gen.slice (Equiv.sigmaUnique X (fun _ => Unit)) x).face c h = 1 := by
  classical
  rw [Gen.face_eq]
  have he : vec ((curtain X a b).gen.slice (Equiv.sigmaUnique X (fun _ => Unit)) x).mat =
      Pi.single ((),(x,x)) 1 := by
    ext ⟨_,p⟩
    rw [Pi.single_apply]
    change (curtain X a b).gen.mat x p = _
    simp [curtain_mat]
  rw [he, Thermal.single]
  simp

lemma fee_curtain {a b : ℝ} (hab : a ≤ b) (c : VolumeData) (h : ℝ) :
    (curtain X a b).gen.fee c h + (curtain X a b).pay =
      ((dist (c.hub h) (wall a) + dist (c.hub h) (wall b)) / 2 - h) *
        Real.log (Fintype.card X) := by
  have e := (curtain_tagged (X := X) a b).face c h
  have eq (x : X) := curtain_slice a b x c h
  simp only [eq, Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_one] at e
  have he := congrArg Real.log e
  have hp := c.band_pos (s := {a,b}) (by simp) h
  rw [Real.log_rpow (Gen.face_pos ..), inv_mul_eq_iff_eq_mul₀ hp.ne',
    VolumeData.band, Finset.image_insert, Finset.image_singleton, Cap.width_triangle, perim3,
    dist_wall, abs_of_nonpos (sub_nonpos.mpr hab),
    dist_comm (wall b) (c.hub h)] at he
  rw [Gen.fee, he, show (curtain X a b).pay = -((b-a)/2 * Real.log (Fintype.card X)) from rfl]
  ring

lemma fee_signed (d : Config X) (a b : ℝ) (c : VolumeData) (h : ℝ) :
    (signed d a b).gen.fee c h + (signed d a b).pay =
      ((dist (c.hub h) (wall a) + dist (c.hub h) (wall b)) / 2 - h) *
        Real.log (Fintype.card X) := by
  unfold signed
  split
  · exact fee_curtain ‹_› c h
  · rw [fee_wing, add_comm (dist ..)]
    exact fee_curtain (le_of_not_ge ‹_›) c h

lemma gem_curtain {a b : ℝ} (hab : a ≤ b) : (curtain X a b).Gem where
  uniform := by
    classical
    intro σ
    exact ⟨1, by simp, fun _ _ => by simp [curtain_mat]⟩
  eu := by
    classical
    rw [eu_sq, Fintype.sum_prod_type]
    have he (x : X) :
        ∑ i, ‖(curtain X a b).gen.mat x i‖ ^ 2 = 1 := by
      erw [Fintype.sum_eq_single (x,x)]
      · simp [curtain_mat]
      · intro i hi; simp [curtain_mat, hi]
    simp only [vec]
    refine (Finset.sum_congr rfl (fun x _ => he x)).trans ?_
    simp
  vol c := by
    apply tendsto_nhds_unique ((Gen.tends_fee ..).add_const _)
    have H := (((c.side.tends_hub_wall a).add (c.side.tends_hub_wall b)).div_const 2).mul_const
      (Real.log (Fintype.card X))
    rw [add_zero, zero_div, zero_mul] at H
    apply H.congr
    intro h
    rw [fee_curtain hab, VolumeData.hub]
    ring

lemma gem_signed (d : Config X) (a b : ℝ) : (signed d a b).Gem := by
  unfold signed
  split
  · exact gem_curtain ‹_›
  · exact (gem_curtain (le_of_not_ge ‹_›)).wing _

end Tile

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.MeanAgreement
section

/-!
# Twins and mean agreement

Interface of the repeated-axis argument for exactness of
the metric after warming and selection.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat Places ShiftedLattice

variable {ι : Type} {s : Season ι} {v : Profile}
variable {X : ThermalReg s.thermalScale}

/-- Bins for switches on the base season. -/
structure Board (p q : Series s X) where
  bin : ∀ i, Bin (p.tile i).gen.portLayout (q.tile i).gen.portLayout
  rad : s.Mild (fun i => (bin i).dst.rad / s.eps i)

namespace Board
variable {p q : Series s X} (b : Board p q)

def ice (v : Profile) (r : ℝ) (i : ι) : ℝ :=
  (b.bin i).ice (p.tile i) (q.tile i) r v (s.side i)

def heat (r : ℝ) (i : ι) (u : Sample v (s.eps i)) : ℝ :=
  (b.bin i).heat (p.tile i) (q.tile i) r ⟨_, u.P, s.side i⟩

abbrev std (p q : Series s X)
    (y : ι → ℝ) (hy : s.Mild (fun i => |y i| / s.eps i)) : Board p q where
  bin i := Bin.std _ _ (y i)
  rad := by
    refine ((p.rad.max q.rad).max hy).of_le (fun i => ?_)
    rw [max_div_div_right (s.eps_pos i).le, max_div_div_right (s.eps_pos i).le]
    exact div_le_div_of_nonneg_right (Bin.rad_std ..) (s.eps_pos i).le

abbrev box (p q : Series s X) : Board p q :=
  std p q (fun _ => 0) (by simpa using s.mild_const 0)

end Board

/-- Signed probe error. -/
def axialError {t : ℝ} (u : Sample v t) (side : Side)
    {X : Type} [Fintype X] [Nonempty X] (c : Config X) (x y y' r : ℝ) : ℝ :=
  let p := Tile.signed c (x * t) (y * t)
  let q := Tile.signed c (x * t) (y' * t)
  p.ice q 0 r v side - p.heat q 0 r ⟨_, u.P, side⟩

section
variable [Sound] [Frames] [HasCellAction]

/-- Shorthand using figures. -/
abbrev Panel (p q : Figure s X) := Board p.toSeries q.toSeries

/-- A cold model and its comparison with every sampled model. -/
structure Twin (v : Profile) (s : Season ι) where
  cold : Model s
  basic_cold : Basic cold
  ridge : Ridge cold
  basic_warm (a : Batch s v) : Basic (s.warm a)
  contract_call (a : Batch s v) {X : ThermalReg s.thermalScale} (p q : Figure s X) :
    call (p.pt (s.warm a)) (q.pt (s.warm a)) ≤ call (p.pt cold) (q.pt cold)
  cold_calls {X : ThermalReg s.thermalScale} (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (b.ice v r) s.U (𝓝 (call (p.pt cold) (q.pt cold) r))
  warm_calls (a : Batch s v) {X : ThermalReg s.thermalScale} (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (fun i => b.heat r i (a i)) s.U (𝓝 (call (p.pt (s.warm a)) (q.pt (s.warm a)) r))

namespace Twin
variable (t : Twin v s)

lemma contracts (a : Batch s v) : DistanceContracts t.cold (s.warm a) :=
  fun p q => dist_le_of_call (t.contract_call a p q) (t.contract_call a q p)

lemma detects (a : Batch s v)
    (hX : X.Warm) (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    let p := Figure.signed hX c x y
    let q := Figure.signed hX c x y'
    Tendsto (fun i => axialError (a i) (s.side i) (c i) x y y' r) s.U (𝓝 (
      call (p.pt t.cold) (q.pt t.cold) r -
      call (p.pt (s.warm a)) (q.pt (s.warm a)) r)) :=
  by intro p q; exact (t.cold_calls p q (.box ..) r).sub (t.warm_calls a p q (.box ..) r)

end Twin
end

/-- Mean agreement after the repeated-axis comparison.
Only the two orientations of an axial query are tested. -/
class Agreement : Prop where
  agrees [Sound] [Frames] [HasCellAction] {ι : Type} {s : Season ι} {v : Profile}
    (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (t : Twin v s) {μ : ι → Law} (b : ∀ i, JointMean (μ i) v (s.eps i))
    {X : ThermalReg s.thermalScale} (hX : X.Warm)
    (c : ∀ i, Config (X i)) (x y y' r : ℝ) :
    Tendsto (fun i => (b i).arch fun u => min 1 |axialError u (s.side i) (c i) x y y' r|)
      s.U (𝓝 0)

section
variable [Sound] [Frames] [HasCellAction] [Agreement]

def gaugeOfTwin (hv : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (t : ∀ {ι : Type} (s : Season ι), Twin v s) : Gauge v where
  cold s := (t s).cold
  basic_cold s := (t s).basic_cold
  ridge s := (t s).ridge
  basic_warm s := (t s).basic_warm
  contracts s := (t s).contracts
  error u side := axialError u side
  detects s a := (t s).detects a
  agrees s := Agreement.agrees hv hc (t s)

end
end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Selection
section

/-!
# High probability template selection

Combine axial tests, an endpoint control, preservation of ridge
geometry and the templates in cells, for high-mass tests on samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

namespace Width

open Presentation Places Tensor Tensor.Flat Circuit Filter Figure

variable [Sound] [Frames] [HasCellAction]
variable {ι : Type} {s : Season ι} {X Y : ThermalReg s.thermalScale}

section
variable {m : Model s}

omit [HasCellAction] in
private lemma endpoint_perm (ok : m.OK)
    (hX : X.Warm) (hY : Y.Warm) (c : ∀ i, Config (X i))
    (e : ∀ i, X i × Y i ≃ X i × Y i) (he : ∀ i p, (e i p).1 = p.1) :
    let p := (signed hX c 0 1).prod (Figure.wire hY 0)
    (p.relabel e).pt m = p.pt m := by
  intro p
  apply ShiftedLattice.Component.val_injective
  rw [Figure.val_pt _ _ ok, Figure.val_pt _ _ ok]
  refine (Series.lat_relabel (Y := (GateSystem.pair X Y)) m p.toSeries e).trans ?_
  exact fixed_endpoint (m := m) (X := X) (Y := Y)
    (perm_unitary m (X := (GateSystem.pair X Y)) e) (perm_control m e he) c zero_le_one (.inl rfl)

variable [Basic m]

lemma control (ok : m.OK) : Control m := by
  intro X hX c e he
  let p := (signed hX c 0 1).prod (Figure.wire hX 0)
  let w (i) : X i × X i ≃ X i × X i := .prodComm ..
  have west' : (west hX c 0 0 0 1).pt m = (p.relabel (Y := (GateSystem.pair X X)) w).pt m :=
    (Basic.prod_congr (Basic.pt_signed_diag hX _ _) rfl).trans (Basic.pt_swap ..).symm
  let f i := ((w i).trans (e i)).trans (w i)
  have fixed : (p.relabel f).pt m = p.pt m :=
    endpoint_perm ok hX hX c f (fun i p => he i p.swap)
  rw [Basic.relabel_congr west', west']
  refine Eq.trans ?_ (Basic.relabel_congr (Y := (GateSystem.pair X X)) fixed w)
  rw [Basic.pt_relabel_trans, Basic.pt_relabel_trans]
  rfl

lemma val_wire (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ) :
    (shape r X a a).val = (Rep.wire m.W (m.post X) _ (mildPos m.W a)).lat := by
  rw [Cell.val, ← pt_shape_wire r hX, Figure.val_pt _ _ ok]
  exact Series.lat_wire m (X := X) a

lemma unitary (r : Ridge m) (ok : m.OK) (hX : X.Warm) (a : ℝ)
    (g : (GateSystem.Gate (m.post X) (m.post X)))
    (he : ∀ j, (g.mat j).conjTranspose * g.mat j = 1) :
    run g (shape r X a a) = shape r X a a := by
  apply Cell.ext
  rw [Cell.run_val, val_wire r ok hX]
  exact fixed_wire he _

end

variable {v : Profile}

def ghzSystem (ht : v.Tight) (hc : PeriodRelations.Score.Conic v) (a : Batch s v)
    [Basic (s.warm a)] (ok : (s.warm a).OK) (r : Ridge (s.warm a)) :
    PlaceSystem (s.warm a).W where
  ghz := shape r
  ghz_zero := shape_zero r
  val_wire := val_wire r ok
  balanced_ghz := balanced r
  pack_ghz := pack_shape r
  dist_ghz_sq hX b t b' t' _ _ := dist_shape_sq r hX b t b' t'
  run_ghz := run_shape r
  ghz_ctrl := ghz_ctrl r ok
  ghz_unitary g he hX b := unitary r ok hX b g he
  unit_ctrl hX hY _ _ _ ha hb g := unit_ctrl r ok hX hY ha hb (g := g)
  call_decay hX b t b' t' _ _ := shape_decay r hX b t b' t'
  shear_chord := shear_chord r
  sampled := ⟨v, ht, hc, fun i => ⟨a i, rfl⟩⟩

end Width

open Width Presentation Places

theorem Select.of_estimates [Sound] [Frames] [HasCellAction] [MetricLaw]
    (test : TestWidths) (inst : GaugeExistence) : Select := by
  intro v ht hc
  by_cases h : ∃ μ, Source v μ
  · obtain ⟨⟨g⟩, ok⟩ := inst ht hc h
    obtain ⟨p⟩ := test g
    refine ⟨⟨p.good, fun _ => p.mass, ?_⟩⟩
    rintro ι ⟨pace, t, price, side, le⟩ he
    change t = pace.eps at he
    subst t
    dsimp only
    intro a he
    have hp : price = fun i => (a i).P := funext he
    subst price
    let s : Season ι := ⟨pace, side⟩
    intro hg
    have := g.basic_cold s
    have := g.basic_warm s a
    have r := MetricLaw.warm (g.ridge s) (g.contracts s a) (p.axial s a hg) (control (ok s a))
    exact fun _ _ => ⟨ghzSystem (s := s) ht hc a (ok s a) r⟩
  · refine ⟨⟨fun _ => ∅, fun hμ => (h ⟨_, hμ⟩).elim, fun _ _ _ _ hg => ?_⟩⟩
    obtain ⟨i, hi⟩ := hg.exists
    exact hi.elim

end OAI.NumberTheory.Transcendence.Schanuel.GHZ

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.Switches
section

/-!
# ShiftedLattice prices via switches

We realize a join of two generator representatives by any controlled-cost
assembly of that switch. This applies to the scored bins in every model,
identifying the call price with the limiting heat price.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Matrix ShiftedLattice

structure Console {X : Type} (t : ℝ) (g p q : Gen X) : Prop where
  inL : Routes t 0 p g
  inR : Routes t 0 q g
  out : ∃ A B, Cost t g.portLayout p.portLayout A 0 ∧ Cost t g.portLayout q.portLayout B 0 ∧
    g.mat = p.mat * A + q.mat * B

lemma console_action {X : Type} [Fintype X] [DecidableEq X]
    (g p q : Gen X) (r : PP X) {A B}
    {F : Matrix r.portLayout.port p.portLayout.port ℂ}
    {G : Matrix r.portLayout.port q.portLayout.port ℂ}
    (h : g.mat = p.mat * A + q.mat * B)
    (hp : p.pp.Action r 1 F) (hq : q.pp.Action r 1 G) :
    g.pp.Action r 1 (F * A + G * B) := by
  intro v x hx
  rw [PP.sol_pp] at hx
  subst x
  rw [h, add_mulVec, add_mulVec, mulVec_add,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (hp ((PP.sol_pp ..).mpr rfl)).add (hq ((PP.sol_pp ..).mpr rfl))

variable {ι : Type}
section
variable {W : Env ι} {R : Reg ι}
  (g p q : ∀ i, Gen (R i)) {hg hp hq}
  (h : ∀ i, Console (W.t i) (g i) (p i) (q i))

include h in
lemma console_lit {r : Rep W R.bulk R}
    (hl : (Rep.song W R p hp).Lit r 1)
    (hr : (Rep.song W R q hq).Lit r 1) :
    (Rep.song W R g hg).Lit r 1 := by
  -- Same mild cost bound as addition in Presentation.Cost
  obtain ⟨a, ha, ha'⟩ := hl
  obtain ⟨b, hb, hb'⟩ := hr
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (g i).portLayout.rad (r.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((hg.max r.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [ha', hb']
    rintro i ⟨F, u, hu⟩ ⟨G, v, hv⟩
    obtain ⟨A, B, hA, hB, hmat⟩ := (h i).out
    have u' := u.mul hA
    rw [add_zero] at u'
    have v' := v.mul hB
    rw [add_zero] at v'
    exact ⟨_, u'.add v' (W.t_pos i), console_action _ _ _ _ hmat hu hv⟩

include h in
lemma console_sup [Sound] :
    (Rep.song W R g hg).lat =
      (Rep.song W R p hp).lat ⊔ (Rep.song W R q hq).lat := by
  have hz : W.Mild (fun i => (0:ℝ) / W.eps i) := by simpa using W.mild_const 0
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [← Lat.merge_one, ← Rep.merge_lat]
    exact (console_lit g p q h (Rep.lit_merge_left ..) (Rep.lit_merge_right ..)).lat_le
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inL)
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inR)

end

section
variable {X : Type} [Fintype X]

lemma Tile.pp_player [DecidableEq X] (p : Tile X) (t : ℝ) :
    (p.player t).pp = p.gen.pp.shift t p.pay := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change p.factor t • p.gen.mat = dilation t p.pay X * p.gen.mat
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, Tile.factor]))

lemma Tile.pp_shift [DecidableEq X] (p : Tile X) (r t : ℝ) :
    ((p.shift r).player t).pp = (p.player t).pp.shift t r := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change (p.shift r).factor t • p.gen.mat =
      dilation t r X * (p.factor t • p.gen.mat)
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
    simp only [Tile.factor, Tile.shift, add_div, Real.exp_add, Complex.ofReal_mul]))

variable [Totals] [Nonempty X]

lemma vol_pp (g : Gen X) (b : VolumeData) : g.pp.vol b = g.vol b := by
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀ _ (by positivity)]

lemma Tile.vol_player (p : Tile X) (b : VolumeData) :
    (p.player b.t).vol b = p.gen.vol b + p.pay := by
  classical
  rw [← vol_pp, p.pp_player, PP.vol, Totals.shift, Totals.pp, Gen.total, add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]

end

lemma vol_song [Sound] {W : Env ι} {R : Reg ι} (g : ∀ i, Gen (R i)) {hg} :
    vol (Rep.song W R g hg).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  simp [vol_floor_lat, Rep.song, vol_pp]

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable [Sound] (m : Model s)

namespace Series
variable (p : Series s X)

abbrev addPay (r : ℝ) : Series s X :=
  ⟨fun i => (p.tile i).shift r, p.rad⟩

omit [Sound] in
lemma mild_broadcast : m.W.Mild (fun j => (p.broadcast m j).portLayout.rad / m.W.eps j) :=
  m.mild_div p.rad

omit [Sound] in
lemma song : p.rep m =
    Rep.song m.W (m.post X) (p.broadcast m) (mild_broadcast m p) := rfl

lemma lat_addPay (r : ℝ) :
    (p.addPay r).lat m = shift (p.lat m) r := by
  rw [lat, lat, ← Rep.shift_lat]
  congr 1
  apply Rep.ext; intro j
  exact Tile.pp_shift ..

lemma vol_lat :
    vol (p.lat m) = trim m.W.U (fun j =>
      (p.tile (m.ix j)).gen.vol (m.W.bell j) + (p.tile (m.ix j)).pay) := by
  rw [lat, song, vol_song]
  congr 1
  exact funext fun j => Tile.vol_player (p.tile (m.ix j)) (m.W.bell j)

lemma vol_zero (h : ∀ i, (p.tile i).Gem) : vol (p.lat m) = 0 := by
  rw [vol_lat]
  simp [(h _).vol]

end Series

namespace Board
variable {p q : Series s X} (b : Board p q) (r : ℝ)

def fee (j : m.κ) : ℝ :=
  (b.bin (m.ix j)).heat (p.tile (m.ix j)) (q.tile (m.ix j)) r (m.W.bell j)

lemma call_fee (hp : vol (p.lat m) = 0) :
    call (p.lat m) (q.lat m) r = trim m.W.U (b.fee m r) := by
  rw [call, ← gap_shift _ _ (-r), shift_shift, add_neg_cancel, shift_zero,
    gap, hp, sub_zero, sup_comm, ← q.lat_addPay]
  let g : ∀ j, Gen ((m.post X) j) := fun j =>
    (b.bin (m.ix j)).thaw (p.tile _) (q.tile _) r (m.W.t j)
  have hg : m.W.Mild (fun j => (g j).portLayout.rad / m.W.eps j) := m.mild_div b.rad
  have h : ∀ j, Console (m.W.t j) (g j)
      (p.broadcast m j) ((q.addPay (-r)).broadcast m j) := fun j =>
    let t := b.bin (m.ix j)
    { inL := ⟨_, (t.cost_inL _).transpose, Bin.thaw_mul_inL ..⟩
      inR := ⟨_, (t.cost_inR _).transpose, Bin.thaw_mul_inR ..⟩
      out := ⟨_, _, t.cost_inL _, t.cost_inR _, Bin.thaw_mat ..⟩ }
  rw [Series.lat, Series.lat, Series.song, Series.song, ← console_sup (hg := hg) g _ _ h]
  exact vol_song _

end Board

namespace Figure

lemma vol_lat (p : Figure s X) : vol (p.lat m) = 0 := p.vol_zero m p.gem

lemma lift_call (h : m.OK) (p q : Figure s X) (r : ℝ) :
    liftH (call (p.pt m) (q.pt m) r) = call (p.lat m) (q.lat m) r := by
  rw [Component.liftH_call, val_pt _ _ h, val_pt _ _ h]

lemma tends_fee (h : m.OK) (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (b.fee m r) m.W.U (𝓝 (call (p.pt m) (q.pt m) r)) := by
  apply trim_tendsto_iff.mp
  rw [← b.call_fee m r (p.vol_lat m), ← lift_call m h]
  rfl

end Figure

/-! ### Closure -/

omit [Sound] in
lemma Series.gem_wire (a : ℝ) (i) : ((wire X a).tile i).Gem := Tile.gem_wire _

omit [Sound] in
lemma Series.gem_signed (c : ∀ i, Config (X i)) (a b : ℝ) (i) :
    ((signed c a b).tile i).Gem := Tile.gem_signed ..

lemma Model.OK.wire (hm : m.OK) (hX : X.Warm) (a : ℝ) :
    Same (origin m.W (m.post X)) ((Series.wire X a).lat m) := by
  let c : ∀ i, Config (X i) := fun i => (Config.nonempty (hX.dyadic i)).some
  rw [← Series.lat_diag m c a]
  exact hm.signed hX c a a

omit [Sound] in
theorem Frames.of_estimates [HasInterchange] [HasCellAction] : Frames where
  holds _ := {
    relabel p e := ⟨fun i => (p.gem i).rows _, fun m h => by
      rw [Series.lat_relabel]
      exact same_gate (p.safe.same m h) _⟩
    prod p q := ⟨fun i => (p.gem i).prod (q.gem i), fun m h =>
      Series.same_prod (p.safe.same m h) (q.safe.same m h)⟩
    wing p c := ⟨fun i => (p.gem i).wing _, fun m h => by
      rw [Series.lat_wing]
      exact same_gate (p.safe.same m h) _⟩
    wire hX a := ⟨Series.gem_wire _, fun m h => h.wire m hX a⟩
    signed hX c a b := ⟨Series.gem_signed c a b, fun _ h => h.signed hX c a b⟩ }

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GHZ.SwitchBound
section

/-!
# Finite thermal estimate for a switch

At finite hub use thermal addition. For signed tiles,
the hub excess fee above normalized volume is bounded explicitly.
Passing to limits gives a sharp enough exponential tail.
We also treat scalar tiles.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat ThermalPrice Matrix

section
open Classical

def softness (b : VolumeData) (d : PortLayout) (h : ℝ) :=
  Tensor.Flat.width (insert (b.hub h) (d.sites.image wall)) + b.t

lemma softness_pos (b : VolumeData) (d : PortLayout) (h : ℝ) : 0 < softness b d h := add_pos_of_nonneg_of_pos (width_insert_wall_nonneg d.sites_nonempty _) b.tpos

lemma softness_le (b : VolumeData) (d : PortLayout) (h : ℝ) :
    softness b d h ≤ |h| + 2 * d.rad + b.t := add_le_add_left (b.side.width_hub_le h d.sites_nonempty (fun _ => d.le_rad)) _

lemma le_softness (b : VolumeData) (d : PortLayout) (h : ℝ) : h ≤ softness b d h := by
  rw [softness, width_insert_wall d.sites_nonempty]
  have he (a : ℝ) : h ≤ dist (b.hub h) (wall a) := by
    rw [VolumeData.hub, Side.dist_hub_wall]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  linarith [he (d.sites.min' d.sites_nonempty), he (d.sites.max' d.sites_nonempty),
    width_wall_nonneg (s := d.sites), b.tpos]

variable {X : Type} [Fintype X] [Nonempty X] (b : VolumeData) (h : ℝ)

lemma fee_player (p : Tile X) : (p.player b.t).fee b h = p.gen.fee b h + p.pay := by
  rw [Gen.fee_eq, Gen.fee_eq]
  have he : ThermalPrice.vec (p.player b.t).mat = p.factor b.t • ThermalPrice.vec p.gen.mat := rfl
  rw [he, Thermal.log_smul _ _ (p.factor_ne _) p.gen.vec_ne, Tile.factor,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_exp, mul_div_cancel₀ _ b.tpos.ne']
  rw [add_comm p.pay, add_sub_right_comm]

lemma kernel_face {p : Gen X} {d : PortLayout} {A} (hc : Cost b.t d p.portLayout A 0) :
    b.price.ρ (d.scene (b.hub h) X) (ThermalPrice.vec (p.mat * A)) ≤ p.face b h := by
  rw [Gen.face_eq]
  simpa using! b.price.kernel_right hc.tp hc.op (Layout.atom (b.hub h) X) p.mat

lemma fee_add (g p q : Gen X) {A B}
    (ha : Cost b.t g.portLayout p.portLayout A 0)
    (hb : Cost b.t g.portLayout q.portLayout B 0)
    (e : g.mat = p.mat * A + q.mat * B) :
    let w := softness b g.portLayout h
    Real.exp (g.fee b h / w) ≤ Real.exp (p.fee b h / w) + Real.exp (q.fee b h / w) := by
  intro w
  have hw : 0 < w := softness_pos ..
  have eq (g : Gen X) : Real.exp (g.fee b h / w) *
      Real.exp ((h + b.t / 2) * Real.log (Fintype.card X) / w) =
      g.face b h ^ w⁻¹ := by
    rw [← Real.exp_add, ← add_div, ← Gen.fee_mass _ _ _ hw,
      SumAsymptotics.mass_eq (by positivity) hw]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos ((h + b.t / 2) * Real.log (Fintype.card X) / w))
  rw [eq, add_mul (Real.exp _), eq, eq, Gen.face_eq, e]
  refine (b.price.add _ (Finset.insert_nonempty ..) (g.portLayout.scene_supp _ _)
    (ThermalPrice.vec (p.mat * A)) (ThermalPrice.vec (q.mat * B))).trans ?_
  exact add_le_add (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h ha) (inv_nonneg.mpr hw.le))
    (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h hb) (inv_nonneg.mpr hw.le))

lemma heat_exp (p q : Tile X) (d : Bin p.gen.portLayout q.gen.portLayout) (r : ℝ) :
    let w := softness b d.dst h
    Real.exp (d.heat p q r b / w) ≤
      Real.exp ((p.gen.fee b h + p.pay) / w) +
      Real.exp ((q.gen.fee b h + q.pay - r) / w) := by
  intro w
  rw [Bin.heat]
  refine le_trans ((Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (Gen.vol_le _ b h) (softness_pos ..).le).trans
    (fee_add b h _ (p.player b.t) ((q.shift (-r)).player b.t)
       (d.cost_inL b.t) (d.cost_inR b.t) (d.thaw_mat p q r b.t))) ?_
  rw [fee_player, fee_player, sub_eq_add_neg, add_assoc _ q.pay]


end

lemma soft_le {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ w * Real.exp (y / w) :=
  (div_le_iff₀' hw).mp (by linarith [Real.add_one_le_exp (x / w)])

lemma soft_max {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ max 0 y + w := by
  rw [← div_le_div_iff_of_pos_right hw, ← Real.exp_le_exp, add_div, div_self hw.ne',
    Real.exp_add]
  have hy := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right (0:ℝ) y) hw.le)
  have hu : 1 ≤ Real.exp (max 0 y / w) := Real.one_le_exp_iff.mpr (by positivity)
  nlinarith [Real.add_one_le_exp 1]

lemma fee_scalar (g : Gen Unit) (b : VolumeData) (h : ℝ) : g.fee b h = g.vol b := by
  apply le_antisymm _ (Gen.vol_le ..)
  apply le_ciInf
  intro k
  have l := (abs_le.mp (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  rw [Gen.fee_eq, Gen.fee_eq]
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero, sub_zero] at *
  exact sub_nonpos.mp l

lemma sqrt_sub_le {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.sqrt (h^2 + a^2) - h ≤ a^2 / (2*h) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (Real.sqrt (h^2 + a^2) - h),
    Real.sq_sqrt (by positivity : 0 ≤ h^2 + a^2)]

lemma signed_tail {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    (a b e : ℝ) (k : VolumeData) (r : ℝ) {h : ℝ} (hh : 0 < h) :
    let p := Tile.signed c (0*e) (0*e)
    let q := Tile.signed c (a*e) (b*e)
    ∀ d : Bin p.gen.portLayout q.gen.portLayout,
    let w := softness k d.dst h
    d.heat p q r k ≤ w * Real.exp ((e^2 * Real.log (Fintype.card X) / 2 *
      (a^2 + b^2) / (2*h) - r) / w) := by
  intro p q d w
  have hw : 0 < w := softness_pos ..
  apply soft_le hw
  refine (heat_exp k h p q d r).trans (add_le_add ?_ ?_)
  · have l := Tile.fee_signed c (0*e) (0*e) k h
    rw [l]
    rw [VolumeData.hub, Side.dist_hub_wall]
    simp [Real.sqrt_sq hh.le]
  · apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hw.le
    apply sub_le_sub_right
    rw [Tile.fee_signed, VolumeData.hub, Side.dist_hub_wall, Side.dist_hub_wall]
    have he : (Real.sqrt (h^2 + (a*e)^2) + Real.sqrt (h^2 + (b*e)^2)) / 2 - h ≤
        ((a*e)^2/(2*h) + (b*e)^2/(2*h))/2 := by
      linarith [sqrt_sub_le hh (a*e), sqrt_sub_le hh (b*e)]
    apply (mul_le_mul_of_nonneg_right he (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))).trans
    exact le_of_eq (by ring)

open ShiftedLattice

variable {ι : Type} {s : Season ι} {X : ThermalReg s.thermalScale}

lemma Board.tends_softness {p q : Series s X} (d : Board p q) (m : Model s)
    {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun j => softness (m.W.bell j) (d.bin (m.ix j)).dst h) m.W.U (𝓝 h) := by
  have hr := (m.mild_div d.rad).tendsto (fun j =>
    div_nonneg (PortLayout.rad_nonneg _) (m.W.eps_pos j).le)
  simp only [mul_div_cancel₀ _ (m.W.eps_pos _).ne'] at hr
  have hu := ((hr.const_mul 2).const_add |h|).add m.W.t_zero
  rw [mul_zero, add_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 h) by simpa only [abs_of_nonneg hh] using hu)
    (fun _ => le_softness ..) (fun j => by
      simpa only [abs_of_nonneg hh] using! softness_le (m.W.bell j) (d.bin _).dst h)

lemma eq_of_call_zero {A : Type*} {H : Type*} [Lattice A] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger A H] {x y : A} (hv : vol x = vol y) (h : call x y 0 ≤ 0) :
    y = x := by
  rw [call, shift_zero] at h
  exact eq_of_le_of_vol (gap_eq_zero.mp (h.antisymm (gap_nonneg ..))) hv.le

variable [Sound] (m : Model s)

lemma Series.lat_scalar (q : Series s unitR) (h : vol (q.lat m) = 0) :
    q.lat m = origin m.W (m.post unitR) := by
  let p : Series s unitR := Series.wire unitR 0
  let d := Board.box p q
  have hp : vol (p.lat m) = 0 := p.vol_zero m (Series.gem_wire _)
  rw [← Series.lat_wire_zero]
  apply eq_of_call_zero (hp.trans h.symm)
  rw [d.call_fee m _ hp]
  rw [Series.vol_lat, ← map_zero (algebraMap ℝ (RealGerm m.W.U)), trim_tendsto_iff] at h
  have he := ((tendsto_const_nhds (x := (0:ℝ))).max h).add (d.tends_softness m (h := 0) le_rfl)
  rw [max_self, add_zero] at he
  apply (trim_mono _).trans ((trim_tendsto_iff.mpr he).le.trans (map_zero _).le)
  refine .of_forall fun j => soft_max (softness_pos ..) ?_
  have hp' := (Series.gem_wire (s := s) (X := unitR) 0 (m.ix j)).vol (m.W.bell j)
  have hh := heat_exp (m.W.bell j) 0 (p.tile (m.ix j)) (q.tile (m.ix j)) (d.bin _) 0
  dsimp only at hh
  rw [fee_scalar, fee_scalar, hp', zero_div, Real.exp_zero, sub_zero] at hh
  exact hh

omit [Sound] in
lemma exp_tail {C z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : ∀ d : ℝ, 0 < d → C ≤ d * Real.exp ((z / (2*d) - t) / d)) :
    C ≤
      let d := Real.sqrt z
      2 * d * Real.exp (-t / d) := by
  rcases eq_or_lt_of_le hz with rfl|hz
  · simp only [Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add (fun d hd => ?_)
    rw [zero_add]
    apply (h d hd).trans
    rw [zero_div, zero_sub]
    exact mul_le_of_le_one_right hd.le <|
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hd.le)
  · let d := Real.sqrt z
    change C ≤ 2 * d * Real.exp (-t / d)
    have hd : 0 < d := Real.sqrt_pos.mpr hz
    have hd2 : d^2 = z := Real.sq_sqrt hz.le
    apply (h d hd).trans
    rw [show (z / (2*d) - t) / d = 1/2 + -t / d by rw [← hd2]; field_simp; ring,
      Real.exp_add, mul_comm 2 d, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith [Real.add_one_le_exp (-(1/2)),
      Real.exp_add (1/2) (-(1/2)), Real.exp_pos (1/2),
      show Real.exp (1/2 + -(1/2)) = 1 by simp]

namespace Figure
variable (hm : m.OK)
include hm

lemma pt_eq {p q : Figure s X} (h : p.lat m = q.lat m) :
    p.pt m = q.pt m := by
  apply Component.val_injective
  rw [val_pt p m hm, val_pt q m hm, h]

lemma pt_vol (p : Figure s X) : vol (p.pt m) = 0 := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [Component.liftH_vol, map_zero, val_pt p m hm, p.vol_lat m]

variable [Frames]

lemma pt_wire_zero (hX : X.Warm) :
    (wire hX 0).pt m = spaceO _ _ := by
  apply Component.val_injective
  rw [val_pt _ _ hm]
  exact Series.lat_wire_zero m

lemma call_decay (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (spaceO _ _) ((signed hX c a b).pt m) t ≤
      let d := Real.sqrt (X.rate / 2 * (a^2 + b^2))
      2 * d * Real.exp (-t / d) := by
  let p := signed hX c 0 0
  let q := signed hX c a b
  have hp : p.pt m = spaceO _ _ := by
    rw [← pt_wire_zero m hm hX]
    exact pt_eq m hm (Series.lat_diag m c 0)
  rw [← hp]
  have := hX.hasRate.nonneg
  apply exp_tail (by positivity) ht
  intro h hh
  let d : Panel p q := .box _ _

  have hw := d.tends_softness m hh.le
  have hu : Tendsto (fun j =>
      s.eps (m.ix j) ^ 2 * Real.log (Fintype.card (X (m.ix j)))) m.W.U (𝓝 X.rate) :=
    Tendsto.comp (g := fun i => s.eps i ^ 2 * Real.log (Fintype.card (X i))) hX.hasRate m.follows
  refine le_of_tendsto_of_tendsto' (tends_fee m hm p q d t)
    (hw.mul ((((((hu.div_const 2).mul_const (a^2+b^2)).div_const (2*h)).sub_const t).div hw
      hh.ne').rexp)) ?_
  intro j
  exact signed_tail (c _) a b _ _ t hh (d.bin _)

end Figure

/-! ## Basic laws -/

open Figure
variable {Y : ThermalReg s.thermalScale}

lemma pt_call_eq (hm : m.OK) {p p' : Figure s X} {q q' : Figure s Y}
    (h : call (p.lat m) (p'.lat m) = call (q.lat m) (q'.lat m)) :
    call (p.pt m) (p'.pt m) = call (q.pt m) (q'.pt m) := by
  funext r
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [lift_call m hm, lift_call m hm, h]

lemma pt_cell (hm : m.OK) {p : Figure s X} {x : Cell m.W (m.post X)} :
    p.pt m = x.point ↔ p.lat m = x.val := by
  rw [← p.val_pt m hm]
  exact ⟨fun e => by rw [e], fun h => Component.val_injective h⟩

lemma pt_cell_run [HasCellAction] (hm : m.OK) {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post X)} {e : (GateSystem.Gate (m.post X) (m.post Y))}
    (h : p.pt m = x.point) (k : q.lat m = e.act (p.lat m)) :
    q.pt m = (run e x).point := by
  rw [pt_cell m hm, k, Cell.run_val, (pt_cell m hm).mp h]

theorem Model.OK.basic [Frames] [HasInterchange] [HasCellAction] (hm : m.OK) : Basic m where
  vol_pt := pt_vol m hm
  call_prod_right _ _ _ := pt_call_eq m hm (Series.call_prod_right ..)
  call_prod_left _ _ _ := pt_call_eq m hm (Series.call_prod_left ..)
  call_relabel _ _ _ := pt_call_eq m hm (Series.call_relabel ..)
  call_wing _ _ _ := pt_call_eq m hm (Series.call_wing ..)
  pt_relabel_refl _ := rfl
  pt_relabel_trans _ _ _ := rfl
  pt_relabel_prod _ _ _ _ := rfl
  pt_swap _ _ := pt_eq m hm (Series.lat_swap ..)
  pt_assoc _ _ _ := pt_eq m hm (Series.lat_assoc ..)
  pt_unit_right _ := pt_eq m hm (Series.lat_unit_right ..)
  pt_signed_le _ c d _ _ h :=
    pt_eq m hm (congrArg (·.lat m) (Series.signed_le c d h))
  pt_wing_signed _ _ _ _ := pt_eq m hm (Series.lat_wing_signed ..)
  pt_relabel_signed _ _ c d e _ _ h :=
    pt_eq m hm (Series.lat_relabel_signed m c d e (fun k => (h.not_gt k).elim))
  exists_signed_relabel _ _ c d h := by
    choose e he using fun i => walsh_reindex (c i) (d i) (h i)
    exact ⟨e, fun _ _ => pt_eq m hm (Series.lat_relabel_signed m c d e (fun _ => he))⟩
  pt_prod_signed _ _ _ _ _ _ := pt_eq m hm (Series.lat_prod_signed ..)
  pt_signed_diag _ _ _ := pt_eq m hm (Series.lat_diag ..)
  pt_signed_zero hX h c a b := by
    apply eq_of_call_zero
    · rw [pt_vol m hm, vol_spaceO]
    simpa [h] using call_decay m hm hX c a b (t := 0) le_rfl
  call_signed_decay := call_decay m hm
  pt_wire_zero := pt_wire_zero m hm
  small_wire _ _ := by
    rw [val_pt _ _ hm]
    exact Series.small_wire ..
  pt_cell_prod hx hy := (pt_cell m hm).mpr
    (Series.lat_cell_prod ((pt_cell m hm).mp hx) ((pt_cell m hm).mp hy))
  pt_cell_relabel hx _ := pt_cell_run m hm hx (Series.lat_relabel ..)
  pt_cell_wing hx _ := pt_cell_run m hm hx (Series.lat_wing ..)
  pt_cell_prod_wing hx _ := pt_cell_run m hm hx (Series.lat_prod_wing ..)

end GHZ
end OAI.NumberTheory.Transcendence.Schanuel
end
end
end
