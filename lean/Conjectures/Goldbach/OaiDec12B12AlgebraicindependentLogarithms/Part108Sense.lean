import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part106Signals
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part107DFT

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Sense
section

/-!
# Sensing central commands

Interpolate a selected central step on the full displacement
lattice, then Fourier transform; this exhibits scalar phases read
only via the probes. The estimate is rank distance; costs proportional
to the possible failures of interpolation due to carries, and no
metric error.

The twist used in the pad action, and a unit rescaling of all frequencies,
are set up so that this works in every mode.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

variable (P : Config)

open Fintype

set_option synthInstance.maxSize 1024 in
abbrev Nodes := P.B.W → P.Zn

set_option synthInstance.maxSize 1024 in
def char (a : P.Znˣ) (x : P.Nodes) : AddChar P.Nodes ℂ where
  toFun y := ZMod.stdAddChar (a.val * (x ⬝ᵥ y))
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

set_option synthInstance.maxSize 1024 in
lemma char_injective (a : P.Znˣ) : Function.Injective (P.char a) := by
  intro x y h
  ext i
  have hx : P.char a x (Pi.single i 1) = P.char a y (Pi.single i 1) := h ▸ rfl
  change ZMod.stdAddChar _ = ZMod.stdAddChar _ at hx
  simpa using a.mul_right_inj.mp (ZMod.injective_stdAddChar hx)

set_option synthInstance.maxSize 1024 in
def charEquiv (a : P.Znˣ) : P.Nodes ≃ AddChar P.Nodes ℂ :=
  .ofBijective _ ((bijective_iff_injective_and_card _).mpr
    ⟨P.char_injective a, (dft P.Nodes).card.symm⟩)

set_option synthInstance.maxSize 1024 in
def fourier (a : P.Znˣ) : Coord P.B.Label P.B.Label ℂ :=
  ((dft P.Nodes).kronecker (.refl ℂ P.Pad)).reindex
    (.prodCongr (P.charEquiv a).symm (.refl _)) (.refl _)

set_option synthInstance.maxSize 1024 in
lemma fourier_small (a : P.Znˣ) : (P.fourier a).Small 0 := by
  apply Coord.Small.reindex
  simpa using (dft_small P.Nodes).kronecker (Coord.refl_small (m := P.Pad))

set_option synthInstance.maxSize 1024 in
def shiftLabel (u : P.Nodes) : Equiv.Perm P.B.Label :=
  .prodCongr (Equiv.addRight u) (.refl _)

set_option synthInstance.maxSize 1024 in
lemma fourier_change (a : P.Znˣ) (u : P.Nodes) (w : P.Pad → ℂ) :
    (P.fourier a).change (P.fourier a)
        (basisMap ℂ (P.shiftLabel u) * diagonal (fun x => w x.2)) =
      diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ u)) * w x.2) := by
  classical
  rw [fourier, ← reindex_refl_refl (_ * _), Coord.reindex_change]
  rw [show (P.shiftLabel u : P.B.Label → _) = fun x => (x.1 + u,x.2) from rfl]
  rw [dft_change_idle_weight]
  ext x y
  simp only [reindex_apply, submatrix_apply, diagonal_apply, EmbeddingLike.apply_eq_iff_eq]
  rfl

set_option synthInstance.maxSize 1024 in
/-- Interpolation nodes. -/
def node (E : P.B.W → ℂ) (x : P.Nodes) : ℂ := E ⬝ᵥ fun i => (x i).val

set_option synthInstance.maxSize 1024 in
abbrev Sep (E : P.B.W → ℂ) := Function.Injective (P.node E)

variable {E : P.B.W → ℂ} (hE : P.Sep E)

set_option synthInstance.maxSize 1024 in
def disk (hE : P.Sep E) : Grid.Disk P.pages P.Pad P.B.Label where
  tag := Prod.snd
  val x := P.node E x.1
  card t := by
    let e : {x : P.B.Label // x.2 = t} ≃ P.Nodes :=
      ⟨fun x => x.1.1, fun x => ⟨(x,t),rfl⟩, fun x => by simp [← x.2], fun _ => rfl⟩
    rw [card_congr e, card_fun, ZMod.card, pages]
  separates h e := Prod.ext (hE e) h

set_option synthInstance.maxSize 1024 in
/-- Basis for a central cell. -/
def wave (hE : P.Sep E) (a : P.Znˣ) : Coord P.L.Line P.B.Label ℂ :=
  (P.disk hE).coord.comp (P.fourier a).symm

set_option synthInstance.maxSize 1024 in
lemma wave_small {h : ℝ} (ht : Grid.Tame h (P.node E)) (a : P.Znˣ) :
    (P.wave hE a).Small (P.pages * (2 * h + 1) + Real.log (card P.B.Label)) := by
  rw [wave, ← add_zero (_ * _)]
  refine ((P.disk hE).small (fun t => ?_)).comp (P.fourier_small a).symm
  refine ⟨ht.nonneg, fun x => ht.norm_le _, fun x y hxy => ht.sep _ _ (fun he => hxy ?_)⟩
  exact Subtype.ext (Prod.ext he (x.2.trans y.2.symm))

set_option synthInstance.maxSize 1024 in
abbrev Short (o : P.B.W → ℤ) :=
  ∀ i, 3 * |(o i : ℝ)| ≤ P.dust * P.B.n

set_option synthInstance.maxSize 1024 in
lemma wave_decode (a : P.Znˣ) (o : P.B.W → ℤ) (ho : P.Short o) (w : P.Pad → ℂ) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE a).symm.change (P.wave hE a).symm
        (Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ o)) ⊗ₖ diagonal w))
      (diagonal (fun x => ZMod.stdAddChar (a.val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ o))) * w x.2)) := by
  classical
  rw [← P.fourier_change, wave, Coord.comp_symm_eq, Coord.comp_change, Coord.symm_symm]
  apply RankErr.change
  let move := P.shiftLabel ((Int.castRingHom P.Zn ∘ o))
  let good (x : P.B.Label) :=
    P.node E (move x).1 = P.node E x.1 + E ⬝ᵥ (Int.castRingHom ℂ ∘ o)
  rw [← Matrix.one_mul (diagonal w), ← basisMap_id]
  refine (P.disk hE).rankErr_weight _ id w move good (fun _ _ => rfl) (fun _ h => h) ?_
  refine Carry.many_full move Prod.fst (fun _ => o) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => ho) (fun x hx => ?_)
  unfold good
  rw [node, node, ← dotProduct_add]
  refine congrArg _ (funext fun i => ?_)
  simp only [Pi.add_apply, Function.comp_apply, Int.coe_castRingHom]
  exact_mod_cast hx i

variable (m : P.Mode) (i : P.B.Island) (k : P.B.Slot)

set_option synthInstance.maxSize 1024 in
/-- Cell phase as a function of the probe. -/
def echo (u : P.B.I i → ℤ) (v : P.V → ℤ) (r : P.B.I i → P.Zn) :=
  ZMod.stdAddChar ((P.freq m).val * (r ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.arg i u v))))

set_option synthInstance.maxSize 1024 in
lemma sense_cell (u v) (h : P.Short (P.offset i k u v)) :
    RankErr (card P.B.W * P.dust)
      ((P.wave hE (P.freq m)).symm.change (P.wave hE (P.freq m)).symm
        ((P.sys E m.σ).step (P.select i k u *ᵥ v)))
      (diagonal (fun x => P.echo m i u v (P.B.probe m.pad i k x))) := by
  let w (t : P.Pad) := P.echo m i u v (m.pad i t)
  have padshift :
      P.padC (P.cyc m.σ)
        ((P.twist m.σ).val *ᵥ (Int.castRingHom P.Zn ∘ (P.select i k u *ᵥ v))) = diagonal w := by
    rw [padC]
    simp_rw [P.pad_select i k u v m, ← mul_assoc]
    rfl
  have eq (x : P.B.Label) :
      P.echo m i u v (P.B.probe m.pad i k x) =
        ZMod.stdAddChar ((P.freq m).val * (x.1 ⬝ᵥ (Int.castRingHom P.Zn ∘ (P.offset i k u v)))) * w x.2 := by
    rw [echo, Board.probe, add_dotProduct, mul_add, AddChar.map_add_eq_mul,
      offset, cast_mulVec, dotProduct_mulVec]
    rfl
  have hs :
      (P.sys E m.σ).step (P.select i k u *ᵥ v) =
        Grid.shift P.pages (E ⬝ᵥ (Int.castRingHom ℂ ∘ (P.offset i k u v))) ⊗ₖ diagonal w := by
    rw [← padshift, ← link_select]
    rfl
  rw [hs]
  simp_rw [eq]
  exact P.wave_decode hE _ _ h w

set_option synthInstance.maxSize 1024 in
def fee := P.L.book.waste + card P.L.Cell * (card P.B.W * P.dust)

set_option synthInstance.maxSize 1024 in
lemma fee_nonneg : 0 ≤ P.fee := by
  have := P.L.book.waste_nonneg
  have h : 0 ≤ P.dust := by unfold dust; positivity
  unfold fee; positivity

set_option synthInstance.maxSize 1024 in
abbrev Hits (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :=
  ∀ a c, P.Short (P.offset i k (u a) (y.col c))

set_option synthInstance.maxSize 1024 in
/-- Echo product as a function of reads. -/
def response (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) (r : P.B.Reads i) :=
  ∏ c : P.L.Cell, P.echo m i (u c.2) (y.col c.1) (r c.swap)

set_option synthInstance.maxSize 1024 in
def diagResponse (u : P.B.Row → P.B.I i → ℤ) (y : P.L.YDir ℤ) :
    Matrix P.Model P.Model ℂ :=
  diagonal fun z => P.response m i u y (P.B.reads m.pad i k (z.2 ∘ Prod.swap))

set_option synthInstance.maxSize 1024 in
def sonde (hE : P.Sep E) (m : P.Mode) :=
  P.L.grid (P.wave hE (P.freq m))

set_option synthInstance.maxSize 1024 in
lemma sense (u y) (h : P.Hits i k u y) :
    RankErr P.fee
      ((P.sonde hE m).symm.change (P.sonde hE m).symm ((P.sys E m.σ).ZB (P.x i k u * y)))
      (P.diagResponse m i k u y) := by
  have hc (c : P.L.Cell) := P.sense_cell hE m i k (u c.2) (y.col c.1) (h _ _)
  have hh := (P.sys E m.σ).decode_ZB _ (P.x i k u * y) _ hc
  rw [onCells_diagonal] at hh
  exact hh

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

end
end
end
