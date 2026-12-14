import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part110Save

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Lift.Drive
section

/-!
# Drive specialization

Ask the drive for the representation on the completed register,
moving all columns at once by its linear action on the carrier.
Use this for the arithmetic H letter. At reference, the excitation
acts as in `refMotion`. At a saving place get a motion as required
for `save_decodes`, using covariance of the arithmetic gates and
the tile-local description.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

variable (P : Config)

set_option synthInstance.maxSize 1024 in
/-- Drive representation requested. -/
def rep : AGL P.s.ι ℂ →* Matrix P.L.Leaf P.L.Leaf ℂ where
  toFun g := P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d g).val)
  map_one' := by simp
  map_mul' := by
    intro g h
    rw [map_mul, Units.val_mul, Book.H_mul, ← mul_kronecker_mul, Matrix.one_mul]

set_option synthInstance.maxSize 1024 in
/-- Complexity parameter for the drive. -/
def repCost := P.B.n ^ (P.B.b ^ 5)

set_option synthInstance.maxSize 1024 in
abbrev Instrument (m : ℕ) := Gate P.s.V P.deck P.rep 1 P.cost P.A P.repCost m

set_option synthInstance.maxSize 1024 in
lemma rep_dR (E) (σ) (g : AGL P.s.ι ℤ) :
    P.rep (P.s.V.dR g) =
      P.L.book.H (1 ⊗ₖ (P.sys E σ).lin (AGL.sym P.s.d g)) := by
  have he : P.s.V.dR g =
      AGL.linear P.s.V.P * AGL.map (Int.castRingHom ℂ) g * (AGL.linear P.s.V.P)⁻¹ := rfl
  change P.L.book.H (1 ⊗ₖ (AGL.sym P.s.d (P.s.V.dR g)).val) = _
  rw [he, map_mul, map_mul, map_inv, ← AGL.map_sym]
  rfl

open Fintype

set_option synthInstance.maxSize 1024 in
abbrev Band (m : ℕ) := P.deck.State m P.L.Leaf

set_option synthInstance.maxSize 1024 in
def std (m : ℕ) (b : Bool) : Matrix (P.Band m) (P.Band m) ℂ :=
  P.deck.ideal P.s.V P.rep m (P.pulse b).1

set_option synthInstance.maxSize 1024 in
def shiftBand (m : ℕ) (σ : P.Gal) : Equiv.Perm (P.Band m) :=
  .prodCongr (.prodCongr (P.deck.gal σ) (.refl _)) (.refl _)

variable {m : ℕ} (g : P.Instrument m) (E : P.B.W → ℂ) (b : Bool)

set_option synthInstance.maxSize 1024 in
def mech : P.GateMat m qbar := P.L.inflate (g.mat (P.pulse b))

set_option synthInstance.maxSize 1024 in
lemma mat_gal (σ : P.Gal) :
    (g.mat (P.pulse b)).map (P.emb σ) =
      reindex (P.shiftBand m σ).symm (P.shiftBand m σ).symm
        ((g.mat (P.pulse b)).map qbar.val) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  exact congrArg (qbar.val) (g.invariant _ σ h' i' j' h i j)

set_option synthInstance.maxSize 1024 in
lemma mat_ref :
    MatSmall (-(m : ℝ))
      ((g.mat (P.pulse b)).map qbar.val - P.std m b) := by
  simpa only [std, Nat.cast_one, one_mul] using g.ref (P.pulse b)

set_option synthInstance.maxSize 1024 in
lemma mech_small (σ : P.Gal) {t : ℝ} (h : MatSmall t (P.std m b)) :
    MatSmall (max (-(m : ℝ)) t + 1) ((P.mech g b).map (P.emb σ)) := by
  rw [mech, map_inflate, mat_gal]
  have hm := (P.mat_ref g b).add h
  rw [sub_add_cancel] at hm
  exact P.L.small_inflate (hm.reindex _ _)

set_option synthInstance.maxSize 1024 in
/-- Relative rank times dimension. -/
def rel (m : ℕ) : ℝ := P.rate * card (P.State m)

set_option synthInstance.maxSize 1024 in
lemma rel_nonneg : 0 ≤ P.rel m := mul_nonneg P.rate_pos.le (by positivity)

set_option synthInstance.maxSize 1024 in
/-- At reference, explains the motion by wire+transport. -/
lemma std_eq :
    P.std m b = (P.sys E 1).bare (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) := by
  ext ⟨⟨h',i'⟩,j'⟩ ⟨⟨h,i⟩,j⟩
  simp only [std, Deck.ideal, WeylSystem.bare, of_apply, basisMap_apply]
  rw [P.rep_dR E 1, move]
  simp [jump]

set_option synthInstance.maxSize 1024 in
lemma ref_wire :
    P.refMotion m E b =
      (P.sys E 1).wire (basisMap ℂ (P.jump m b)) (fun _ _ => P.move b) :=
  WeylSystem.refH_wire ..

set_option synthInstance.maxSize 1024 in
lemma near_ref :
    Near (P.rel m) (-(m : ℝ)) ((P.mech g b).map (P.emb 1)) (P.refMotion m E b) := by
  rw [mech, map_inflate, ref_wire, WeylSystem.wire, ← std_eq]
  apply near_inflate
  exact (P.mat_ref g b).near.mono (mul_nonneg P.rate_pos.le (by positivity)) le_rfl

variable (M : P.Mode)

set_option synthInstance.maxSize 1024 in
private lemma locate (A : Matrix (P.Band m) (P.Band m) ℂ)
    (hA : P.deck.Localizes P.s.V P.rep P.A A) :
    ∃ c : Matrix (P.Spine m) (P.Spine m) ℂ,
      (∀ j i, c j i ≠ 0 →
        (P.chart m M.σ).center j = (P.chart m M.σ).center i) ∧
      reindex (P.shiftBand m M.σ).symm (P.shiftBand m M.σ).symm A =
        (P.sys E M.σ).bare c (P.chart m M.σ).edge := by
  choose c hc hc' using (fun j i : P.Spine m =>
    hA (P.deck.gal M.σ j.1) j.2 (P.deck.gal M.σ i.1) i.2)
  refine ⟨.of c, fun j i hn => ?_, ?_⟩
  · rw [chart_center, chart_center, hc j i hn]
  · ext ⟨j',k'⟩ ⟨j,k⟩
    refine (hc' j' j k' k).trans ?_
    rw [P.rep_dR E M.σ, map_mul, map_inv]
    rfl

set_option synthInstance.maxSize 1024 in
lemma near_save :
    ∃ w : P.Wire m, P.Respects m M w ∧
      ∀ b, Near (P.rel m) (-(P.A * (m : ℝ)))
        ((P.mech g b).map (P.emb M.σ)) (P.saveMotion m E M w b) := by
  choose A loc near using (fun b => g.loc (P.pulse b) P.A2 le_rfl (P.pulse b).2)
  choose c hc he using (fun b => P.locate E M _ (loc b))
  refine ⟨c, hc, fun b => ?_⟩
  rw [mech, map_inflate, mat_gal, saveMotion, WeylSystem.wire, ← he]
  apply near_inflate
  rw [rate, mul_comm, ← div_eq_mul_inv]
  exact (near b).reindex _ _

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

end
end
end
