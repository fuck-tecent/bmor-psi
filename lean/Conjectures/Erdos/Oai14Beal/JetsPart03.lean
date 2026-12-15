import Conjectures.Erdos.Oai14Beal.ABCPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart01
import Conjectures.Erdos.Oai14Beal.JetBoundsPart03
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Conjectures.Erdos.Oai14Beal.PowerPricePart01
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart03
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithLocal
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.WittVector.Identities

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Jets/Over.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open NumberField
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (A : Type) [CommRing A]

def Over := A ⊗[ℤ] 𝓞 K
deriving CommRing

namespace Over

variable {K A}

def l : A →+* Over K A := algebraMap A (A ⊗[ℤ] 𝓞 K)
def r : 𝓞 K →+* Over K A := Algebra.TensorProduct.includeRight.toRingHom

abbrev Ix (K : Type) [Field K] [NumberField K] := Fin (Module.finrank ℚ K)

def basis (K : Type) [Field K] [NumberField K] : Module.Basis (Ix K) ℤ (𝓞 K) :=
  (Module.finBasis ℤ (𝓞 K)).reindex (finCongr (RingOfIntegers.rank K))

def equiv : Over K A ≃+ (Ix K → A) :=
  ((basis K).baseChange A).equivFun.toAddEquiv

def proj (i : Ix K) : Over K A →+ A :=
  (Pi.evalAddMonoidHom (fun _ => A) i).comp equiv.toAddMonoidHom

instance [Finite A] : Finite (Over K A) := Finite.of_equiv _ equiv.symm.toEquiv

lemma proj_r (i : Ix K) (z : 𝓞 K) :
    proj i (r z) = ((basis K).equivFun z i : A) := by
  change ((basis K).baseChange A).repr (1 ⊗ₜ[ℤ] z) i = _
  rw [Module.Basis.baseChange_repr_tmul, zsmul_eq_mul, mul_one]
  rfl

lemma proj_l_mul (i : Ix K) (a : A) (x : Over K A) :
    proj i (l a * x) = a * proj i x := by
  unfold Over at x
  change ((basis K).baseChange A).repr (algebraMap A _ a * x) i = _
  rw [← Algebra.smul_def, map_smul]
  rfl

lemma sum (x : Over K A) :
    ∑ i, l (proj i x) * r (basis K i) = x := by
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (((basis K).baseChange A).sum_repr x)
  rw [Module.Basis.baseChange_apply]
  exact (Algebra.smul_def (proj i x) ((1 : A) ⊗ₜ[ℤ] basis K i)).symm

lemma proj_mul_left (i : Ix K) (x y : Over K A) :
    proj i (x * y) = ∑ j, proj j y * proj i (x * r (basis K j)) := by
  conv_lhs => rw [← sum y, Finset.mul_sum, map_sum]
  simp_rw [mul_left_comm x, proj_l_mul]

section

omit [NumberField K]
variable {B : Type} [CommRing B] (f : A →+* B) (g : 𝓞 K →+* B)

def lift : Over K A →+* B :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => Commute.all ..)).toRingHom

private lemma lift_tmul (x : A) (z : 𝓞 K) :
    lift f g (x ⊗ₜ[ℤ] z) = f x * g z :=
  Algebra.TensorProduct.lift_tmul ..

lemma lift_l (x : A) : lift f g (l x) = f x := by
  change lift f g (x ⊗ₜ[ℤ] 1) = _
  rw [lift_tmul, map_one, mul_one]

lemma lift_r (x : 𝓞 K) : lift f g (r x) = g x := by
  change lift f g (1 ⊗ₜ[ℤ] x) = _
  rw [lift_tmul, map_one, one_mul]

end

variable {n : ℕ}

def literal (hn : (n : A) = 0) : ModO K n →+* Over K A :=
  ModO.lift r (by rw [← map_natCast l, hn, map_zero])

omit [NumberField K] in
lemma literal_modO (hn : (n : A) = 0) (x : 𝓞 K) :
    literal hn (modO n x) = r x :=
  ModO.lift_modO ..

lemma literal_proj (hn : (n : A) = 0) (f : ZMod n →+* A) (x : ModO K n) (i : Ix K) :
    proj i (literal hn x) = f (ModO.equiv (basis K) n x i) := by
  obtain ⟨x,rfl⟩ := modO_surjective x
  rw [literal_modO, proj_r, ModO.equiv_modO, map_intCast]

end Over
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/LateGhost.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

def Red (k : ℕ) (R : Type) [CommRing R] := R ⧸ Ideal.span {(k : R)}
deriving CommRing

namespace Red

variable {R : Type} [CommRing R]
variable (k : ℕ)

def mk : R →+* Red k R := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk k (R := R)) := Ideal.Quotient.mk_surjective

variable {k}

instance [Finite R] : Finite (Red k R) := Finite.of_surjective _ (surj k)

@[simp] lemma mk_eq_zero {x : R} : mk k x = 0 ↔ (k : R) ∣ x :=
  Ideal.Quotient.eq_zero_iff_dvd ..

@[simp] lemma cast_self : (k : Red k R) = 0 := by
  rw [← map_natCast (mk k), mk_eq_zero]

end Red
end OAI.NumberTheory.Beal.Jets

namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

lemma map_surj (f : R →+* T) (hf : Function.Surjective f) :
    Function.Surjective (map (p := p) (s := n) f) := by
  intro x
  refine ⟨⟨fun j => Function.surjInv hf (x.slot j)⟩, ext (fun _ => Function.surjInv_eq ..)⟩

lemma slot_p_pow (hp : (p : R) = 0) (i : ℕ) (j : Fin n) :
    ((p : W p n R)^i).slot j = if j.val = i then 1 else 0 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim ..
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← map_natCast ofFull, ← map_pow, slot_ofFull]
  split
  · subst i; exact WittVector.coeff_p_pow ..
  · rename_i h; exact WittVector.coeff_p_pow_eq_zero _ _ h

lemma p_pow_final (hp : (p : R) = 0) :
    (p : W p (n+1) R)^n = final 1 :=
  ext (slot_p_pow hp _)

lemma cast_p_pow (hp : (p : R) = 0) :
    ((p^n : ℕ) : W p n R) = 0 := by
  apply W.ext; intro j
  rw [Nat.cast_pow, slot_p_pow hp, slot_zero, ite_eq_right j.isLt.ne]

private lemma ker_late (h : n ≤ m+1) :
    RingHom.ker ((map (Red.mk p)).comp (trunc h)) ≤
      RingHom.ker ((Red.mk (p^n)).comp (ghost (p := p) (R := R))) := by
  intro x hx
  rw [RingHom.mem_ker, RingHom.comp_apply] at hx ⊢
  rw [Red.mk_eq_zero, Nat.cast_pow, ghost_def]
  refine Finset.dvd_sum fun i _ => ?_
  by_cases hi : i.val < n
  · have hh := congrArg (fun y => y.slot (⟨_,hi⟩ : Fin n)) hx
    rw [slot_map, slot_trunc, slot_zero, Red.mk_eq_zero] at hh
    have hl : m - i.val < p ^ (m - i.val) :=
      Nat.lt_pow_self (Fact.out (p := p.Prime)).one_lt
    refine (pow_dvd_pow _ (show n ≤ i.val + p ^ (m - i.val) by omega)).trans ?_
    rw [pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hh _)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hi)) _

def late (h : n ≤ m+1) : W p n (Red p R) →+* Red (p^n) R :=
  RingHom.liftOfSurjective ((map (Red.mk p)).comp (trunc h))
    ((map_surj _ (Red.surj _)).comp (trunc_surjective h))
    ⟨_, ker_late h⟩

lemma late_trunc (h : n ≤ m+1) (x : W p (m+1) R) :
    late h (map (Red.mk p) (trunc h x)) = Red.mk (p^n) (ghost x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma late_teich (h : n ≤ m+1) (x : R) :
    late (p := p) h (teich (Red.mk p x)) = Red.mk (p^n) (x ^ (p^m)) := by
  simpa using late_trunc (p := p) h (teich x)

lemma teich_dvd_of_reduction {r : R} (hr : r ^ (p^n) ∣ (p : R))
    (x : W p n R) (hx : map (Red.mk p) x = 0) : teich r ∣ x := by
  have hd (i : Fin n) : r ^ (p^i.val) ∣ x.slot i := by
    refine (pow_dvd_pow _ (Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos i.isLt.le)).trans
      (hr.trans ?_)
    rw [← Red.mk_eq_zero, ← slot_map, hx, slot_zero]
  choose y hy using hd
  refine ⟨mk y, ?_⟩
  apply W.ext; intro
  rw [slot_teich_mul]
  exact hy _

end OAI.NumberTheory.ABC.Witt.W

end
end
end

/- OAI/NumberTheory/Beal/Jets/WittGerm.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

private def germIdeal : Ideal (∀ i, X i) := {
  carrier := {x | ∀ᶠ i in u, x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  , add_mem' := by
    intro x y hx hy
    exact (hx.and hy).mono fun i hi => by simp [hi]
  smul_mem' := by
    intro c x hx
    exact hx.mono fun i hi => by simp [hi]
}

def GermRing : Type :=
  (∀ i, X i) ⧸ germIdeal u X
deriving CommRing

namespace GermRing

variable {X}

def mk : (∀ i, X i) →+* GermRing u X := Ideal.Quotient.mk _

lemma surj : Function.Surjective (mk u (X := X)) :=
  Ideal.Quotient.mk_surjective

variable {u}

lemma eq_zero {x : ∀ i, X i} :
    mk u x = 0 ↔ ∀ᶠ i in u, x i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

lemma eq {x y : ∀ i, X i} :
    mk u x = mk u y ↔ ∀ᶠ i in u, x i = y i := by
  rw [← sub_eq_zero, ← map_sub, eq_zero]
  simp [sub_eq_zero]

lemma cast_zero {n : ℕ} (h : ∀ i, (n : X i) = 0) :
    (n : GermRing u X) = 0 := by
  rw [← map_natCast (mk u), eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

def map (f : ∀ i, X i →+* Y i) : GermRing u X →+* GermRing u Y :=
  Ideal.Quotient.lift _ ((mk u).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom X i)))
    (fun _ hx => eq_zero.mpr (hx.mono fun i hi => (congrArg (f i) hi).trans (map_zero _)))

@[simp] lemma map_mk (f : ∀ i, X i →+* Y i) (x : ∀ i, X i) :
    map f (mk u x) = mk u (fun i => f i (x i)) := by
  rw [map]
  exact Ideal.Quotient.lift_mk ..

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private def rawW : W p n (∀ i, X i) →+* GermRing u (fun i => W p n (X i)) :=
  (mk u).comp (RingHom.pi fun i => W.map (Pi.evalRingHom X i))

private def descW : W p n (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  RingHom.liftOfSurjective (W.map (p := p) (s := n) (mk (X := X) u))
    (W.map_surj (p := p) (n := n) (mk (X := X) u) (surj u (X := X))) ⟨rawW, by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    have h : ∀ᶠ i in u, ∀ j, x.slot j i = 0 := by
      refine eventually_all.mpr fun j => eq_zero.mp ?_
      rw [← W.slot_map, hx, W.slot_zero]
    exact eq_zero.mpr (h.mono fun i hi => W.ext fun j => (hi j).trans (W.slot_zero _).symm)⟩

private lemma descW_map (x : W p n (∀ i, X i)) :
    descW (W.map (mk u) x) = rawW x :=
  RingHom.liftOfSurjective_comp_apply ..

def witt : WittVector p (GermRing u X) →+* GermRing u (fun i => W p n (X i)) :=
  descW.comp W.ofFull

lemma witt_teich (x : ∀ i, X i) :
    witt (n := n) (WittVector.teichmuller p (mk u x)) =
      mk u (fun i => W.teich (x i)) := by
  change descW (W.teich (mk u x)) = _
  rw [← W.map_teich, descW_map, rawW]
  simp only [RingHom.comp_apply]
  refine congrArg (mk u) (funext fun i => W.map_teich (Pi.evalRingHom X i) x)

end GermRing
end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/Jets/BuildProfile.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open Cone ProbeCalculus Profile Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {p : Nat.Primes} {b : Budget p}
variable {A X Y : ι → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

structure Tracks (P : Strip b → BProbe L I X) : Prop where
  ceil {t g} : g.Ceil t → (P g).Ceil t
  sup {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → P h = P f ⊔ P g
  cool {f g t} : 0 ≤ t → (∀ r, 0 < r → g r = max 0 (f r - t)) → (P f).cool t = P g
  curved : Curved P

lemma read_atom_pull (P : BProbe L I Y) (f : ∀ i, X i →+ Y i) (x : ∀ i, A i → X i) :
    ((P.pull f).raw.read x : Read L (fun i => Env.atom I (A i))) =
      P.raw.read (fun i a => f i (x i a)) := by
  refine Read.ext fun W v hv => ?_
  have ⟨ht,ha⟩ := World.assigns_atom.mp hv
  rw [World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      World.sees_read (Eventually.of_forall fun _ => Env.typed_atom),
      BProbe.has_pull, and_iff_right (World.has_tap.mpr ⟨ht.map x,ha.map x⟩)]

variable {P : Strip b → BProbe L I Y}

lemma curved_pull (hp : Curved P) (f : ∀ i, X i →+ Y i) :
    Curved (fun g => (P g).pull f) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [read_atom_pull]
  exact hp hc _

lemma Tracks.pull (hp : Tracks P) (f : ∀ i, X i →+ Y i) :
    Tracks (fun g => (P g).pull f) where
  ceil hc := (hp.ceil hc).pull hc.nonneg f
  sup hs := by rw [hp.sup hs, BProbe.pull_sup]
  cool ht hc := by rw [BProbe.cool_pull, hp.cool ht hc]
  curved := curved_pull hp.curved f

lemma curved_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Curved (fun g => (P g).pull f)) : Curved P := by
  intro _ _ _ _ hc _ _ _ x
  simpa only [read_atom_pull, Function.surjInv_eq]
    using hp hc (fun i a => Function.surjInv (hf i) (x i a))

lemma tracks_of_pull {f : ∀ i, X i →+ Y i} (hf : ∀ i, Function.Surjective (f i))
    (hp : Tracks (fun g => (P g).pull f)) : Tracks P where
  ceil {t g} hc := Probe.le_iff.mpr fun W _ hy => by
    simpa only [Function.surjInv_eq] using (BProbe.has_pull.mp
      ((BProbe.tap_map hy (fun i => Function.surjInv (hf i))).mono (hp.ceil hc))).2
  sup hs := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [BProbe.pull_sup]
    exact hp.sup hs)
  cool ht hc := (BProbe.pull_inj f (Eventually.of_forall hf)).mp (by
    rw [← BProbe.cool_pull]
    exact hp.cool ht hc)
  curved := curved_of_pull hf hp.curved

variable {Q : Strip b → BProbe L I Y}

lemma curved_sup (hp : Curved P) (hq : Curved Q) :
    Curved (fun g => P g ⊔ Q g) := by
  intro _ _ _ _ hc _ _ _ x
  simp only [BProbe.raw_sup, Probe.read_sup (Eventually.of_forall fun _ => Env.typed_atom)]
  exact (hp hc x).sup (hq hc x)

lemma Tracks.join (hp : Tracks P) (hq : Tracks Q) :
    Tracks (fun g => P g ⊔ Q g) where
  ceil hc := (hp.ceil hc).sup (hq.ceil hc)
  sup hs := by rw [hp.sup hs, hq.sup hs, sup_sup_sup_comm]
  cool ht hc := by rw [BProbe.cool_sup, hp.cool ht hc, hq.cool ht hc]
  curved := curved_sup hp.curved hq.curved

lemma tracks_bot : Tracks (fun _ : Strip b => (⊥ : BProbe L I X)) where
  ceil hc := BProbe.ceil_bot hc.nonneg
  sup _ := (sup_idem _).symm
  cool _ _ := BProbe.cool_bot _
  curved := by intro _ _ _ _ _ _ _ _ _; exact Read.interp_refl _ _

lemma tracks_finset_sup {D : Type*} (s : Finset D) {F : D → Strip b → BProbe L I X}
    (h : ∀ d, Tracks (F d)) : Tracks (fun g => s.sup (fun d => F d g)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using tracks_bot
  | @insert d s _ ih => simpa only [Finset.sup_insert] using (h d).join ih

end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/Project.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ a : ℝ} {Z : ScaledModel v κ} {b : Budget v.resPrime}

structure Project (Z : ScaledModel v κ) (b : Budget v.resPrime) (a : ℝ) (S : Shape)
    {Y : Z.ι → Type} [∀ j, CommRing (Y j)]
    (q : ∀ j, S.X (Z.R j) →+ Y j) : Prop where
  pos : 0 < a
  surj (j) : Function.Surjective (q j)
  mul : ∃ β : Shape.Bilin S S S, ∀ j x y, q j (β.f x y) = q j x * q j y
  kills (I : Sector) (g : Strip b) (W : World Z.series) (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Probe.tap 0 : Probe Z.series I _) x → (∀ j ω, q j (x j ω) = 0) →
    W.Has (Z.win I S 0 (fun r => g (r/a))) x

lemma radial_strip (ha : 0 < a) (g : Strip b) : Radial 0 (fun r => g (r/a)) := by
  simpa only [div_eq_inv_mul] using g.win.toRadial.dilate (inv_pos.mpr ha)

lemma energy_strip (ha : 0 < a) {g : Strip b} {E E' : ℝ}
    (hg : g.Low E) (h : a * E ≤ E') (r : ℝ) (hr : 0 < r) :
    r * (g (r/a) - 0) ≤ E' := by
  rw [sub_zero]
  refine le_trans ?_ h
  simpa only [← mul_assoc, mul_div_cancel₀ _ ha.ne'] using
    mul_le_mul_of_nonneg_left (hg _ (div_pos hr ha)) ha.le

namespace Project

variable [Z.WindowLaws]
variable {I : Sector} {S : Shape}
variable {Y : Z.ι → Type} [∀ j, CommRing (Y j)] [∀ j, Finite (Y j)]
variable {q : ∀ j, S.X (Z.R j) →+ Y j} (P : Project Z b a S q)

private lemma tracks_win (ha : 0 < a)
    {F : Strip b → BProbe Z.series I (fun j => S.X (Z.R j))}
    (h : ∀ g, (F g).raw = Z.win I S 0 (fun r => g (r/a))) : Tracks F where
  ceil {t g} hc := by
    rw [BProbe.Ceil, h]
    exact Z.win_le_tap (radial_strip ha g) (fun _ hr => hc _ (div_pos hr ha))
  sup {f g k} hs := by
    apply BProbe.raw_injective
    rw [BProbe.raw_sup, h, h, h, Z.win_sup (radial_strip ha f) (radial_strip ha g),
      show k = f ⊔ g from Strip.ext_pos hs]
    rfl
  cool {f g t} ht hc := by
    apply BProbe.raw_injective
    have ht' : 0 + -t ≤ 0 := by simpa
    have hf := radial_strip ha f
    rw [BProbe.raw_cool _ ht, h, h, ← up_neg, Z.win_shift hf,
      ← up_zero, Z.win_raise (hf.shift _) ht']
    exact Z.win_congr ((hf.shift _).raise ht') (radial_strip ha g)
      (fun _ hr => (hc _ (div_pos hr ha)).symm)
  curved := by
    intro t f g k hc _ _ _ x
    rw [h, h, h]
    exact Z.interp_win (radial_strip ha f) (radial_strip ha g) (radial_strip ha k)
      hc.1 (fun _ hr => (hc.2 _ (div_pos hr ha)).le)
      (Eventually.of_forall fun _ => Env.typed_atom)

include P in
private lemma pull_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).pull 0 q =
      Z.win I S 0 (fun r => g (r/a)) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  refine le_antisymm (Probe.pull_push_le P.surj hf) (Probe.le_iff.mpr fun W x hx => ?_)
  obtain ⟨ht,hy⟩ := World.has_pull.mp hx
  obtain ⟨y,hy,he⟩ := (World.has_push P.surj).mp hy
  have hd := P.kills I g W (x-y) (ht.sub (hy.mono hf)) (fun j ω => by
    rw [Pi.sub_apply, Pi.sub_apply, map_sub, sub_eq_zero]
    exact congrFun (congrFun he.symm j) ω)
  simpa only [sub_add_cancel] using hd.add hy

include P in
private lemma len_push (I : Sector) (g : Strip b) :
    ((Z.win I S 0 (fun r => g (r/a))).push q).len =
      BProbe.scale Z.U I (Nat.card S.D * g.area) := by
  have hf := Z.tap_le_win_zero (S := S) (I := I) (radial_strip P.pos g)
  rw [← Probe.cap_zero, ← Probe.cap_pull_of_surjective q _
    (Probe.tap_le_push P.surj hf) (Eventually.of_forall P.surj), P.pull_push]
  simp only [div_eq_inv_mul]
  have h := inv_pos.mpr P.pos
  rw [Z.win_cap_zero (g.win.dilate h), logHaar_integral_mul h,
    mul_comm _ I.mass, mul_assoc, BProbe.scale_apply, Strip.area]

def heights (I : Sector) (g : Strip b) : BProbe Z.series I Y where
  raw := (Z.win I S 0 (fun r => g (r/a))).push q
  floor := Probe.tap_le_push P.surj (Z.tap_le_win_zero (radial_strip P.pos g))
  bd := ⟨_, (P.len_push I g).le⟩

lemma cap (I : Sector) (g : Strip b) :
    (P.heights I g).cap = Nat.card S.D * g.area := by
  apply BProbe.scale_inj Z.U I
  rw [BProbe.scale_cap]
  exact P.len_push I g

lemma pull (I : Sector) (g : Strip b) :
    ((P.heights I g).pull q).raw = Z.win I S 0 (fun r => g (r/a)) :=
  P.pull_push I g

lemma tracks (I : Sector) : Tracks (P.heights I) :=
  tracks_of_pull P.surj (tracks_win P.pos (P.pull I))

variable {W : World Z.series} {g : Strip b}

lemma has {x : W.Val Y} :
    W.Has (P.heights I g).raw x ↔
    ∃ x', W.Has (Z.win I S 0 (fun r => g (r/a))) x' ∧ (fun j ω => q j (x' j ω)) = x :=
  World.has_push P.surj

lemma has_focus (c : Cut) (g : Strip b)
    (x : W.Val (fun j => S.X (Z.R j))) :
    W.Has (Z.view c S 0 (fun r => g (r/a))) x ↔
      W.Has (Probe.tap 0 : Probe Z.series c.I _) x ∧
      W.Has ((P.heights c.J g).raw.focus c.I 0) (fun j ω => q j (x j ω)) := by
  rw [ScaledModel.view, up_zero, ← P.pull, BProbe.raw_pull, ← Probe.pull_focus _ _ _ c.le,
    World.has_pull]

lemma has_mul (z : ∀ j, Y j) {x : W.Val Y} (hx : W.Has (P.heights I g).raw x) :
    W.Has (P.heights I g).raw (fun j ω => z j * x j ω) := by
  obtain ⟨β,hβ⟩ := P.mul
  choose t ht using fun j => P.surj j (z j)
  obtain ⟨x,hx',rfl⟩ := P.has.mp hx
  obtain ⟨_,hy⟩ := World.has_pull.mp (hx'.mono (Z.win_pull_bilin_le (radial_strip P.pos g) β t))
  exact P.has.mpr ⟨_,hy,funext fun j => funext fun _ => by rw [hβ, ht]⟩

lemma gate (d : Angle) {f g h : Strip b} (he : Strip.Gate d f g h)
    {x y : W.Val Y} (hx : W.Has (P.heights d.left f).raw x)
    (hy : W.Has (P.heights d.right g).raw y) :
    W.Has ((P.heights d.mid h).raw.focus d.all 0) (x * y) := by
  have he' : EnergyLe d.left d.right d.mid f g h := by
    intro s hs t ht u hu _ _ _ _ _ hr ha hv
    obtain ⟨h₁,h₂⟩ := d.radii hs ht hu hr.le ha hv
    exact he hr ha h₁ h₂
  obtain ⟨β,hβ⟩ := P.mul
  obtain ⟨x',hx',rfl⟩ := P.has.mp hx
  obtain ⟨y',hy',rfl⟩ := P.has.mp hy
  have hz := Z.has_view_bilin (c := ⟨d.all,d.mid,d.mid_le⟩)
    (radial_strip P.pos f) (radial_strip P.pos g) (radial_strip P.pos h)
    d.left_le d.right_le
    (by simpa only [div_eq_inv_mul] using he'.dilate (inv_pos.mpr P.pos))
    β hx' hy'
  exact ((P.has_focus _ _ _).mp hz).2.congr
    (Eventually.of_forall fun _ => funext fun _ => hβ ..)

end Project
end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/WittView.lean -/
section
section

noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {Ω : World Z.series}
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}

lemma view_cap_of_integrable {S} (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c S a f).cap (up a) =
      Asymptotic.const Z.U (Nat.card S.D * c.J.mass * ∫ r, f r - a ∂logHaar) := by
  rw [Probe.cap, ← view_const]
  exact view_len_sub hf (.const _) hi

lemma view_pull_final (hf : Radial a f) :
    (Z.view c (W.shape p (n+1)) a f).pull (up a) (fun _ => W.final) =
      Z.view c .id a (fun r => f (((p : ℝ)^n)⁻¹ * r)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  simpa only [Nat.cast_one, Nat.cast_pow, one_div] using
    (Z.view_pull_unary (c := c) hf (W.final_op p n) (by positivity) one_pos
      (W.reflects_final p n))

lemma view_pull_trunc_le (hf : Radial a f) (h : m ≤ n) :
    (Z.view c (W.shape p m) a f).pull (up a) (fun _ => (W.trunc h).toAddMonoidHom) ≤
      Z.view c (W.shape p n) a f := by
  simpa only [Nat.cast_one, div_one, one_mul] using
    (Z.view_pull_unary_le (c := c) hf (W.trunc_op p h) one_pos one_pos)

lemma view_push_trunc_succ (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar) :
    (Z.view c (W.shape p (n+1)) a f).push (fun _ => (W.trunc n.le_succ).toAddMonoidHom) =
      Z.view c (W.shape p n) a f := by
  apply Probe.push_eq_of_exact (fun _ => W.final)
    (fun _ => W.trunc_surjective _) (fun _ => W.exact_final)
    (tap_le_view hf) (view_pull_trunc_le hf _)
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have ht : 0 < ((p : ℝ)^n)⁻¹ := by positivity
  rw [view_pull_final hf, view_cap_of_integrable hf hi, view_cap_of_integrable hf hi,
    view_cap_of_integrable (hf.dilate ht) ((logHaar_integrable_mul ht _).mpr hi),
    logHaar_integral_mul ht (fun r => f r - a), ← map_add]
  simp [add_mul]

lemma has_trunc_lift (hf : Radial a f) (hi : Integrable (fun r => f r - a) logHaar)
    {x} (hx : Ω.Has (Z.view c (W.shape p m) a f) x) (h : m ≤ n) :
    ∃ y, Ω.Has (Z.view c (W.shape p n) a f) y ∧ (fun j ω => W.trunc h (y j ω)) = x := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨x,hx,rfl⟩
  | succ n h ih =>
    obtain ⟨z,hz,rfl⟩ := ih
    rw [← view_push_trunc_succ hf hi,
      World.has_push (fun _ => W.trunc_surjective _)] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨y,hy,rfl⟩

lemma has_view_ghost (hf : Radial a f)
    {x} (hx : Ω.Has (Z.view c (W.shape p (n+1)) a (fun r => f (((p^n : ℕ) : ℝ) * r))) x) :
    Ω.Has (Z.view c .id a f) (fun j ω => W.ghost (x j ω)) := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have h := Z.view_pull_unary_le (c := c) hf (W.ghost_op p n) one_pos (by positivity)
  simp only [Nat.cast_one, div_one] at h
  exact (World.has_pull.mp (hx.mono h)).2

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/Jets/StageRings.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

abbrev T (n : ℕ) (j : Z.ι) := W (v.resPrime.val) n (Red (v.resPrime.val) (Z.R j))

abbrev X (j : Z.ι) := Over K (T Z b.n j)

abbrev Q (j : Z.ι) := Red ((v.resPrime.val)^b.n) (Z.R j)

lemma t_cast (n : ℕ) (j : Z.ι) : (((v.resPrime.val)^n : ℕ) : T Z n j) = 0 :=
  W.cast_p_pow Red.cast_self

def lit (j : Z.ι) : ModO K ((v.resPrime.val)^b.n) →+* X Z b j :=
  Over.literal (t_cast Z b.n j)

lemma lit_modO (j : Z.ι) (x : 𝓞 K) : lit Z b j (modO _ x) = Over.r x :=
  Over.literal_modO ..

def late (s : ℕ) (j : Z.ι) : T Z b.n j →+* Q Z b j :=
  W.late (show b.n ≤ (2*b.n+s)+1 by omega)

def branch (τ : Gal(K/ℚ)) (j : Z.ι) : 𝓞 K →+* Q Z b j :=
  (Red.mk _).comp ((Z.glob j).comp (MulSemiringAction.toRingHom _ _ τ⁻¹))

lemma branch_def (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    branch Z b τ j x = Red.mk _ (Z.glob j (τ⁻¹ • x)) := by
  rw [branch, RingHom.comp_apply, RingHom.comp_apply]
  simp

def listen (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) : X Z b j →+* Q Z b j :=
  Over.lift (late Z b s j) (branch Z b τ j)

@[simp] lemma listen_l (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : T Z b.n j) :
    listen Z b s τ j (Over.l x) = late Z b s j x :=
  Over.lift_l ..

@[simp] lemma listen_r (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    listen Z b s τ j (Over.r x) = branch Z b τ j x :=
  Over.lift_r ..

lemma listen_sum (s : ℕ) (τ : Gal(K/ℚ)) (j : Z.ι) (x : X Z b j) :
    listen Z b s τ j x =
      ∑ i, late Z b s j (Over.proj i x) * branch Z b τ j (Over.basis K i) := by
  conv_lhs => rw [← Over.sum x, map_sum]
  simp

end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/WittScale.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter
open OAI.NumberTheory.ABC.Witt Jets

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (L : ScaledModel v κ)
variable {x : ℂ_[v.resPrime.val]}

private def sample (f : ℕ → ℕ) (x : ℂ_[(v.resPrime.val)]) (j : L.ι) : L.R j :=
  L.red j (L.cp j.1 (f (LocalModel.prec j.2)) x)

private lemma cp_ne (h : x ≠ 0) (i n) : L.cp i n x ≠ 0 := by
  intro h0
  have hp : (0:ℝ) < ‖x‖ ^ L.t i := by positivity
  rwa [← L.av_cp i n, h0, map_zero, lt_self_iff_false] at hp

private lemma sample_dvd (hx : ‖x‖ ≤ 1) (h : x ≠ 0) (f g : ℕ → ℕ) :
    ∀ᶠ j in L.U, sample L f x j ∣ sample L g x j := by
  rw [L.eventually_iff]
  refine Eventually.of_forall fun i => ?_
  let c (n : ℕ) := L.cp i (g n) x / L.cp i (f n) x
  have hc (n : ℕ) : c n ∈ (L.lab i).O := by
    refine (L.lab i).mem_O_of_alg ?_ ?_
    · unfold c
      rw [map_div₀, L.av_cp, L.av_cp]
      exact div_self_le_one _
    · unfold c
      rw [div_eq_mul_inv]
      exact (L.cp_alg ..).mul (L.cp_alg ..).inv
  filter_upwards [(L.lab i).eventually_mem_S_seq c hc,
    (L.lab i).eventually_mem_S_seq (fun n => L.cp i (f n) x) (fun n => L.cp_mem_O i (f n) hx)] with k hc hk
  refine ⟨(L.lab i).red k (c (LocalModel.prec k)), ?_⟩
  unfold sample red; dsimp
  rw [← LocalModel.red_mul _ hk hc]
  simp [c, mul_div_cancel₀ _ (cp_ne L h _ _)]

lemma val_associated_sec (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    ∃ y, L.Val y (κ * (-Real.log ‖x‖)) ∧
      (∀ᶠ j in L.U, y j ∣ L.sec x j) ∧ (∀ᶠ j in L.U, L.sec x j ∣ y j) := by
  refine ⟨sample L (fun _ => 0) x, ?_, sample_dvd L hx h _ id, sample_dvd L hx h id _⟩
  refine ⟨fun i => L.cp i 0 x, Eventually.of_forall fun _ => ⟨L.cp_mem_O _ _ hx, cp_ne L h _ _⟩,
    Eventually.of_forall fun _ => rfl, ?_⟩
  apply (L.tendsto_bt.mul_const _).congr
  intro i
  rw [L.av_cp, Real.log_rpow (norm_pos_iff.mpr h), mul_assoc, mul_neg]

variable {L} [WindowLaws L]
variable {c : Cut} {a : ℝ} {f : ℝ → ℝ}
variable {n : ℕ} {Ω : World L.series}

lemma view_pull_witt_dvd (hf : Radial a f) {x y : ∀ j, L.R j}
    (h : ∀ᶠ j in L.U, x j ∣ y j) :
    (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (y j))) ≤
      (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (x j))) := by
  obtain ⟨z,hz⟩ : ∃ z : ∀ j, L.R j, ∀ᶠ j in L.U, y j = x j * z j := by
    choose! z hz using fun j (h : x j ∣ y j) => h
    exact ⟨z,h.mono hz⟩

  rw [Probe.le_iff]
  intro Ω u
  rw [World.has_pull, World.has_pull]
  rintro ⟨ht,hu⟩
  refine ⟨ht, (has_view_bilin_const hf (W.mul_op (v.resPrime.val) n) (fun j => W.teich (z j)) hu).congr ?_⟩
  filter_upwards [hz] with j hj
  funext ω
  change W.teich (z j) * (W.teich (x j) * u j ω) = W.teich (y j) * u j ω
  rw [hj, mul_comm (x j), map_mul, mul_assoc]

lemma view_pull_witt_sec (hf : Radial a f) (hx : ‖x‖ ≤ 1) (h : x ≠ 0) :
    (L.view c (W.shape (v.resPrime.val) n) a f).pull (up a) (fun j => .mulLeft (W.teich (L.sec x j))) =
      L.view c (W.shape (v.resPrime.val) n) a (fun r => max a (f r - (κ * (-Real.log ‖x‖)) / r)) := by
  obtain ⟨_,hv,h₁,h₂⟩ := val_associated_sec L hx h
  rw [le_antisymm (view_pull_witt_dvd hf h₁) (view_pull_witt_dvd hf h₂)]
  exact view_pull_scale hf hv

omit [WindowLaws L] in
private lemma pow_root (L : ScaledModel v κ) (n : ℕ) :
    ∃ y, L.Val y (κ * (Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n)) ∧
      ∀ᶠ j in L.U, y j ^ ((v.resPrime.val) ^ n) ∣ ((v.resPrime.val) : L.R j) := by
  have hp := pow_pos v.resPrime.prop.pos n
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq ((v.resPrime.val) : ℂ_[(v.resPrime.val)]) hp
  have hx₀ : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at hx
    exact (Nat.cast_ne_zero.mpr v.resPrime.prop.ne_zero) hx.symm
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg x) hp.ne', ← norm_pow, hx]
    exact (Local.norm_p_lt_one ..).le
  obtain ⟨y,hv,hd,_⟩ := val_associated_sec L hx₁ hx₀
  refine ⟨y, ?_, ?_⟩
  · have he := congrArg (fun x => Real.log ‖x‖) hx
    rw [norm_pow, Real.log_pow, Nat.cast_pow, Local.norm_p, Real.log_inv] at he
    have hp' : 0 < ((v.resPrime.val) : ℝ)^n := by exact_mod_cast hp
    rwa [show Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n = -Real.log ‖x‖ from
      (div_eq_iff hp'.ne').mpr (by rw [neg_mul, mul_comm, he, neg_neg])]
  · filter_upwards [hd,L.sec_pow hx₁ ((v.resPrime.val)^n)] with j hd he
    rw [hx, sec_natCast] at he
    rw [he]
    exact pow_dvd_pow_of_dvd hd _

lemma has_view_witt_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (Real.log (v.resPrime.val) / ((v.resPrime.val) : ℝ)^n))
    {z} (hz : Ω.Has (Probe.tap (up a) :
      Probe L.series c.I (fun j => W (v.resPrime.val) n (L.R j))) z)
    (hk : ∀ j ω, W.map (Red.mk (v.resPrime.val)) (z j ω) = 0) :
    Ω.Has (L.view c (W.shape (v.resPrime.val) n) a f) z := by
  obtain ⟨_,hv,hd⟩ := pow_root L n
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_range hf hv he ht ha (hd.mono fun j hd ω => ?_)
  obtain ⟨y,hy⟩ := W.teich_dvd_of_reduction hd _ (hk j ω)
  exact ⟨y,hy.symm⟩

lemma has_view_scalar_kernel (hf : Radial a f)
    (he : ∀ r, 0 < r → r * (f r - a) ≤ κ * (n * Real.log (v.resPrime.val)))
    {z} (hz : Ω.Has (Probe.tap (up a) : Probe L.series c.I L.R) z)
    (hk : ∀ j ω, Red.mk ((v.resPrime.val)^n) (z j ω) = 0) :
    Ω.Has (L.view c .id a f) z := by
  obtain ⟨ht,ha⟩ := World.has_tap.mp hz
  refine has_view_of_dvd hf (L.val_p.pow n) (by rwa [mul_left_comm]) ht ha
    (Eventually.of_forall fun j ω => ?_)
  simpa only [Nat.cast_pow] using Red.mk_eq_zero.mp (hk j ω)

end OAI.NumberTheory.Beal.ScaledModel

end
end
end

/- OAI/NumberTheory/Beal/Jets/Place.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}

structure Placed (C : Coeff Z.U P.R (X Z b)) : Prop where
  compatibility (x : 𝓞 K) :
    ∀ᶠ j in Z.U, C.rep (P.of x) j = lit Z b j (modO _ x)
  teich {x} (hx : P.isTeich x) (hne : x ≠ 0) :
    ∃ z : ℂ_[(v.resPrime.val)], ‖z‖ ≤ 1 ∧ z ≠ 0 ∧
      (∀ i, P.w i x = ((v.resPrime.val):ℝ)^(2*b.n) * (-Real.log ‖z‖)) ∧
      ∀ᶠ j in Z.U, C.rep x j = Over.l (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))
  eta (s : ℕ) (τ : Gal(K/ℚ)) :
    ∀ᶠ j in Z.U, listen Z b s τ j (C.rep (P.eta (s, emb v τ)) j) = 0

private def sectionHom : OC v.resPrime →+* (GermRing (Z.U.toFilter)) Z.R where
  toFun x := (GermRing.mk (Z.U.toFilter)) (Z.sec x)
  map_one' := by
    rw [← map_one (GermRing.mk (Z.U.toFilter)), GermRing.eq]
    exact Eventually.of_forall Z.sec_one
  map_zero' := by
    rw [GermRing.eq_zero]
    exact Eventually.of_forall Z.sec_zero
  map_add' x y := by
    rw [← map_add, GermRing.eq]
    exact Z.sec_add x.property y.property
  map_mul' x y := by
    rw [← map_mul, GermRing.eq]
    exact Z.sec_mul x.property y.property

private def sectionRed (k : ℕ) :
    OC v.resPrime →+* (GermRing (Z.U.toFilter)) (fun j => Red k (Z.R j)) :=
  (GermRing.map (fun _ => Red.mk k)).comp (sectionHom Z)

private lemma sectionRed_def (k : ℕ) (x : OC v.resPrime) :
    sectionRed Z k x = (GermRing.mk (Z.U.toFilter)) (fun j => Red.mk k (Z.sec x j)) :=
  GermRing.map_mk _ _

private structure PlacedGerm (φ : P.R →+* (GermRing (Z.U.toFilter)) (X Z b)) : Prop where
  of (x : 𝓞 K) : φ (P.of x) = (GermRing.mk (Z.U.toFilter)) (fun _ => Over.r x)
  teich {x} (hx : P.isTeich x) :
    ∃ z : OC v.resPrime, φ x = (GermRing.mk (Z.U.toFilter)) (fun j => Over.l (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))) ∧
      ∀ σ, P.ev (0, σ) x = (z : ℂ_[(v.resPrime.val)]) ^ ((v.resPrime.val) ^ (2*b.n))

private theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let o : 𝓞 K →+* (GermRing (Z.U.toFilter)) (X Z b) := ((GermRing.mk (Z.U.toFilter))).comp (RingHom.pi (fun _ => Over.r))
  let f : WittVector (v.resPrime.val) ((GermRing (Z.U.toFilter)) (fun j => Red (v.resPrime.val) (Z.R j))) →+* (GermRing (Z.U.toFilter)) (X Z b) :=
    (GermRing.map (fun _ => Over.l)).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift (2*b.n) (GermRing.cast_zero (fun _ => Red.cast_self))
    (sectionRed Z (v.resPrime.val)) o f
  refine ⟨φ, ho, fun {x} hx => ?_⟩
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  unfold f at hz
  rw [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk]

private def evalHom (i : Slot v.resPrime K) : P.R →+* (GermRing (Z.U.toFilter)) (Q Z b) :=
  (sectionRed Z ((v.resPrime.val)^b.n)).comp ((P.ev i).codRestrict (OC v.resPrime) (P.norm_ev_le_one i))

private lemma evalHom_def (i : Slot v.resPrime K) (x : P.R) :
    evalHom Z b i x = (GermRing.mk (Z.U.toFilter)) (fun j => Red.mk _ (Z.sec (P.ev i x) j)) :=
  sectionRed_def Z _ _

private lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    (s : ℕ) (τ : Gal(K/ℚ)) :
    (GermRing.map (listen Z b s τ)).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  · refine ⟨b.n, ?_⟩
    rw [← Nat.cast_pow]
    exact GermRing.cast_zero (fun _ => Red.cast_self)
  · intro x
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    refine Eventually.of_forall fun j => ?_
    rw [listen_r, branch_def, emb_apply, ← Z.sec_embedding]
    rfl
  · intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    have he' : P.ev (s, emb v τ) x = (z : ℂ_[(v.resPrime.val)]) ^ ((v.resPrime.val) ^ (2*b.n+s)) := by
      rw [pow_add, pow_mul, ← he (emb v τ)]
      simpa only [zero_add] using P.teich_consistent hx 0 s (emb v τ) (emb v τ)
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, he', GermRing.eq]
    filter_upwards [Z.sec_pow z.property ((v.resPrime.val)^(2*b.n+s))] with j hj
    rw [listen_l, late, W.late_teich, hj]

theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ (φ x)
  let C : Coeff Z.U P.R (X Z b) := {
    rep := f
    one := (GermRing.eq (y := 1)).mp (by rw [hf, map_one, map_one])
    add := fun x y => (GermRing.eq (y := f x + f y)).mp (by rw [hf, map_add, map_add, hf, hf])
    mul := fun x y => (GermRing.eq (y := f x * f y)).mp (by rw [hf, map_mul, map_mul, hf, hf])
  }
  refine ⟨C, ⟨?_, ?_, ?_⟩⟩
  · intro x
    simpa only [lit_modO] using GermRing.eq.mp ((hf _).trans (hφ.of x))
  · intro x hx hne
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp ((hf _).trans hz)⟩
    · intro h0
      exact P.teich_ne hx hne (0, emb v 1)
        (by rw [he, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
    · intro i
      rw [P.teich_w hx i (0, i.2), Prism.w, he, norm_pow, Real.log_pow]
      simp
  · intro s τ
    have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) (P.eta (s, emb v τ))
    rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def,
      P.ev_eta_self, GermRing.eq] at this
    simpa using this

end OAI.NumberTheory.Beal.Jets.Build

end
end

/- OAI/NumberTheory/Beal/Jets/Base.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

private lemma enough (hs : s ≤ b.shifts) :
    ((v.resPrime.val):ℝ)^s * b.energy ≤ b.n * Real.log (v.resPrime.val) := by
  obtain ⟨d,hd,h,_⟩ := b.enough
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prime_gt _).le hs) b.pos.le).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_prime_pos _).le))

include hκ

lemma high (hs : s ≤ b.shifts) :
    Project Z b (κ * (v.resPrime.val)^s) .id (Y := Q Z b) (fun _ => (Red.mk ((v.resPrime.val)^b.n)).toAddMonoidHom) := by
  have ha : 0 < κ * (v.resPrime.val)^s := mul_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => Red.surj _, ⟨Shape.mul, fun _ _ _ => map_mul (Red.mk _) ..⟩, ?_⟩
  intro I g W x hx hk
  rw [← Z.view_full]
  exact Z.has_view_scalar_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (enough b hs) hκ.le))
    (by rwa [up_zero]) hk

private lemma low_enough (hk : k ≤ b.n) :
    κ / (v.resPrime.val)^(2*b.n) * b.energy ≤ κ * (Real.log (v.resPrime.val) / (v.resPrime.val)^k) := by
  have he : b.energy ≤ b.n * Real.log (v.resPrime.val) := by simpa using enough b (Nat.zero_le _)
  have hn : (b.n:ℝ) ≤ ((v.resPrime.val):ℝ)^b.n := by
    exact_mod_cast (Nat.lt_pow_self v.resPrime.prop.one_lt).le
  have hp := prime_gt v.resPrime
  have hp' := one_pos.trans hp
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  rw [div_le_div_iff₀ (by positivity) (by positivity), two_mul, pow_add]
  calc
    _ ≤ (((v.resPrime.val):ℝ)^b.n * Real.log (v.resPrime.val)) * (v.resPrime.val)^b.n := by
      have hp1 := hp.le
      have := log_prime_pos v.resPrime
      gcongr
      exact he.trans (by gcongr)
    _ = _ := by ring

lemma deep (hk : k ≤ b.n) :
    Project Z b (κ / (v.resPrime.val)^(2*b.n)) (W.shape (v.resPrime.val) k) (Y := T Z k)
      (fun _ => (W.map (Red.mk (v.resPrime.val))).toAddMonoidHom) := by
  have ha : 0 < κ / (v.resPrime.val)^(2*b.n) := div_pos hκ (pow_pos (one_pos.trans (prime_gt _)) _)
  refine ⟨ha, fun _ => W.map_surj _ (Red.surj _),
    ⟨W.mul_op (v.resPrime.val) k, fun _ _ _ => map_mul (W.map _) ..⟩, ?_⟩
  intro I g Ω x hx hz
  rw [← Z.view_full]
  exact Z.has_view_witt_kernel (radial_strip ha g)
    (energy_strip ha (fun _ => g.low) (low_enough hκ b hk))
    (by rwa [up_zero]) hz

abbrev base (I : Sector) (g : Strip b) : BProbe Z.series I (T Z b.n) :=
  (deep Z hκ b le_rfl).heights I g

variable {I : Sector} {Ω : World Z.series}

lemma has_late (hs : s ≤ b.shifts) (g : Strip b)
    {x} (hx : Ω.Has (base Z hκ b I g).raw x) :
    Ω.Has ((high Z hκ b hs).heights I g).raw (fun j ω => late Z b s j (x j ω)) := by
  obtain ⟨y,hy,rfl⟩ := (deep Z hκ b le_rfl).has.mp hx
  have hw : Window 0 (fun r => g (r / (κ / (v.resPrime.val)^(2*b.n)))) := by
    simpa only [div_eq_inv_mul] using
      g.win.dilate (inv_pos.mpr (deep Z hκ b le_rfl).pos)
  rw [← Z.view_full] at hy
  obtain ⟨z,hz,rfl⟩ := Z.has_trunc_lift hw.toRadial hw.logIntegrable hy
    (show b.n ≤ 2*b.n+s+1 by omega)
  refine (high Z hκ b hs).has.mpr
    ⟨fun j ω => W.ghost (z j ω), ?_, funext fun _ => funext fun _ => (W.late_trunc ..).symm⟩
  rw [← Z.view_full]
  apply Z.has_view_ghost (radial_strip (high Z hκ b hs).pos g)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have e (r : ℝ) : ((v.resPrime.val):ℝ)^(2*b.n+s) * r / (κ * (v.resPrime.val)^s) = r / (κ / (v.resPrime.val)^(2*b.n)) := by
    rw [pow_add]
    field_simp
  simpa only [Nat.cast_pow, e]

lemma base_teich (I : Sector) {z : ℂ_[(v.resPrime.val)]} (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    {f g : Strip b}
    (hg : ∀ r, 0 < r → g r = max 0 (f r - (v.resPrime.val)^(2*b.n) * (-Real.log ‖z‖) / r)) :
    (base Z hκ b I f).pull (fun j => .mulLeft (W.teich (Red.mk (v.resPrime.val) (Z.sec z j)))) =
      base Z hκ b I g := by
  let M := deep Z hκ b le_rfl
  apply (BProbe.pull_inj _ (Eventually.of_forall M.surj)).mp
  rw [BProbe.pull_pull]
  have e := BProbe.pull_pull (base Z hκ b I f)
    (fun _ => (W.map (Red.mk (v.resPrime.val))).toAddMonoidHom)
    (fun j => .mulLeft (W.teich (Z.sec z j)))
  refine ((BProbe.pull_congr _ ?_).trans e.symm).trans ?_
  · exact Eventually.of_forall fun j x => by simp
  apply BProbe.raw_injective
  rw [BProbe.raw_pull, M.pull, M.pull, ← Z.view_full]
  have hf := radial_strip M.pos f
  rw [← up_zero]
  refine (Z.view_pull_witt_sec hf hz hne).trans ?_
  rw [Z.view_full]
  apply Z.win_congr
    (hf.tilt (mul_nonneg hκ.le (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) hz))))
    (radial_strip M.pos g)
  intro r hr
  rw [hg _ (div_pos hr M.pos)]
  congr 2
  have hp := one_pos.trans (prime_gt v.resPrime)
  field_simp

end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/Tap.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

variable {I : Sector} {Ω : World Z.series}
variable {D : Band} {t : ℝ}

omit [Z.WindowLaws] in
private lemma small_int (i : Z.I) (z : ℤ) :
    (Z.lab i).av z < 1 ↔ (z : ZMod (v.resPrime.val)) = 0 := by
  rw [← map_intCast Z.emb, Z.av_emb, ← v.norm_embedding, map_intCast,
    ← map_intCast (algebraMap ℚ_[(v.resPrime.val)] (PadicAlgCl (v.resPrime.val))), norm_algebraMap',
    ← Real.one_rpow (Z.t i), Real.rpow_lt_rpow_iff (norm_nonneg _) zero_le_one (Z.t_pos i),
    Padic.norm_intCast_lt_one_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma digit (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {a : ℝ} (ha : 0 < a)
    (x : Ω.Val (fun _ => ZMod (v.resPrime.val)))
    (hx : Ω.Has (Z.win I .id 0 (fun r => g (r/a))) (fun j ω => (x j ω).val)) :
    Ω.At (up t) x := by
  have hi := D.isBand.dilate (inv_pos.mpr ha)
  refine Z.at_of_win hi ⟨1, one_pos, (pow_one _).symm⟩
    ((D.covers (prime_gt _) hD.ge).dilate (inv_pos.mpr ha))
    (fun _ c => c.val) (Eventually.of_forall fun i => ⟨?_,?_,?_⟩) (I := I) ?_
  · exact fun _ => natCast_mem _ _
  · intro c
    simpa [ZMod.pow_card] using small_int Z i ((c.val:ℤ)^(v.resPrime.val) - c.val)
  · intro c d hne
    refine le_antisymm ((Z.lab i).av_le_one
      (sub_mem (natCast_mem _ _) (natCast_mem _ _))) (not_lt.mp ?_)
    simpa [hne, sub_eq_zero] using small_int Z i ((c.val:ℤ) - d.val)
  · rw [← Z.win_congr (radial_strip ha g) (hi.window_rise 0 t).toRadial
      (fun r hr => by rw [hg.2 _ (div_pos hr ha), div_eq_inv_mul]; rfl)]
    simpa only [ScaledModel.red, LocalModel.red_natCast]

private lemma cast_mod {R : Type} [CommRing R] {n : ℕ} (h : (n:R) = 0) (x : ℕ) :
    ((x % n : ℕ) : R) = x := by
  simpa [h] using congrArg (Nat.cast (R := R)) (Nat.mod_add_div x n)

omit [Z.WindowLaws] in
private lemma final_eq (k : ℕ) (j : Z.ι) (x : ℕ) :
    W.map (Red.mk (v.resPrime.val)) (W.final (x : Z.R j)) =
      ((v.resPrime.val) : T Z (k+1) j)^k * (x : T Z (k+1) j) := by
  rw [W.map_final, map_natCast, W.p_pow_final Red.cast_self, mul_comm]
  simpa using map_nsmul (W.final (p := (v.resPrime.val)) (n := k)) x (1 : Red (v.resPrime.val) (Z.R j))

include hκ

private lemma deep_trunc (hk : k+1 ≤ b.n) (g : Strip b)
    (x : Ω.Val (fun _ => ℕ))
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z (k+1) j))) :
    Ω.Has ((deep Z hκ b (show k ≤ b.n by omega)).heights I g).raw
      (fun j ω => (x j ω : T Z k j)) := by
  obtain ⟨y,hy,he⟩ := Project.has _ |>.mp hx
  rw [← Z.view_full] at hy
  have hz := hy.mono
    (Z.view_pull_trunc_le (p := (v.resPrime.val)) (c := .full I) (radial_strip (deep Z hκ b hk).pos g) k.le_succ)
  have hz := (World.has_pull.mp hz).2
  rw [Z.view_full] at hz
  refine (Project.has _).mpr ⟨_,hz,funext fun j => funext fun ω => ?_⟩
  exact (congrArg (W.trunc k.le_succ) (congrFun (congrFun he j) ω)).trans (map_natCast ..)

private lemma deep_digit (hk : k+1 ≤ b.n)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    {x : Ω.Val (fun _ => ZMod (v.resPrime.val))} (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw
      (fun j ω => ((v.resPrime.val):T Z (k+1) j)^k * (x j ω).val)) :
    Ω.At (up t) x := by
  let M := deep Z hκ b hk
  let a : ℝ := κ / (v.resPrime.val)^(2*b.n)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hr := radial_strip M.pos g
  let y : Ω.Val Z.R := fun j ω => (x j ω).val
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I _) y :=
    World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)), ha.map (fun j z => (z.val : Z.R j))⟩
  refine digit Z b hD hg (a := (v.resPrime.val)^k*a) (mul_pos (pow_pos hp _) M.pos) (I := I) x ?_
  have e := Z.view_pull_final (p := (v.resPrime.val)) (c := .full I) (n := k) hr
  simp only [← div_eq_inv_mul, div_div, Z.view_full, up_zero] at e
  rw [← e, ← M.pull]
  exact World.has_pull.mpr ⟨hy,BProbe.has_pull.mpr
    ⟨BProbe.tap_map hy _, hx.congr
      (Eventually.of_forall fun j => funext fun ω => (final_eq Z k j _).symm)⟩⟩

private lemma deep_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (x : Ω.Val (fun _ => ℕ)) (ht : Ω.Typed I x) (ha : Ω.At 0 x) (hk : k ≤ b.n)
    (hx : Ω.Has ((deep Z hκ b hk).heights I g).raw (fun j ω => (x j ω : T Z k j))) :
    Ω.At (up t) (fun j ω => x j ω % (v.resPrime.val)^k) := by
  induction k with
  | zero => simpa [Nat.mod_one] using Ω.at_const (up t) (fun _ => (0:ℕ))
  | succ k ih =>
    have hy := ih (by omega) (deep_trunc Z hκ b hk g x hx)
    let d (m : ℕ) : ZMod (v.resPrime.val) := ((m / (v.resPrime.val)^k : ℕ) : ZMod (v.resPrime.val))
    have he (m : ℕ) : m % (v.resPrime.val)^(k+1) = m % (v.resPrime.val)^k + (v.resPrime.val)^k * (d m).val := by
      rw [pow_succ, Nat.mod_mul]
      simp [d, ZMod.val_natCast]
    simp_rw [he]
    apply hy.map₂ _ (fun _ m z => m + (v.resPrime.val)^k * (z : ZMod (v.resPrime.val)).val)
    refine deep_digit Z hκ b hk hD hg (ht.map (fun _ => d)) (ha.map (fun _ => d)) ?_
    refine (hx.sub ((World.has_tap.mpr
      ⟨(ht.map (fun _ m => m % (v.resPrime.val)^k)).map _, hy.map (fun j m => (m:T Z (k+1) j))⟩).mono
      (((deep Z hκ b hk).tracks I).ceil hg.ceil))).congr ?_
    refine Eventually.of_forall fun j => funext fun ω => ?_
    have := cast_mod (t_cast Z (k+1) j) (x j ω)
    rw [he, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    exact (sub_eq_iff_eq_add'.mpr this.symm)

lemma base_at (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, ZMod ((v.resPrime.val)^b.n) →+* T Z b.n j) (x : Ω.Val (fun _ => ZMod ((v.resPrime.val)^b.n)))
    (ht : Ω.Typed I x) (ha : Ω.At 0 x)
    (hx : Ω.Has (base Z hκ b I g).raw (fun j ω => f j (x j ω))) :
    Ω.At (up t) x := by
  have hm (j) (z : ZMod ((v.resPrime.val)^b.n)) : f j z = z.val := by
    simpa using map_natCast (f j) z.val
  simp only [hm] at hx
  have h := deep_at Z hκ b hD hg _ (ht.map (fun _ => ZMod.val)) (ha.map _) le_rfl hx
  exact (h.map (fun _ m => (m : ZMod ((v.resPrime.val)^b.n)))).congr (Eventually.of_forall fun _ =>
    funext fun _ => by rw [Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val])

omit hκ in
private lemma cap_le_of_input {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A B : ι → Type}
    [∀ i, Finite (A i)] [∀ i, AddCommGroup (A i)]
    [∀ i, Finite (B i)] [∀ i, AddCommGroup (B i)]
    {P : BProbe L I A} {F : BProbe L I B} (f : ∀ i, A i → B i)
    (h : ∀ (W : World L) (x : W.Val A), W.Typed I x → W.At 0 x →
      W.Has F.raw (fun i ω => f i (x i ω)) → W.Has P.raw x) :
    P.cap ≤ F.cap := by
  have ht : ∀ᶠ i in u, (Env.atom I (A i)).Typed I (f i) :=
    Eventually.of_forall fun _ => Env.typed_atom
  have hm : (P.raw.read (fun _ => id) : Read L (fun i => Env.atom I (A i))) ≤
      F.raw.read f := by
    refine Read.le_iff.mpr fun W x => ?_
    rw [World.sees_read ht, World.sees_read (Eventually.of_forall fun _ => Env.typed_atom)]
    exact fun ⟨hx,hf⟩ => ⟨hx,h W x (World.assigns_atom.mp hx).1 (World.assigns_atom.mp hx).2 hf⟩
  have hc := (Read.cost_mono hm).trans (F.raw.read_ub_bot ht).cost
  rw [Probe.cost_read_id, Probe.defect_of_ge P.floor, Probe.defect_of_ge F.floor,
    Probe.len_tap_zero, sub_zero, Probe.len_tap_zero, sub_zero, Read.cost_bot, zero_add] at hc
  rwa [← BProbe.scale_le u I, BProbe.scale_cap, BProbe.scale_cap]

lemma le_cap_high (hs : s ≤ b.shifts) (I : Sector)
    (hD : Period v.resPrime D) {g : Strip b} (hg : g.Flat D t)
    (f : ∀ j, X Z b j →+* Q Z b j) :
    g.area ≤ (((high Z hκ b hs).heights I g).pull (fun j => (f j).toAddMonoidHom)).cap := by
  have he : (BProbe.tap t : BProbe Z.series I (fun _ => ZMod (v.resPrime.val))).cap = g.area := by
    rw [BProbe.cap_tap hg.1, hg.area, hD.len, Nat.card_eq_fintype_card, ZMod.card, mul_comm]
  rw [← he]
  refine cap_le_of_input (fun j z => (z.val : X Z b j)) (fun W x ht ha hx => ?_)
  let H := high Z hκ b hs
  rw [BProbe.raw_tap hg.1, World.has_tap]
  refine ⟨ht, digit Z b hD hg H.pos (I := I) x ?_⟩
  rw [← H.pull, BProbe.has_pull]
  refine ⟨World.has_tap.mpr ⟨ht.map (fun j z => (z.val : Z.R j)),
    ha.map (fun j z => (z.val : Z.R j))⟩, ?_⟩
  exact (BProbe.has_pull.mp hx).2.congr (Eventually.of_forall fun j => funext fun ω =>
    (map_natCast (f j) _).trans (map_natCast (Red.mk _) _).symm)

end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/Main.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)
variable {k s : ℕ}

open Over

private lemma has_focus_sup {ι : Type} {u : Ultrafilter ι} {L : Series u}
    {A Y : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
    {I J : Sector} (h : J ≤ I)
    {D : Type} (s : Finset D) (P : BProbe L J Y)
    (f : D → ∀ i, A i →+ Y i) {W : World L} {x : W.Val A} :
    W.Has ((s.sup (fun d => P.pull (f d))).raw.focus I 0) x ↔
      W.Has (Probe.tap 0 : Probe L I _) x ∧
      ∀ d ∈ s, W.Has (P.raw.focus I 0) (fun i ω => f d i (x i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Probe.focus_tap _ h]
  | @insert d s _ ih =>
    rw [Finset.sup_insert, BProbe.raw_sup, Probe.focus_sup _ _ _ h, World.has_sup, ih,
      BProbe.raw_pull, ← Probe.pull_focus _ _ _ h, World.has_pull,
      Finset.forall_mem_insert, and_and_and_comm, and_self]

def mainProbe (I : Sector) (g : Strip b) : BProbe Z.series I (X Z b) :=
  Finset.univ.sup (fun i => (base Z hκ b I g).pull (fun _ => proj i))

variable {Z b hκ} {I J : Sector} {Ω : World Z.series} {g : Strip b}
variable {x y : Ω.Val (X Z b)}

lemma tracks_main : Tracks ((mainProbe Z hκ b) I) :=
  tracks_finset_sup _ (fun _ => (((deep Z hκ b le_rfl)).tracks I).pull _)

lemma has_focus_main (h : J ≤ I) :
    Ω.Has (((mainProbe Z hκ b) J g).raw.focus I 0) x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has (((base Z hκ b) J g).raw.focus I 0) (fun j ω => proj i (x j ω)) := by
  rw [mainProbe, has_focus_sup h]
  simp

lemma has_main :
    Ω.Has ((mainProbe Z hκ b) I g).raw x ↔
      Ω.Has (Probe.tap 0 : Probe Z.series I _) x ∧
      ∀ i, Ω.Has ((base Z hκ b) I g).raw (fun j ω => proj i (x j ω)) := by
  simpa only [Probe.focus_self] using
    has_focus_main (hκ := hκ) (J := I) (x := x) (g := g) le_rfl

lemma cap_main :
    ((mainProbe Z hκ b) I g).cap = b.n * (Module.finrank ℚ K * g.area) := by
  let P := Probe.pi (fun _ : Ix K => ((base Z hκ b) I g).raw)
  have e : ((mainProbe Z hκ b) I g).raw = P.pull 0 (fun _ => equiv.toAddMonoidHom) := by
    unfold P
    apply le_antisymm <;> refine Probe.le_iff.mpr (fun W z => ?_) <;>
      rw [World.has_pull, World.has_pi, has_main] <;> exact id
  have hp : Probe.tap 0 ≤ P := Probe.le_iff.mpr (fun W z hz =>
    World.has_tap.mpr ⟨hz.typed, World.at_pi.mpr (fun i =>
      (World.has_tap.mp ((World.has_pi.mp hz i).mono ((base Z hκ b) I g).floor)).2)⟩)
  have c : ((mainProbe Z hκ b) I g).cap = ∑ _i : Ix K, ((base Z hκ b) I g).cap := by
    apply BProbe.scale_inj Z.U I
    rw [BProbe.scale_cap, e, ← Probe.cap_zero,
      Probe.cap_pull_of_surjective _ _ hp (Eventually.of_forall (fun _ => equiv.surjective)),
      Probe.cap_zero, map_sum]
    simp only [P, Probe.len_pi, BProbe.scale_cap]
  rw [c, Finset.sum_const, base, Project.cap]
  simp [Ix, mul_left_comm]

lemma has_main_mul (hx : Ω.Has ((mainProbe Z hκ b) I g).raw x) (y : ∀ j, X Z b j) :
    Ω.Has ((mainProbe Z hκ b) I g).raw (fun j ω => y j * x j ω) := by
  obtain ⟨ht,hb⟩ := has_main.mp hx
  refine has_main.mpr ⟨BProbe.tap_map ht _, fun i => ?_⟩
  refine (World.has_sum (d := Finset.univ) (fun k _ =>
    ((deep Z hκ b le_rfl)).has_mul (fun j => proj i (y j * r (basis K k))) (hb k))).congr
    (Eventually.of_forall (fun j => funext fun ω => ?_))
  rw [proj_mul_left, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

lemma stable_main (z : ∀ j, X Z b j) :
    ((mainProbe Z hκ b) I g).pull (fun j => .mulLeft (z j)) ≤ (mainProbe Z hκ b) I g :=
  BProbe.le_iff.mpr fun _ _ hx =>
    BProbe.has_pull.mpr ⟨hx.mono ((mainProbe Z hκ b) I g).floor, has_main_mul hx z⟩

lemma gate_main (a : Angle) {f g h : Strip b} (he : Strip.Gate a f g h)
    (hx : Ω.Has ((mainProbe Z hκ b) a.left f).raw x) (hy : Ω.Has ((mainProbe Z hκ b) a.right g).raw y) :
    Ω.Has (((mainProbe Z hκ b) a.mid h).raw.focus a.all 0) (x * y) := by
  refine (has_focus_main a.mid_le).mpr ⟨?_, fun i => ?_⟩
  · obtain ⟨tx,ax⟩ := World.has_tap.mp (has_main.mp hx).1
    obtain ⟨ty,ay⟩ := World.has_tap.mp (has_main.mp hy).1
    exact World.has_tap.mpr ⟨(tx.mono a.left_le).map₂ (ty.mono a.right_le) (fun _ x y => x * y), ax.map₂ ay (fun _ x y => x * y)⟩
  · refine (World.has_sum (d := Finset.univ) (fun k _ =>
      ((deep Z hκ b le_rfl)).gate a he ((has_main.mp (has_main_mul hx (fun _ => r (basis K k)))).2 i)
        ((has_main.mp hy).2 k))).congr (Eventually.of_forall (fun j => funext fun ω => ?_))
    rw [Pi.mul_apply, Pi.mul_apply, proj_mul_left, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm, mul_comm _ (x j ω)]

lemma saturate_main {D : Band} {t : ℝ} (hD : Period v.resPrime D) (hg : g.Flat D t) :
    ((mainProbe Z hκ b) I g).pull (fun j => (lit Z b j).toAddMonoidHom) = BProbe.tap t := by
  refine le_antisymm ((BProbe.le_tap hg.1).mpr ((tracks_main.ceil hg.ceil).pull hg.1 _))
    (BProbe.le_iff.mpr fun W z hz => ?_)
  obtain ⟨ht,hz'⟩ := BProbe.has_pull.mp hz
  obtain ⟨tz,az⟩ := World.has_tap.mp ht
  rw [BProbe.raw_tap hg.1, World.has_tap]
  let e := ModO.equiv (basis K) ((v.resPrime.val)^b.n)
  have a : W.At (up t) (fun j ω => e (z j ω)) := by
    let c (j : Z.ι) := ZMod.castHom (ringChar.dvd (t_cast Z b.n j)) (T Z b.n j)
    refine World.at_pi.mpr fun i => base_at Z hκ b hD hg c _
      (tz.map (fun _ z => e z i)) (az.map (fun _ z => e z i))
      (((has_main.mp hz').2 i).congr
        (Eventually.of_forall fun j => funext fun ω => by
          obtain ⟨w, hw⟩ := modO_surjective (z j ω)
          change proj i (lit Z b j _) = _
          rw [← hw, lit_modO, ← literal_modO (t_cast Z b.n j)]
          exact literal_proj _ (c j) _ i))
  exact ⟨tz, (a.map (fun _ => e.symm)).congr
    (Eventually.of_forall fun _ => funext fun _ => e.symm_apply_apply _)⟩

lemma teich_main {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}
    (hC : Placed Z b C)
    (I : Sector) {c} (s : Slot v.resPrime K) {f g : Strip b}
    (hc : P.isTeich c) (hne : c ≠ 0)
    (hg : ∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) :
    ((mainProbe Z hκ b) I f).pull (C.act c) = (mainProbe Z hκ b) I g := by
  obtain ⟨z,hz,hn,hw,he⟩ := hC.teich hc hne
  rw [hw s] at hg
  rw [mainProbe, mainProbe, BProbe.pull_finset_sup]
  refine Finset.sup_congr rfl (fun i _ => ?_)
  rw [← base_teich Z hκ b I hz hn hg, BProbe.pull_pull, BProbe.pull_pull]
  refine BProbe.pull_congr _ (he.mono fun j hj x => ?_)
  change proj i (C.rep c j * x) = _
  rw [hj, proj_l_mul]
  rfl

end OAI.NumberTheory.Beal.Jets.Build

end
end
end

/- OAI/NumberTheory/Beal/Jets/Lower.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

private def reindex (v : FinPlace K) : Gal(K/ℚ) ≃ (K →+* ℂ_[v.resPrime]) :=
  Equiv.ofBijective (emb v) (by
    classical
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun σ τ h => ?_, ?_⟩
    · apply inv_injective
      ext x
      apply v.embedding.injective
      exact (algebraMap _ ℂ_[v.resPrime]).injective (DFunLike.congr_fun h x)
    · rw [NumberField.Embeddings.card, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank])

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

private def ghost (s : Slot v.resPrime K) (I : Sector) (g : Strip b) :
    BProbe Z.series I (X Z b) :=
  if hs : s.1 ≤ b.shifts then
    ((high Z hκ b hs).heights I g).pull
      (fun j => (listen Z b s.1 ((reindex v).symm s.2) j).toAddMonoidHom)
  else ⊥

variable {Z hκ b}
variable {s : Slot v.resPrime K}

private lemma ghost_tracks (hs : s.1 ≤ b.shifts) (I : Sector) :
    Tracks ((ghost Z hκ b) s I) := by
  unfold ghost
  simp only [dite_eq_left hs]
  exact ((high Z hκ b hs).tracks I).pull _

private lemma ghost_le (hs : s.1 ≤ b.shifts) (I : Sector) (g : Strip b) :
    (ghost Z hκ b) s I g ≤ (mainProbe Z hκ b) I g := by
  refine BProbe.le_iff.mpr fun W x hx => ?_
  obtain ⟨ht,hb⟩ := has_main.mp hx
  rw [ghost, dite_eq_left hs, BProbe.has_pull]
  let τ := (reindex v).symm s.2
  refine ⟨ht, (World.has_sum (d := Finset.univ) (fun i _ =>
    (high Z hκ b hs).has_mul (fun j => branch Z b τ j (Over.basis K i))
      (has_late Z hκ b hs g (hb i)))).congr
    (Eventually.of_forall fun j => funext fun ω => ?_)⟩
  change _ = listen Z b _ _ _ _
  rw [Finset.sum_apply, Finset.sum_apply, listen_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

private lemma ghost_killed (hC : Placed Z b C) (hs : s.1 ≤ b.shifts)
    (I : Sector) (g : Strip b) :
    ((ghost Z hκ b) s I g).pull (C.act (P.eta s)) = ⊥ := by
  rw [ghost, dite_eq_left hs, BProbe.pull_pull]
  let τ := (reindex v).symm s.2
  have he : emb v τ = s.2 := (reindex v).apply_symm_apply _
  have h := hC.eta s.1 τ
  rw [he, Prod.mk.eta] at h
  refine (BProbe.pull_congr _ (h.mono fun j hj x => ?_)).trans (BProbe.pull_zero _)
  change listen Z b s.1 τ j (C.rep _ j * x) = 0
  rw [map_mul, hj, zero_mul]

variable (hκ)

private def assemble (hC : Placed Z b C) : Frame Z.series P b where
  X := X Z b
  literal := lit Z b
  C := C
  compatible := hC.compatibility
  F := (mainProbe Z hκ b)
  cap_F _ _ := cap_main
  ceil_F _ _ := tracks_main.ceil
  sup_F _ := tracks_main.sup
  cool_F _ := tracks_main.cool
  interp_F _ := tracks_main.curved
  saturate _ _ _ _ hD hg _ := saturate_main hD hg
  stable _ _ := stable_main
  teich := teich_main hC
  gate a := gate_main a
  ghost := (ghost Z hκ b)
  ghost_le := ghost_le
  ghost_killed := ghost_killed hC
  sup_ghost hs I := (ghost_tracks hs I).sup
  interp_ghost hs I := (ghost_tracks hs I).curved
  cap_ghost_le hs I g := by
    rw [ghost, dite_eq_left hs]
    apply (BProbe.cap_pull_le ..).trans
    simp [Project.cap]
  le_cap_ghost hs I _ _ _ hD hg _ := by
    rw [ghost, dite_eq_left hs]
    exact le_cap_high Z hκ b hs I hD hg _

private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has (((ghost Z hκ b) (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

theorem lower [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Prisms K) : Lower K := by
  intro v
  obtain ⟨P,hP⟩ := h v.resPrime
  refine ⟨P, ?_⟩
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hP
  exact ⟨_, realized hκ hC⟩

end OAI.NumberTheory.Beal.Jets

end
end
