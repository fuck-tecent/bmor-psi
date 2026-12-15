import Conjectures.Erdos.Oai14Beal.ConePart01
import Conjectures.Erdos.Oai14Beal.JetsPart02
import Conjectures.Erdos.Oai14Beal.ProbeCalculusPart06
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.Projection
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Residue.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField

def ModO (K : Type*) [Field K] (n : ℕ) := 𝓞 K ⧸ Ideal.span {(n : 𝓞 K)}
deriving CommRing

variable {K : Type*} [Field K] {n : ℕ}

def modO (n : ℕ) : 𝓞 K →+* ModO K n := Ideal.Quotient.mk _

theorem modO_surjective : Function.Surjective (modO (K := K) n) := Ideal.Quotient.mk_surjective

theorem modO_eq_zero {x : 𝓞 K} : modO n x = 0 ↔ (n : 𝓞 K) ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

@[simp] theorem ModO.cast_self (n : ℕ) : (n : ModO K n) = 0 := by
  rw [← map_natCast (modO n), modO_eq_zero]

namespace ModO

@[simp] theorem smul_self (x : ModO K n) : n • x = 0 := by simp [nsmul_eq_mul]

def liftAdd {G : Type*} [AddGroup G] (f : 𝓞 K →+ G) (h : ∀ x : G, n • x = 0) :
    ModO K n →+ G :=
  (modO n).toAddMonoidHom.liftOfSurjective modO_surjective ⟨f, by
    intro x hx
    obtain ⟨y, rfl⟩ := modO_eq_zero.mp hx
    rw [← nsmul_eq_mul, AddMonoidHom.mem_ker, map_nsmul, h]⟩

@[simp] theorem liftAdd_modO {G : Type*} [AddGroup G] (f : 𝓞 K →+ G)
    (h : ∀ x : G, n • x = 0) (x : 𝓞 K) :
    liftAdd f h (modO n x) = f x :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..

def lift {R : Type*} [Ring R] (f : 𝓞 K →+* R) (h : (n : R) = 0) :
    ModO K n →+* R :=
  Ideal.Quotient.lift _ f fun _ hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, map_natCast, h, zero_mul]

@[simp] theorem lift_modO {R : Type*} [Ring R] (f : 𝓞 K →+* R)
    (h : (n : R) = 0) (x : 𝓞 K) :
    lift f h (modO n x) = f x := Eq.refl _

variable {ι : Type*} [Finite ι]

private def coords (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n →+ (ι → ZMod n) :=
  liftAdd (AddMonoidHom.pi fun i => (Int.castAddHom _).comp (b.coord i).toAddMonoidHom)
    (fun _ => funext fun _ => by simp [nsmul_eq_mul])

private theorem coords_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    coords b n (modO n x) i = b.equivFun x i := by
  rw [coords, liftAdd_modO]
  rfl

def equiv (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) : ModO K n ≃+ (ι → ZMod n) :=
  AddEquiv.ofBijective (coords b n) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x h
      obtain ⟨x, rfl⟩ := modO_surjective x
      have hd (i : ι) : (n : ℤ) ∣ b.equivFun x i :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [← coords_modO, h]; rfl)
      choose y hy using hd
      rw [modO_eq_zero]
      refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
      rw [← nsmul_eq_mul, map_nsmul, b.equivFun.apply_symm_apply]
      exact funext fun i => by simp [hy]
    · intro z
      refine ⟨modO n (b.equivFun.symm fun i => ZMod.cast (z i)), ?_⟩
      funext i
      rw [coords_modO, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

@[simp] theorem equiv_modO (b : Module.Basis ι ℤ (𝓞 K)) (n : ℕ) (x : 𝓞 K) (i : ι) :
    equiv b n (modO n x) i = b.equivFun x i :=
  coords_modO ..

instance [NumberField K] [NeZero n] : Finite (ModO K n) :=
  Finite.of_equiv _ (equiv (RingOfIntegers.basis K) n).symm.toEquiv

theorem card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Nat.card (ModO K n) = n ^ Module.finrank ℚ K := by
  rw [Nat.card_congr (equiv (RingOfIntegers.basis K) n).toEquiv, Nat.card_fun,
    Nat.card_zmod, ← RingOfIntegers.rank, Module.finrank_eq_card_basis (RingOfIntegers.basis K),
    Nat.card_eq_fintype_card]

def rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) : 𝓞 K :=
  b.equivFun.symm fun i => ZMod.cast (equiv b n x i)

@[simp] theorem modO_rep (b : Module.Basis ι ℤ (𝓞 K)) (x : ModO K n) :
    modO n (rep b x) = x :=
  (equiv b n).injective (funext fun i => by
    rw [equiv_modO, rep, b.equivFun.apply_symm_apply, ZMod.intCast_zmod_cast])

theorem rep_bound (b : Module.Basis ι ℤ (𝓞 K)) [NeZero n] (x : ModO K n) (i : ι) :
    b.equivFun (rep b x) i ∈ Set.Ico 0 (n : ℤ) := by
  rw [rep, b.equivFun.apply_symm_apply, ZMod.cast_eq_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

end ModO
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Residue/Norm.lean -/
section
section
noncomputable section

open NumberField Module

namespace OAI.NumberTheory.Beal.ModO

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

def repConstant (b : Basis ι ℤ (𝓞 K)) : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖σ (b i)‖

theorem repConstant_nonneg (b : Basis ι ℤ (𝓞 K)) : 0 ≤ repConstant b := by
  unfold repConstant
  positivity

theorem norm_le (b : Basis ι ℤ (𝓞 K)) (x : 𝓞 K) (σ : K →+* ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ i, |(b.equivFun x i : ℝ)| ≤ M) :
    ‖σ x‖ ≤ repConstant b * M := by
  trans (∑ i, ‖σ (b i)‖) * M
  · rw [← b.sum_repr x, Finset.sum_mul]
    simp only [map_sum]
    refine norm_sum_le_of_le _ (fun i _ => ?_)
    simp
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun τ : K →+* ℂ => ∑ i, ‖τ (b i)‖)
        (fun _ _ => by positivity) (Finset.mem_univ σ)) hM

theorem norm_rep_le {n : ℕ} [NeZero n] (b : Basis ι ℤ (𝓞 K))
    (x : ModO K n) (σ : K →+* ℂ) :
    ‖σ (rep b x)‖ ≤ repConstant b * n := by
  refine norm_le _ _ _ (Nat.cast_nonneg _) (fun i => ?_)
  obtain ⟨h₁, h₂⟩ := rep_bound b x i
  rw [abs_of_nonneg (Int.cast_nonneg h₁)]
  exact_mod_cast h₂.le

end OAI.NumberTheory.Beal.ModO

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Descent.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Probe
open Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {a b : Plane} {P : Probe L I X} {F G : Probe L I Y}
variable (f : ∀ i, X i →+ Y i)

theorem exists_descend (hp : tap a ≤ P) (hc : P ≤ tap b)
    (hab : ∀ r ∈ I, temp r a ≤ temp r b)
    (hk : ∀ (W : World L) (x : W.Val X), W.Has (tap a : Probe L I X) x →
      (∀ i w, f i (x i w) = 0) → W.Has P x) :
    ∃ F : Probe L I Y, tap a ≤ F ∧ F ≤ tap b ∧ F.pull a f = P := by
  refine exists_pull_interval f _ _ (tap_mono hab) ?_ ?_
  · simpa only [pull_tap]
  refine le_iff.mpr fun W x h => ?_
  obtain ⟨hx, hf⟩ := World.has_pull.mp h

  let g := fun i => Function.invFun (f i)
  let z : W.Val X := fun i w => g i (f i (x i w))
  have hz : W.Has (tap b : Probe L I X) z :=
    World.has_tap.mpr ⟨hf.typed.map g, (World.has_tap.mp hf).2.map g⟩
  have hd := hk W (x-z) (hx.sub (hz.mono (tap_mono hab))) (by
    intro i w
    simp only [z, g, Pi.sub_apply, map_sub, sub_eq_zero]
    exact (Function.invFun_eq ⟨_, rfl⟩).symm)
  simpa only [sub_add_cancel] using hd.add (hz.mono hc)

theorem defect_pull_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull a f).defect (G.pull a f) = F.defect G := by
  simp only [defect, ← pull_sup]
  simpa only [cap, sub_sub_sub_cancel_right] using
    congrArg₂ (· - ·) (cap_pull_of_surjective f (F ⊔ G) (h.trans le_sup_right) hf)
      (cap_pull_of_surjective f G h hf)

theorem pull_le_iff_of_surjective (h : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f ≤ G.pull a f ↔ F ≤ G := by
  rw [← defect_eq_zero, defect_pull_of_surjective f h hf, defect_eq_zero]

theorem pull_eq_iff_of_surjective (h : tap a ≤ F) (h' : tap a ≤ G)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull a f = G.pull a f ↔ F = G := by
  simp_rw [le_antisymm_iff, pull_le_iff_of_surjective f h hf,
    pull_le_iff_of_surjective f h' hf]

end OAI.NumberTheory.Beal.ProbeCalculus.Probe

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/BoundedProbes.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

structure BProbe {ι : Type} {u : Ultrafilter ι} (L : Series u)
    (I : Sector) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  raw : Probe L I X
  floor : Probe.tap 0 ≤ raw
  bd : ∃ r : ℝ, raw.len ≤ Asymptotic.const u r

namespace BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {I J K : Sector} {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {P Q R : BProbe L I X} {F G : BProbe L I Y}
variable {W : World L} {x : W.Val X} {y : W.Val Y}
variable {κ : Type*} {s : Finset κ}

theorem ext {P Q : BProbe L I X} (h : P.raw = Q.raw) : P = Q := by
  cases P; cases Q; simp_all

theorem raw_injective : Function.Injective (raw : BProbe L I X → _) :=
  fun _ _ => BProbe.ext

instance : PartialOrder (BProbe L I X) := PartialOrder.lift _ raw_injective

theorem raw_le : P.raw ≤ Q.raw ↔ P ≤ Q := .rfl

theorem raw_mono : Monotone (raw : BProbe L I X → _) :=
  fun _ _ => id

theorem le_iff :
    P ≤ Q ↔ ∀ (W : World L) (x : W.Val X), W.Has Q.raw x → W.Has P.raw x := Probe.le_iff

instance : OrderBot (BProbe L I X) where
  bot := ⟨Probe.tap 0, le_rfl, 0, by simp⟩
  bot_le := floor

@[simp] theorem raw_bot : (⊥ : BProbe L I X).raw = Probe.tap 0 := rfl

theorem bd_of_le {q : Probe L I X} (h : q ≤ P.raw) :
    ∃ r : ℝ, q.len ≤ Asymptotic.const u r :=
  let ⟨r, hr⟩ := P.bd
  ⟨r, (Probe.len_mono h).trans hr⟩

instance : Min (BProbe L I X) where
  min P Q :=
    ⟨P.raw ⊓ Q.raw, le_inf P.floor Q.floor, bd_of_le (P := P) inf_le_left⟩

theorem len_nonneg (P : BProbe L I X) : 0 ≤ P.raw.len := by
  simpa only [Probe.len_tap_zero] using Probe.len_mono P.floor

instance : Max (BProbe L I X) where
  max P Q := ⟨P.raw ⊔ Q.raw, P.floor.trans le_sup_left, by
    obtain ⟨a, ha⟩ := P.bd
    obtain ⟨b, hb⟩ := Q.bd
    refine ⟨a+b, ?_⟩
    apply (le_add_of_nonneg_right (len_nonneg (P ⊓ Q))).trans
    change _ + (P.raw ⊓ Q.raw).len ≤ _
    rw [Probe.len_sup_add_len_inf, map_add]
    exact add_le_add ha hb⟩

instance : Lattice (BProbe L I X) :=
  raw_injective.lattice _ raw_le .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem raw_sup (P Q : BProbe L I X) : (P ⊔ Q).raw = P.raw ⊔ Q.raw := rfl

@[simp] theorem raw_inf (P Q : BProbe L I X) : (P ⊓ Q).raw = P.raw ⊓ Q.raw := rfl

theorem raw_finset_sup (hne : s.Nonempty) (p : κ → BProbe L I X) :
    (s.sup p).raw = s.sup' hne (fun i => (p i).raw) := by
  rw [← Finset.sup'_eq_sup hne]
  exact map_finset_sup' (⟨raw, raw_sup⟩ : SupHom _ _) hne p

theorem through_sup {α β : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β]
    (f : α → β) (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (hb : f ⊥ = ⊥)
    (s : Finset κ) (p : κ → α) :
    f (s.sup p) = s.sup (fun i => f (p i)) :=
  map_finset_sup (⟨⟨f, h⟩, hb⟩ : SupBotHom α β) s p

def scale (u : Ultrafilter ι) (I : Sector) : ℝ →ₗ[ℝ] Asymptotic u :=
  (Asymptotic.const u).comp (I.mass • LinearMap.id)

theorem scale_apply (r : ℝ) : scale u I r = Asymptotic.const u (I.mass * r) := rfl

theorem scale_strictMono : StrictMono (scale u I) :=
  fun _ _ h => Asymptotic.const_strictMono (mul_lt_mul_of_pos_left h I.mass_pos)

theorem scale_inj (u : Ultrafilter ι) (I : Sector) : Function.Injective (scale u I) :=
  scale_strictMono.injective

theorem scale_le (u : Ultrafilter ι) (I : Sector) {r s : ℝ} :
    scale u I r ≤ scale u I s ↔ r ≤ s :=
  scale_strictMono.le_iff_le

def cap (P : BProbe L I X) : ℝ := Asymptotic.st P.raw.len / I.mass

@[simp] theorem scale_cap (P : BProbe L I X) : scale u I P.cap = P.raw.len := by
  obtain ⟨_, hb⟩ := P.bd
  rw [cap, scale_apply, mul_div_cancel₀ _ I.mass_pos.ne']
  exact Asymptotic.const_st_of_nonneg P.len_nonneg hb

theorem len_raw (P : BProbe L I X) :
    P.raw.len = Asymptotic.const u (I.mass * P.cap) :=
  (scale_cap P).symm

@[simp] theorem cap_bot : (⊥ : BProbe L I X).cap = 0 := by simp [cap]

theorem cap_mono (h : P ≤ Q) : P.cap ≤ Q.cap := by
  rw [← scale_le u I, scale_cap, scale_cap]
  exact Probe.len_mono h

theorem cap_nonneg (P : BProbe L I X) : 0 ≤ P.cap := by
  rw [← cap_bot (L := L) (I := I) (X := X)]
  exact cap_mono bot_le

theorem eq_of_cap_le (h : P ≤ Q) (hc : Q.cap ≤ P.cap) : P = Q := by
  rw [← scale_le u I, scale_cap, scale_cap] at hc
  exact raw_injective (Probe.eq_of_len_le h hc)

@[simp] theorem cap_le_zero : P.cap ≤ 0 ↔ P = ⊥ :=
  ⟨fun h => (eq_of_cap_le bot_le (by simpa)).symm, by rintro rfl; simp⟩

@[simp] theorem cap_eq_zero : P.cap = 0 ↔ P = ⊥ := by
  rw [← cap_le_zero, le_antisymm_iff, and_iff_left P.cap_nonneg]

theorem cap_modular (P Q : BProbe L I X) :
    (P ⊔ Q).cap + (P ⊓ Q).cap = P.cap + Q.cap := by
  apply scale_inj u I
  simp only [map_add, scale_cap, raw_sup, raw_inf, Probe.len_sup_add_len_inf]

theorem cap_sup_le (P Q : BProbe L I X) : (P ⊔ Q).cap ≤ P.cap + Q.cap := by
  rw [← cap_modular]
  exact le_add_of_nonneg_right (cap_nonneg _)

theorem cap_finset_sup_le (s : Finset κ) (p : κ → BProbe L I X) :
    (s.sup p).cap ≤ ∑ i ∈ s, (p i).cap := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (cap_sup_le ..).trans (by gcongr)

def defect (P Q : BProbe L I X) : ℝ := (P ⊔ Q).cap - Q.cap

@[simp] theorem scale_defect (P Q : BProbe L I X) :
    scale u I (P.defect Q) = P.raw.defect Q.raw := by
  rw [defect, map_sub, scale_cap, scale_cap, raw_sup, Probe.defect]

theorem defect_raw (P Q : BProbe L I X) :
    P.raw.defect Q.raw = Asymptotic.const u (I.mass * P.defect Q) :=
  (scale_defect P Q).symm

theorem defect_of_ge (h : Q ≤ P) : P.defect Q = P.cap - Q.cap := by
  rw [defect, sup_eq_left.mpr h]

theorem defect_inf (P Q : BProbe L I X) :
    P.defect Q = P.cap - (P ⊓ Q).cap := by
  rw [defect, sub_eq_sub_iff_add_eq_add, cap_modular]

theorem cap_sub_le_defect (P Q : BProbe L I X) :
    P.cap - Q.cap ≤ P.defect Q :=
  sub_le_sub_right (cap_mono le_sup_left) _

theorem defect_le_cap (P Q : BProbe L I X) : P.defect Q ≤ P.cap := by
  rw [defect_inf]
  exact sub_le_self _ (cap_nonneg _)

@[simp] theorem defect_bot (P : BProbe L I X) : P.defect ⊥ = P.cap := by simp [defect]

theorem defect_triangle (P Q R : BProbe L I X) :
    P.defect R ≤ P.defect Q + Q.defect R := by
  rw [← scale_le u I, map_add, scale_defect, scale_defect, scale_defect]
  exact Probe.defect_triangle P.raw Q.raw R.raw

theorem defect_mono {P' Q' : BProbe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_mono hp hq

theorem defect_sup_right (P Q R : BProbe L I X) :
    (P ⊔ R).defect (Q ⊔ R) ≤ P.defect Q := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_sup_right P.raw Q.raw R.raw

theorem defect_sup {P Q P' Q' : BProbe L I X} :
    (P ⊔ P').defect (Q ⊔ Q') ≤ P.defect Q + P'.defect Q' := by
  refine (defect_triangle _ (Q ⊔ P') _).trans (add_le_add (defect_sup_right ..) ?_)
  rw [sup_comm, sup_comm Q Q']
  exact defect_sup_right ..

theorem defect_finset_sup (s : Finset κ) (p q : κ → BProbe L I X) :
    (s.sup p).defect (s.sup q) ≤ ∑ i ∈ s, (p i).defect (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert, Finset.sup_insert]
    exact defect_sup.trans (by gcongr)

section Pull
variable (f : ∀ i, X i →+ Y i)

theorem len_pull (F : BProbe L I Y) :
    (F.raw.pull 0 f).len ≤ F.raw.len := by
  simpa only [Probe.cap_zero] using Probe.cap_pull_le f F.raw F.floor

def pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) : BProbe L I X :=
  ⟨F.raw.pull 0 f, Probe.tap_le_pull _ _ _,
    let ⟨r, h⟩ := F.bd; ⟨r, (len_pull f F).trans h⟩⟩

theorem raw_pull (F : BProbe L I Y) : (F.pull f).raw = F.raw.pull 0 f := rfl

@[simp] theorem pull_bot : (⊥ : BProbe L I Y).pull f = ⊥ :=
  raw_injective (Probe.pull_tap ..)

theorem pull_sup (F G : BProbe L I Y) :
    (F ⊔ G).pull f = F.pull f ⊔ G.pull f :=
  raw_injective (Probe.pull_sup ..)

theorem pull_mono (h : F ≤ G) : F.pull f ≤ G.pull f :=
  Probe.pull_mono f h

theorem pull_finset_sup (s : Finset κ) (p : κ → BProbe L I Y) :
    (s.sup p).pull f = s.sup (fun i => (p i).pull f) :=
  through_sup (fun F => pull F f) (pull_sup f) (pull_bot f) s p

theorem defect_pull_le (F G : BProbe L I Y) :
    (F.pull f).defect (G.pull f) ≤ F.defect G := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_pull_le _ _ _ _

theorem cap_pull_le (F : BProbe L I Y) : (F.pull f).cap ≤ F.cap := by
  simpa only [pull_bot, defect_bot] using defect_pull_le f F ⊥

theorem cap_pull (F : BProbe L I Y)
    (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    (F.pull f).cap = F.cap := by
  apply scale_inj u I
  rw [scale_cap, scale_cap, raw_pull]
  simpa only [Probe.cap_zero] using Probe.cap_pull_of_surjective f F.raw F.floor hf

theorem pull_le_iff (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f ≤ G.pull f ↔ F ≤ G :=
  Probe.pull_le_iff_of_surjective f G.floor hf

theorem pull_inj (hf : ∀ᶠ i in u, Function.Surjective (f i)) :
    F.pull f = G.pull f ↔ F = G := by
  rw [le_antisymm_iff, pull_le_iff f hf, pull_le_iff f hf, ← le_antisymm_iff]

theorem pull_loss_mono (h : F ≤ G) :
    F.cap - (F.pull f).cap ≤ G.cap - (G.pull f).cap := by
  rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff,
    ← defect_of_ge h, ← defect_of_ge (pull_mono f h)]
  exact defect_pull_le ..

theorem cap_pull_sub (h : F ≤ G) (hs : (G.pull f).cap = G.cap) :
    (F.pull f).cap = F.cap :=
  le_antisymm (cap_pull_le ..)
    (sub_nonpos.mp (by simpa only [hs, sub_self] using pull_loss_mono f h))

variable {f}

theorem has_pull :
    W.Has (F.pull f).raw x ↔
      W.Has (Probe.tap 0 : Probe L I X) x ∧
      W.Has F.raw (fun i w => f i (x i w)) := World.has_pull

end Pull

theorem eq_semantic
    (h : ∀ (W : World L) (x : W.Val X), W.Has (Probe.tap 0 : Probe L I X) x →
      (W.Has P.raw x ↔ W.Has Q.raw x)) : P = Q :=
  le_antisymm
    (le_iff.mpr fun W x hx => (h W x (hx.mono Q.floor)).mpr hx)
    (le_iff.mpr fun W x hx => (h W x (hx.mono P.floor)).mp hx)

theorem tap_map {a : Plane}
    (hx : W.Has (Probe.tap a : Probe L I X) x) (f : ∀ i, X i → Y i) :
    W.Has (Probe.tap a : Probe L I Y) (fun i w => f i (x i w)) :=
  World.has_tap.mpr ⟨hx.typed.map f, (World.has_tap.mp hx).2.map f⟩

@[simp] theorem pull_id (P : BProbe L I X) :
    P.pull (fun i => .id (X i)) = P := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, and_iff_right hx]
  rfl

theorem pull_pull (F : BProbe L I Z) (f : ∀ i, Y i →+ Z i)
    (g : ∀ i, X i →+ Y i) :
    (F.pull f).pull g = F.pull (fun i => (f i).comp (g i)) := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, has_pull,
    and_iff_right (tap_map hx (fun i => g i))]
  rfl

theorem pull_congr (F : BProbe L I Y) {f g : ∀ i, X i →+ Y i}
    (h : ∀ᶠ i in u, ∀ x, f i x = g i x) :
    F.pull f = F.pull g := by
  refine eq_semantic fun W x hx => ?_
  rw [has_pull, has_pull, and_iff_right hx, and_iff_right hx]
  exact ⟨fun hf => hf.congr (h.mono fun _ hi => funext fun _ => hi _),
    fun hg => hg.congr (h.mono fun _ hi => funext fun _ => (hi _).symm)⟩

theorem pull_zero (F : BProbe L I Y) :
    F.pull (0 : ∀ i, X i →+ Y i) = ⊥ :=
  le_bot_iff.mp (le_iff.mpr fun _ _ hx => has_pull.mpr ⟨hx, World.has_zero⟩)

theorem pull_add_le (F : BProbe L I Y) (f g : ∀ i, X i →+ Y i) :
    F.pull (f + g) ≤ F.pull f ⊔ F.pull g := by
  refine le_iff.mpr fun W x hx => ?_
  rw [raw_sup, World.has_sup, has_pull, has_pull] at hx
  exact has_pull.mpr ⟨hx.1.1, hx.1.2.add hx.2.2⟩

def Ceil (P : BProbe L I X) (t : ℝ) : Prop := P.raw ≤ Probe.tap (up t)

variable {t t' : ℝ}

theorem Ceil.mono (h : P.Ceil t) (ht : t ≤ t') : P.Ceil t' :=
  h.trans (Probe.tap_mono fun _ _ => by simpa)

theorem Ceil.of_le (h : Q.Ceil t) (hp : P ≤ Q) : P.Ceil t :=
  (raw_mono hp).trans h

theorem ceil_bot (ht : 0 ≤ t) : (⊥ : BProbe L I X).Ceil t :=
  Probe.tap_mono fun _ _ => by simpa

theorem Ceil.sup (h : P.Ceil t) (h' : Q.Ceil t) : (P ⊔ Q).Ceil t :=
  sup_le h h'

theorem ceil_finset_sup {p : κ → BProbe L I X} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, (p i).Ceil t) : (s.sup p).Ceil t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa only [Finset.sup_empty] using (ceil_bot (L := L) (I := I) (X := X) ht)
  rw [Ceil, raw_finset_sup hne]
  exact (Finset.sup'_le_iff hne _).mpr h

theorem Ceil.pull (h : F.Ceil t) (ht : 0 ≤ t) (f : ∀ i, X i →+ Y i) :
    (F.pull f).Ceil t :=
  Probe.le_iff.mpr fun _ _ hx =>
    has_pull.mpr ⟨hx.mono (Probe.tap_mono fun _ _ => by simpa), (tap_map hx _).mono h⟩

section Tap

variable {A : Type} [Finite A] [AddCommGroup A]

theorem len_up (t : ℝ) :
    (Probe.tap (up t) : Probe L I (fun _ => A)).len =
      scale u I (t * Real.log (Nat.card A)) := by
  rw [Probe.len_tap, Asymptotic.mk_const, Sector.dot_up, mul_assoc, scale_apply]

def tap (t : ℝ) : BProbe L I (fun _ => A) :=
  ⟨Probe.tap (up (max t 0)), Probe.tap_mono fun _ _ => by simp,
    by rw [len_up, scale_apply]; exact ⟨_, le_rfl⟩⟩

theorem tap_mono (h : t ≤ t') : (tap t : BProbe L I (fun _ => A)) ≤ tap t' :=
  Probe.tap_mono fun _ _ => by simpa using (max_le_max h (le_refl 0))

theorem raw_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).raw = Probe.tap (up t) :=
  congrArg (Probe.tap ∘ up) (max_eq_left h)

theorem le_tap {P : BProbe L I (fun _ => A)} (h : 0 ≤ t) :
    P ≤ tap t ↔ P.Ceil t := by rw [← raw_le, raw_tap h, Ceil]

theorem ceil_tap (h : 0 ≤ t) : (tap t : BProbe L I (fun _ => A)).Ceil t :=
  (le_tap h).mp le_rfl

@[simp] theorem tap_zero : (tap 0 : BProbe L I (fun _ => A)) = ⊥ :=
  raw_injective (by rw [raw_tap le_rfl, up_zero, raw_bot])

theorem cap_tap (h : 0 ≤ t) :
    (tap t : BProbe L I (fun _ => A)).cap = t * Real.log (Nat.card A) := by
  apply scale_inj u I
  rw [scale_cap, raw_tap h, len_up]

end Tap

theorem raw_cool_le (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.shift (-up t) ⊔ Probe.tap 0 ≤ P.raw := by
  refine sup_le ?_ P.floor
  nth_rw 2 [← P.raw.shift_zero]
  exact Probe.shift_mono _ fun _ _ => by simpa

def cool (P : BProbe L I X) (t : ℝ) : BProbe L I X :=
  ⟨P.raw.shift (-up (max t 0)) ⊔ Probe.tap 0, le_sup_right,
    bd_of_le (raw_cool_le P (le_max_right _ _))⟩

theorem cool_le (P : BProbe L I X) (t : ℝ) : P.cool t ≤ P :=
  raw_cool_le P (le_max_right _ _)

theorem raw_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw = P.raw.shift (-up t) ⊔ Probe.tap 0 := by
  simp only [cool, max_eq_left h]

@[simp] theorem cool_bot (t : ℝ) : (⊥ : BProbe L I X).cool t = ⊥ :=
  le_bot_iff.mp (cool_le _ _)

theorem cool_sup (P Q : BProbe L I X) (t : ℝ) :
    (P ⊔ Q).cool t = P.cool t ⊔ Q.cool t := by
  apply raw_injective
  simp only [cool, raw_sup, Probe.shift_sup]
  rw [sup_sup_sup_comm _ (Probe.tap 0), sup_idem]

theorem cool_finset_sup (s : Finset κ) (p : κ → BProbe L I X) (t : ℝ) :
    (s.sup p).cool t = s.sup (fun i => (p i).cool t) :=
  through_sup (fun P => cool P t) (fun _ _ => cool_sup ..) (cool_bot _) s p

theorem cool_pull (F : BProbe L I Y) (f : ∀ i, X i →+ Y i) (t : ℝ) :
    (F.pull f).cool t = (F.cool t).pull f := by
  apply raw_injective
  simp only [cool, raw_pull, Probe.pull_sup, Probe.shift_pull, zero_add, Probe.pull_tap]
  rw [← Probe.pull_raise, sup_eq_left.mpr (Probe.tap_le_pull _ _ _)]
  intro r _
  simp

theorem shift_cool (P : BProbe L I X) (h : 0 ≤ t) :
    (P.cool t).raw.shift (up t) = P.raw ⊔ Probe.tap (up t) := by
  rw [raw_cool P h, Probe.shift_sup, Probe.shift_shift, neg_add_cancel, Probe.shift_zero,
    Probe.shift_tap, zero_add]

theorem defect_up (P : BProbe L I X) (h : 0 ≤ t) :
    P.raw.defect (Probe.tap (up t)) = scale u I (P.cool t).cap := by
  rw [Probe.defect, ← shift_cool P h, Probe.len_shift, add_sub_cancel_right, scale_cap]

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Frame.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open Cone ProbeCalculus Profile Filter NumberField

structure Budget (p : Nat.Primes) where
  energy : ℝ
  pos : 0 < energy
  shifts : ℕ
  n : ℕ
  big : 4 ≤ n
  enough : ∃ d ≤ n, (p.val : ℝ) ^ shifts * energy ≤ d * Real.log p.val ∧
    p.val ^ d * d.factorial ∣ n

variable {p : Nat.Primes}

def Period (p : Nat.Primes) (D : Band) : Prop := D.hi = p.val * D.lo

structure Strip (b : Budget p) where
  val : ℝ → ℝ
  win : Window 0 val
  low {r : ℝ} : 0 < r → r * val r ≤ b.energy
  off {r : ℝ} : r ≤ 0 → val r = 0

namespace Strip

variable {b : Budget p}
theorem ext {f g : Strip b} (h : f.val = g.val) : f = g := by
  cases f; cases g; simp_all

instance : CoeFun (Strip b) (fun _ => ℝ → ℝ) := ⟨val⟩

def area (g : Strip b) : ℝ := ∫ r, g r ∂logHaar

def Flat (g : Strip b) (D : Band) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ r, 0 < r → g r = D.up 0 t r

def Low (g : Strip b) (E : ℝ) : Prop := ∀ r, 0 < r → r * g r ≤ E

def Gate (a : Angle) (g₁ g₂ g : Strip b) : Prop :=
  ∀ {r₁ r₂ r : ℝ}, 0 < r → r₁+r₂=r →
    r₁ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r₂ ∈ Set.Icc ((1-a.η)/2*r) ((1+a.η)/2*r) →
    r * g r ≤ r₁ * g₁ r₁ + r₂ * g₂ r₂

def Chord (t : ℝ) (f g h : Strip b) : Prop :=
  t ∈ Set.Icc 0 1 ∧ ∀ r, 0 < r → h r = (1-t)*f r + t*g r

end Strip

variable {ι : Type}

structure Coeff (u : Ultrafilter ι) (R : Type) (X : ι → Type)
    [CommRing R] [∀ i, CommRing (X i)] where
  rep : R → ∀ i, X i
  one : ∀ᶠ i in u, rep 1 i = 1
  add (a b) : ∀ᶠ i in u, rep (a+b) i = rep a i + rep b i
  mul (a b) : ∀ᶠ i in u, rep (a*b) i = rep a i * rep b i

variable {u : Ultrafilter ι}

def Coeff.act {R : Type} {X : ι → Type} [CommRing R] [∀ i, CommRing (X i)]
    (C : Coeff u R X) (a : R) (i) : X i →+ X i :=
  .mulLeft (C.rep a i)

def Curved {b : Budget p} {L : Series u} {I : Sector} {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Strip b → BProbe L I X) : Prop :=
  ∀ {t f g h}, Strip.Chord t f g h →
    ∀ {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
      (x : ∀ i, Y i → X i),
      Read.Interp t ((P f).raw.read x : Read L (fun i => Env.atom I (Y i)))
        ((P g).raw.read x) ((P h).raw.read x)

variable {K : Type} [Field K] [NumberField K]

structure Frame (L : Series u) (P : Prism p K) (b : Budget p) where
  X : ι → Type
  [ring : ∀ i, CommRing (X i)]
  [finite : ∀ i, Finite (X i)]
  literal (i) : ModO K (p.val ^ b.n) →+* X i
  C : Coeff u P.R X
  compatible (a : 𝓞 K) : ∀ᶠ i in u, C.rep (P.of a) i = literal i (modO _ a)

  F (I : Sector) (g : Strip b) : BProbe L I X
  cap_F I g : (F I g).cap = b.n * (Module.finrank ℚ K * g.area)
  ceil_F I g {t} : (∀ r, 0 < r → g r ≤ t) → (F I g).Ceil t
  sup_F I {f g h} : (∀ r, 0 < r → h r = max (f r) (g r)) → F I h = F I f ⊔ F I g
  cool_F I {f g} {t} : 0 ≤ t →
    (∀ r, 0 < r → g r = max 0 (f r - t)) → (F I f).cool t = F I g
  interp_F I : Curved (F I)

  saturate I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val) →
    (F I g).pull (fun i => (literal i).toAddMonoidHom) = BProbe.tap t
  stable I g (x : ∀ i, X i) :
    (F I g).pull (fun i => .mulLeft (x i)) ≤ F I g
  teich I {c} (s : Slot p K) {f g} : P.isTeich c → c ≠ 0 →
    (∀ r, 0 < r → g r = max 0 (f r - P.w s c / r)) →
    (F I f).pull (C.act c) = F I g
  gate (a : Angle) {f g h} {W : World L} {x y : W.Val X} :
    Strip.Gate a f g h →
    W.Has (F a.left f).raw x →
    W.Has (F a.right g).raw y →
    W.Has ((F a.mid h).raw.focus a.all 0) (x * y)

  ghost (s : Slot p K) (I : Sector) (g : Strip b) : BProbe L I X
  ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    ghost s I g ≤ F I g
  ghost_killed {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).pull (C.act (P.eta s)) = ⊥
  sup_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I {f g h} :
    (∀ r, 0 < r → h r = max (f r) (g r)) →
      ghost s I h = ghost s I f ⊔ ghost s I g
  interp_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I : Curved (ghost s I)
  cap_ghost_le {s : Slot p K} (hs : s.1 ≤ b.shifts) I g :
    (ghost s I g).cap ≤ g.area
  le_cap_ghost {s : Slot p K} (hs : s.1 ≤ b.shifts) I (g : Strip b) {D : Band} {t} :
    Period p D → g.Flat D t → g.Low (Real.log p.val / p.val ^ s.1) →
    g.area ≤ (ghost s I g).cap

instance instNumberTheoryBealJetBoundsFrameFramering : OAI.fieldType (@Frame.ring) := @Frame.ring
instance instNumberTheoryBealJetBoundsFrameFramefinite : OAI.fieldType (@Frame.finite) := @Frame.finite

end OAI.NumberTheory.Beal.Jets

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Coefficients.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, CommRing (X i)] [∀ i, Finite (X i)]
variable {P Q : BProbe L I X}
variable {κ : Type*} {s : Finset κ}

namespace ProbeCalculus.BProbe

def Stable (P : BProbe L I X) : Prop :=
  ∀ c : ∀ i, X i, P.pull (fun i => .mulLeft (c i)) ≤ P

theorem Stable.sup (h : P.Stable) (h' : Q.Stable) : (P ⊔ Q).Stable :=
  fun c => (pull_sup ..).trans_le (sup_le_sup (h c) (h' c))

theorem stable_finset_sup {p : κ → BProbe L I X} (h : ∀ i ∈ s, (p i).Stable) :
    (s.sup p).Stable :=
  fun c => (pull_finset_sup ..).trans_le (Finset.sup_mono_fun fun i hi => h i hi c)

theorem Stable.pull {Y : ι → Type} [∀ i, CommRing (Y i)] [∀ i, Finite (Y i)]
    (h : P.Stable) (f : ∀ i, Y i →+* X i) :
    (P.pull (fun i => (f i).toAddMonoidHom)).Stable := by
  intro c
  refine le_trans ?_ (pull_mono _ (h fun i => f i (c i)))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun i x => map_mul (f i) _ _)).le

theorem Stable.pull_mul (h : P.Stable) (c : ∀ i, X i) :
    (P.pull (fun i => .mulLeft (c i))).Stable := by
  intro d
  refine le_trans ?_ (pull_mono _ (h d))
  rw [pull_pull, pull_pull]
  exact (pull_congr _ (Eventually.of_forall fun _ _ => mul_left_comm ..)).le

end ProbeCalculus.BProbe

namespace Jets.Coeff
open ProbeCalculus.BProbe

variable {R : Type} [CommRing R] (C : Coeff u R X)
variable {a b : R}

omit [∀ i, Finite (X i)] in
theorem zero : ∀ᶠ i in u, C.rep 0 i = 0 := by
  simpa using C.add 0 0

omit [∀ i, Finite (X i)] in
theorem act_apply (a : R) (i : ι) (x : X i) : C.act a i x = C.rep a i * x := rfl

def star (a : R) (P : BProbe L I X) : BProbe L I X := P.pull (C.act a)

theorem star_mono (a : R) (h : P ≤ Q) : C.star a P ≤ C.star a Q :=
  pull_mono _ h

theorem star_le (h : P.Stable) (a : R) : C.star a P ≤ P :=
  h _

theorem stable_star (h : P.Stable) (a : R) : (C.star a P).Stable :=
  h.pull_mul _

@[simp] theorem star_bot (a : R) : C.star a (⊥ : BProbe L I X) = ⊥ :=
  pull_bot _

theorem star_sup (a : R) (P Q : BProbe L I X) :
    C.star a (P ⊔ Q) = C.star a P ⊔ C.star a Q :=
  pull_sup ..

theorem star_finset_sup (a : R) (s : Finset κ) (p : κ → BProbe L I X) :
    C.star a (s.sup p) = s.sup (fun i => C.star a (p i)) :=
  pull_finset_sup ..

theorem cool_star (a : R) (P : BProbe L I X) (t : ℝ) :
    (C.star a P).cool t = C.star a (P.cool t) :=
  cool_pull ..

@[simp] theorem star_one (P : BProbe L I X) : C.star 1 P = P := by
  refine (pull_congr P ?_).trans (pull_id P)
  filter_upwards [C.one] with i h x
  simp [act_apply, h]

theorem star_mul (a b : R) (P : BProbe L I X) :
    C.star (a*b) P = C.star b (C.star a P) := by
  unfold star
  rw [pull_pull]
  refine pull_congr _ ?_
  filter_upwards [C.mul a b] with i h x
  rw [AddMonoidHom.coe_comp, Function.comp_apply, act_apply, act_apply, act_apply,
    h, mul_assoc]

theorem star_swap (a b : R) (P : BProbe L I X) :
    C.star a (C.star b P) = C.star b (C.star a P) := by
  rw [← star_mul, mul_comm, star_mul]

theorem star_anti (h : P.Stable) (hd : a ∣ b) : C.star b P ≤ C.star a P := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul]
  exact C.star_le (C.stable_star h _) _

theorem kill_dvd (h : C.star a P = ⊥) (hd : a ∣ b) : C.star b P = ⊥ := by
  obtain ⟨_, rfl⟩ := hd
  rw [star_mul, h, star_bot]

theorem kill_down (h : P ≤ Q) (hk : C.star a Q = ⊥) : C.star a P = ⊥ :=
  le_bot_iff.mp ((C.star_mono a h).trans_eq hk)

theorem star_zero_of (P : BProbe L I X) (h : ∀ᶠ i in u, C.rep a i = 0) : C.star a P = ⊥ := by
  refine (pull_congr _ ?_).trans (pull_zero _)
  filter_upwards [h] with i hi x
  simp [act_apply, hi]

@[simp] theorem star_zero (P : BProbe L I X) : C.star 0 P = ⊥ :=
  C.star_zero_of P C.zero

theorem star_add (a b : R) (P : BProbe L I X) :
    C.star (a+b) P ≤ C.star a P ⊔ C.star b P := by
  refine (pull_congr _ ?_).trans_le (pull_add_le P (C.act a) (C.act b))
  filter_upwards [C.add a b] with i h x
  simp [act_apply, h, add_mul]

theorem star_sum (s : Finset κ) (f : κ → R) (P : BProbe L I X) :
    C.star (∑ i ∈ s, f i) P ≤ s.sup (fun i => C.star (f i) P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (C.star_add _ _ P).trans (sup_le_sup le_rfl ih)

theorem kill_sum (s : Finset κ) (f : κ → R) (h : ∀ i ∈ s, C.star (f i) P = ⊥) :
    C.star (∑ i ∈ s, f i) P = ⊥ :=
  le_bot_iff.mp <| (C.star_sum s f P).trans (Finset.sup_le fun i hi => (h i hi).le)

theorem star_congr (h : C.star (a-b) P = ⊥) : C.star a P = C.star b P := by
  have aux (a b : R) (h : C.star (a-b) P = ⊥) : C.star a P ≤ C.star b P := by
    simpa only [sub_add_cancel, h, bot_sup_eq] using C.star_add (a-b) b P
  exact le_antisymm (aux a b h) (aux b a (C.kill_dvd h (by rw [← neg_sub a b, dvd_neg])))

def ker (a : R) (P : BProbe L I X) : BProbe L I X :=
  ⟨P.raw.transfer (C.act a) (Probe.tap 0),
    (Probe.le_transfer_iff (C.act a) P.raw (Probe.tap 0) (a := 0) le_rfl).mpr ⟨P.floor, (Probe.pull_tap ..).le⟩,
    bd_of_le (Probe.transfer_le (C.act a) P.raw (Probe.tap 0))⟩

theorem has_ker {W : World L} {x : W.Val X} :
    W.Has (C.ker a P).raw x ↔
      ∃ y : W.Val X, W.Has (Probe.tap 0 : Probe L I X) y ∧
        W.Has P.raw (fun i w => x i w - C.rep a i * y i w) :=
  World.has_transfer (W := W) (f := C.act a) (Q := P.raw) (P := Probe.tap 0) (y := x)

theorem le_ker : P ≤ C.ker a Q ↔ P ≤ Q ∧ C.star a P = ⊥ := by
  rw [← le_bot_iff]
  exact Probe.le_transfer_iff (C.act a) Q.raw P.raw (a := 0) (P := Probe.tap 0) le_rfl

theorem ker_le (a : R) (P : BProbe L I X) : C.ker a P ≤ P :=
  (C.le_ker.mp le_rfl).1

@[simp] theorem kill_ker (a : R) (P : BProbe L I X) :
    C.star a (C.ker a P) = ⊥ :=
  (C.le_ker.mp le_rfl).2

theorem ker_mono (a : R) (h : P ≤ Q) : C.ker a P ≤ C.ker a Q :=
  C.le_ker.mpr ⟨(C.ker_le a P).trans h, C.kill_ker _ _⟩

theorem ker_interval (hl : C.ker a Q ≤ P) (hu : P ≤ Q) :
    C.ker a P = C.ker a Q :=
  le_antisymm (C.ker_mono a hu) (C.le_ker.mpr ⟨hl, C.kill_ker _ _⟩)

theorem ker_dvd (hd : a ∣ b) (P : BProbe L I X) : C.ker a P ≤ C.ker b P :=
  C.le_ker.mpr ⟨C.ker_le a P, C.kill_dvd (C.kill_ker _ _) hd⟩

def loss (a : R) (P : BProbe L I X) : ℝ :=
  P.cap - (C.star a P).cap

theorem cap_star (a : R) (P : BProbe L I X) : (C.star a P).cap = P.cap - C.loss a P :=
  (sub_sub_cancel ..).symm

theorem cap_ker (a : R) (P : BProbe L I X) :
    (C.ker a P).cap = C.loss a P := by
  unfold loss
  rw [← defect_bot (C.star a P)]
  apply scale_inj u I
  rw [map_sub, scale_cap, scale_cap, scale_defect]
  exact Probe.len_transfer (C.act a) P.raw (a := 0) (P := Probe.tap 0) le_rfl

theorem cap_add (a : R) (P : BProbe L I X) :
    (C.star a P).cap + (C.ker a P).cap = P.cap := by
  rw [cap_ker, loss, add_sub_cancel]

@[simp] theorem loss_one (P : BProbe L I X) : C.loss 1 P = 0 := by simp [loss]

theorem loss_of_kill (h : C.star a P = ⊥) : C.loss a P = P.cap := by simp [loss, h]

theorem loss_eq_defect (a : R) (h : P.Stable) :
    C.loss a P = P.defect (C.star a P) :=
  (defect_of_ge (C.star_le h a)).symm

theorem loss_mul_eq (a b : R) (P : BProbe L I X) :
    C.loss (a*b) P = C.loss a P + C.loss b (C.star a P) := by
  rw [loss, loss, loss, star_mul, sub_add_sub_cancel]

theorem loss_mul (h : P.Stable) (a b : R) :
    C.loss (a*b) P ≤ C.loss a P + C.loss b P := by
  rw [loss_mul_eq]
  exact add_le_add le_rfl (pull_loss_mono _ (C.star_le h _))

theorem loss_mul_of_le (h : P.Stable) (hle : C.ker b P ≤ C.star a P) :
    C.loss (a*b) P = C.loss a P + C.loss b P := by
  rw [loss_mul_eq, ← cap_ker C b, C.ker_interval hle (C.star_le h _), cap_ker]

theorem loss_pow (h : P.Stable) (a : R) (n : ℕ) :
    C.loss (a^n) P ≤ n * C.loss a P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (C.loss_mul h ..).trans (add_le_add ih le_rfl)

theorem loss_finset_sup (s : Finset κ) (p : κ → BProbe L I X)
    (h : ∀ i ∈ s, (p i).Stable) (a : R) :
    C.loss a (s.sup p) ≤ ∑ i ∈ s, C.loss a (p i) := by
  rw [C.loss_eq_defect _ (stable_finset_sup h), star_finset_sup]
  exact (defect_finset_sup ..).trans_eq
    (Finset.sum_congr rfl fun i hi => (C.loss_eq_defect _ (h i hi)).symm)

structure Full (x : R) (n : ℕ) (P : BProbe L I X) : Prop where
  stable : P.Stable
  nilp : C.star (x^n) P = ⊥
  rank : P.cap = n * C.loss x P

namespace Full

variable {C} {x : R} {n : ℕ} (h : C.Full x n P)
variable {i j : ℕ}
include h

theorem loss_pow_eq (hi : i ≤ n) : C.loss (x^i) P = i * C.loss x P := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  apply le_antisymm (C.loss_pow h.stable ..)
  apply le_of_add_le_add_right (a := j * C.loss x P)
  rw [← add_mul, ← Nat.cast_add, ← h.rank, ← C.loss_of_kill h.nilp, pow_add]
  exact (C.loss_mul h.stable ..).trans (add_le_add le_rfl (C.loss_pow h.stable ..))

theorem ker_pow (hi : i ≤ n) : C.ker (x^i) P = C.star (x^(n-i)) P := by
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, ← pow_add, Nat.sub_add_cancel hi, h.nilp]
  rw [cap_ker, cap_star, h.loss_pow_eq hi, h.loss_pow_eq (Nat.sub_le ..),
    Nat.cast_sub hi, h.rank, sub_mul, sub_sub_cancel]

theorem ker_le_star (hi : 2*i ≤ n) : C.ker (x^i) P ≤ C.star (x^i) P := by
  rw [h.ker_pow (by omega : i ≤ n)]
  exact C.star_anti h.stable (pow_dvd_pow _ (by omega))

theorem loss_mul_eq_of_dvd (hi : 2*i ≤ n) (hd : a*b ∣ x^i) :
    C.loss (a*b) P = C.loss a P + C.loss b P :=
  C.loss_mul_of_le h.stable <| calc
    _ ≤ C.ker (x^i) P := C.ker_dvd (dvd_of_mul_left_dvd hd) _
    _ ≤ _ := (h.ker_le_star hi).trans (C.star_anti h.stable (dvd_of_mul_right_dvd hd))

theorem loss_prod_eq_of_dvd (hi : 2*i ≤ n) (s : Finset κ) (f : κ → R)
    (hd : (∏ i ∈ s, f i) ∣ x^i) :
    C.loss (∏ i ∈ s, f i) P = ∑ i ∈ s, C.loss (f i) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hk ih =>
    rw [Finset.prod_insert hk] at hd
    rw [Finset.prod_insert hk, Finset.sum_insert hk,
      h.loss_mul_eq_of_dvd hi hd, ih (dvd_of_mul_left_dvd hd)]

theorem ker_factor (hi : 2*i ≤ n) (he : b*a = x^i) :
    C.ker a P = C.star (x^(n-i)*b) P := by
  have hi' : i ≤ n := by omega
  symm
  refine eq_of_cap_le (C.le_ker.mpr ⟨C.star_le h.stable _, ?_⟩) ?_
  · rw [← star_mul, mul_assoc, he, ← pow_add, Nat.sub_add_cancel hi', h.nilp]
  rw [cap_ker, cap_star, le_sub_iff_add_le', h.rank]
  refine (add_le_add (C.loss_mul h.stable ..) le_rfl).trans ?_
  rw [add_assoc, ← h.loss_mul_eq_of_dvd hi (dvd_of_eq he), he,
    h.loss_pow_eq hi', h.loss_pow_eq (Nat.sub_le ..), Nat.cast_sub hi',
    sub_mul, sub_add_cancel]

end Full

end Jets.Coeff

end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/JetBounds/Strip.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Jets
open Profile MeasureTheory Filter

variable {p : Nat.Primes}
variable {b : Budget p} {D D' : Band} {t r : ℝ}

theorem prime_gt (p : Nat.Primes) : (1 : ℝ) < p.val := by
  exact_mod_cast p.prop.one_lt

theorem log_prime_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (prime_gt _)

theorem Period.len (h : Period p D) : D.len = Real.log p.val := by
  rw [Band.len, h, mul_div_cancel_right₀ _ D.pos.ne']

namespace Strip

variable {f g k : Strip b}

theorem ext_pos (h : ∀ r, 0 < r → f r = g r) : f = g := by
  refine Strip.ext (funext fun r => ?_)
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem nonneg (g : Strip b) (r) : 0 ≤ g r := by
  rcases lt_or_ge 0 r with hr | hr
  · exact g.win.le hr
  · exact (g.off hr).ge

theorem measurable (g : Strip b) : Measurable g :=
  g.win.measurable

def On (g : Strip b) (D : Band) : Prop :=
  ∀ ⦃r⦄, r ∉ D → g r = 0

theorem on_of_pos (h : ∀ r, 0 < r → r ∉ D → g r = 0) : g.On D :=
  fun {r} hr => (lt_or_ge 0 r).elim (fun hp => h r hp hr) g.off

theorem On.mono (h : g.On D) (hle : D ≤ D') : g.On D' :=
  fun _ hr => h (mt (@hle _) hr)

theorem exists_on (g : Strip b) : ∃ D, g.On D := by
  obtain ⟨l, u, hl, hlu, hu⟩ := g.win.band.compactRange
  refine ⟨⟨l, u+1, hl, hlu.trans (lt_add_one _)⟩, on_of_pos fun r hr hd => ?_⟩
  by_contra h
  have hm := hu (a := r) ⟨hr, h⟩
  exact hd ⟨hm.1, hm.2.trans_lt (lt_add_one _)⟩

def Ceil (g : Strip b) (t : ℝ) : Prop := ∀ r, 0 < r → g r ≤ t

theorem Ceil.nonneg (h : g.Ceil t) : 0 ≤ t :=
  (g.nonneg 1).trans (h _ one_pos)

theorem Ceil.mono {u : ℝ} (h : g.Ceil t) (hle : t ≤ u) : g.Ceil u :=
  fun r hr => (h r hr).trans hle

theorem Low.mono {E E' : ℝ} (h : g.Low E) (hle : E ≤ E') : g.Low E' :=
  fun r hr => (h r hr).trans hle

theorem On.low (h : g.On D) (hc : g.Ceil t) : g.Low (D.hi * t) := by
  intro r hr
  by_cases hd : r ∈ D
  · exact mul_le_mul hd.2.le (hc r hr) (g.nonneg _) D.hi_pos.le
  · rw [h hd, mul_zero]
    exact mul_nonneg D.hi_pos.le hc.nonneg

theorem Flat.onBand (h : g.Flat D t) : g.On D :=
  on_of_pos fun r hr hd => (h.2 r hr).trans (D.up_of_notMem _ _ hd)

theorem Flat.of_mem (h : g.Flat D t) (hr : r ∈ D) : g r = t := by
  rw [h.2 r (D.mem_pos hr), D.up_of_mem _ _ hr, max_eq_right h.1]

theorem Flat.ceil (h : g.Flat D t) : g.Ceil t := by
  intro r hr
  by_cases hd : r ∈ D
  · exact (h.of_mem hd).le
  · exact (h.onBand hd).le.trans h.1

instance : PartialOrder (Strip b) :=
  PartialOrder.lift val (fun _ _ => Strip.ext)

theorem le_def : f ≤ g ↔ ∀ r, f r ≤ g r := .rfl

theorem le_of_pos (h : ∀ r, 0 < r → f r ≤ g r) : f ≤ g := by
  refine le_def.mpr fun r => ?_
  rcases lt_or_ge 0 r with hr | hr
  · exact h r hr
  · rw [f.off hr, g.off hr]

theorem Ceil.of_le (h : g.Ceil t) (hle : f ≤ g) : f.Ceil t :=
  fun r hr => (hle r).trans (h r hr)

theorem On.of_le (h : g.On D) (hle : f ≤ g) : f.On D :=
  fun {r} hr => ((hle r).trans_eq (h hr)).antisymm (f.nonneg r)

instance : OrderBot (Strip b) where
  bot := ⟨fun _ => 0, Window.const 0,
          fun _ => by simpa using b.pos.le, fun _ => rfl⟩
  bot_le g := g.nonneg

@[simp] theorem bot_apply (r : ℝ) : (⊥ : Strip b) r = 0 := rfl

instance : Max (Strip b) where
  max f g :=
    ⟨fun r => max (f r) (g r), f.win.sup g.win, by
      intro r hr
      rw [mul_max_of_nonneg _ _ hr.le]
      exact max_le (f.low hr) (g.low hr),
    fun hr => by rw [f.off hr, g.off hr, max_self]⟩

instance : Min (Strip b) where
  min f g :=
    ⟨fun r => min (f r) (g r), f.win.inf g.win,
      fun hr => (mul_le_mul_of_nonneg_left (min_le_left ..) hr.le).trans (f.low hr),
      fun hr => by rw [f.off hr, g.off hr, min_self]⟩

instance : Lattice (Strip b) :=
  Function.Injective.lattice val (fun _ _ => Strip.ext)
    .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] theorem sup_apply (f g : Strip b) (r : ℝ) :
    (f ⊔ g) r = max (f r) (g r) := rfl

@[simp] theorem inf_apply (f g : Strip b) (r : ℝ) :
    (f ⊓ g) r = min (f r) (g r) := rfl

theorem On.sup (h : f.On D) (h' : g.On D) : (f ⊔ g).On D :=
  fun _ hr => by rw [sup_apply, h hr, h' hr, max_self]

theorem disjoint_iff : Disjoint f g ↔ ∀ r, f r = 0 ∨ g r = 0 := by
  rw [disjoint_iff_inf_le, le_def]
  exact forall_congr' fun r => by
    rw [inf_apply, bot_apply, min_le_iff, (f.nonneg r).ge_iff_eq',
      (g.nonneg r).ge_iff_eq']

theorem On.disjoint (h : f.On D) (h' : g.On D')
    (hd : Disjoint (D : Set ℝ) (D' : Set ℝ)) : Disjoint f g := by
  refine disjoint_iff.mpr fun r => ?_
  by_cases hr : r ∈ D
  · exact .inr (h' (Set.disjoint_left.mp hd hr))
  · exact .inl (h hr)

def clip (b : Budget p) (φ : ℝ → ℝ) (hφ : Window 0 φ) : Strip b where
  val r := if 0 < r then min (φ r) (b.energy / r) else 0
  win := hφ.of_le
    (Measurable.ite measurableSet_Ioi
      (hφ.measurable.min (measurable_const.div measurable_id')) measurable_const)
    (fun r hr => by
      rw [ite_eq_left hr]
      exact le_min (hφ.le hr) (div_nonneg b.pos.le hr.le))
    (fun r hr => by rw [ite_eq_left hr]; exact min_le_left ..)
  low hr := by rw [ite_eq_left hr, ← le_div_iff₀' hr]; exact min_le_right ..
  off hr := ite_eq_right hr.not_gt

theorem clip_apply {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r) :
    clip b φ hφ r = min (φ r) (b.energy / r) := ite_eq_left hr

theorem clip_of_low {φ : ℝ → ℝ} {hφ : Window 0 φ} (hr : 0 < r)
    (h : r * φ r ≤ b.energy) :
    clip b φ hφ r = φ r := by
  rw [clip_apply hr, min_eq_left ((le_div_iff₀' hr).mpr h)]

def rect (b : Budget p) (D : Band) (t : ℝ) : Strip b :=
  clip b (D.up 0 t) (D.window_up ..)

theorem le_rect (ht : 0 ≤ t) :
    g ≤ rect b D t ↔ g.On D ∧ g.Ceil t := by
  constructor
  · intro h
    have le (r) (hr : 0 < r) : g r ≤ D.up 0 t r :=
      (h r).trans (by rw [rect, clip_apply hr]; exact min_le_left ..)
    constructor
    · refine on_of_pos fun r hr hd =>
        ((le r hr).trans_eq (D.up_of_notMem _ _ hd)).antisymm (g.nonneg r)
    · intro r hr
      refine (le r hr).trans ?_
      by_cases hd : r ∈ D
      · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      · rwa [D.up_of_notMem _ _ hd]
  · rintro ⟨ho, hc⟩
    refine le_of_pos fun r hr => ?_
    rw [rect, clip_apply hr]
    refine le_min ?_ ((le_div_iff₀' hr).mpr (g.low hr))
    by_cases hd : r ∈ D
    · rw [D.up_of_mem _ _ hd, max_eq_right ht]
      exact hc r hr
    · rw [D.up_of_notMem _ _ hd, ho hd]

theorem rect_flat (ht : 0 ≤ t) (he : D.hi * t ≤ b.energy) :
    (rect b D t).Flat D t := by
  refine ⟨ht, fun r hr => clip_of_low hr ?_⟩
  by_cases hd : r ∈ D
  · rw [D.up_of_mem _ _ hd, max_eq_right ht]
    exact (mul_le_mul_of_nonneg_right hd.2.le ht).trans he
  · rw [D.up_of_notMem _ _ hd, mul_zero]
    exact b.pos.le

def lower (g : Strip b) (φ : ℝ → ℝ) (hm : Measurable φ)
    (h : ∀ r, 0 < r → 0 ≤ φ r ∧ φ r ≤ g r)
    (ho : ∀ r, r ≤ 0 → φ r = 0) : Strip b where
  val := φ
  win := g.win.of_le hm (fun r hr => (h r hr).1) (fun r hr => (h r hr).2)
  low {r} hr := (mul_le_mul_of_nonneg_left (h r hr).2 hr.le).trans (g.low hr)
  off := ho _

def cool (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max t 0))
    (measurable_const.max (g.measurable.sub measurable_const))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem cool_apply (g : Strip b) (ht : 0 ≤ t) (r : ℝ) :
    g.cool t r = max 0 (g r - t) := by
  simp [cool, lower, max_eq_left ht]

def tilt (g : Strip b) (t : ℝ) : Strip b :=
  g.lower (fun r => max 0 (g r - max (t/r) 0))
    (measurable_const.max (g.measurable.sub
      ((measurable_const.div measurable_id').max measurable_const)))
    (fun r _ => ⟨le_max_left .., max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))⟩)
    (fun _ hr => by simp [g.off hr])

theorem tilt_apply (g : Strip b) (ht : 0 ≤ t) (hr : 0 < r) :
    g.tilt t r = max 0 (g r - t/r) := by
  simp [tilt, lower, max_eq_left (div_nonneg ht hr.le)]

theorem tilt_le (g : Strip b) (t : ℝ) : g.tilt t ≤ g :=
  fun r => max_le (g.nonneg r) (sub_le_self _ (le_max_right ..))

@[simp] theorem tilt_zero (g : Strip b) : g.tilt 0 = g := by
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g le_rfl hr, zero_div, sub_zero, max_eq_right (g.nonneg _)]

theorem tilt_eq_bot (h : g.Low t) : g.tilt t = ⊥ := by
  have ht : 0 ≤ t := (mul_nonneg zero_le_one (g.nonneg 1)).trans (h 1 one_pos)
  refine ext_pos fun r hr => ?_
  rw [tilt_apply g ht hr, bot_apply, max_eq_left_iff, sub_nonpos, le_div_iff₀' hr]
  exact h r hr

def cut (g : Strip b) (D : Band) : Strip b :=
  g.lower ((D : Set ℝ).indicator g) (g.measurable.indicator D.measurableSet)
    (fun r _ => by
      by_cases hd : r ∈ (D : Set ℝ)
      · rw [Set.indicator_of_mem hd]; exact ⟨g.nonneg _, le_rfl⟩
      · rw [Set.indicator_of_notMem hd]; exact ⟨le_rfl, g.nonneg _⟩)
    (fun r hr => Set.indicator_of_notMem (fun hd => hr.not_gt (D.mem_pos hd)) _)

theorem cut_on (g : Strip b) (D : Band) : (g.cut D).On D :=
  fun _ hd => Set.indicator_of_notMem hd _

theorem cut_of_mem (g : Strip b) (hr : r ∈ D) : g.cut D r = g r :=
  Set.indicator_of_mem (show r ∈ (D : Set ℝ) from hr) _

theorem cut_le (g : Strip b) (D : Band) : g.cut D ≤ g := by
  intro r
  by_cases hd : r ∈ D
  · exact (g.cut_of_mem hd).le
  · exact (g.cut_on D hd).trans_le (g.nonneg _)

def Simple (g : Strip b) : Prop := ∃ D, Period p D ∧ g.On D

def period (p : Nat.Primes) (l : ℝ) (hl : 0 < l) : Band :=
  ⟨l, p.val*l, hl, lt_mul_of_one_lt_left hl (prime_gt _)⟩

theorem On.simple (h : g.On D) (hD : D.hi ≤ p.val * D.lo) : g.Simple :=
  ⟨period p _ D.pos, rfl, h.mono (by exact Band.le_iff.mpr ⟨le_rfl, hD⟩)⟩

theorem induction_simple {motive : Strip b → Prop}
    (base : ∀ g : Strip b, g.Simple → motive g)
    (step : ∀ f g, Disjoint f g → motive f → motive g → motive (f ⊔ g))
    (g : Strip b) : motive g := by
  obtain ⟨D, hg⟩ := g.exists_on
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (D.hi / D.lo) (prime_gt p)
  rw [div_lt_iff₀ D.pos] at hn
  induction n generalizing D g with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm D.lt hn).elim
  | succ n ih =>
    rcases le_or_gt D.hi (p.val * D.lo) with h | h
    · exact base g (hg.simple h)
    let A := period p _ D.pos
    let B : Band := ⟨A.hi, D.hi, A.hi_pos, h⟩
    have he : g = g.cut A ⊔ g.cut B := by
      refine le_antisymm (fun r => ?_) (sup_le (cut_le _ _) (cut_le _ _))
      by_cases hd : r ∈ D
      · rw [sup_apply]
        rcases lt_or_ge r A.hi with hl | hr
        · exact le_max_of_le_left (g.cut_of_mem (D := A) ⟨hd.1, hl⟩).ge
        · exact le_max_of_le_right (g.cut_of_mem (D := B) ⟨hr, hd.2⟩).ge
      · exact (hg hd).trans_le (nonneg ..)
    rw [he]
    refine step _ _ ?_ (base _ ⟨A, rfl, cut_on _ _⟩) (ih _ _ (cut_on _ _) ?_)
    · exact (g.cut_on A).disjoint (g.cut_on B) <|
        Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge hb.1
    · rwa [pow_succ, mul_assoc] at hn

theorem integral (g : Strip b) : Integrable g logHaar := by
  simpa only [sub_zero] using g.win.logIntegrable

@[simp] theorem area_bot : area (⊥ : Strip b) = 0 :=
  integral_zero _ _

theorem Chord.area (h : Chord t f g k) :
    k.area = (1-t) * f.area + t * g.area := by
  unfold Strip.area
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (f.integral.const_mul _) (g.integral.const_mul _)]
  exact integral_congr_ae (logHaar_ae_pos.mono h.2)

theorem Flat.area (h : g.Flat D t) : g.area = D.len * t := by
  have he := D.integral_up 0 t
  simp only [sub_zero, max_eq_right h.1] at he
  exact (integral_congr_ae (logHaar_ae_pos.mono h.2)).trans he

theorem area_sup (h : Disjoint f g) : (f ⊔ g).area = f.area + g.area := by
  rw [area, area, area, ← integral_add f.integral g.integral]
  refine congrArg (fun l : ℝ → ℝ => ∫ r, l r ∂logHaar) <| funext fun r => ?_
  rw [sup_apply]
  rcases disjoint_iff.mp h r with hr | hr
  · rw [hr, zero_add, max_eq_right (g.nonneg _)]
  · rw [hr, add_zero, max_eq_left (f.nonneg _)]

theorem reflect (h : g.On D) {E : ℝ} (hE : 0 < E) :
    ∃ (f k : Strip b) (t u : ℝ), f.On D ∧ 0 < t ∧ Chord t f g k ∧
      k.Flat D u ∧ k.Low E := by
  let v := min E b.energy / D.hi
  have hv : 0 < v := div_pos (lt_min hE b.pos) D.hi_pos
  have ⟨hvE, hvb⟩ : D.hi * v ≤ E ∧ D.hi * v ≤ b.energy := by
    rw [← le_min_iff, mul_div_cancel₀ _ D.hi_pos.ne']
  let r := rect b D v
  have hr : r.Flat D v := rect_flat hv.le hvb
  obtain ⟨M, hM⟩ := g.win.bdd
  let a := v / max M 1
  have hm : 0 < max M 1 := lt_max_of_lt_right one_pos
  have ha : 0 < a := div_pos hv hm
  have ha1 : 0 < 1 + a := add_pos one_pos ha
  have ag (x : ℝ) (hx : 0 < x) : a * g x ≤ r x := by
    by_cases hd : x ∈ D
    · rw [hr.of_mem hd]
      refine (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 1)) ha.le).trans_eq ?_
      exact div_mul_cancel₀ _ hm.ne'
    · rw [h hd, mul_zero, hr.onBand hd]
  let f := r.lower (fun x => r x - a * g x)
    (r.measurable.sub (measurable_const.mul g.measurable))
    (fun x hx => ⟨sub_nonneg.mpr (ag x hx),
      sub_le_self _ (mul_nonneg ha.le (g.nonneg _))⟩)
    (fun _ hx => by rw [r.off hx, g.off hx, mul_zero, sub_zero])
  have hf : f.On D :=
    hr.onBand.of_le (fun _ => sub_le_self _ (mul_nonneg ha.le (g.nonneg _)))
  let k := r.lower (fun x => r x / (1+a))
    (r.measurable.div_const _)
    (fun x _ => ⟨div_nonneg (r.nonneg _) ha1.le,
      div_le_self (r.nonneg _) (le_add_of_nonneg_right ha.le)⟩)
    (fun _ hx => by rw [r.off hx, zero_div])
  let t := a / (1+a)
  have ht : 0 < t := div_pos ha ha1
  refine ⟨f, k, t, v / (1+a), hf, ht, ⟨⟨ht.le, (div_le_one ha1).mpr
    (le_add_of_nonneg_left zero_le_one)⟩, ?_⟩, ⟨(div_pos hv ha1).le, ?_⟩, ?_⟩
  · intro x _
    change r x / _ = (_ - a / _) * (r x - a * g x) + a / _ * g x
    field_simp
    ring
  · intro x _
    change r x / _ = _
    by_cases hd : x ∈ D
    · rw [D.up_of_mem _ _ hd, hr.of_mem hd, max_eq_right (div_pos hv ha1).le]
    · rw [D.up_of_notMem _ _ hd, hr.onBand hd, zero_div]
  · intro x hx
    refine le_trans ?_ ((hr.onBand.low hr.ceil).mono hvE x hx)
    exact mul_le_mul_of_nonneg_left
      (div_le_self (r.nonneg x) (le_add_of_nonneg_right ha.le)) hx.le

end Strip
end OAI.NumberTheory.Beal.Jets

end
end
end
