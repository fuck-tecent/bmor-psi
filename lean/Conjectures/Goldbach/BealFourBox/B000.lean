import Mathlib
import Conjectures.Goldbach.BealFourBox.A000
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorFlat

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Band
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  lt : lo < hi
theorem Band.ext {a b : Band} (hl : a.lo = b.lo) (hh : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all
namespace Band
instance : Inhabited Band := ⟨⟨1, 2, zero_lt_one, one_lt_two⟩⟩
instance : SetLike Band ℝ where
  coe I := Set.Ico I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨h1, h2⟩ := (Set.Ico_eq_Ico_iff (.inl I.lt)).mp h
    exact Band.ext h1 h2
instance : PartialOrder Band := PartialOrder.lift _ SetLike.coe_injective
instance : IsConcreteLE Band ℝ := ⟨Iff.rfl⟩
variable {I J : Band} {r : ℝ}
theorem mem_iff : r ∈ I ↔ I.lo ≤ r ∧ r < I.hi := Iff.rfl
theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Ico_subset_Ico_iff I.lt
variable (I)
theorem coe_eq : (I : Set ℝ) = Set.Ico I.lo I.hi := rfl
@[simp] theorem lo_mem : I.lo ∈ I := ⟨le_rfl, I.lt⟩
theorem hi_pos : 0 < I.hi := I.pos.trans I.lt
theorem mem_pos (h : r ∈ I) : 0 < r := I.pos.trans_le h.1
def len : ℝ := Real.log (I.hi / I.lo)
theorem len_pos : 0 < I.len := Real.log_pos ((one_lt_div I.pos).mpr I.lt)
theorem len_eq : I.len = Real.log I.hi - Real.log I.lo :=
  Real.log_div I.hi_pos.ne' I.pos.ne'
@[simp] theorem exp_len : Real.exp I.len = I.hi / I.lo :=
  Real.exp_log (div_pos I.hi_pos I.pos)
def width : ℝ := 1 / I.lo - 1 / I.hi
theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)
variable (c : ℝ) (hc : 0 < c)
def scale (c : ℝ) (hc : 0 < c) : Band :=
  ⟨c * I.lo, c * I.hi, mul_pos hc I.pos, mul_lt_mul_of_pos_left I.lt hc⟩
@[simp] theorem lo_scale : (I.scale c hc).lo = c * I.lo := rfl
@[simp] theorem hi_scale : (I.scale c hc).hi = c * I.hi := rfl
theorem mem_scale : r ∈ I.scale c hc ↔ r/c ∈ I := by
  simp only [mem_iff, lo_scale, hi_scale, le_div_iff₀' hc, div_lt_iff₀' hc]
@[simp] theorem mul_mem_scale : c*r ∈ I.scale c hc ↔ r ∈ I := by
  rw [mem_scale, mul_div_cancel_left₀ _ hc.ne']
@[simp] theorem len_scale : (I.scale c hc).len = I.len := by
  rw [len, hi_scale, lo_scale, mul_div_mul_left _ _ hc.ne']
  rfl
@[simp] theorem width_scale : (I.scale c hc).width = I.width / c := by
  simp [width, div_eq_mul_inv, sub_mul]
@[simp] theorem scale_one : I.scale 1 zero_lt_one = I := by
  apply Band.ext <;> simp
theorem scale_scale (d : ℝ) (hd : 0 < d) :
    (I.scale c hc).scale d hd = I.scale (d*c) (mul_pos hd hc) := by
  apply Band.ext <;> simp [mul_assoc]
end Band
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Jets
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
variable (p : ℕ) [Fact p.Prime]
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)
variable {p}
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Spectral
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Spectral
open Real NumberField OAI.NumberTheory.Transcendence.Arith MeasureTheory
open scoped Matrix Classical BigOperators
structure Flag where
  mat : Matrix (Fin 2) (Fin 2) ℤ
  det : mat.det = 1
  w : ℝ
  c : ℝ
  d : ℝ
  w_nonneg : 0 ≤ w
  c_nonneg : 0 ≤ c
  d_le : d ≤ c
variable {K : Type} [Field K] [NumberField K]
namespace Flag
variable (F : Flag)
abbrev α := F.mat 0
abbrev β := F.mat 1
def cross {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  F.α 0 * z 1 - F.α 1 * z 0
def pivot {R : Type*} [Ring R] (z : Fin 2 → R) : R :=
  z 0 * F.β 1 - z 1 * F.β 0
def slope {R : Type*} [Field R] (z : Fin 2 → R) : R :=
  F.cross z / F.pivot z
def FitsLocal {p : ℕ} [Fact p.Prime] (z : Fin 2 → PadicAlgCl p) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (F.slope z) (F.c / log p) (F.d / log p)
def Fits (v : FinPlace K) (z : Fin 2 → K) : Prop :=
  F.pivot z ≠ 0 ∧ JBound (v.embedding (F.slope z))
    (F.c / log v.resPrime.val) (F.d / log v.resPrime.val)
def psi (band : Band) : ℝ :=
  ∫ u in band, min F.w (min (2 * F.c / u - F.w) (F.d / u))
    ∂(volume.map exp)
def fee (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  log ‖M.det‖ / 4 + log ‖(a ᵥ* M⁻¹) ⬝ᵥ a‖ / 2
def Null : Prop := F.w = 0 ∧ F.c = 0 ∧ F.d = 0
end Flag
def Stable (band : Band) (flag : FinPlace K → Flag) : Prop :=
  ∃ ρ > band.width, ∀ z : Fin 2 → K, z ≠ 0 →
    ρ ≤ ∑ᶠ v, v.place.weight *
        (if (flag v).cross z = 0 then -(flag v).w/2 else (flag v).w/2)
def delta (v : FinPlace K) (z : Fin 2 → K) : ℝ :=
  -log (max (v.abv (z 0)) (v.abv (z 1)))
def theta (band : Band) : ℝ :=
  let q := band.hi / band.lo
  (1 - eulerMascheroniConstant + q / (q - 1) * log q - log (q - 1)) / 2 -
    log (2 * π * exp 1) / 2
structure Input (K : Type) [Field K] [NumberField K] where
  band : Band
  x : Fin 2 → 𝓞 K
  x_ne_zero : x ≠ 0
  flag : FinPlace K → Flag
  fits : ∀ v, (flag v).Fits v (fun i ↦ x i)
  stable : Stable band flag
  finite : {v | ¬ (flag v).Null}.Finite
  m : ℕ
  L : Matrix (Fin m ⊕ Fin 2) (Fin 2) (𝓞 K)
  slot : Gal(K/ℚ) → Fin m ⊕ Fin 2
  slot_eq : ∀ τ i, L (slot τ) i = τ (x i : K)
  Ldummy : ∀ i j, L (.inr i) j = 0
namespace Input
variable (s : Input K)
abbrev Rows := Fin s.m ⊕ Fin 2
def Xi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x ↦ σ x
  1 + Tᴴ * T
def j : ℝ :=
  𝔼 σ : K →+* ℂ, log ‖(s.Xi σ).det‖ / 2
def S (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee (s.Xi σ)
def δ (v : FinPlace K) : ℝ :=
  delta v (fun i ↦ s.x i)
def Bound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi s.band + 2 * s.band.width * s.δ v - (s.flag v).w * s.S v) ≤
  s.band.width * (s.j + 2 * s.band.len + 4 * theta s.band)
end Input
def SpectralInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    (s : Input K), s.Bound
end OAI.NumberTheory.Beal.Spectral
end
end
end

-- OAI.NumberTheory.Beal.Cone.Sector
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory
structure Sector where
  lo : ℝ
  hi : ℝ
  lt : lo < hi
theorem Sector.ext {a b : Sector} (hl : a.lo = b.lo) (hh : a.hi = b.hi) : a = b := by
  cases a; cases b; simp_all
namespace Sector
variable {I J : Sector}
instance : Inhabited Sector := ⟨⟨0,1,zero_lt_one⟩⟩
instance : SetLike Sector ℝ where
  coe I := Set.Icc I.lo I.hi
  coe_injective := by
    intro I J h
    obtain ⟨hl, hh⟩ := (Set.Icc_eq_Icc_iff I.lt.le).mp h
    exact Sector.ext hl hh
theorem mem_iff {s : ℝ} : s ∈ I ↔ I.lo ≤ s ∧ s ≤ I.hi := Iff.rfl
instance : PartialOrder Sector := PartialOrder.lift _ SetLike.coe_injective
instance : IsConcreteLE Sector ℝ := ⟨Iff.rfl⟩
theorem le_iff : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Set.Icc_subset_Icc_iff I.lt.le
@[simp] theorem lo_mem (I : Sector) : I.lo ∈ I := ⟨le_rfl,I.lt.le⟩
@[simp] theorem hi_mem (I : Sector) : I.hi ∈ I := ⟨I.lt.le,le_rfl⟩
instance : SemilatticeSup Sector where
  sup I J := ⟨min I.lo J.lo, max I.hi J.hi,
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le I.lt (le_max_left _ _))⟩
  le_sup_left _ _ := le_iff.mpr ⟨min_le_left .., le_max_left ..⟩
  le_sup_right _ _ := le_iff.mpr ⟨min_le_right .., le_max_right ..⟩
  sup_le _ _ _ hi hj := by
    rw [le_iff] at *
    exact ⟨le_min hi.1 hj.1, max_le hi.2 hj.2⟩
@[simp] theorem lo_sup : (I ⊔ J).lo = min I.lo J.lo := rfl
@[simp] theorem hi_sup : (I ⊔ J).hi = max I.hi J.hi := rfl
end Sector
def up (h : ℝ) : Plane := PiLp.single 2 1 h
def temp (s : ℝ) (a : Plane) : ℝ := a 0 * s + a 1
def topTemp (S : Finset Plane) (s : ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h (temp s) else 0
def slopeVol : Measure ℝ :=
  ((stdGaussian Plane).withDensity (fun g => ENNReal.ofReal (Real.sqrt (2 * Real.pi) * g 1))).map
    fun g => g 0 / g 1
def Sector.mass (I : Sector) : ℝ := slopeVol.real I
def Sector.width (I : Sector) (f : ℝ → ℝ) : ℝ := ∫ s in (I : Set ℝ), f s ∂slopeVol
def Sector.w (I : Sector) (S : Finset Plane) : ℝ := I.width (topTemp S)
def Sector.dot (I : Sector) (a : Plane) : ℝ := I.width (fun s => temp s a)
variable (s h k c : ℝ) (a b : Plane)
@[simp] theorem temp_up : temp s (up h) = h := by simp [temp, up]
@[simp] theorem up_zero : up 0 = 0 := by simp [up]
theorem up_add : up (h+k) = up h + up k := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_neg : up (-h) = -up h := by
  ext i; simp [up, PiLp.single_apply]; split <;> simp
theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]
theorem up_mul (c h : ℝ) : up (c*h) = c • up h := by
  ext i; simp [up, PiLp.single_apply]
@[simp] theorem temp_zero : temp s 0 = 0 := by simp [temp]
@[simp] theorem temp_add : temp s (a + b) = temp s a + temp s b := by simp [temp]; ring
@[simp] theorem temp_neg : temp s (-a) = -temp s a := by simp [temp]; ring
@[simp] theorem temp_sub : temp s (a - b) = temp s a - temp s b := by simp [sub_eq_add_neg]
@[simp] theorem temp_smul : temp s (c • a) = c * temp s a := by simp [temp]; ring
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.Beal.Cut
section
section
namespace OAI.NumberTheory.Beal
open Cone
structure Cut where
  I : Sector
  J : Sector
  le : J ≤ I
def Cut.full (I : Sector) : Cut := ⟨I,I,le_rfl⟩
end OAI.NumberTheory.Beal
end
end

-- OAI.NumberTheory.Beal.Cone.Environment
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
structure Rows (X : Type) where
  ι : Type
  [fintype : Fintype ι]
  α : ι → Type
  tag : ι → Sector
  equiv : X ≃ ∀ i, α i
instance instRowsFintype {X : Type} (r : Rows X) : Fintype r.ι := r.fintype
variable {X Y Z W κ : Type} {I J : Sector}
def Rows.rel (R : Rows X) (I : Sector) (x x' : X) : Prop :=
  ∀ i, R.tag i ≤ I → R.equiv x i = R.equiv x' i
structure Env (X : Type) where
  rel : Sector → X → X → Prop
  valid : ∃ R : Rows X, R.rel = rel
theorem Env.ext {A B : Env X} (h : ∀ I x x', A.rel I x x' ↔ B.rel I x x') : A = B := by
  have h : A.rel = B.rel := funext fun I => funext fun x => funext fun x' => propext (h I x x')
  cases A; cases B; congr
namespace Rows
variable (R : Rows X)
def env : Env X := ⟨R.rel, R, rfl⟩
instance [Nonempty X] (i : R.ι) : Nonempty (R.α i) := ⟨R.equiv (Classical.arbitrary _) i⟩
instance [Finite X] [Nonempty X] (i : R.ι) : Finite (R.α i) :=
  .of_surjective _ ((Function.surjective_eval i).comp R.equiv.surjective)
def atom (I : Sector) (X : Type) : Rows X where
  ι := Unit
  α _ := X
  tag _ := I
  equiv := (Equiv.funUnique Unit X).symm
theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') :=
  ⟨fun h => h (), fun h _ => h⟩
def prod (S : Rows Y) : Rows (X × Y) where
  ι := R.ι ⊕ S.ι
  α := Sum.elim R.α S.α
  tag := Sum.elim R.tag S.tag
  equiv := (R.equiv.prodCongr S.equiv).trans
    (Equiv.sumPiEquivProdPi (Sum.elim R.α S.α)).symm
theorem prod_rel (S : Rows Y) {x x' : X × Y} :
    (R.prod S).rel I x x' ↔ R.rel I x.1 x'.1 ∧ S.rel I x.2 x'.2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, fun h i => ?_⟩
  cases i with
  | inl i => exact h.1 i
  | inr j => exact h.2 j
def pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) : Rows (∀ i, X i) where
  ι := Σ i, (R i).ι
  α p := (R p.1).α p.2
  tag p := (R p.1).tag p.2
  equiv := (Equiv.piCongrRight fun i => (R i).equiv).trans
    (Equiv.piCurry fun i => (R i).α).symm
theorem pi_rel [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) {x x' : ∀ i, X i} :
    (pi R).rel I x x' ↔ ∀ i, (R i).rel I (x i) (x' i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h p => h p.1 p.2⟩
end Rows
namespace Env
theorem rows_exists (A : Env X) : ∃ R : Rows X, R.env = A := by
  obtain ⟨R,hR⟩ := A.valid
  exact ⟨R, ext fun I x x' => by rw [← hR]; rfl⟩
def rows (A : Env X) : Rows X := A.rows_exists.choose
@[simp] theorem rows_env (A : Env X) : A.rows.env = A := A.rows_exists.choose_spec
def atom (I : Sector) (X : Type) : Env X where
  rel J x x' := I ≤ J → x = x'
  valid := ⟨Rows.atom I X, funext fun _ => funext fun _ => funext fun _ =>
    propext Rows.atom_rel⟩
instance : Inhabited (Env X) := ⟨atom default X⟩
@[simp] theorem atom_rel {x x' : X} :
    (atom I X).rel J x x' ↔ (I ≤ J → x = x') := Iff.rfl
def prod (A : Env X) (B : Env Y) : Env (X × Y) where
  rel I x x' := A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2
  valid := by
    obtain ⟨R,rfl⟩ := A.rows_exists
    obtain ⟨S,rfl⟩ := B.rows_exists
    exact ⟨R.prod S, funext fun _ => funext fun _ => funext fun _ => propext (R.prod_rel S)⟩
@[simp] theorem prod_rel {A : Env X} {B : Env Y} {x x' : X × Y} :
    (A.prod B).rel I x x' ↔ A.rel I x.1 x'.1 ∧ B.rel I x.2 x'.2 := Iff.rfl
def pi [Finite κ] {X : κ → Type} (A : ∀ i, Env (X i)) : Env (∀ i, X i) where
  rel I x x' := ∀ i, (A i).rel I (x i) (x' i)
  valid := by
    let := Fintype.ofFinite κ
    choose R hR using fun i => (A i).valid
    refine ⟨Rows.pi R, ?_⟩
    funext I x x'
    simp only [Rows.pi_rel, hR]
@[simp] theorem pi_rel [Finite κ] {X : κ → Type} {A : ∀ i, Env (X i)} {x x' : ∀ i, X i} :
    (pi A).rel I x x' ↔ ∀ i, (A i).rel I (x i) (x' i) := Iff.rfl
def Typed (A : Env X) (I : Sector) (f : X → Y) : Prop :=
  ∀ ⦃x x'⦄, A.rel I x x' → f x = f x'
def Local (A : Env X) (B : Env Y) (f : X → Y) : Prop :=
  ∀ ⦃I x x'⦄, A.rel I x x' → B.rel I (f x) (f x')
def IsIso (A : Env X) (B : Env Y) (f : X ≃ Y) : Prop :=
  ∀ I x x', A.rel I x x' ↔ B.rel I (f x) (f x')
theorem rel_equivalence (A : Env X) (I : Sector) : Equivalence (A.rel I) := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun h k i hi => (h i hi).trans (k i hi)⟩
variable {A : Env X} {B : Env Y} {C : Env Z}
variable {f : X → Y} {g : Y → Z} {x x' : X}
@[simp] theorem rel_refl : A.rel I x x := (A.rel_equivalence I).refl x
theorem rel_anti (hle : I ≤ J) (h : A.rel J x x') : A.rel I x x' := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  exact fun i hi => h i (hi.trans hle)
theorem typed_exists (A : Env X) : ∃ I, A.Typed I id := by
  obtain ⟨R,rfl⟩ := A.rows_exists
  obtain ⟨I,hI⟩ := Finite.exists_le R.tag
  exact ⟨I, fun _ _ h => R.equiv.injective (funext fun i => h i (hI i))⟩
theorem Typed.mono (hf : A.Typed I f) (hle : I ≤ J) : A.Typed J f :=
  fun _ _ h => hf (rel_anti hle h)
theorem Typed.post (hf : A.Typed I f) (g : Y → Z) : A.Typed I (g ∘ f) :=
  fun _ _ h => congrArg g (hf h)
theorem Typed.comp (hg : B.Typed I g) (hf : A.Local B f) : A.Typed I (g ∘ f) :=
  fun _ _ h => hg (hf h)
theorem Local.comp (hg : B.Local C g) (hf : A.Local B f) : A.Local C (g ∘ f) :=
  fun _ _ _ h => hg (hf h)
@[simp] theorem local_atom : A.Local (atom I Y) f ↔ A.Typed I f :=
  ⟨fun h _ _ k => h k le_rfl, fun h _ _ _ k hle => h.mono hle k⟩
@[simp] theorem typed_atom : (atom I X).Typed I f := fun _ _ h => congrArg f (h le_rfl)
@[simp] theorem local_id : A.Local A id := fun _ _ _ h => h
@[simp] theorem local_fst : (A.prod B).Local A Prod.fst := fun _ _ _ h => h.1
@[simp] theorem local_snd : (A.prod B).Local B Prod.snd := fun _ _ _ h => h.2
theorem local_prod {k : X → Y × Z} :
    A.Local (B.prod C) k ↔ A.Local B (Prod.fst ∘ k) ∧ A.Local C (Prod.snd ∘ k) :=
  ⟨fun h => ⟨local_fst.comp h, local_snd.comp h⟩, fun h _ _ _ r => ⟨h.1 r, h.2 r⟩⟩
variable {e : X ≃ Y} {d : Y ≃ Z}
theorem IsIso.local (he : A.IsIso B e) : A.Local B e := fun _ _ _ => (he ..).mp
theorem IsIso.symm (he : A.IsIso B e) : B.IsIso A e.symm := by
  intro I y y'
  rw [he I]
  simp
theorem IsIso.trans (he : A.IsIso B e) (hd : B.IsIso C d) : A.IsIso C (e.trans d) :=
  fun _ _ _ => (he ..).trans (hd ..)
theorem isIso_iff : A.IsIso B e ↔ A.Local B e ∧ B.Local A e.symm := by
  refine ⟨fun h => ⟨h.local, h.symm.local⟩, fun h I x x' => ⟨fun k => h.1 k, fun k => ?_⟩⟩
  simpa using h.2 k
end Env
namespace Rows
@[simp] theorem env_atom : (atom I X).env = Env.atom I X :=
  Env.ext fun _ _ _ => atom_rel
@[simp] theorem env_prod (R : Rows X) (S : Rows Y) :
    (R.prod S).env = R.env.prod S.env :=
  Env.ext fun _ _ _ => R.prod_rel S
@[simp] theorem env_pi [Fintype κ] {X : κ → Type} (R : ∀ i, Rows (X i)) :
    (pi R).env = Env.pi (fun i => (R i).env) :=
  Env.ext fun _ _ _ => pi_rel _
end Rows
end OAI.NumberTheory.Beal.Cone
end
end
end

-- OAI.NumberTheory.ABC.LogRootDiscriminant
section
section
noncomputable section
namespace OAI.NumberTheory.ABC
open NumberField Real
def logRootDiscriminant (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / Module.finrank ℚ K
variable (K : Type*) [Field K] [NumberField K]
lemma logRootDiscriminant_nonneg : 0 ≤ logRootDiscriminant K := by
  unfold logRootDiscriminant
  refine div_nonneg (log_nonneg ?_) (by positivity)
  exact_mod_cast Int.one_le_abs (discr_ne_zero K)
end OAI.NumberTheory.ABC
end
end
end

-- OAI.NumberTheory.Beal.Angle
section
section
noncomputable section
namespace OAI.NumberTheory.Beal
open Cone
structure Angle where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/10
  ω : ℝ
  omega_eq : ω = η^2 / 100
  all : Sector
  left : Sector
  right : Sector
  mid : Sector
  wide : Sector
  left_le : left ≤ all
  right_le : right ≤ all
  mid_le_wide : mid ≤ wide
  wide_le : wide ≤ all
  all_lo : -1 ≤ all.lo
  all_hi : all.hi ≤ 1
  left_lt_wide : left.hi < wide.lo
  wide_lt_right : wide.hi < right.lo
  mass_left : left.mass = ω
  mass_right : right.mass = ω
  mass_mid : mid.mass = ω
  mass_wide_le : wide.mass ≤ (1+η)*ω
  mean_lo : wide.lo < (left.lo + right.lo) / 2
  mean_hi : (left.hi + right.hi) / 2 < wide.hi
  radii_wide {x y z r₁ r₂ r : ℝ} (hx : x ∈ left) (hy : y ∈ right)
      (hz : z ∈ wide) (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
      r₁ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r) ∧ r₂ ∈ Set.Icc ((1-η)/2*r) ((1+η)/2*r)
namespace Angle
variable (g : Angle)
@[simp] lemma omega_left : g.left.mass = g.ω := g.mass_left
@[simp] lemma omega_right : g.right.mass = g.ω := g.mass_right
@[simp] lemma omega_mid : g.mid.mass = g.ω := g.mass_mid
lemma omega_pos : 0 < g.ω := by
  rw [g.omega_eq]
  have := g.pos
  positivity
lemma mid_le : g.mid ≤ g.all := g.mid_le_wide.trans g.wide_le
lemma left_lt_mid : g.left.hi < g.mid.lo :=
  g.left_lt_wide.trans_le (Sector.le_iff.mp g.mid_le_wide).1
lemma mid_lt_right : g.mid.hi < g.right.lo :=
  lt_of_le_of_lt (Sector.le_iff.mp g.mid_le_wide).2 g.wide_lt_right
lemma left_lt_right : g.left.hi < g.right.lo :=
  (g.left_lt_mid.trans g.mid.lt).trans g.mid_lt_right
lemma radii {x y z r₁ r₂ r : ℝ} (hx : x ∈ g.left) (hy : y ∈ g.right) (hz : z ∈ g.mid)
    (hr : 0 ≤ r) (he : r₁+r₂=r) (hv : r₁*x+r₂*y=r*z) :
    r₁ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) ∧ r₂ ∈ Set.Icc ((1-g.η)/2*r) ((1+g.η)/2*r) :=
  g.radii_wide hx hy (g.mid_le_wide hz) hr he hv
def side (b : Bool) : Sector := cond b g.right g.left
@[simp] lemma side_false : g.side false = g.left := rfl
@[simp] lemma side_true : g.side true = g.right := rfl
lemma side_le (b) : g.side b ≤ g.all := by
  cases b
  · exact g.left_le
  · exact g.right_le
@[simp] lemma mass_side (b) : (g.side b).mass = g.ω := by cases b <;> simp
end Angle
end OAI.NumberTheory.Beal
end
end
end
