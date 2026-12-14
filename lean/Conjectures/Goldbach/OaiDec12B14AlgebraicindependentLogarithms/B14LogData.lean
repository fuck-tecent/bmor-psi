import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Galois
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Kummer
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- PadicLogarithms.AffRep
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix

structure AffRep (I B : Type) [Fintype B] [DecidableEq B] where
  mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) : Matrix B B R
  map_mat {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (c : Rˣ) (a : I → R) :
    (mat c a).map f = mat (Units.map f.toMonoidHom c) (fun i => f (a i))
  mat_one {R : Type} [CommRing R] : mat (1 : Rˣ) 0 = 1
  mul_mat {R : Type} [CommRing R] (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    mat c a * mat d b = mat (c * d) (a + (c : R) • b)
  reader : B
  read_mat {R : Type} [CommRing R] (c : Rˣ) (x : B → R) : (mat c 0 *ᵥ x) reader = x reader
  probe : B → I → ℤ
  probe_det : (Matrix.of fun b b' => mat 1 (probe b) reader b').det ≠ 0

namespace AffRep

@[simp] theorem b14mat_one {I B : Type} [Fintype B] [DecidableEq B]
    (A : AffRep I B) {R : Type} [CommRing R] : A.mat (1 : Rˣ) 0 = 1 := A.mat_one
@[simp] theorem b14read_mat {I B : Type} [Fintype B] [DecidableEq B]
    (A : AffRep I B) {R : Type} [CommRing R] (c : Rˣ) (x : B → R) :
    (A.mat c 0 *ᵥ x) A.reader = x A.reader := A.read_mat c x

variable {I B : Type} [Fintype B] [DecidableEq B] (A : AffRep I B)
variable {R S : Type} [CommRing R] [CommRing S]

lemma map_mat_apply (f : R →+* S) (c : Rˣ) (a : I → R) (b b' : B) :
    f (A.mat c a b b') =
      A.mat (Units.map f.toMonoidHom c) (fun i => f (a i)) b b' :=
  congrFun (congrFun (A.map_mat f c a) b) b'

def gl (c : Rˣ) (a : I → R) : Matrix.GeneralLinearGroup B R where
  val := A.mat c a
  inv := A.mat c⁻¹ (-((↑(c⁻¹) : R) • a))
  val_inv := by rw [mul_mat]; simp [smul_smul]
  inv_val := by rw [mul_mat]; simp

@[simp] lemma val_gl (c : Rˣ) (a : I → R) : (A.gl c a).val = A.mat c a := rfl

lemma isUnit_mat (c : Rˣ) (a : I → R) : IsUnit (A.mat c a) := ⟨_, val_gl A c a⟩

@[simp] lemma gl_one : A.gl (1 : Rˣ) 0 = 1 := Units.ext A.mat_one

lemma mul_gl (c : Rˣ) (a : I → R) (d : Rˣ) (b : I → R) :
    A.gl c a * A.gl d b = A.gl (c * d) (a + (c : R) • b) :=
  Units.ext (A.mul_mat c a d b)

lemma inv_gl (c : Rˣ) (a : I → R) :
    (A.gl c a)⁻¹ = A.gl c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  Units.ext rfl

lemma inv_mat (c : Rˣ) (a : I → R) :
    (A.mat c a)⁻¹ = A.mat c⁻¹ (-((↑(c⁻¹) : R) • a)) :=
  (Matrix.GeneralLinearGroup.coe_inv (A.gl c a)).symm

lemma map_gl (f : R →+* S) (c : Rˣ) (a : I → R) :
    Matrix.GeneralLinearGroup.map f (A.gl c a) =
      A.gl (Units.map f.toMonoidHom c) (fun i => f (a i)) :=
  Units.ext (A.map_mat f c a)

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- PadicLogarithms.LogData
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

structure LogData (K : IntermediateField ℚ ℂ) (I : Type*) where
  alpha : I → qbar
  mem (i : I) : (alpha i : ℂ) ∈ K
  ell : I → ℂ
  exp_ell (i : I) : Complex.exp (ell i) = alpha i

namespace LogData

@[simp] theorem b14exp_ell {K : IntermediateField ℚ ℂ} {I : Type*}
    (L : LogData K I) (i : I) : Complex.exp (L.ell i) = L.alpha i := L.exp_ell i

variable {K : IntermediateField ℚ ℂ} {I : Type*} (L : LogData K I)

theorem ell_mem_logSpace (i : I) : L.ell i ∈ logSpace := by
  rw [mem_logSpace, exp_ell]
  exact (L.alpha i).property

@[simp] theorem alpha_ne_zero (i : I) : L.alpha i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [L.exp_ell i, h]; rfl)

@[simp] theorem gal_alpha (σ : GK K) (i : I) : (σ : GQ) (L.alpha i) = L.alpha i :=
  (mem_GK K).mp σ.property _ (L.mem i)

def root (n : ℕ) (i : I) : qbar :=
  ⟨Complex.exp (L.ell i / n), by
    rw [← mem_logSpace, div_eq_inv_mul]
    simpa [Rat.smul_def] using logSpace.smul_mem (n : ℚ)⁻¹ (L.ell_mem_logSpace i)⟩

theorem coe_root (n : ℕ) (i : I) :
    (L.root n i : ℂ) = Complex.exp (L.ell i / n) := rfl

@[simp] theorem root_ne_zero (n : ℕ) (i : I) : L.root n i ≠ 0 := by
  intro h
  exact Complex.exp_ne_zero _ (by rw [← L.coe_root n i, h]; rfl)

@[simp] theorem root_pow (n : ℕ) [NeZero n] (i : I) :
    L.root n i ^ n = L.alpha i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ n = _
  rw [coe_root, ← Complex.exp_nat_mul,
    mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n), exp_ell]

theorem root_pow_div {n m : ℕ} [NeZero n] (h : m ∣ n) (i : I) :
    L.root n i ^ (n / m) = L.root m i := by
  apply Subtype.ext
  change (L.root n i : ℂ) ^ (n / m) = _
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast ne_zero_of_dvd_ne_zero (NeZero.ne n) h
  rw [coe_root, coe_root, ← Complex.exp_nat_mul, Nat.cast_div h hm]
  congr 1
  field_simp

theorem exists_kum (n : ℕ) [NeZero n] (σ : GK K) (i : I) :
    ∃ a, (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  have h : ((σ : GQ) (L.root n i) / L.root n i) ^ n = 1 := by
    rw [div_pow, ← map_pow, root_pow, gal_alpha, div_self (L.alpha_ne_zero i)]
  obtain ⟨a, ha⟩ := exists_tateChar h
  exact ⟨a, by rw [ha, mul_div_cancel₀ _ (L.root_ne_zero n i)]⟩

def kum (n : ℕ) (σ : GK K) (i : I) : ZMod n :=
  if h : n = 0 then 0 else
    have : NeZero n := ⟨h⟩
    (L.exists_kum n σ i).choose

@[simp] theorem kum_level_zero (σ : GK K) : L.kum 0 σ = 0 :=
  funext fun _ => dite_eq_left rfl

theorem gal_root (n : ℕ) (σ : GK K) (i : I) :
    (σ : GQ) (L.root n i) = L.root n i * tateChar n (L.kum n σ i) := by
  by_cases h : n = 0
  · subst n
    have h : L.root 0 i = 1 := Subtype.ext (by simp [coe_root])
    simp [h]
  have : NeZero n := ⟨h⟩
  rw [kum, dite_eq_right h]
  exact (L.exists_kum n σ i).choose_spec

theorem kum_eq_iff {n : ℕ} [NeZero n] (σ : GK K) (i : I) (a : ZMod n) :
    L.kum n σ i = a ↔ (σ : GQ) (L.root n i) = L.root n i * tateChar n a := by
  rw [gal_root, mul_right_inj' (L.root_ne_zero n i), (injective_tateChar n).eq_iff]

@[simp] theorem kum_one (n : ℕ) : L.kum n 1 = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  exact funext fun i => (L.kum_eq_iff 1 i _).mpr (by simp)

theorem kum_mul (n : ℕ) (σ τ : GK K) :
    L.kum n (σ * τ) = L.kum n σ + (modCyc n σ).val • L.kum n τ := by
  by_cases h : n = 0
  · subst n
    simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff, Subgroup.coe_mul, AlgEquiv.mul_apply, gal_root, map_mul, gal_root,
      gal_tateChar, mul_assoc, Pi.add_apply, AddChar.map_add_eq_mul]
  rfl

theorem cast_kum {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) (i : I) :
    (L.kum n σ i).cast = L.kum m σ i := by
  have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) h⟩
  symm
  rw [kum_eq_iff, ← tateChar_pow_div h, ← L.root_pow_div h i,
      map_pow, gal_root, mul_pow]

theorem isLocallyConstant_kum [Finite I] (n : ℕ) : IsLocallyConstant (L.kum n) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  simp only [funext_iff, Filter.eventually_all]
  intro i
  filter_upwards [(continuous_subtype_val.tendsto σ).eventually (eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (L.root n i)) (σ : GQ))] with τ hτ
  exact (L.kum_eq_iff τ i _).mpr (hτ.trans (L.gal_root _ σ i))

def zero (K : IntermediateField ℚ ℂ) (I : Type*) : LogData K I where
  alpha := 1
  mem _ := K.one_mem
  ell := 0
  exp_ell := by simp

variable (K I) in
@[simp] theorem zero_alpha : (zero K I).alpha = 1 := rfl

variable (K I) in
@[simp] theorem zero_ell : (zero K I).ell = 0 := rfl

variable (K I) in
@[simp] theorem zero_root (n : ℕ) : (zero K I).root n = 1 := by
  funext i
  exact Subtype.ext (by simp [coe_root])

variable (I) in
@[simp] theorem zero_kum (n : ℕ) (σ : GK K) : (zero K I).kum n σ = 0 := by
  by_cases h : n = 0
  · subst n; simp
  have : NeZero n := ⟨h⟩
  funext i
  rw [kum_eq_iff]
  simp

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 240000 in
theorem exists_gal [NumberField K] [Fintype I]
    (hi : ∀ e : I → ℤ, ∏ i, L.alpha i ^ e i = 1 → e = 0) :
    ∃ D > (0 : ℕ), ∃ E > (0 : ℕ),
      ∀ (n : ℕ), 0 < n → ∀ (b : I → ZMod n) (c : (ZMod n)ˣ),
        ∃ σ : GK K, L.kum n σ = D • b ∧ modCyc n σ = c ^ E := by
  letI : IsAlgClosure (qPart K) qbar := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) (qPart K)⟩
  let a : I → qPart K := fun i => ⟨_, L.mem i⟩
  have ha (i : I) : a i ≠ 0 := fun h => L.alpha_ne_zero i (congrArg Subtype.val h)
  have hi' : ∀ e : I → ℤ, ∏ i, a i ^ e i = 1 → e = 0 := by
    intro e he
    apply hi
    simpa only [map_prod, map_zpow₀, map_one] using! congrArg (qPart K).val he
  obtain ⟨D, hD, E, hE, h⟩ := Kummer.joint qbar a ha hi'
  refine ⟨D, hD, E, hE, fun n hn b c => ?_⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ, hσ'⟩ := h n hn (L.root n) (fun i => L.root_pow n i)
    (fun i => tateChar n (b i)) (fun i => tateChar_pow _) _ (ZMod.val_coe_unit_coprime c)
  have hs : σ.restrictScalars ℚ ∈ GK K := (mem_GK K).mpr fun x hx => σ.commutes ⟨x, hx⟩
  refine ⟨⟨_, hs⟩, funext fun i => ?_, ?_⟩
  · rw [kum_eq_iff, Pi.smul_apply, AddChar.map_nsmul_eq_pow]
    exact hσ i
  · apply Units.ext
    apply injective_tateChar
    rw [← gal_tateRoot]
    refine (hσ' _ (tateRoot_pow n)).trans ?_
    rw [← tateChar_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
    rfl

end LogData
end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end

-- PadicLogarithms.TorusData
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Matrix

variable {K : IntermediateField ℚ ℂ} {I B : Type}

structure LogData.Split (L : LogData K I) (p : ℕ) [Fact p.Prime] (n : ℕ) where
  tau : qbar →+* ℂ_[p]
  ell : I → ℂ_[p]
  shift : I → ZMod n
  small (i : I) : ‖ell i‖ < ((p : ℝ) ^ 4)⁻¹
  exp_ell (i : I) : NormedSpace.exp (ell i) = tau (L.alpha i)
  root (i : I) : tau (L.root n i) =
    NormedSpace.exp (ell i / (n : ℂ_[p])) * tau (tateChar n (shift i))
  coprime : n.Coprime p

namespace AffRep

variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)

def period : GL B ℂ := A.gl tatePeriodUnit L.ell

def gal (n : ℕ) : GK K →* GL B (ZMod n) where
  toFun σ := A.gl (modCyc n σ) (L.kum n σ)
  map_one' := by simp
  map_mul' σ τ := by rw [Subgroup.coe_mul, map_mul, LogData.kum_mul, mul_gl]

theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl

theorem isLocallyConstant_gal [Finite I] (n : ℕ) :
    IsLocallyConstant (A.gal L n) := by
  have h := L.isLocallyConstant_kum n
  have h' := isLocallyConstant_modCyc n
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [h σ, (continuous_subtype_val.tendsto σ).eventually (h' σ)] with τ hτ hτ'
  rw [gal_apply, gal_apply, hτ, hτ']

theorem map_gal {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (A.gal L n σ) = A.gal L m σ := by
  rw [gal_apply, gal_apply, map_gl]
  congr 1
  · exact Units.ext (cast_modCyc h _)
  · exact funext fun _ => L.cast_kum h _ _

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end
end
