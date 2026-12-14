import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev002
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev022
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev025
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev034
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.AuxFunctions -/
section
open Real Finset Height

namespace Matveev

set_option maxHeartbeats 1000000 in 
 
structure AuxSetup (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
    [DecidableEq ι] where
  P : MData
  hP : P.Valid
  σ : K →+* ℂ
  α : ι → K
  ℓ : ι → ℂ
  hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)
  hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0
  b : ι → ℤ
  j₀ : ι
  hb : b j₀ ≠ 0
  v₀ : ι → ℝ
  L₀ : Finset (ι → ℝ)
  hL₀ : ∀ l ∈ L₀, l - v₀ ∈ fracMult σ α ℓ
  p : Fin (P.L0 + 1) × {l // l ∈ L₀} → K

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

abbrev lat : AddSubgroup (ι → ℝ) := fracMult A.σ A.α A.ℓ

noncomputable def lam (s : ℕ) (l : {l // l ∈ A.L₀}) : ι → ℝ :=
  ((2 : ℝ) ^ s)⁻¹ • l.1 - ((2 : ℝ) ^ s)⁻¹ • A.v₀

def inLs (s : ℕ) (l : {l // l ∈ A.L₀}) : Prop := A.lam s l ∈ A.lat

noncomputable def Lam : ℂ := ∑ j, (A.b j : ℂ) * A.ℓ j

noncomputable def dot (t : ι → ℝ) : ℂ := ∑ j, (t j : ℂ) * A.ℓ j

noncomputable def beta (t : ι → ℝ) : ℂ := A.dot t - (t j₀ : ℂ) * A.Lam / A.b A.j₀
  where j₀ := A.j₀

noncomputable def coeffS (s : ℕ) (x : ℤ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    K := by
  classical
  exact if h : A.inLs s u.2 then
    algebraMap ℚ K (polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x *
        binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m) *
      expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ h x)
  else 0

noncomputable def phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : K :=
  ∑ u, A.coeffS s x m u * A.p u

lemma lam_zero (l : {l // l ∈ A.L₀}) : A.lam 0 l = l.1 - A.v₀ := by simp [lam]

lemma inLs_zero (l : {l // l ∈ A.L₀}) : A.inLs 0 l := by
  rw [inLs, lam_zero]; exact A.hL₀ l.1 l.2

lemma phiS_zero (x : ℤ) (m : ι → ℕ) :
    A.phiS 0 x m = ∑ u, coeff A.P.H A.hP.one_le_H A.P.L0 A.P.S A.b A.j₀ A.v₀ A.L₀ A.hL₀ A.hN x m u *
      A.p u := by
  unfold phiS
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  unfold coeffS coeff
  simp only [A.inLs_zero u.2, ↓reduceDIte]
  have e1 : ((2 : ℝ) ^ 0)⁻¹ • u.2.1 = u.2.1 := by simp
  have e2 : ((2 : ℝ) ^ 0)⁻¹ • A.v₀ = A.v₀ := by simp
  have hk : kInt (l := ((2 : ℝ) ^ 0)⁻¹ • u.2.1) (v₀ := ((2 : ℝ) ^ 0)⁻¹ • A.v₀)
      (A.inLs_zero u.2) A.hN = kInt (A.hL₀ u.2.1 u.2.2) A.hN :=
    kInt_congr e1 e2 _ _ A.hN
  have he : expPart A.σ A.α A.ℓ (AddSubgroup.zsmul_mem _ (A.inLs_zero u.2) x) =
      expVec A.σ A.α A.ℓ A.v₀ A.L₀ A.hL₀ x u.2 := by
    unfold expVec
    exact expPart_congr (by rw [show A.lam 0 u.2 = u.2.1 - A.v₀ from A.lam_zero u.2]) _ _
  rw [hk, he]
  rfl

noncomputable def term (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z E : ℂ) :
    ℂ := by
  classical
  exact if h : A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval ((2 : ℂ) ^ (A.P.S - s) * z) *
      ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ) * E
  else 0

noncomputable def strue (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.dot (A.lam s u.2)))

noncomputable def psi (s : ℕ) (m : ι → ℕ) (z : ℂ) : ℂ :=
  ∑ u, A.term s m u z (Complex.exp (z * A.beta (A.lam s u.2)))

lemma sigma_phiS (s : ℕ) (x : ℤ) (m : ι → ℕ) : A.σ (A.phiS s x m) = A.strue s m x := by
  classical
  unfold phiS strue
  rw [map_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  unfold coeffS term
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, map_mul]
    rw [← expPart_exp]
    have hpoly : ((polyPart A.P.H A.hP.one_le_H A.P.L0 (A.P.S - s) (m A.j₀) u.1 x : ℚ) : ℂ) =
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
          (Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)).eval
            ((2 : ℂ) ^ (A.P.S - s) * (x : ℂ)) := by
      rw [polyPart]; push_cast; rw [hasse_genBinom_cast]; push_cast; ring_nf
    have hexp : Complex.exp (∑ j, (((x • A.lam s u.2) j : ℝ) : ℂ) * A.ℓ j) =
        Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) := by
      congr 1
      unfold dot
      rw [mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [Pi.smul_apply, zsmul_eq_mul]; ring
    have hσ : ∀ q : ℚ, A.σ (algebraMap ℚ K q) = (q : ℂ) := fun q ↦ by
      rw [eq_ratCast (algebraMap ℚ K) q, map_ratCast]
    rw [hσ, hσ, hpoly, hexp]
    ring
  · simp [h]

def chiT (t : ι → ℝ) (j : ι) : ℝ := A.b A.j₀ * t j - A.b j * t A.j₀

abbrev Jdx := {j // j ∈ (univ : Finset ι).erase A.j₀}

lemma chiT_add (t t' : ι → ℝ) (j : ι) : A.chiT (t + t') j = A.chiT t j + A.chiT t' j := by
  unfold chiT; simp only [Pi.add_apply]; ring

lemma beta_eq (t : ι → ℝ) :
    A.beta t = ∑ j : A.Jdx, ((A.chiT t j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀ := by
  have hb : (A.b A.j₀ : ℂ) ≠ 0 := by exact_mod_cast A.hb
  have e1 : A.beta t = ∑ j, ((A.chiT t j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀ := by
    unfold beta beta.j₀ dot Lam chiT
    rw [mul_sum, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    push_cast
    field_simp
  rw [e1, ← add_sum_erase _ _ (mem_univ A.j₀), ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]
  have : A.chiT t A.j₀ = 0 := by unfold chiT; ring
  rw [this]; simp

lemma binomPart_eq (s : ℕ) (l : {l // l ∈ A.L₀}) (h : A.inLs s l) (m : ι → ℕ) :
    ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN) m : ℚ) : ℂ) =
      ∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (((A.chiT (A.lam s l) j : ℝ) : ℂ) -
          -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
            shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ))) := by
  have hk : ∀ j, ((kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
      h A.hN j : ℤ) : ℝ) = ((intLattice ι).relIndex A.lat : ℝ) *
        ((((2 : ℝ) ^ s)⁻¹ • l.1) j - shift ((intLattice ι).relIndex A.lat)
          (((2 : ℝ) ^ s)⁻¹ • A.v₀) j) := fun j ↦
    (kInt_spec (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN j).symm
  rw [binomPart, Rat.cast_prod, ← prod_coe_sort]
  refine prod_congr rfl fun j _ ↦ ?_
  have hcast : ∀ (q : Polynomial ℚ) (r : ℚ), ((q.eval r : ℚ) : ℂ) = (q.map (algebraMap ℚ ℂ)).eval (r : ℂ) :=
    fun q r ↦ by rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := q) (algebraMap ℚ ℂ) r).symm
  rw [hcast, map_mBinom]
  congr 1
  have hr : (((A.b A.j₀ * kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN j - A.b j * kInt (l := ((2 : ℝ) ^ s)⁻¹ • l.1) (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀)
        h A.hN A.j₀ : ℤ)) : ℝ) =
      ((intLattice ι).relIndex A.lat : ℝ) * (A.chiT (A.lam s l) j -
        -A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
          shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j) := by
    push_cast
    rw [hk, hk]
    have hlam : A.lam s l = ((2 : ℝ) ^ s)⁻¹ • l.1 - ((2 : ℝ) ^ s)⁻¹ • A.v₀ := rfl
    rw [hlam]
    unfold chiT
    simp only [Pi.sub_apply]
    ring
  have hc : ∀ z : ℤ, (((z : ℚ)) : ℂ) = (((z : ℝ)) : ℂ) := fun z ↦ by push_cast; rfl
  rw [hc, hr]
  push_cast
  ring

noncomputable def Kc (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : ℂ := by
  classical
  exact if h : A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      ((binomPart A.b A.j₀ (kInt (l := ((2 : ℝ) ^ s)⁻¹ • u.2.1)
          (v₀ := ((2 : ℝ) ^ s)⁻¹ • A.v₀) h A.hN) m : ℚ) : ℂ)
  else 0

noncomputable def qpol (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) : Polynomial ℂ :=
  Polynomial.hasseDeriv (m A.j₀) (genBinom ℂ A.P.H u.1)

lemma term_eq (s : ℕ) (m : ι → ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (z E : ℂ) :
    A.term s m u z E = A.Kc s m u * ((A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * z) * E) := by
  classical
  unfold term Kc qpol
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte]; ring
  · simp [h]

lemma jet_psi (s : ℕ) (m : ι → ℕ) (x : ℂ) (τ : ℕ) :
    iteratedDeriv τ (A.psi s m) x / τ.factorial =
      ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        Complex.exp (A.beta (A.lam s u.2) * x) := by
  set c : ℂ := (2 : ℂ) ^ (A.P.S - s)
  have hpsi : A.psi s m = fun z ↦ ∑ u, A.Kc s m u *
      ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z)) := by
    funext z
    unfold psi
    refine sum_congr rfl fun u _ ↦ ?_
    rw [term_eq, mul_comm z]
  have hcd : ∀ u, ContDiffAt ℂ τ (fun z ↦ A.Kc s m u *
      ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z))) x := by
    intro u
    have hd : Differentiable ℂ (fun z ↦ A.Kc s m u *
        ((A.qpol m u).eval (c * z) * Complex.exp (A.beta (A.lam s u.2) * z))) := fun z ↦
      ((((A.qpol m u).differentiableAt).comp z (differentiableAt_id.const_mul c)).mul
        (differentiableAt_id.const_mul _).cexp).const_mul _
    exact hd.contDiff.contDiffAt
  rw [hpsi, iteratedDeriv_fun_sum fun u _ ↦ hcd u, sum_div]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, mul_div_assoc, jet_poly_exp]

end AuxSetup

lemma sum_piAntidiag_prod_div_C {J : Type*} [Fintype J] [DecidableEq J] (a : J → ℂ) (n : ℕ) :
    ∑ t ∈ piAntidiag univ n, ∏ j, a j ^ t j / (t j).factorial =
      (∑ j, a j) ^ n / n.factorial := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun t ht ↦ ?_
  have hsum : ∑ j, t j = n := (mem_piAntidiag.mp ht).1
  have hspec := Nat.multinomial_spec univ t
  rw [hsum] at hspec
  have hf : (∏ j, ((t j).factorial : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ by exact_mod_cast (Nat.factorial_pos _).ne'
  have hn : (n.factorial : ℂ) = (∏ j, ((t j).factorial : ℂ)) * Nat.multinomial univ t := by
    exact_mod_cast hspec.symm
  have hmu : (Nat.multinomial univ t : ℂ) ≠ 0 := by exact_mod_cast (Nat.multinomial_pos _ _).ne'
  rw [hn, prod_div_distrib]
  field_simp

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (A : AuxSetup K ι)

def joinIdx (m₀ : ℕ) (mt : A.Jdx → ℕ) (j : ι) : ℕ := by
  classical
  exact if h : j ∈ (univ : Finset ι).erase A.j₀ then mt ⟨j, h⟩ else m₀

lemma joinIdx_j₀ (m₀ : ℕ) (mt : A.Jdx → ℕ) : A.joinIdx m₀ mt A.j₀ = m₀ := by
  simp [joinIdx]

lemma joinIdx_ne (m₀ : ℕ) (mt : A.Jdx → ℕ) (j : A.Jdx) : A.joinIdx m₀ mt j = mt j := by
  simp [joinIdx, j.2]

lemma sum_joinIdx (m₀ : ℕ) (mt : A.Jdx → ℕ) : ∑ j, A.joinIdx m₀ mt j = m₀ + ∑ j, mt j := by
  rw [← add_sum_erase _ _ (mem_univ A.j₀), joinIdx_j₀, ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]
  congr 1
  exact sum_congr rfl fun j _ ↦ A.joinIdx_ne m₀ mt j

lemma sum_eq_j₀_add (m : ι → ℕ) : ∑ j, m j = m A.j₀ + ∑ j : A.Jdx, m j := by
  rw [← add_sum_erase _ _ (mem_univ A.j₀), ← sum_coe_sort ((univ : Finset ι).erase A.j₀)]

noncomputable def coefT (s : ℕ) (m : ι → ℕ) (x : ℂ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    ℂ := by
  classical
  exact if A.inLs s u.2 then
    A.σ (A.p u) * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) *
      (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) * Complex.exp (x * A.dot (A.lam s u.2))
  else 0

noncomputable def yv (s : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (j : A.Jdx) : ℂ :=
  ((A.chiT (A.lam s u.2) j : ℝ) : ℂ)

noncomputable def wv (s : ℕ) (j : A.Jdx) : ℂ :=
  -((A.chiT (((2 : ℝ) ^ s)⁻¹ • A.v₀ -
    shift ((intLattice ι).relIndex A.lat) (((2 : ℝ) ^ s)⁻¹ • A.v₀)) j : ℝ) : ℂ)

lemma Kc_mul_eq (s : ℕ) (m : ι → ℕ) (x : ℂ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) (F : ℂ) :
    A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) * F *
        Complex.exp (x * A.dot (A.lam s u.2)) =
      A.coefT s m x u * (∏ j : A.Jdx, (mBinom ℂ (m j)).eval
        (((intLattice ι).relIndex A.lat : ℂ) * (A.yv s u j - A.wv s j))) * F := by
  classical
  unfold Kc coefT
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rw [binomPart_eq A s u.2 h m]
    unfold yv wv
    ring
  · simp [h]

theorem core_vanish (s : ℕ) (x : ℤ) (M : ℕ) (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0)
    (m : ι → ℕ) (t : ℕ) (hmt : ∑ j, m j + t ≤ M) :
    ∑ u, A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ t / t.factorial) * Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) =
      0 := by
  classical
  set N : ℂ := ((intLattice ι).relIndex A.lat : ℂ)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr A.hN
  have hb : (A.b A.j₀ : ℂ) ≠ 0 := by exact_mod_cast A.hb
  
  have hbin : ∀ mt : A.Jdx → ℕ, ∑ j, mt j ≤ M - m A.j₀ →
      ∑ u, A.coefT s m x u * ∏ j : A.Jdx, (mBinom ℂ (mt j)).eval (N * (A.yv s u j - A.wv s j)) =
        0 := by
    intro mt hmt'
    set m' := A.joinIdx (m A.j₀) mt with hm'def
    have hj : m' A.j₀ = m A.j₀ := A.joinIdx_j₀ _ _
    have hm' : ∑ j, m' j ≤ M := by
      rw [A.sum_joinIdx]; have := A.sum_eq_j₀_add m; omega
    have h0 := congrArg A.σ (hΦ m' hm')
    rw [map_zero, sigma_phiS] at h0
    rw [← h0]
    unfold strue
    refine sum_congr rfl fun u _ ↦ ?_
    have hq : A.qpol m' u = A.qpol m u := by unfold qpol; rw [hj]
    have hc : A.coefT s m' (x : ℂ) u = A.coefT s m x u := by
      unfold coefT; rw [hq, hj]
    rw [term_eq]
    have := A.Kc_mul_eq s m' (x : ℂ) u 1
    rw [hq, mul_one, mul_one, hc] at this
    rw [← mul_assoc, hq, this]
    refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [hm'def, A.joinIdx_ne]
  
  have hβ : ∀ u, A.beta (A.lam s u.2) ^ t / t.factorial =
      ∑ τt ∈ piAntidiag (univ : Finset A.Jdx) t,
        ∏ j : A.Jdx, (A.yv s u j * A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial := by
    intro u
    rw [beta_eq, ← sum_piAntidiag_prod_div_C]
    rfl
  have hstep : ∀ u, A.Kc s m u * (A.qpol m u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
      (A.beta (A.lam s u.2) ^ t / t.factorial) * Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) =
      ∑ τt ∈ piAntidiag (univ : Finset A.Jdx) t, A.coefT s m x u *
        ∏ j : A.Jdx, ((mBinom ℂ (m j)).eval (N * (A.yv s u j - A.wv s j)) *
          ((A.yv s u j * A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial)) := by
    intro u
    rw [A.Kc_mul_eq s m (x : ℂ) u, hβ, mul_sum]
    refine sum_congr rfl fun τt _ ↦ ?_
    rw [prod_mul_distrib]; ring
  simp_rw [hstep]
  rw [sum_comm]
  refine sum_eq_zero fun τt hτt ↦ ?_
  have hτsum : ∑ j, τt j = t := (mem_piAntidiag.mp hτt).1
  
  set r : A.Jdx → Polynomial ℂ := fun j ↦
    (mBinom ℂ (m j)).comp (Polynomial.C N * (Polynomial.X - Polynomial.C (A.wv s j))) *
      Polynomial.C ((A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial) * Polynomial.X ^ τt j
  have hr : ∀ j, (r j).natDegree ≤ m j + τt j := by
    intro j
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine add_le_add ((Polynomial.natDegree_mul_le).trans ?_) (by simp)
    have h1 : ((mBinom ℂ (m j)).comp (Polynomial.C N *
        (Polynomial.X - Polynomial.C (A.wv s j)))).natDegree ≤ m j := by
      rw [Polynomial.natDegree_comp, natDegree_mBinom, natDegree_lin hN, mul_one]
    have h2 := (Polynomial.natDegree_C ((A.ℓ j / A.b A.j₀) ^ τt j / (τt j).factorial)).le
    omega
  have hd : ∑ j : A.Jdx, (m j + τt j) ≤ M - m A.j₀ := by
    rw [sum_add_distrib, hτsum]; have := A.sum_eq_j₀_add m; omega
  have hv := lemma31_vanish_prod hN (A.wv s) (A.coefT s m x) (A.yv s) (M - m A.j₀) hbin r
    (fun j ↦ m j + τt j) hr hd
  rw [← hv]
  refine sum_congr rfl fun u _ ↦ ?_
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  simp only [r, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_pow]
  rw [div_pow, mul_pow]
  ring

lemma binomPart_update (b : ι → ℤ) (j₀ : ι) (k : ι → ℤ) (m : ι → ℕ) (a : ℕ) :
    binomPart b j₀ k (Function.update m j₀ a) = binomPart b j₀ k m := by
  unfold binomPart
  refine prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma Kc_update (s : ℕ) (m : ι → ℕ) (i : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    A.Kc s m u * (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) =
      A.Kc s (Function.update m A.j₀ (m A.j₀ + i)) u *
        (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) := by
  classical
  unfold Kc
  by_cases h : A.inLs s u.2
  · simp only [h, ↓reduceDIte, Function.update_self, binomPart_update]
    ring
  · simp [h]

lemma qpol_hasse (m : ι → ℕ) (i : ℕ) (u : Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) :
    Polynomial.hasseDeriv i (A.qpol m u) =
      ((i + m A.j₀).choose i : ℂ) • A.qpol (Function.update m A.j₀ (m A.j₀ + i)) u := by
  unfold qpol
  have h := LinearMap.congr_fun (Polynomial.hasseDeriv_comp (R := ℂ) i (m A.j₀))
    (genBinom ℂ A.P.H u.1)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.smul_apply] at h
  rw [h, Function.update_self, add_comm i, Nat.cast_smul_eq_nsmul]

theorem jet_psi_eq_diff (s : ℕ) (x : ℤ) (M : ℕ)
    (hΦ : ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0) (m : ι → ℕ) (τ : ℕ)
    (hmτ : ∑ j, m j + τ ≤ M) :
    iteratedDeriv τ (A.psi s m) x / τ.factorial =
      ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        (Complex.exp (A.beta (A.lam s u.2) * x) - Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) := by
  classical
  rw [A.jet_psi s m x τ]
  
  have hzero : ∑ u, A.Kc s m u * ∑ i ∈ range (τ + 1), ((2 : ℂ) ^ (A.P.S - s)) ^ i *
      (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
      (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
      Complex.exp ((x : ℂ) * A.dot (A.lam s u.2)) = 0 := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ τ := Nat.lt_succ_iff.mp (mem_range.mp hi)
    set m'' := Function.update m A.j₀ (m A.j₀ + i)
    have hsum : ∑ j, m'' j = ∑ j, m j + i := by
      rw [sum_update_of_mem (mem_univ A.j₀), sdiff_singleton_eq_erase,
        ← add_sum_erase _ _ (mem_univ A.j₀)]
      ring
    have hd0 : (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) ≠ 0 := by
      exact_mod_cast (d0_pos _ _ _ _).ne'
    have hcore := A.core_vanish s x M hΦ m'' (τ - i) (by omega)
    
    have hterm : ∀ u, A.Kc s m u * (((2 : ℂ) ^ (A.P.S - s)) ^ i *
        (Polynomial.hasseDeriv i (A.qpol m u)).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
        (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
        Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) =
        (((2 : ℂ) ^ (A.P.S - s)) ^ i * ((i + m A.j₀).choose i : ℂ) *
          (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) /
          (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ)) *
        (A.Kc s m'' u * (A.qpol m'' u).eval ((2 : ℂ) ^ (A.P.S - s) * x) *
          (A.beta (A.lam s u.2) ^ (τ - i) / (τ - i).factorial) *
          Complex.exp ((x : ℂ) * A.dot (A.lam s u.2))) := by
      intro u
      have hK := A.Kc_update s m i u
      have hKc : A.Kc s m u = A.Kc s m'' u * (d0 A.P.H A.hP.one_le_H (m A.j₀) A.P.L0 : ℂ) /
          (d0 A.P.H A.hP.one_le_H (m A.j₀ + i) A.P.L0 : ℂ) := by
        rw [eq_div_iff hd0]; exact hK
      rw [A.qpol_hasse m i u, Polynomial.eval_smul, smul_eq_mul, hKc]
      ring
    rw [sum_congr rfl fun u _ ↦ hterm u, ← mul_sum, hcore, mul_zero]
  rw [← sub_zero (∑ u, A.Kc s m u * _), ← hzero, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  ring

end AuxSetup

end Matveev
end

/- Matveev.Num203 -/
section
open Real

namespace Matveev

lemma Gamma_half_sq_le (ν : ℕ) : Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 ≤ ν.factorial := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := (ν : ℝ) + 1)
    (a := 1 / 2) (b := 1 / 2) one_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * ((ν : ℝ) + 1) = (ν : ℝ) / 2 + 1 by ring, Real.Gamma_one,
    Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at h
  have h0 : 0 ≤ Real.Gamma ((ν : ℝ) / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  calc Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 ≤ (((ν.factorial : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = ν.factorial := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma C192_sq_le (n ν : ℕ) : C192 n ν ^ 2 ≤ (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hr : ((2 * (n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2)) ^ 2 = (2 * (n : ℝ) / Real.pi) ^ ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (ν : ℝ) / 2 * ((2 : ℕ) : ℝ) = (ν : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hs : Real.sqrt (n.choose ν : ℝ) ^ 2 = n.choose ν := Real.sq_sqrt (Nat.cast_nonneg _)
  have hG := Gamma_half_sq_le ν
  have hc : (n.choose ν : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n ν
  have hq : (2 * (n : ℝ) / Real.pi) ^ ν ≤ (2 * (n : ℝ) / 3) ^ ν := by
    gcongr
  have e : C192 n ν ^ 2 = 4 ^ ν * (2 * (n : ℝ) / Real.pi) ^ ν *
      Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 * (ν.factorial : ℝ) ^ 2 * n.choose ν := by
    unfold C192
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hr, hs, ← pow_mul, mul_comm ν 2, pow_mul]
    norm_num
  rw [e]
  have hf : (0 : ℝ) ≤ ν.factorial := Nat.cast_nonneg _
  calc 4 ^ ν * (2 * (n : ℝ) / Real.pi) ^ ν * Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 *
        (ν.factorial : ℝ) ^ 2 * n.choose ν
      ≤ 4 ^ ν * (2 * (n : ℝ) / 3) ^ ν * ν.factorial * (ν.factorial : ℝ) ^ 2 * 2 ^ n := by
        gcongr
    _ = (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := by
        rw [show (8 * (n : ℝ) / 3) = 4 * (2 * n / 3) by ring, mul_pow]; ring

lemma q203_pow_le (n ν : ℕ) (hn : 2 ≤ n) (hνn : ν < n) (hν : 1 ≤ ν) :
    (8 * exp 6 / (27 * (n : ℝ) ^ 4)) ^ ν ≤ 8 := by
  have he3 := exp_three_lt
  have he6 : exp 6 < 404.01 := by
    have : exp 6 = exp 3 ^ 2 := by rw [← exp_nat_mul]; norm_num
    rw [this]; nlinarith [exp_pos 3]
  have he0 := exp_pos 6
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with h | h | h
  · subst h
    obtain rfl : ν = 1 := by omega
    rw [pow_one, div_le_iff₀ (by norm_num)]; norm_num; linarith
  · subst h
    have hq : 8 * exp 6 / (27 * ((3 : ℕ) : ℝ) ^ 4) ≤ 1.5 := by
      rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    calc (8 * exp 6 / (27 * ((3 : ℕ) : ℝ) ^ 4)) ^ ν ≤ 1.5 ^ ν := by gcongr
      _ ≤ 1.5 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 8 := by norm_num
  · have hn4 : (256 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast h
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 4; norm_num at this; linarith
    have hq : 8 * exp 6 / (27 * (n : ℝ) ^ 4) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (8 * exp 6 / (27 * (n : ℝ) ^ 4)) ^ ν ≤ 1 := pow_le_one₀ (by positivity) hq
      _ ≤ 8 := by norm_num

theorem g203_le (n ν : ℕ) (hn : 2 ≤ n) (hν : 1 ≤ ν) (hνn : ν < n) :
    C192 n ν * (ν + 1).factorial *
        (5 * exp 3 * (exp 3 / (3 * (n : ℝ) ^ 5)) ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ≤
      1 / 2 * (4 * exp 1 ^ 2) ^ (n - ν) := by
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC0 : 0 ≤ C192 n ν := by
    unfold C192
    have : 0 < Real.Gamma ((ν : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 ≤ (2 * (n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2) :=
      Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
    positivity
  set E : ℝ := exp 3 / (3 * (n : ℝ) ^ 5) with hE
  set q : ℝ := 8 * exp 6 / (27 * (n : ℝ) ^ 4) with hq
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  
  have hCsq := C192_sq_le n ν
  have hf1 : (ν.factorial : ℝ) ^ 3 ≤ ((n : ℝ) ^ 3) ^ ν := by
    rw [← pow_mul, mul_comm 3 ν, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_pow_of_le hνn.le) 3
  have hf2 : ((ν + 1).factorial : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add, mul_comm 2 ν, ← add_one_mul, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_pow_of_le hνn) 2
  have hL : (C192 n ν * (ν + 1).factorial * (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2))) ^ 2
      ≤ ((8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * 2 ^ n) * (((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2) *
        (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow]
    gcongr
    calc C192 n ν ^ 2 ≤ (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := hCsq
      _ ≤ _ := by gcongr
  have e6 : exp 6 = exp 3 ^ 2 := by rw [← exp_nat_mul]; norm_num
  have eL : ((8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * 2 ^ n) * (((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2) *
        (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ^ 2 =
      25 * exp 6 * q ^ ν / (64 * 2 ^ n * (n : ℝ) ^ 2) := by
    have hqE : (8 * n / 3) * (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * E ^ 2 = q := by
      rw [hE, hq, e6]; field_simp; ring
    have hqν' : q ^ ν = (8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * ((n : ℝ) ^ 2) ^ ν * (E ^ ν) ^ 2 := by
      rw [← hqE]; ring_nf
    rw [hqν', e6]
    field_simp
    ring
  rw [eL] at hL
  refine hL.trans ?_
  
  have hqν := q203_pow_le n ν hn hνn hν
  have hk : 1 ≤ n - ν := by omega
  have he1 := exp_one_gt_d9
  have he1' := exp_one_lt_d9
  have h4 : 1 ≤ 4 * exp 1 ^ 2 := by nlinarith
  have hR : 4 * exp 1 ^ 2 ≤ (4 * exp 1 ^ 2) ^ (n - ν) := le_self_pow₀ h4 (by omega)
  have h2n : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have e6' : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
  have hd : (1024 : ℝ) ≤ 64 * 2 ^ n * (n : ℝ) ^ 2 := by nlinarith
  calc 25 * exp 6 * q ^ ν / (64 * 2 ^ n * (n : ℝ) ^ 2) ≤ 25 * exp 6 * 8 / 1024 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := exp_pos 6
        nlinarith [mul_le_mul_of_nonneg_left hqν (by positivity : (0 : ℝ) ≤ 25 * exp 6)]
    _ ≤ (1 / 2 * (4 * exp 1 ^ 2)) ^ 2 := by
        rw [e6']
        have hx : exp 1 ^ 2 ≤ 7.39 := by nlinarith
        have hx0 : 0 < exp 1 ^ 2 := by positivity
        have : exp 1 ^ 6 = (exp 1 ^ 2) ^ 2 * exp 1 ^ 2 := by ring
        rw [this]
        nlinarith [mul_pos hx0 hx0]
    _ ≤ (1 / 2 * (4 * exp 1 ^ 2) ^ (n - ν)) ^ 2 := by gcongr

end Matveev
end

/- Matveev.PolyBoundC -/
section
open Real Finset Polynomial

namespace Matveev

namespace MData

variable {P : MData}

theorem Valid.poly_bound_C (hP : P.Valid) (hH : 1 ≤ P.H) (c z : ℂ)
    (hQ : exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / P.H) ≤ exp P.C0N) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by
  set Q : ℝ := exp 1 * (1 + ‖c‖ * (‖z‖ + 1) / P.H) with hQdef
  have hQ0 : 0 < Q := by rw [hQdef]; positivity
  have hRHS : 0 < 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by positivity
  
  have h82 : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ ≤
      1.6 * exp (P.H / exp 1) * Q ^ l₀ := by
    rcases Nat.lt_or_ge l₀ k with hlt | hge
    · have h0 : hasseDeriv k (genBinom ℂ P.H l₀) = 0 :=
        hasseDeriv_eq_zero_of_lt_natDegree _ _
          (lt_of_le_of_lt (natDegree_genBinom_le ℂ P.H l₀) hlt)
      rw [h0]; simp; positivity
    · have hsum := sum_genBinom_hasse_le P.H hH c z P.L0
      have hterm : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ /
          Q ^ l₀ ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) := by
        refine le_trans ?_ hsum
        have hin : (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ ≤
            ∑ i ∈ range (l₀ + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖ :=
          single_le_sum (f := fun i ↦ (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖)
            (fun i _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hge))
        calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ / Q ^ l₀
            ≤ (∑ i ∈ range (l₀ + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l₀)).eval (c * z)‖) / Q ^ l₀ :=
              div_le_div_of_nonneg_right hin (by positivity)
          _ ≤ _ := single_le_sum (f := fun l ↦ (∑ i ∈ range (l + 1), (1 + ‖c‖) ^ i *
              ‖(hasseDeriv i (genBinom ℂ P.H l)).eval (c * z)‖) / Q ^ l)
              (fun l _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le hl₀))
      rw [div_le_iff₀ (by positivity)] at hterm
      have := exp_div_exp_sub_one_le
      have hE := exp_pos (P.H / exp 1)
      calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖
          ≤ exp 1 / (exp 1 - 1) * exp (P.H / exp 1) * Q ^ l₀ := hterm
        _ ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ := by gcongr
  
  have hQL : Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ exp P.G := by
    have hC0L0 : P.C0N * P.L0 ≤ P.G := by
      have : (P.L0 : ℝ) ≤ P.W0N * P.xi * P.om :=
        Nat.floor_le (by have := hP.W0N_pos; have := hP.xi_pos; have := hP.om_pos; positivity)
      have h := mul_le_mul_of_nonneg_left this hP.C0N_pos.le
      calc P.C0N * P.L0 ≤ P.C0N * (P.W0N * P.xi * P.om) := h
        _ = P.G := by unfold G; ring
    calc Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))
        ≤ exp P.C0N ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) := by gcongr
      _ = exp (P.C0N * P.L0) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
      _ ≤ exp P.G := exp_le_exp.mpr hC0L0
  have hHe : exp (P.H / exp 1) ≤ exp (0.4 * (P.e1 * P.G)) := exp_le_exp.mpr hP.H_div_e_le
  have he0 := exp_pos (P.C0N * ((P.L0 : ℝ) - l₀))
  calc (1 + ‖c‖) ^ k * ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval (c * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀))
      ≤ 1.6 * exp (P.H / exp 1) * Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀)) :=
        mul_le_mul_of_nonneg_right h82 he0.le
    _ = 1.6 * exp (P.H / exp 1) * (Q ^ l₀ * exp (P.C0N * ((P.L0 : ℝ) - l₀))) := by ring
    _ ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by gcongr

def PolyOK (P : MData) (s : ℕ) (ρ : ℝ) : Prop :=
  exp 1 * (1 + 2 ^ (P.S - s) * (ρ + 1) / P.H) ≤ exp P.C0N

lemma Valid.polyOK_R (hP : P.Valid) {s ν : ℕ} (hs : s ≤ P.S) (hν : ν + 1 ≤ P.n) :
    P.PolyOK s (P.R s ν) :=
  hP.poly_circle_le hs hν

lemma PolyOK.mono {s : ℕ} {ρ ρ' : ℝ} (h : P.PolyOK s ρ) (hρ : ρ' ≤ ρ) (hH : 1 ≤ P.H) :
    P.PolyOK s ρ' := by
  have hH0 : (0 : ℝ) < P.H := by exact_mod_cast hH
  refine le_trans ?_ h
  gcongr

theorem Valid.poly_bound_rho (hP : P.Valid) (hH : 1 ≤ P.H) {s : ℕ} {ρ : ℝ}
    (hρ : P.PolyOK s ρ) (z : ℂ) (hz : ‖z‖ ≤ ρ) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + 2 ^ (P.S - s)) ^ k *
        ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval ((2 : ℂ) ^ (P.S - s) * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G := by
  have hc : ‖(2 : ℂ) ^ (P.S - s)‖ = 2 ^ (P.S - s) := by rw [norm_pow]; simp
  have hH0 : (0 : ℝ) < P.H := by exact_mod_cast hH
  have hQ : exp 1 * (1 + ‖(2 : ℂ) ^ (P.S - s)‖ * (‖z‖ + 1) / P.H) ≤ exp P.C0N := by
    refine le_trans ?_ hρ
    rw [hc]
    gcongr
  have h := hP.poly_bound_C hH ((2 : ℂ) ^ (P.S - s)) z hQ k l₀ hl₀
  rwa [hc] at h

theorem Valid.poly_bound_R (hP : P.Valid) (hH : 1 ≤ P.H) {s ν : ℕ} (hs : s ≤ P.S)
    (hν : ν + 1 ≤ P.n) (z : ℂ) (hz : ‖z‖ ≤ P.R s ν) (k l₀ : ℕ) (hl₀ : l₀ ≤ P.L0) :
    (1 + 2 ^ (P.S - s)) ^ k *
        ‖(hasseDeriv k (genBinom ℂ P.H l₀)).eval ((2 : ℂ) ^ (P.S - s) * z)‖ *
        exp (P.C0N * ((P.L0 : ℝ) - l₀)) ≤ 1.6 * exp (0.4 * (P.e1 * P.G)) * exp P.G :=
  hP.poly_bound_rho hH (hP.polyOK_R hs hν) z hz k l₀ hl₀

end MData

end Matveev
end
