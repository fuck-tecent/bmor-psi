import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.EllipticCurve.Hasse.ProjHeight
section
section
namespace RamanujanPetersson.Hasse
open Polynomial
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]
noncomputable def maxDeg (p : ι → F[X]) : ℕ := Finset.univ.sup fun i => (p i).natDegree
def IsProjRep (v : ι → RatFunc F) (p : ι → F[X]) : Prop :=
  (∃ l : RatFunc F, l ≠ 0 ∧ ∀ i, v i = l * algebraMap F[X] (RatFunc F) (p i)) ∧
    ∀ g : F[X], (∀ i, g ∣ p i) → IsUnit g
omit [Fintype ι] in
theorem exists_clear_denom [Finite ι] (v : ι → RatFunc F) :
    ∃ D : F[X], D ≠ 0 ∧ ∃ r : ι → F[X],
      ∀ i, algebraMap F[X] (RatFunc F) (r i) = v i * algebraMap F[X] (RatFunc F) D := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (v i).denom, Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero _,
    fun i => (v i).num * ∏ j ∈ Finset.univ.erase i, (v j).denom, fun i => ?_⟩
  have hd : algebraMap F[X] (RatFunc F) (v i).denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
  have h := RatFunc.num_div_denom (v i)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (v j).denom) (Finset.mem_univ i), map_mul,
    map_mul]
  rw [div_eq_iff hd] at h
  rw [h]; ring
omit [Fintype ι] in
theorem exists_isProjRep [Finite ι] (v : ι → RatFunc F) (hv : v ≠ 0) : ∃ p, IsProjRep v p := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨D, hD, r, hr⟩ := exists_clear_denom v
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hD' : algebraMap F[X] (RatFunc F) D ≠ 0 := RatFunc.algebraMap_ne_zero hD
  have hri0 : r i0 ≠ 0 := by
    intro h
    have := hr i0
    rw [h, map_zero] at this
    exact mul_ne_zero hi0 hD' this.symm
  obtain ⟨p, hp, hg⟩ := Finset.extract_gcd r (s := Finset.univ) ⟨i0, Finset.mem_univ _⟩
  have hG : Finset.univ.gcd r ≠ 0 := by
    intro h
    exact hri0 (zero_dvd_iff.mp (h ▸ Finset.gcd_dvd (Finset.mem_univ i0)))
  refine ⟨p, ⟨⟨algebraMap F[X] (RatFunc F) (Finset.univ.gcd r) /
    algebraMap F[X] (RatFunc F) D, div_ne_zero (RatFunc.algebraMap_ne_zero hG) hD', fun i => ?_⟩,
    fun g hg' => ?_⟩⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hD', ← map_mul, ← hp i (Finset.mem_univ _), hr i]
  · exact isUnit_of_dvd_one (hg ▸ Finset.dvd_gcd fun i _ => hg' i)
theorem maxDeg_eq_of_isProjRep {v : ι → RatFunc F} {p p' : ι → F[X]} (_hv : v ≠ 0)
    (h : IsProjRep v p) (h' : IsProjRep v p') : maxDeg p = maxDeg p' := by
  obtain ⟨⟨l, hl, hlp⟩, hprim⟩ := h
  obtain ⟨⟨l', hl', hlp'⟩, hprim'⟩ := h'
  set μ : RatFunc F := l / l' with hμ
  have hμ0 : μ ≠ 0 := div_ne_zero hl hl'
  have hrel : ∀ i, algebraMap F[X] (RatFunc F) (μ.denom * p' i) =
      algebraMap F[X] (RatFunc F) (μ.num * p i) := by
    intro i
    have h1 : algebraMap F[X] (RatFunc F) (p' i) * l' = l * algebraMap F[X] (RatFunc F) (p i) := by
      have := (hlp i).symm.trans (hlp' i)
      rw [mul_comm]
      exact this.symm
    have h2 := RatFunc.num_div_denom μ
    have hd : algebraMap F[X] (RatFunc F) μ.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    rw [div_eq_iff hd] at h2
    simp only [map_mul]
    rw [h2, hμ]
    field_simp
    linear_combination (algebraMap F[X] (RatFunc F) μ.denom) * h1
  have hrel' : ∀ i, μ.denom * p' i = μ.num * p i := fun i =>
    RatFunc.algebraMap_injective F (hrel i)
  have hcop := RatFunc.isCoprime_num_denom μ
  have hb : IsUnit μ.denom := hprim _ fun i => by
    have : μ.denom ∣ μ.num * p i := ⟨p' i, (hrel' i).symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left this
  have ha : IsUnit μ.num := hprim' _ fun i => by
    have : μ.num ∣ μ.denom * p' i := ⟨p i, hrel' i⟩
    exact hcop.dvd_of_dvd_mul_left this
  have key : ∀ i, (p' i).natDegree = (p i).natDegree := by
    intro i
    obtain ⟨u, hu, hub⟩ := Polynomial.isUnit_iff.mp hb
    obtain ⟨w, hw, hwa⟩ := Polynomial.isUnit_iff.mp ha
    have e := congrArg Polynomial.natDegree (hrel' i)
    rw [← hub, ← hwa, Polynomial.natDegree_C_mul hu.ne_zero,
      Polynomial.natDegree_C_mul hw.ne_zero] at e
    exact e
  unfold maxDeg
  exact Finset.sup_congr rfl fun i _ => (key i).symm
noncomputable def projHeight (v : ι → RatFunc F) : ℕ :=
  open Classical in if h : ∃ p, IsProjRep v p then maxDeg h.choose else 0
theorem projHeight_eq {v : ι → RatFunc F} {p : ι → F[X]} (hv : v ≠ 0) (h : IsProjRep v p) :
    projHeight v = maxDeg p := by
  have hex : ∃ p, IsProjRep v p := ⟨p, h⟩
  rw [projHeight, dite_eq_left hex]
  exact maxDeg_eq_of_isProjRep hv hex.choose_spec h
theorem projHeight_smul (l : RatFunc F) (hl : l ≠ 0) (v : ι → RatFunc F) :
    projHeight (l • v) = projHeight v := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨p, ⟨⟨l0, hl0, hp⟩, hprim⟩⟩ := exists_isProjRep v hv
  have hlv : l • v ≠ 0 := by
    intro h
    apply hv
    funext i
    have := congrFun h i
    simpa [hl] using this
  rw [projHeight_eq hlv (p := p) ⟨⟨l * l0, mul_ne_zero hl hl0, fun i => by
    simp [hp i, mul_assoc]⟩, hprim⟩, projHeight_eq hv ⟨⟨l0, hl0, hp⟩, hprim⟩]
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.DoublingAux
section
section
namespace RamanujanPetersson.Hasse
open Polynomial
def monoV {S : Type*} [CommRing S] (v : Fin 3 → S) : Fin 6 → S :=
  ![v 0 * v 0, v 0 * v 1, v 0 * v 2, v 1 * v 1, v 1 * v 2, v 2 * v 2]
def quadF {F S : Type*} [CommRing F] [CommRing S] (φ : F →+* S) (c : Fin 6 → F)
    (v : Fin 3 → S) : S := ∑ k, φ (c k) * monoV v k
def sigF {F : Type*} [CommRing F] (a b : F) : Fin 3 → Fin 6 → F :=
  ![![1, 0, -2 * a, 0, -4 * b, a ^ 2], ![0, 2, 0, 0, 2 * a, 4 * b], ![0, 0, -4, 1, 0, 0]]
def kapF {F : Type*} [CommRing F] (a b : F) : Fin 3 → Fin 3 → Fin 6 → F :=
  let B2 : F := 0
  let B4 : F := 2 * a
  let B6 : F := 4 * b
  let B8 : F := -a ^ 2
  ![![![(-B2^2*B8 + 9*B2*B4*B6 - 8*B4^3 - 27*B6^2), (2*B2*B4*B8 - 2*B4^2*B6 - 10*B6*B8),
        (-B2*B6*B8 + B4*B6^2), (3*B4^2*B8 - 3*B4*B6^2), (3*B4*B6*B8 - 3*B6^3), (0)],
      ![(-B2*B4*B8 + B4^2*B6 + 5*B6*B8), (2*B2*B6*B8 - 2*B4*B6^2 - 10*B8^2),
        (-B2*B8^2 + B4*B6*B8), (3*B4*B6*B8 - 3*B6^3), (3*B4*B8^2 - 3*B6^2*B8), (0)],
      ![(B2*B6*B8 - 8*B4^2*B8 + 7*B4*B6^2), (-6*B4*B6*B8 + 6*B6^3), (-8*B4*B8^2 + 8*B6^2*B8),
        (0), (0), (0)]],
    ![![(0), (96*B6), (0), (12*B2*B6 - 64*B8), (16*B4*B6), (0)],
      ![(-48*B6), (32*B8), (0), (-4*B2*B8 + 16*B4*B6), (16*B4*B8), (0)],
      ![(-12*B2*B6), (8*B2*B8 - 32*B4*B6), (-12*B6^2), (-B2^2*B8 + 9*B2*B4*B6 - 8*B4^3 - 27*B6^2),
        (4*B2*B4*B8 - 4*B2*B6^2), (0)]],
    ![![(0), (0), (0), (-12), (-4*B2), (B2^2 - 32*B4)],
      ![(0), (6), (-B2), (0), (-5*B4), (B2*B4 - 27*B6)],
      ![(0), (0), (-8*B4), (0), (-12*B6), (B4^2 - 28*B8)]]]
theorem key_identity {F S : Type*} [CommRing F] [CommRing S] (φ : F →+* S) (a b : F)
    (v : Fin 3 → S) (i : Fin 3) :
    ∑ j, quadF φ (kapF a b i j) v * quadF φ (sigF a b j) v =
      φ (-16 * (4 * a ^ 3 + 27 * b ^ 2)) * v i ^ 4 := by
  fin_cases i <;>
  · simp [Fin.sum_univ_three, quadF, Fin.sum_univ_six, monoV, kapF, sigF, map_add, map_mul,
      map_pow, map_neg, map_sub, map_ofNat, -Fin.isValue]
    ring
theorem natDegree_quadF_le {F : Type*} [CommRing F] (c : Fin 6 → F) (v : Fin 3 → F[X]) (m : ℕ)
    (hv : ∀ i, (v i).natDegree ≤ m) : (quadF Polynomial.C c v).natDegree ≤ 2 * m := by
  unfold quadF
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  have h : ∀ i j, (v i * v j).natDegree ≤ 2 * m := fun i j =>
    (natDegree_mul_le).trans (by have := hv i; have := hv j; omega)
  fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue, ge_iff_le] <;> exact h _ _
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.Doubling
section
section
namespace RamanujanPetersson.Hasse
variable {F : Type*} [Field F]
def shortSigma {R : Type*} [CommRing R] (a b : R) (v : Fin 3 → R) : Fin 3 → R :=
  ![v 0 ^ 2 - 2 * a * v 0 * v 2 - 4 * b * v 1 * v 2 + a ^ 2 * v 2 ^ 2,
    2 * v 1 * v 0 + 2 * a * v 1 * v 2 + 4 * b * v 2 ^ 2,
    v 1 ^ 2 - 4 * v 0 * v 2]
theorem shortSigma_smul {R : Type*} [CommRing R] (a b l : R) (v : Fin 3 → R) :
    shortSigma a b (l • v) = (l ^ 2) • shortSigma a b v := by
  ext i
  fin_cases i <;> simp [shortSigma] <;> ring
lemma shortSigma_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b : R)
    (v : Fin 3 → R) :
    shortSigma (f a) (f b) (fun i => f (v i)) = fun j => f (shortSigma a b v j) := by
  ext j
  fin_cases j <;> simp [shortSigma, map_ofNat]
open Polynomial in
lemma shortSigma_eq_quadF (a b : F) (v : Fin 3 → F[X]) (j : Fin 3) :
    shortSigma (C a) (C b) v j = quadF C (sigF a b j) v := by
  fin_cases j <;> simp [shortSigma, quadF, sigF, monoV, Fin.sum_univ_six, map_ofNat] <;> ring
open Polynomial in
lemma shortSigma_primitive (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (p : Fin 3 → F[X]) (hprim : ∀ g : F[X], (∀ i, g ∣ p i) → IsUnit g) :
    (∀ g : F[X], (∀ j, g ∣ shortSigma (C a) (C b) p j) → IsUnit g) ∧
      shortSigma (C a) (C b) p ≠ 0 ∧
      maxDeg (shortSigma (C a) (C b) p) = 2 * maxDeg p := by
  set Δ0 : F := -16 * (4 * a ^ 3 + 27 * b ^ 2) with hΔ0
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  have hΔ0' : Δ0 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h16) hΔ
  have hid : ∀ i, ∑ j, quadF C (kapF a b i j) p * shortSigma (C a) (C b) p j =
      C Δ0 * p i ^ 4 := by
    intro i
    have := key_identity (Polynomial.C : F →+* F[X]) a b p i
    simp only [← shortSigma_eq_quadF] at this
    exact this
  have hunit : IsUnit (C Δ0 : F[X]) := (isUnit_iff_ne_zero.mpr hΔ0').map C
  have hdvd : ∀ g : F[X], (∀ j, g ∣ shortSigma (C a) (C b) p j) → ∀ i, g ∣ p i ^ 4 := by
    intro g hg i
    have h1 : g ∣ C Δ0 * p i ^ 4 := by
      rw [← hid i]
      exact Finset.dvd_sum fun j _ => Dvd.dvd.mul_left (hg j) _
    exact (hunit.dvd_mul_left).mp h1
  have hp0 : p ≠ 0 := by
    intro h0
    have := hprim 0 (fun i => by simp [h0])
    exact not_isUnit_zero this
  have hnz : shortSigma (C a) (C b) p ≠ 0 := by
    intro h0
    apply hp0
    funext i
    have := hid i
    simp only [h0, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at this
    have h' : p i ^ 4 = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd (by simpa using h) hΔ0'
      · exact h
    simpa using pow_eq_zero_iff (by norm_num) |>.mp h'
  refine ⟨?_, hnz, ?_⟩
  · intro g hg
    by_cases hg0 : g = 0
    · subst hg0
      exfalso
      apply hp0
      funext i
      have := hdvd 0 hg i
      simpa using this
    by_contra hnu
    obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    have hpr : Prime π := hπ.prime
    apply hπ.not_isUnit
    exact hprim π fun i => hpr.dvd_of_dvd_pow ((hπg.trans (hdvd g hg i)))
  · set m := maxDeg p with hm
    set M := maxDeg (shortSigma (C a) (C b) p) with hM
    have hpm : ∀ i, (p i).natDegree ≤ m := fun i =>
      Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)
    have hσM : ∀ j, (shortSigma (C a) (C b) p j).natDegree ≤ M := fun j =>
      Finset.le_sup (f := fun i => (shortSigma (C a) (C b) p i).natDegree) (Finset.mem_univ j)
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      rw [shortSigma_eq_quadF]
      exact natDegree_quadF_le _ _ _ hpm
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 3))
        Finset.univ_nonempty (fun i => (p i).natDegree)
      have h4 : (C Δ0 * p i ^ 4).natDegree = 4 * m := by
        rw [natDegree_C_mul hΔ0', natDegree_pow]
        have : (p i).natDegree = m := hi.symm
        rw [this]
      have hle : (∑ j, quadF C (kapF a b i j) p * shortSigma (C a) (C b) p j).natDegree ≤
          2 * m + M := by
        refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
        refine natDegree_mul_le.trans ?_
        exact add_le_add (natDegree_quadF_le _ _ _ hpm) (hσM j)
      rw [hid i, h4] at hle
      omega
open Polynomial in
theorem projHeight_shortSigma (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (v : Fin 3 → RatFunc F) (hv : v ≠ 0) :
    projHeight (shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b) v) =
      2 * projHeight v := by
  obtain ⟨p, ⟨l, hl, hvl⟩, hprim⟩ := exists_isProjRep v hv
  have hproj : IsProjRep v p := ⟨⟨l, hl, hvl⟩, hprim⟩
  obtain ⟨hprim', hnz, hdeg⟩ := shortSigma_primitive a b h2 hΔ p hprim
  set σp := shortSigma (C a) (C b) p with hσp
  set ι : F[X] →+* RatFunc F := algebraMap F[X] (RatFunc F) with hι
  have hA : ∀ x : F, algebraMap F (RatFunc F) x = ι (C x) := fun x => by
    rw [hι, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hv_eq : v = l • fun i => ι (p i) := funext hvl
  have hσ : shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b) v =
      (l ^ 2) • fun j => ι (σp j) := by
    rw [hv_eq, shortSigma_smul, hA, hA, shortSigma_map ι (C a) (C b) p]
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  have hne : (fun j => ι (σp j)) ≠ 0 := by
    intro h0
    apply hnz
    funext j
    have := congrFun h0 j
    simpa using (map_eq_zero_iff ι (IsFractionRing.injective F[X] (RatFunc F))).mp this
  have hrep : IsProjRep (fun j => ι (σp j)) σp :=
    ⟨⟨1, one_ne_zero, fun j => (one_mul _).symm⟩, hprim'⟩
  rw [hσ, projHeight_smul _ hl2, projHeight_eq hne hrep, projHeight_eq hv hproj, hdeg]
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.ShortGroupLaw
section
section
namespace RamanujanPetersson.Hasse
open WeierstrassCurve WeierstrassCurve.Affine
def shortCurve {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R := ⟨0, 0, 0, a, b⟩
section
private lemma two_ne_zero_of_isElliptic {L : Type*} [Field L] (a b : L)
    [(shortCurve a b).IsElliptic] : (2 : L) ≠ 0 := by
  intro h
  have hΔ := (shortCurve a b).isUnit_Δ.ne_zero
  apply hΔ
  have : (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortCurve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]; ring
  rw [this]
  have h16 : (16 : L) = 2 * 2 * 2 * 2 := by norm_num
  rw [h16, h]; ring
private lemma sym2x_zero_left {L : Type*} [Field L] (a b : L)
    [(shortCurve a b).IsElliptic] (Q : (shortCurve a b).toAffine.Point) :
    shortSigma a b ((0 : (shortCurve a b).toAffine.Point).sym2x Q) = Q.sym2x Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · rw [← Point.zero_def]; ext i; fin_cases i <;> simp [shortSigma]
  · ext i; fin_cases i <;> simp [shortSigma] <;> ring
private lemma doubling_case {L : Type*} [Field L] [DecidableEq L] (a b : L)
    [(shortCurve a b).IsElliptic] (P : (shortCurve a b).toAffine.Point) :
    ∃ c : L, c ≠ 0 ∧ shortSigma a b (P.sym2x P) = c • (P + P).sym2x 0 := by
  have h2 := two_ne_zero_of_isElliptic a b
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [← Point.zero_def, zero_add]
    ext i; fin_cases i <;> simp [shortSigma]
  · have hy : y = (shortCurve a b).toAffine.negY x y ↔ y = 0 := by
      simp only [WeierstrassCurve.Affine.negY, shortCurve]
      constructor
      · intro e
        have : (2 : L) * y = 0 := by linear_combination e
        simpa [h2] using this
      · intro e; simp [e]
    have heq := (equation_iff x y).mp h.1
    simp only [shortCurve] at heq
    by_cases hy0 : y = 0
    · have hy' := hy.mpr hy0
      rw [Point.add_self_of_Y_eq hy']
      have hns : 3 * x ^ 2 + a ≠ 0 := by
        have := ((nonsingular_iff' x y).mp h).2
        simp only [shortCurve, hy0] at this
        rcases this with h' | h'
        · intro e; apply h'; linear_combination (-1 : L) * e
        · simp at h'
      refine ⟨(3 * x ^ 2 + a) ^ 2, pow_ne_zero 2 hns, ?_⟩
      subst hy0
      ext i
      fin_cases i <;> simp [shortSigma]
      · linear_combination (8 * x) * heq
      · linear_combination (-4) * heq
      · ring
    · have hy' : y ≠ (shortCurve a b).toAffine.negY x y := fun e => hy0 (hy.mp e)
      refine ⟨4 * y ^ 2, mul_ne_zero (by
        have : (4 : L) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2) (pow_ne_zero 2 hy0), ?_⟩
      have hx := Point.xRep_add_self_of_Y_ne h hy'
      rw [Point.add_self_of_Y_ne hy'] at hx
      rw [Point.add_self_of_Y_ne hy', Point.sym2x_some_zero]
      have hx0 := congrFun hx 0
      simp only [Point.xRep_some] at hx0
      simp only [Matrix.cons_val_zero] at hx0
      rw [hx0]
      have hd : (4 * x ^ 3 + b₂ (shortCurve a b).toAffine * x ^ 2 +
          2 * b₄ (shortCurve a b).toAffine * x + b₆ (shortCurve a b).toAffine) = 4 * y ^ 2 := by
        simp only [shortCurve, b₂, b₄, b₆]; linear_combination (-4 : L) * heq
      have hy2 : 4 * y ^ 2 ≠ 0 := mul_ne_zero (by
        have : (4 : L) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2 h2) (pow_ne_zero 2 hy0)
      rw [hd, Point.sym2x_some_some]
      ext i
      fin_cases i <;> simp [shortSigma, shortCurve, b₄, b₆, b₈] <;> field_simp
      · have h4 : (4 : L) ≠ 0 := by
          have : (4 : L) = 2 * 2 := by norm_num
          rw [this]; exact mul_ne_zero h2 h2
        field_simp
        ring1
      · linear_combination (-4) * heq
      · ring1
end
theorem shortSigma_sym2x {L : Type*} [Field L] [DecidableEq L] (a b : L)
    [(shortCurve a b).IsElliptic] (P Q : (shortCurve a b).toAffine.Point) :
    ∃ c : L, c ≠ 0 ∧ shortSigma a b (P.sym2x Q) = c • (P + Q).sym2x (P - Q) := by
  have h2 := two_ne_zero_of_isElliptic a b
  have h2' : (2 : L) ≠ 0 := h2
  by_cases hP : P = 0
  · subst hP
    refine ⟨1, one_ne_zero, ?_⟩
    rw [sym2x_zero_left, zero_add, zero_sub, Point.sym2x_neg_right, one_smul]
  by_cases hQ : Q = 0
  · subst hQ
    refine ⟨1, one_ne_zero, ?_⟩
    rw [Point.sym2x_comm, sym2x_zero_left, add_zero, sub_zero, one_smul]
  rcases P with _ | ⟨x1, y1, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨x2, y2, h2q⟩
  · exact absurd rfl hQ
  by_cases hx : x1 = x2
  · rcases Point.X_eq_iff.mp hx with e | e
    · rw [← e]
      obtain ⟨c, hc, hc'⟩ := doubling_case a b (Point.some x1 y1 h1)
      refine ⟨c, hc, ?_⟩
      rw [sub_self, hc']
    · have e' : Point.some x2 y2 h2q = -Point.some x1 y1 h1 := by rw [e, neg_neg]
      rw [e']
      obtain ⟨c, hc, hc'⟩ := doubling_case a b (Point.some x1 y1 h1)
      refine ⟨c, hc, ?_⟩
      rw [Point.sym2x_neg_right, hc', add_neg_cancel, sub_neg_eq_add, Point.sym2x_comm]
  · have hd : x1 - x2 ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨(x1 - x2) ^ 2, pow_ne_zero 2 hd, ?_⟩
    have hn : Point.some x2 ((shortCurve a b).toAffine.negY x2 y2)
        ((nonsingular_neg _ _).mpr h2q) = -Point.some x2 y2 h2q := rfl
    rw [sub_eq_add_neg (Point.some x1 y1 h1), Point.neg_some h2q, Point.add_of_X_ne hx,
      Point.add_of_X_ne hx, Point.sym2x_some_some, Point.sym2x_some_some]
    have e1 := (equation_iff x1 y1).mp h1.1
    have e2 := (equation_iff x2 y2).mp h2q.1
    simp only [shortCurve] at e1 e2
    ext i
    fin_cases i <;> simp [shortSigma, shortCurve, addX, slope_of_X_ne hx, negY]
    · field_simp
      linear_combination (-(y1 ^ 2 - y2 ^ 2 + (x1 ^ 3 + a * x1 + b) - (x2 ^ 3 + a * x2 + b) -
          2 * ((x1 + x2) * (x1 - x2) ^ 2))) * e1 +
        ((y1 ^ 2 - y2 ^ 2 + (x1 ^ 3 + a * x1 + b) - (x2 ^ 3 + a * x2 + b)) +
          2 * ((x1 + x2) * (x1 - x2) ^ 2)) * e2
    · field_simp
      linear_combination (-2) * e1 + (-2) * e2
    · field_simp
      ring
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.SymHeight
section
section
namespace RamanujanPetersson.Hasse
open Polynomial
variable {F : Type*} [Field F]
def sym2 {R : Type*} [CommRing R] (u w : Fin 2 → R) : Fin 3 → R :=
  ![u 0 * w 0, u 0 * w 1 + u 1 * w 0, u 1 * w 1]
theorem sym2_smul_left {R : Type*} [CommRing R] (l : R) (u w : Fin 2 → R) :
    sym2 (l • u) w = l • sym2 u w := by
  ext i; fin_cases i <;> simp [sym2] <;> ring
theorem sym2_smul_right {R : Type*} [CommRing R] (l : R) (u w : Fin 2 → R) :
    sym2 u (l • w) = l • sym2 u w := by
  ext i; fin_cases i <;> simp [sym2] <;> ring
theorem sym2_ne_zero {K : Type*} [Field K] (u w : Fin 2 → K) (hu : u ≠ 0) (hw : w ≠ 0) :
    sym2 u w ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [sym2, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> grind
theorem isCoprime_of_primitive (x y : F[X]) (h : ∀ g : F[X], g ∣ x → g ∣ y → IsUnit g) :
    IsCoprime x y := by
  classical
  have hg := h _ (EuclideanDomain.gcd_dvd_left x y) (EuclideanDomain.gcd_dvd_right x y)
  obtain ⟨u, hu⟩ := hg
  refine ⟨EuclideanDomain.gcdA x y * ↑u⁻¹, EuclideanDomain.gcdB x y * ↑u⁻¹, ?_⟩
  have := EuclideanDomain.gcd_eq_gcd_ab x y
  calc EuclideanDomain.gcdA x y * ↑u⁻¹ * x + EuclideanDomain.gcdB x y * ↑u⁻¹ * y
      = (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) * ↑u⁻¹ := by ring
    _ = 1 := by rw [← this, ← hu]; simp
theorem sym2_primitive (a b : Fin 2 → F[X])
    (ha : ∀ g : F[X], (∀ i, g ∣ a i) → IsUnit g) (hb : ∀ g : F[X], (∀ i, g ∣ b i) → IsUnit g) :
    ∀ g : F[X], (∀ i, g ∣ sym2 a b i) → IsUnit g := by
  intro g hg
  by_contra hng
  obtain ⟨π, hπ, hπg⟩ : ∃ π : F[X], Prime π ∧ π ∣ g := by
    by_cases hg0 : g = 0
    · exact ⟨X, Polynomial.prime_X, hg0 ▸ dvd_zero _⟩
    · obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hng hg0
      exact ⟨π, hπ.prime, hπg⟩
  have e0 : π ∣ a 0 * b 0 := hπg.trans (hg 0)
  have e1 : π ∣ a 0 * b 1 + a 1 * b 0 := hπg.trans (hg 1)
  have e2 : π ∣ a 1 * b 1 := hπg.trans (hg 2)
  have hA : ¬ (π ∣ a 0 ∧ π ∣ a 1) := fun h =>
    hπ.not_isUnit (ha π fun i => by fin_cases i <;> simp [h.1, h.2])
  have hB : ¬ (π ∣ b 0 ∧ π ∣ b 1) := fun h =>
    hπ.not_isUnit (hb π fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases hπ.dvd_or_dvd e0 with h0 | h0 <;> rcases hπ.dvd_or_dvd e2 with h2 | h2
  · exact hA ⟨h0, h2⟩
  · have : π ∣ a 1 * b 0 := by
      have := (dvd_sub e1 (h0.mul_right (b 1)))
      simpa using this
    rcases hπ.dvd_or_dvd this with h3 | h3
    · exact hA ⟨h0, h3⟩
    · exact hB ⟨h3, h2⟩
  · have : π ∣ a 0 * b 1 := by
      have := (dvd_sub e1 (h2.mul_left (a 1) |> fun _ => (h0.mul_left (a 1))))
      simpa using this
    rcases hπ.dvd_or_dvd this with h3 | h3
    · exact hA ⟨h3, h2⟩
    · exact hB ⟨h0, h3⟩
  · exact hB ⟨h0, h2⟩
theorem natDegree_le_maxDeg {ι : Type*} [Fintype ι] (a : ι → F[X]) (i : ι) :
    (a i).natDegree ≤ maxDeg a := Finset.le_sup (f := fun i => (a i).natDegree) (Finset.mem_univ i)
theorem exists_lead (a : Fin 2 → F[X]) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ (a i).natDegree = maxDeg a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2))
    Finset.univ_nonempty (fun i => (a i).natDegree)
  by_cases h : a i = 0
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (funext hc)
    refine ⟨j, hj, le_antisymm (natDegree_le_maxDeg a j) ?_⟩
    have : maxDeg a = 0 := by simp only [maxDeg]; rw [hi, h]; simp
    omega
  · exact ⟨i, h, hi.symm⟩
theorem maxDeg_sym2 (a b : Fin 2 → F[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    maxDeg (sym2 a b) = maxDeg a + maxDeg b := by
  set m := maxDeg a
  set n := maxDeg b
  have ham : ∀ i, (a i).natDegree ≤ m := natDegree_le_maxDeg a
  have hbn : ∀ i, (b i).natDegree ≤ n := natDegree_le_maxDeg b
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    fin_cases k
    · simp only [sym2]
      exact (natDegree_mul_le).trans (add_le_add (ham 0) (hbn 0))
    · simp only [sym2]
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (add_le_add (ham 0) (hbn 1)))
        (natDegree_mul_le.trans (add_le_add (ham 1) (hbn 0))))
    · simp only [sym2]
      exact (natDegree_mul_le).trans (add_le_add (ham 1) (hbn 1))
  · obtain ⟨i, hai, hi⟩ := exists_lead a ha
    obtain ⟨j, hbj, hj⟩ := exists_lead b hb
    have hα : (fun i => (a i).coeff m) ≠ 0 := by
      intro h
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      have h' : (a i).coeff (a i).natDegree = 0 := by rw [hi]; exact this
      exact leadingCoeff_ne_zero.mpr hai h'
    have hβ : (fun i => (b i).coeff n) ≠ 0 := by
      intro h
      have := congrFun h j
      simp only [Pi.zero_apply] at this
      have h' : (b j).coeff (b j).natDegree = 0 := by rw [hj]; exact this
      exact leadingCoeff_ne_zero.mpr hbj h'
    have hne := sym2_ne_zero _ _ hα hβ
    obtain ⟨k, hk⟩ : ∃ k, sym2 (fun i => (a i).coeff m) (fun i => (b i).coeff n) k ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hcoeff : (sym2 a b k).coeff (m + n) =
        sym2 (fun i => (a i).coeff m) (fun i => (b i).coeff n) k := by
      fin_cases k
      · simp only [sym2]
        exact coeff_mul_add_eq_of_natDegree_le (ham 0) (hbn 0)
      · change (a 0 * b 1 + a 1 * b 0).coeff (m + n) =
          (a 0).coeff m * (b 1).coeff n + (a 1).coeff m * (b 0).coeff n
        rw [coeff_add, coeff_mul_add_eq_of_natDegree_le (ham 0) (hbn 1),
          coeff_mul_add_eq_of_natDegree_le (ham 1) (hbn 0)]
      · simp only [sym2]
        exact coeff_mul_add_eq_of_natDegree_le (ham 1) (hbn 1)
    rw [← hcoeff] at hk
    exact (le_natDegree_of_ne_zero hk).trans (natDegree_le_maxDeg _ k)
theorem projHeight_sym2 (u w : Fin 2 → RatFunc F) (hu : u ≠ 0) (hw : w ≠ 0) :
    projHeight (sym2 u w) = projHeight u + projHeight w := by
  obtain ⟨a, ⟨⟨l, hl, hua⟩, hpa⟩⟩ := exists_isProjRep u hu
  obtain ⟨b, ⟨⟨m, hm, hwb⟩, hpb⟩⟩ := exists_isProjRep w hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hu
    funext i
    simp [hua i]
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hw
    funext i
    simp [hwb i]
  have hcast : sym2 (fun i => algebraMap F[X] (RatFunc F) (a i))
      (fun i => algebraMap F[X] (RatFunc F) (b i)) =
      fun k => algebraMap F[X] (RatFunc F) (sym2 a b k) := by
    ext k; fin_cases k <;> simp [sym2]
  have hsym : sym2 u w = (l * m) • fun k => algebraMap F[X] (RatFunc F) (sym2 a b k) := by
    have hu' : u = l • fun i => algebraMap F[X] (RatFunc F) (a i) := funext hua
    have hw' : w = m • fun i => algebraMap F[X] (RatFunc F) (b i) := funext hwb
    rw [hu', hw', sym2_smul_left, sym2_smul_right, smul_smul, hcast]
  rw [projHeight_eq hu ⟨⟨l, hl, hua⟩, hpa⟩, projHeight_eq hw ⟨⟨m, hm, hwb⟩, hpb⟩,
    ← maxDeg_sym2 a b ha0 hb0]
  refine projHeight_eq (sym2_ne_zero u w hu hw) ⟨⟨l * m, mul_ne_zero hl hm, fun k => ?_⟩,
    sym2_primitive a b hpa hpb⟩
  rw [hsym]; rfl
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.Twist
section
section
namespace RamanujanPetersson.Hasse
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F]
noncomputable def dT (a b : F) : RatFunc F :=
  RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X + algebraMap F (RatFunc F) b
theorem dT_ne_zero (a b : F) : dT a b ≠ 0 := by
  have h : dT a b = algebraMap F[X] (RatFunc F) (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X +
      Polynomial.C b) := by
    simp [dT]
  rw [h]
  refine (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr ?_
  intro h0
  have := congrArg (fun p : F[X] => p.coeff 3) h0
  simp [Polynomial.coeff_X_pow] at this
noncomputable def twist (a b : F) : WeierstrassCurve (RatFunc F) :=
  shortCurve (algebraMap F (RatFunc F) a * dT a b ^ 2) (algebraMap F (RatFunc F) b * dT a b ^ 3)
theorem twist_isElliptic (a b : F) (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    (twist a b).IsElliptic := by
  have h2' : (2 : RatFunc F) ≠ 0 := by
    intro h
    exact h2 ((map_eq_zero_iff _ (algebraMap F (RatFunc F)).injective).mp
      (by rw [map_ofNat]; exact h))
  have hd := dT_ne_zero a b
  have hΔ' : algebraMap F (RatFunc F) (4 * a ^ 3 + 27 * b ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr hΔ
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  have : (twist a b).Δ = -16 * dT a b ^ 6 * algebraMap F (RatFunc F) (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [twist, shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [this]
  have h16 : (-16 : RatFunc F) ≠ 0 := by
    have : (16 : RatFunc F) = 2 ^ 4 := by norm_num
    simpa [this] using h2'
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero _ hd)) hΔ'
section
variable [Fintype F] (a b : F)
omit [Fintype F] in
theorem equation_P0 :
    (twist a b).toAffine.Equation (dT a b * RatFunc.X) (dT a b ^ 2) := by
  rw [equation_iff]
  have hd : dT a b = RatFunc.X ^ 3 + algebraMap F (RatFunc F) a * RatFunc.X +
    algebraMap F (RatFunc F) b := rfl
  simp only [twist, shortCurve]
  linear_combination (dT a b) ^ 3 * hd
theorem dT_pow_card : dT a b ^ Fintype.card F = RatFunc.X ^ (3 * Fintype.card F) +
    algebraMap F (RatFunc F) a * RatFunc.X ^ Fintype.card F + algebraMap F (RatFunc F) b := by
  obtain ⟨n, hpn, hcard⟩ := FiniteField.card F (ringChar F)
  have : CharP (RatFunc F) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective _
  have : Fact (ringChar F).Prime := ⟨hpn⟩
  have hfrob : ∀ x y : RatFunc F,
      (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    intro x y
    rw [hcard]
    exact add_pow_char_pow x y (ringChar F) (n : ℕ)
  have hpow : ∀ c : F,
      (algebraMap F (RatFunc F) c) ^ Fintype.card F = algebraMap F (RatFunc F) c := by
    intro c
    rw [← map_pow, FiniteField.pow_card]
  unfold dT
  rw [hfrob, hfrob, mul_pow, hpow, hpow, pow_mul]
theorem equation_Psi (hq : Odd (Fintype.card F)) :
    (twist a b).toAffine.Equation (dT a b * RatFunc.X ^ Fintype.card F)
      (dT a b ^ ((Fintype.card F + 3) / 2)) := by
  rw [equation_iff]
  have hd := dT_pow_card a b
  obtain ⟨k, hk⟩ := hq
  have hk2 : (Fintype.card F + 3) / 2 = k + 2 := by omega
  rw [hk2]
  simp only [twist, shortCurve]
  have e : dT a b ^ (Fintype.card F + 3) = dT a b ^ 3 * dT a b ^ Fintype.card F := by
    rw [pow_add, mul_comm]
  have e2 : (dT a b ^ (k + 2)) ^ 2 = dT a b ^ (Fintype.card F + 3) := by
    rw [← pow_mul]; congr 1; omega
  rw [e2, e, hd]
  ring
variable [(twist a b).IsElliptic]
noncomputable def P0 : (twist a b).toAffine.Point :=
  .some _ _ ((equation_iff_nonsingular).mp (equation_P0 a b))
noncomputable def Psi (hq : Odd (Fintype.card F)) : (twist a b).toAffine.Point :=
  .some _ _ ((equation_iff_nonsingular).mp (equation_Psi a b hq))
end
variable (a b : F)
noncomputable def xrepD (A : (twist a b).toAffine.Point) : Fin 2 → RatFunc F :=
  ![A.xRep 0, A.xRep 1 * dT a b]
noncomputable def ht (A : (twist a b).toAffine.Point) : ℕ := projHeight (xrepD a b A)
theorem xrepD_ne_zero (A : (twist a b).toAffine.Point) : xrepD a b A ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  cases A with
  | zero => simp [← WeierstrassCurve.Affine.Point.zero_def, xrepD] at h0
  | some x y hxy => simp [xrepD, dT_ne_zero] at h1
theorem projHeight_X_pow_one (n : ℕ) :
    projHeight (![(RatFunc.X : RatFunc F) ^ n, 1]) = n := by
  have hv : (![(RatFunc.X : RatFunc F) ^ n, 1]) ≠ 0 := fun h => by
    have := congrFun h 1; simp at this
  have hrep : IsProjRep (![(RatFunc.X : RatFunc F) ^ n, 1]) ![(Polynomial.X : F[X]) ^ n, 1] :=
    ⟨⟨1, one_ne_zero, fun i => by fin_cases i <;> simp⟩, fun g hg => by
      have := hg 1
      simpa using isUnit_of_dvd_one this⟩
  rw [projHeight_eq hv hrep]
  simp [maxDeg, Fin.univ_succ]
theorem ht_zero : ht a b (0 : (twist a b).toAffine.Point) = 0 := by
  have hv : (![1, 0] : Fin 2 → RatFunc F) ≠ 0 := fun h => by
    have := congrFun h 0; simp at this
  have hrep : IsProjRep (![1, 0] : Fin 2 → RatFunc F) ![(1 : F[X]), 0] :=
    ⟨⟨1, one_ne_zero, fun i => by fin_cases i <;> simp⟩, fun g hg => by
      simpa using isUnit_of_dvd_one (hg 0)⟩
  have : projHeight (![1, 0] : Fin 2 → RatFunc F) = 0 := by
    rw [projHeight_eq hv hrep]; simp [maxDeg, Fin.univ_succ]
  simp only [ht, xrepD, Point.xRep_zero]
  simpa using this
theorem ht_neg (A : (twist a b).toAffine.Point) : ht a b (-A) = ht a b A := by
  simp [ht, xrepD, Point.xRep_neg]
variable [(twist a b).IsElliptic] [Fintype F]
omit [Fintype F] in
theorem ht_P0 : ht a b (P0 a b) = 1 := by
  have h := projHeight_smul (dT a b) (dT_ne_zero a b) ![(RatFunc.X : RatFunc F) ^ 1, 1]
  rw [projHeight_X_pow_one] at h
  rw [← h]
  unfold ht
  congr 1
  ext i
  fin_cases i <;> simp [xrepD, P0, Point.xRep_some, mul_comm]
theorem ht_Psi (hq : Odd (Fintype.card F)) : ht a b (Psi a b hq) = Fintype.card F := by
  have h := projHeight_smul (dT a b) (dT_ne_zero a b)
    ![(RatFunc.X : RatFunc F) ^ Fintype.card F, 1]
  rw [projHeight_X_pow_one] at h
  rw [← h]
  unfold ht
  congr 1
  ext i
  fin_cases i <;> simp [xrepD, Psi, Point.xRep_some, mul_comm]
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.Parallelogram
section
section
namespace RamanujanPetersson.Hasse
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] (a b : F)
theorem sym2_xrepD_eq (A B : (twist a b).toAffine.Point) :
    sym2 (xrepD a b A) (xrepD a b B) =
      ![(A.sym2x B) 0, dT a b * (A.sym2x B) 1, dT a b ^ 2 * (A.sym2x B) 2] := by
  ext i
  fin_cases i <;> simp [sym2, xrepD, Point.sym2x] <;> ring
theorem shortSigma_theta (v : Fin 3 → RatFunc F) :
    shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
        ![v 0, dT a b * v 1, dT a b ^ 2 * v 2] =
      ![(shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 0,
        dT a b * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 1,
        dT a b ^ 2 * (shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
          (algebraMap F (RatFunc F) b * dT a b ^ 3) v) 2] := by
  ext i
  fin_cases i <;> simp [shortSigma] <;> ring
variable [DecidableEq (RatFunc F)] [(twist a b).IsElliptic]
theorem ht_add_add_sub (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (A B : (twist a b).toAffine.Point) :
    ht a b (A + B) + ht a b (A - B) = 2 * ht a b A + 2 * ht a b B := by
  have hu : ∀ P : (twist a b).toAffine.Point, xrepD a b P ≠ 0 := xrepD_ne_zero a b
  have hS : sym2 (xrepD a b A) (xrepD a b B) ≠ 0 := sym2_ne_zero _ _ (hu A) (hu B)
  have : (shortCurve (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3)).IsElliptic := inferInstanceAs (twist a b).IsElliptic
  obtain ⟨c, hc, hcσ⟩ := shortSigma_sym2x (algebraMap F (RatFunc F) a * dT a b ^ 2)
    (algebraMap F (RatFunc F) b * dT a b ^ 3) A B
  have hcσ' : shortSigma (algebraMap F (RatFunc F) a * dT a b ^ 2)
      (algebraMap F (RatFunc F) b * dT a b ^ 3) (Point.sym2x A B) =
      c • Point.sym2x (A + B) (A - B) := hcσ
  have e : shortSigma (algebraMap F (RatFunc F) a) (algebraMap F (RatFunc F) b)
      (sym2 (xrepD a b A) (xrepD a b B)) = c • sym2 (xrepD a b (A + B)) (xrepD a b (A - B)) := by
    rw [sym2_xrepD_eq, shortSigma_theta, hcσ', sym2_xrepD_eq]
    ext i
    fin_cases i <;> simp <;> ring
  have h1 := projHeight_shortSigma a b h2 hΔ _ hS
  rw [e, projHeight_smul c hc, projHeight_sym2 _ _ (hu _) (hu _),
    projHeight_sym2 _ _ (hu _) (hu _)] at h1
  simp only [ht]
  omega
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.QuadForm
section
section
namespace RamanujanPetersson.Hasse
theorem eq_zero_of_second_diff (f : ℤ → ℤ) (h : ∀ n, f (n + 1) + f (n - 1) = 2 * f n)
    (h0 : f 0 = 0) (h1 : f 1 = 0) : ∀ n, f n = 0 := by
  have key : ∀ n : ℤ, f n = 0 ∧ f (n + 1) = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have := h (i + 1)
      simp only [add_sub_cancel_right] at this
      linarith [ih.1, ih.2]
    | pred i ih =>
      have := h (-(i:ℤ))
      refine ⟨?_, by simpa using ih.1⟩
      have e : -(i:ℤ) - 1 + 1 = -i := by ring
      rw [e] at *
      linarith [ih.1, ih.2]
  exact fun n => (key n).1
theorem closed_form (q N : ℤ) (d : ℤ → ℤ → ℤ)
    (hn : ∀ m n, d m (n + 1) + d m (n - 1) = 2 * d m n + 2)
    (hm : ∀ m n, d (m + 1) n + d (m - 1) n = 2 * d m n + 2 * q)
    (h00 : d 0 0 = 0) (h10 : d 1 0 = q) (h01 : d 0 1 = 1) (h11 : d 1 1 = N) :
    ∀ m n, d m n = q * m ^ 2 - (q + 1 - N) * m * n + n ^ 2 := by
  set g : ℤ → ℤ → ℤ := fun m n => d m n - (q * m ^ 2 - (q + 1 - N) * m * n + n ^ 2) with hg
  have gn : ∀ m n, g m (n + 1) + g m (n - 1) = 2 * g m n := by
    intro m n; have := hn m n; simp only [hg]; linarith
  have gm : ∀ m n, g (m + 1) n + g (m - 1) n = 2 * g m n := by
    intro m n; have := hm m n; simp only [hg]; linarith
  have g00 : g 0 0 = 0 := by simp [hg, h00]
  have g01 : g 0 1 = 0 := by simp [hg, h01]
  have g10 : g 1 0 = 0 := by simp [hg, h10]
  have g11 : g 1 1 = 0 := by simp [hg, h11]; ring
  intro m n
  have a0 := eq_zero_of_second_diff (g 0) (gn 0) g00 g01
  have a1 := eq_zero_of_second_diff (g 1) (gn 1) g10 g11
  have := eq_zero_of_second_diff (fun m => g m n) (fun m => gm m n) (a0 n) (a1 n)
  have := this m
  simp only [hg] at this
  linarith
theorem sq_le_of_forall_nonneg (q a : ℤ) (hq : 0 < q)
    (h : ∀ m n : ℤ, 0 ≤ q * m ^ 2 - a * m * n + n ^ 2) : a ^ 2 ≤ 4 * q := by
  have := h a (2 * q)
  have h2 : 0 ≤ q * (4 * q - a ^ 2) := by nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hq (sub_pos.2 hc)]
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.Sequence
section
section
namespace RamanujanPetersson.Hasse
open WeierstrassCurve WeierstrassCurve.Affine
variable {F : Type*} [Field F] [Fintype F] [DecidableEq (RatFunc F)] (a b : F)
  [(twist a b).IsElliptic]
theorem sq_le_of_ht_Psi_sub (h2 : (2 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (hq : Odd (Fintype.card F)) (N : ℕ) (hN : ht a b (Psi a b hq - P0 a b) = N) :
    ((Fintype.card F : ℤ) + 1 - N) ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  set q : ℤ := (Fintype.card F : ℤ) with hqdef
  have hqpos : 0 < q := by
    have : 0 < Fintype.card F := Fintype.card_pos
    simp only [hqdef]; exact_mod_cast this
  let d : ℤ → ℤ → ℤ := fun m n => (ht a b (m • Psi a b hq - n • P0 a b) : ℤ)
  have hP0 : (ht a b (P0 a b) : ℤ) = 1 := by rw [ht_P0]; simp
  have hPsi : (ht a b (Psi a b hq) : ℤ) = q := by rw [ht_Psi]
  have pl : ∀ A B : (twist a b).toAffine.Point, (ht a b (A + B) : ℤ) + ht a b (A - B)
      = 2 * ht a b A + 2 * ht a b B := fun A B => by exact_mod_cast ht_add_add_sub a b h2 hΔ A B
  have hn : ∀ m n, d m (n + 1) + d m (n - 1) = 2 * d m n + 2 := by
    intro m n
    have := pl (m • Psi a b hq - n • P0 a b) (P0 a b)
    have e1 : m • Psi a b hq - n • P0 a b + P0 a b = m • Psi a b hq - (n - 1) • P0 a b := by
      rw [sub_smul, one_smul]; abel
    have e2 : m • Psi a b hq - n • P0 a b - P0 a b = m • Psi a b hq - (n + 1) • P0 a b := by
      rw [add_one_zsmul]; abel
    rw [e1, e2, hP0] at this
    simp only [d]; linarith
  have hm : ∀ m n, d (m + 1) n + d (m - 1) n = 2 * d m n + 2 * q := by
    intro m n
    have := pl (m • Psi a b hq - n • P0 a b) (Psi a b hq)
    have e1 : m • Psi a b hq - n • P0 a b + Psi a b hq = (m + 1) • Psi a b hq - n • P0 a b := by
      rw [add_one_zsmul]; abel
    have e2 : m • Psi a b hq - n • P0 a b - Psi a b hq = (m - 1) • Psi a b hq - n • P0 a b := by
      rw [sub_smul, one_smul]; abel
    rw [e1, e2, hPsi] at this
    simp only [d]; linarith
  have h00 : d 0 0 = 0 := by simp [d, ht_zero]
  have h10 : d 1 0 = q := by simpa [d] using hPsi
  have h01 : d 0 1 = 1 := by simp [d, ht_neg, hP0]
  have h11 : d 1 1 = N := by simp [d, hN]
  have cf := closed_form q N d hn hm h00 h10 h01 h11
  refine sq_le_of_forall_nonneg q (q + 1 - N) hqpos fun m n => ?_
  rw [← cf]; exact Int.natCast_nonneg _
end RamanujanPetersson.Hasse
end
end

-- RamanujanPetersson.EllipticCurve.Hasse.PolyPair
section
section
namespace RamanujanPetersson.Hasse
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]
theorem projHeight_pair (N D : F[X]) (h : ¬(N = 0 ∧ D = 0)) :
    projHeight ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D] =
      max N.natDegree D.natDegree - (EuclideanDomain.gcd N D).natDegree := by
  set g := EuclideanDomain.gcd N D with hgdef
  have hg0 : g ≠ 0 := fun h0 => h (EuclideanDomain.gcd_eq_zero_iff.mp h0)
  obtain ⟨N', hN'⟩ := EuclideanDomain.gcd_dvd_left N D
  obtain ⟨D', hD'⟩ := EuclideanDomain.gcd_dvd_right N D
  rw [← hgdef] at hN' hD'
  have hbez : g = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D :=
    EuclideanDomain.gcd_eq_gcd_ab N D
  have hcop : IsCoprime N' D' := by
    refine ⟨EuclideanDomain.gcdA N D, EuclideanDomain.gcdB N D, ?_⟩
    apply mul_left_cancel₀ hg0
    calc g * (EuclideanDomain.gcdA N D * N' + EuclideanDomain.gcdB N D * D')
        = N * EuclideanDomain.gcdA N D + D * EuclideanDomain.gcdB N D := by
          rw [hN', hD']; ring
      _ = g * 1 := by rw [← hbez, mul_one]
  have hv : ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D] ≠ 0 := by
    intro h0
    apply h
    have h1 := congrFun h0 0
    have h2 := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h1 h2
    exact ⟨(map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp h1,
      (map_eq_zero_iff _ (RatFunc.algebraMap_injective F)).mp h2⟩
  have hrep : IsProjRep ![algebraMap F[X] (RatFunc F) N, algebraMap F[X] (RatFunc F) D]
      ![N', D'] := by
    refine ⟨⟨algebraMap F[X] (RatFunc F) g, RatFunc.algebraMap_ne_zero hg0, fun i => ?_⟩,
      fun x hx => hcop.isUnit_of_dvd' (hx 0) (hx 1)⟩
    fin_cases i
    · simp [hN']
    · simp [hD']
  rw [projHeight_eq hv hrep]
  have hN'D' : ¬(N' = 0 ∧ D' = 0) := by
    rintro ⟨h1, h2⟩
    apply h
    rw [hN', hD', h1, h2]; simp
  have hdeg : ∀ x : F[X], x ≠ 0 → (g * x).natDegree = g.natDegree + x.natDegree :=
    fun x hx => Polynomial.natDegree_mul hg0 hx
  have hmax : maxDeg ![N', D'] = max N'.natDegree D'.natDegree := by
    simp [maxDeg, Fin.univ_succ]
  rw [hmax, hN', hD']
  by_cases h1 : N' = 0
  · have h2 : D' ≠ 0 := fun h2 => hN'D' ⟨h1, h2⟩
    simp [h1, hdeg D' h2]
  · by_cases h2 : D' = 0
    · simp [h2, hdeg N' h1]
    · rw [hdeg N' h1, hdeg D' h2]
      omega
end RamanujanPetersson.Hasse
end
end
