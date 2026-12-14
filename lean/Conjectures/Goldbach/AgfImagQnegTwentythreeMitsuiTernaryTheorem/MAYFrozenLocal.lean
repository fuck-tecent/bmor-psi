import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYEisensteinField
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYLocalDensity

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardLocalNorm

open Polynomial

theorem norm_ne_zero_iff_unit {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] (x : A) : Algebra.norm K x ≠ 0 ↔ IsUnit x := by
  constructor
  · intro h
    have hdet : IsUnit ((Algebra.lmul K A x).det) := isUnit_iff_ne_zero.mpr h
    have hu := (LinearMap.isUnit_iff_isUnit_det (Algebra.lmul K A x)).mpr hdet
    have hi := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp hu)
    have hs : Function.Surjective (Algebra.lmul K A x) := LinearMap.injective_iff_surjective.mp hi
    obtain ⟨y, hy⟩ := hs 1
    exact isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  · exact fun h => isUnit_iff_ne_zero.mp (h.map (Algebra.norm K))

theorem mk_unit_iff_coprime {K : Type*} [Field K] (f g : K[X]) :
    IsUnit (AdjoinRoot.mk f g) ↔ IsCoprime f g := by
  constructor
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective (g := f) y
    have hz : AdjoinRoot.mk f (1 - g * v) = 0 := by simp [map_sub, map_mul, hy]
    obtain ⟨u, h⟩ := AdjoinRoot.mk_eq_zero.mp hz
    refine ⟨u, v, ?_⟩
    linear_combination -h
  · rintro ⟨u, v, huv⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨AdjoinRoot.mk f v, ?_⟩
    have h := congrArg (AdjoinRoot.mk f) huv
    simpa [map_add, map_mul, mul_comm] using h

theorem norm_mk_zero_iff {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) (g : K[X]) :
    Algebra.norm K (AdjoinRoot.mk f g) = 0 ↔ ¬ IsCoprime f g := by
  let : FiniteDimensional K (AdjoinRoot f) := hf.finite_adjoinRoot
  have h := (norm_ne_zero_iff_unit (K := K) (AdjoinRoot.mk f g)).trans (mk_unit_iff_coprime f g)
  simpa only [not_not] using not_congr h

theorem not_coprime_iff_common_irreducible {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    (g : K[X]) : ¬ IsCoprime f g ↔ ∃ h : K[X], Irreducible h ∧ h ∣ f ∧ h ∣ g := by
  classical
  constructor
  · intro h
    have hnf : ¬ IsUnit (EuclideanDomain.gcd f g) := fun hu => h (EuclideanDomain.gcd_isUnit_iff.mp hu)
    have hne : EuclideanDomain.gcd f g ≠ 0 := by
      intro he
      have hdiv := EuclideanDomain.gcd_dvd_left f g
      rw [he] at hdiv
      exact hf (zero_dvd_iff.mp hdiv)
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hnf hne
    exact ⟨p, hp, hpg.trans (EuclideanDomain.gcd_dvd_left ..), hpg.trans (EuclideanDomain.gcd_dvd_right ..)⟩
  · rintro ⟨p, hpi, hpf, hpg⟩ ⟨u, v, huv⟩
    apply hpi.not_isUnit
    apply isUnit_iff_dvd_one.mpr
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hpf _) (dvd_mul_of_dvd_right hpg _)

theorem norm_mk_zero_iff_irreducible {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) (g : K[X]) :
    Algebra.norm K (AdjoinRoot.mk f g) = 0 ↔ ∃ h : K[X], Irreducible h ∧ h ∣ f ∧ h ∣ g :=
  (norm_mk_zero_iff hf g).trans (not_coprime_iff_common_irreducible hf.ne_zero g)

end MaynardLocalNorm

namespace MaynardFrozenLocal

open Finset Polynomial MaynardLocalFactors
open scoped Classical

def pad {R : Type*} [Zero R] {m : ℕ} (a : Fin m → R) (i : ℕ) : R :=
  if h : i < m then a ⟨i,h⟩ else 0

noncomputable def form {R : Type*} [CommRing R] (n : ℕ) (θ : R) {m : ℕ} (a : Fin m → R) : R :=
  (Matrix.of fun r s : Fin n =>
    if s.val ≤ r.val then pad a (r.val-s.val) else θ*pad a (n+r.val-s.val)).det

noncomputable def gridForm (n m θ N : ℕ) (a : Fin m → Fin N) : ℤ :=
  form n (θ : ℤ) (fun i => (((a i).val+1 : ℕ) : ℤ))

theorem padded_polynomial {K : Type*} [Field K] {m n : ℕ} (hm : m ≤ n) (a : Fin m → K) :
    (∑ i : Fin n, C (pad a i.val) * X^i.val) = coeffPoly a := by
  let v := fun i : ℕ => C (pad a i) * X^i
  calc
    _ = ∑ i ∈ range n, v i := Fin.sum_univ_eq_sum_range v n
    _ = ∑ i ∈ range m, v i := by
      symm
      apply sum_subset (range_mono hm)
      intro i _ hi
      have hi' : ¬ i < m := by simpa only [mem_range] using hi
      simp [v,pad,hi']
    _ = ∑ i : Fin m, v i.val := (Fin.sum_univ_eq_sum_range v m).symm
    _ = _ := by rw [coeffPoly_eq_sum]; apply sum_congr rfl; intro i _; simp [v,pad,i.isLt]

theorem form_eq_zero_iff {K : Type*} [Field K] {m n : ℕ} (hn : 0 < n) (hm : m ≤ n)
    (θ : K) (a : Fin m → K) :
    form n θ a = 0 ↔ ∃ h : K[X], Irreducible h ∧ h ∣ MaynardPureNorm.purePolynomial n θ ∧ h ∣ coeffPoly a := by
  unfold form
  rw [MaynardPureNorm.det_eq_norm hn θ (pad a), MaynardPureNorm.element_eq_polynomial,
    padded_polynomial hm]
  exact MaynardLocalNorm.norm_mk_zero_iff_irreducible (monic_X_pow_sub_C θ hn.ne') _

theorem mapped_form {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    {m n : ℕ} (θ : R) (a : Fin m → R) : φ (form n θ a) = form n (φ θ) (fun i => φ (a i)) := by
  unfold form
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext r s
  change φ (if _ then _ else _) = if _ then _ else _
  split_ifs <;> simp [pad, apply_dite φ, map_mul]

noncomputable def badGrid (n m θ p : ℕ) : Finset (Fin m → Fin p) :=
  univ.filter (fun a => (p : ℤ) ∣ gridForm n m θ p a)

private noncomputable def residueEquiv (m p : ℕ) [NeZero p] : (Fin m → Fin p) ≃ (Fin m → ZMod p) :=
  Equiv.piCongrRight (fun _ => (ZMod.finEquiv p).toEquiv.trans (Equiv.addRight 1))

private theorem finEquiv_value (p : ℕ) [NeZero p] (x : Fin p) :
    ZMod.finEquiv p x = (x.val : ZMod p) := by
  cases p with
  | zero => exact Fin.elim0 x
  | succ p =>
    apply ZMod.val_injective (p + 1)
    change x.val = (x.val : ZMod (p + 1)).val
    exact (ZMod.val_natCast_of_lt x.isLt).symm

theorem grid_bad_count (p : ℕ) [Fact p.Prime] {n m θ : ℕ} (hn : 0<n) (hm : m≤n) :
    (badGrid n m θ p).card = (MaynardLocalDensity.badVectors m (MaynardPureNorm.purePolynomial n (θ : ZMod p))).card := by
  classical
  let e := residueEquiv m p
  apply Finset.card_equiv e
  intro a
  have hc (i : Fin m) : (e a) i = ((((a i).val+1 : ℕ) : ℤ) : ZMod p) := by
    simp [e,residueEquiv,Equiv.addRight,finEquiv_value]
  have hval : ((gridForm n m θ p a : ℤ) : ZMod p) = form n (θ : ZMod p) (e a) := by
    unfold gridForm
    change (Int.castRingHom (ZMod p)) (form _ _ _) = _
    rw [mapped_form]
    congr 1
    · simp
    · funext i; simpa using (hc i).symm
  simp only [badGrid, MaynardLocalDensity.badVectors, mem_filter, mem_univ, true_and]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hval]
  exact form_eq_zero_iff hn hm _ _

end MaynardFrozenLocal
