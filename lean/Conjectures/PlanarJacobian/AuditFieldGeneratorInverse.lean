import Mathlib
import Conjectures.PlanarJacobian.DegreeLoweringShear
import Conjectures.PlanarJacobian.QuadraticComponent
import Conjectures.PlanarJacobian.AuditGeneratorOnePole
import Conjectures.PlanarJacobian.AuditGeneratorSplitDenominator
import Conjectures.PlanarJacobian.AuditLaurentTwoPoles

/- Field generators, following Kiselev, https://doi.org/10.5281/zenodo.24946576.
The one and two pole inputs are due to studyingfather (7ac2df3d5, 7db259195).
The splitting step uses our proof f1e88413a. We keep P and the field
generator fixed during the induction, choosing a new parameter for the
pole classification at each stage. -/

-- Three-pole step from our single-file proof 59e4e3208.


/- Independent proof of the three-pole degree constraint, following
Daniil Kiselev, https://doi.org/10.5281/zenodo.24946576, Section 8.
We use an integral grid for the actual Taylor expansions, with no choice
of fractional powers. Coefficient homomorphisms, shifts and the
Hamiltonian identity give a discrete comparison of the slopes.
Parts of the formal Laurent series calculus and pole construction
are reused from our earlier proof of AuditGeneratorSplitDenominator,
upstream f1e88413a. -/

noncomputable section
namespace FibreChart
open HahnSeries

abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev S (k : Type*) [Field k] := LaurentSeries (Polynomial k)

variable {k : Type*} [Field k]

def Ds : LaurentSeries (Polynomial k) →+ LaurentSeries (Polynomial k) where
  toFun p := ⟨fun n => n • p.coeff n, p.isPWO_support.mono <| by
    intro n hn h
    change p.coeff n = 0 at h
    exact hn (by simp [h])⟩
  map_zero' := by
    apply HahnSeries.ext
    funext n
    exact smul_zero _
  map_add' x y := by
    apply HahnSeries.ext
    funext n
    exact smul_add _ _ _

def Dz : LaurentSeries (Polynomial k) →+ LaurentSeries (Polynomial k) where
  toFun p := HahnSeries.map p (Polynomial.derivative.toAddMonoidHom : Polynomial k →+ Polynomial k)
  map_zero' := by
    apply HahnSeries.ext
    funext n
    exact map_zero (Polynomial.derivative (R := k))
  map_add' x y := by
    apply HahnSeries.ext
    funext n
    exact map_add (Polynomial.derivative (R := k)) _ _

theorem coeff_Ds (p : LaurentSeries (Polynomial k)) (n : ℤ) :
    (Ds p).coeff n = n • p.coeff n := rfl

theorem coeff_Dz (p : LaurentSeries (Polynomial k)) (n : ℤ) :
    (Dz p).coeff n = Polynomial.derivative (p.coeff n) := rfl

theorem Ds_support (p : LaurentSeries (Polynomial k)) :
    (Ds p).support ⊆ p.support := by
  intro i hi
  rw [mem_support, coeff_Ds] at hi
  exact fun h => hi (by rw [h, smul_zero])

theorem Dz_support (p : LaurentSeries (Polynomial k)) :
    (Dz p).support ⊆ p.support := by
  intro i hi
  rw [mem_support, coeff_Dz] at hi
  exact fun h => hi (by rw [h, map_zero])

theorem Ds_single (d : ℤ) (c : Polynomial k) :
    Ds (HahnSeries.single d c) = HahnSeries.single d (d • c) := by
  apply HahnSeries.ext
  funext n
  by_cases hn : n = d
  · subst n; simp [coeff_Ds]
  · simp [coeff_Ds,hn]

theorem Dz_single (d : ℤ) (c : Polynomial k) :
    Dz (HahnSeries.single d c) = HahnSeries.single d (Polynomial.derivative c) := by
  apply HahnSeries.ext
  funext n
  by_cases hn : n = d
  · subst n; simp [coeff_Dz]
  · simp [coeff_Dz,hn]

theorem Ds_mul (x y : LaurentSeries (Polynomial k)) :
    Ds (x*y) = Ds x * y + x * Ds y := by
  apply HahnSeries.ext
  funext n
  rw [coeff_Ds, HahnSeries.coeff_mul, HahnSeries.coeff_add,
    coeff_mul_left' x.isPWO_support (Ds_support x),
    coeff_mul_right' y.isPWO_support (Ds_support y), Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have he := (Finset.mem_antidiagonal.mp hij).2.2
  rw [coeff_Ds, coeff_Ds, ← he, add_smul, smul_mul_assoc, mul_smul_comm]

theorem Dz_mul (x y : LaurentSeries (Polynomial k)) :
    Dz (x*y) = Dz x * y + x * Dz y := by
  apply HahnSeries.ext
  funext n
  rw [coeff_Dz, HahnSeries.coeff_mul, HahnSeries.coeff_add,
    coeff_mul_left' x.isPWO_support (Dz_support x),
    coeff_mul_right' y.isPWO_support (Dz_support y), map_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => Polynomial.derivative_mul)


def jac (P Q : A k) :=
  MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
  MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q

theorem alg_eq (c : k) :
    algebraMap k (S k) c = HahnSeries.single 0 (Polynomial.C c) := by
  exact (HahnSeries.algebraMap_apply' ℤ (R := Polynomial k) c).trans (by
    rw [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply])

theorem chain (d : S k →+ S k)
    (h0 : ∀ c : k, d (algebraMap k (S k) c) = 0)
    (hm : ∀ x y : S k, d (x*y) = d x * y + x * d y)
    (x y : S k) (P : A k) :
    d (MvPolynomial.aeval ![x,y] P) =
      MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv 0 P) * d x +
      MvPolynomial.aeval ![x,y] (MvPolynomial.pderiv 1 P) * d y := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [h0]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, hm, hp, MvPolynomial.aeval_X]
    fin_cases i <;> simp <;> ring

theorem jac_chain (x y : S k) (P Q : A k) :
    Ds (MvPolynomial.aeval ![x,y] P) * Dz (MvPolynomial.aeval ![x,y] Q) -
      Dz (MvPolynomial.aeval ![x,y] P) * Ds (MvPolynomial.aeval ![x,y] Q) =
      MvPolynomial.aeval ![x,y] (jac P Q) * (Ds x * Dz y - Dz x * Ds y) := by
  have hs (c : k) : Ds (algebraMap k (S k) c) = 0 := by simp [alg_eq,Ds_single]
  have hz (c : k) : Dz (algebraMap k (S k) c) = 0 := by simp [alg_eq,Dz_single]
  rw [chain Ds hs Ds_mul, chain Dz hz Dz_mul, chain Dz hz Dz_mul, chain Ds hs Ds_mul]
  simp only [jac, map_sub, map_mul]
  ring

theorem lead (u v f g : S k) (hu : u.support ⊆ f.support)
    (hv : v.support ⊆ g.support) :
    (u*v).coeff (f.order + g.order) = u.coeff f.order * v.coeff g.order := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (f.order,g.order) ?_ ?_
  · rintro ⟨i,j⟩ h hn
    obtain ⟨hi,hj,he⟩ := Finset.mem_antidiagonal.mp h
    have h1 : f.order ≤ i := order_le_of_coeff_ne_zero (hu hi)
    have h2 : g.order ≤ j := order_le_of_coeff_ne_zero (hv hj)
    change i + j = f.order + g.order at he
    exact False.elim (hn (Prod.ext (by exact show i = f.order by omega)
      (by exact show j = g.order by omega)))
  · intro h
    by_contra hn
    exact h (Finset.mem_antidiagonal.mpr ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, rfl⟩)


end FibreChart
end

noncomputable section
namespace FibreChart
open MvPolynomial

abbrev L (k : Type*) [Field k] := FractionRing (A k)
abbrev emb (k : Type*) [Field k] := algebraMap (A k) (L k)
abbrev base {k : Type*} [Field k] (P : A k) :=
  IntermediateField.adjoin k ({emb k P} : Set (L k))

variable {k : Type*} [Field k]

-- A generating pair already has the full transcendence degree, so it
-- is algebraically independent before one uses the Jacobian hypothesis.
theorem generate (P Q : A k) (_hj : IsUnit (jac P Q)) (t : L k)
    (h : IntermediateField.adjoin k ({emb k P, t} : Set (L k)) = ⊤) :
    Transcendental k (emb k P) ∧ Transcendental (base P) t ∧
    IntermediateField.adjoin (base P) ({t} : Set (L k)) = ⊤ := by
  let x : Fin 2 → L k := ![emb k P,t]
  have hr : Set.range x = {emb k P,t} := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [x]
    · rintro (rfl|hy)
      · exact ⟨0,rfl⟩
      exact ⟨1,hy.symm⟩
  have : Algebra.IsAlgebraic (A k) (L k) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (A k))
  have hv : IsTranscendenceBasis k (algebraMap (A k) (L k) ∘ MvPolynomial.X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin 2) k).algebraMap_comp
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) (L k) := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    rw [hr, h]
    exact ⟨fun z => isAlgebraic_algebraMap (⟨z, by simp⟩ : (⊤ : IntermediateField k (L k)))⟩
  have hx : IsTranscendenceBasis k x :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
      hv.lift_cardinalMk_eq_trdeg.le
  refine ⟨hx.1.transcendental 0, ?_, ?_⟩
  · have ht := hx.1.transcendental_adjoin (s := {0}) (i := 1) (by decide)
    rw [Set.image_singleton] at ht
    exact IntermediateField.transcendental_adjoin_iff.mpr ht
  · apply (IntermediateField.restrictScalars_eq_top_iff (K := k)).mp
    rw [base, IntermediateField.adjoin_adjoin_left, Set.singleton_union, h]

end FibreChart
end

noncomputable section
namespace FibreChart
open HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω]
def Good (x : LaurentSeries Ω) (a : Ω) := (∀ i < (0 : ℤ), x.coeff i = 0) ∧ x.coeff 0 = a

theorem Good.of_order {x : LaurentSeries Ω} (h : 0 ≤ x.order) : Good x (x.coeff 0) :=
  ⟨fun _ hi => coeff_eq_zero_of_lt_order (hi.trans_le h), rfl⟩

theorem Good.order_nonneg {x : LaurentSeries Ω} {a : Ω} (h : Good x a) :
    0 ≤ x.order := by
  by_contra! ht
  have hx := HahnSeries.coeff_order_eq_zero.mp (h.1 _ ht)
  simp [hx] at ht

theorem Good.C (c : Ω) : Good (HahnSeries.C c) c := by
  rw [HahnSeries.C_apply]
  exact ⟨fun _ hi => coeff_single_of_ne hi.ne, coeff_single_same _ _⟩

theorem Good.alg [Algebra k Ω] (c : k) :
    Good (algebraMap k (LaurentSeries Ω) c) (algebraMap k Ω c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C]
  exact Good.C _

theorem Good.add {x y : LaurentSeries Ω} {a b : Ω} (h : Good x a) (g : Good y b) :
    Good (x+y) (a+b) := by
  exact ⟨fun i hi => by rw [coeff_add, h.1 i hi, g.1 i hi, add_zero],
    by rw [coeff_add, h.2, g.2]⟩

theorem Good.mul {x y : LaurentSeries Ω} {a b : Ω} (h : Good x a) (g : Good y b) :
    Good (x*y) (a*b) := by
  have hm {i j : ℤ} (hi : i ∈ x.support) (hj : j ∈ y.support) : 0 ≤ i ∧ 0 ≤ j :=
    ⟨h.order_nonneg.trans (order_le_of_coeff_ne_zero hi),
      g.order_nonneg.trans (order_le_of_coeff_ne_zero hj)⟩
  constructor
  · intro n hn
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun ⟨i,j⟩ hij => ?_
    obtain ⟨hi,hj,he⟩ := Finset.mem_antidiagonal.mp hij
    have hs := hm hi hj
    change i+j = n at he
    omega
  · rw [coeff_mul, ← h.2, ← g.2]
    refine Finset.sum_eq_single (0,0) ?_ ?_
    · rintro ⟨i,j⟩ hij hn
      obtain ⟨hi,hj,he⟩ := Finset.mem_antidiagonal.mp hij
      have hs := hm hi hj
      change i+j = 0 at he
      exact False.elim (hn (Prod.ext (by exact show i = 0 by omega)
        (by exact show j = 0 by omega)))
    · intro hf
      by_contra hn
      exact hf (Finset.mem_antidiagonal.mpr
        ⟨left_ne_zero_of_mul hn,right_ne_zero_of_mul hn,zero_add _⟩)

theorem Good.poly [Algebra k Ω] {x : LaurentSeries Ω} {a : Ω}
    (h : Good x a) (f : Polynomial k) : Good (Polynomial.aeval x f) (Polynomial.aeval a f) := by
  induction f using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C, Polynomial.aeval_C]; exact Good.alg c
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval x), map_mul (Polynomial.aeval a),
      Polynomial.aeval_X, Polynomial.aeval_X]
    exact ih.mul h

theorem Good.mv [Algebra k Ω] (z : Fin 2 → LaurentSeries Ω)
    (hz : ∀ i, 0 ≤ (z i).order) (P : A k) : 0 ≤ (MvPolynomial.aeval z P).order := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact (Good.alg (Ω := Ω) c).order_nonneg
  | add p q hp hq =>
    rw [map_add]
    exact ((Good.of_order hp).add (Good.of_order hq)).order_nonneg
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact ((Good.of_order hp).mul (Good.of_order (hz i))).order_nonneg

end FibreChart
end

namespace FibreChart

private theorem trans_series {Ω : Type*} [Field Ω] (θ : Ω) :
    Transcendental Ω (HahnSeries.C θ + HahnSeries.single 1 1 : LaurentSeries Ω) := by
  let j : Polynomial Ω →ₐ[Ω] LaurentSeries Ω :=
    { algebraMap (Polynomial Ω) (LaurentSeries Ω) with
      commutes' := by
        intro a
        change algebraMap (Polynomial Ω) (LaurentSeries Ω) (Polynomial.C a) = _
        rw [Polynomial.algebraMap_hahnSeries_apply,Polynomial.coe_C,PowerSeries.coe_C,
          LaurentSeries.algebraMap_apply] }
  have hj : Function.Injective j := Polynomial.algebraMap_hahnSeries_injective ℤ
  have hx : j Polynomial.X = HahnSeries.single 1 1 := by
    change algebraMap (Polynomial Ω) (LaurentSeries Ω) Polynomial.X = _
    rw [Polynomial.algebraMap_hahnSeries_apply,Polynomial.coe_X,PowerSeries.coe_X]
  intro h
  apply Polynomial.transcendental_X Ω
  apply (isAlgebraic_algHom_iff j hj).mp
  rw [hx]
  have hc : IsIntegral Ω (HahnSeries.C θ : LaurentSeries Ω) := by
    rw [← LaurentSeries.algebraMap_apply]
    exact isIntegral_algebraMap
  simpa using (h.isIntegral.sub hc).isAlgebraic

private theorem trans_small {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (θ : Ω) :
    Transcendental K (HahnSeries.C θ + HahnSeries.single 1 1 : LaurentSeries Ω) :=
  by
    have := IsScalarTower.of_algebraMap_eq (R := K) (S := Ω) (A := LaurentSeries Ω) (fun r => by
      rw [LaurentSeries.algebraMap_apply,HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,PowerSeries.coe_C])
    exact (trans_series θ).of_tower_top K

theorem embed {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k L]
    (K : IntermediateField k L) [Algebra K Ω] (t : L) (ht : Transcendental K t)
    (hgen : IntermediateField.adjoin K ({t} : Set L) = ⊤) (θ : Ω) :
    ∃ φ : L →ₐ[K] LaurentSeries Ω, φ t = HahnSeries.C θ + HahnSeries.single 1 1 := by
  let x : LaurentSeries Ω := HahnSeries.C θ + HahnSeries.single 1 1
  have h : Transcendental K x := trans_small θ
  let e : RatFunc K ≃ₐ[K] L := (RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have he : e RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  let f : RatFunc K →ₐ[K] LaurentSeries Ω :=
    (IntermediateField.adjoin K {x}).val.comp (RatFunc.algEquivOfTranscendental x h).toAlgHom
  refine ⟨f.comp e.symm.toAlgHom,?_⟩
  change f (e.symm t) = x
  rw [← he,e.symm_apply_apply]
  exact RatFunc.algEquivOfTranscendental_X x h

end FibreChart

noncomputable section
namespace FibreChart
open Polynomial hiding map_ne_zero
variable {Ω : Type*} [Field Ω]

def family (H : A Ω) (x y : LaurentSeries Ω) : Polynomial (LaurentSeries Ω) :=
  MvPolynomial.aeval ![C x, C y + X] H

-- Take a top-degree monomial maximal in the second exponent. At its Taylor
-- index, all other contributions vanish or have strictly higher order.
private def famTerm (H : A Ω) (x y : LaurentSeries Ω) (i : ℕ) (d : Fin 2 →₀ ℕ) :
    LaurentSeries Ω :=
  HahnSeries.C (H.coeff d * ((d 1).choose i : Ω)) * x ^ d 0 * y ^ (d 1 - i)

private theorem fam_exp (H : A Ω) (x y : LaurentSeries Ω) (i : ℕ) :
    (family H x y).coeff i = ∑ d ∈ H.support, famTerm H x y i d := by
  conv_lhs => rw [family, H.as_sum, map_sum, ← lcoeff_apply i, map_sum]
  refine Finset.sum_congr rfl ?_
  intro d _
  rw [lcoeff_apply, MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two,
    Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← C_pow, coeff_C_mul]
  rw [add_comm (C y), coeff_X_add_C_pow, famTerm, map_mul, map_natCast]
  ring

private theorem famTerm_bound {H : A Ω} {x y : LaurentSeries Ω} {m : ℤ}
    (hx : x.order = m) (hy : m ≤ y.order) {i : ℕ} {d : Fin 2 →₀ ℕ} {j : ℤ}
    (h : (famTerm H x y i d).coeff j ≠ 0) :
    i ≤ d 1 ∧ m * ((d 0 : ℤ) + d 1) ≤ j + m * i := by
  have hf := HahnSeries.ne_zero_of_coeff_ne_zero h
  have hi : i ≤ d 1 := by
    by_contra! hh
    simp [famTerm, Nat.choose_eq_zero_of_lt hh] at hf
  refine ⟨hi, ?_⟩
  have he := HahnSeries.order_le_of_coeff_ne_zero h
  unfold famTerm at he hf
  have h1 := left_ne_zero_of_mul hf
  rw [HahnSeries.order_mul h1 (right_ne_zero_of_mul hf),
    HahnSeries.order_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1),
    HahnSeries.order_C, HahnSeries.order_pow, HahnSeries.order_pow, hx, zero_add,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hi] at he
  have hb := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (Int.ofNat_le.mpr hi))
  linarith only [he, hb]

private theorem fam_bound_degree {H : A Ω} {d : Fin 2 →₀ ℕ} (hd : d ∈ H.support) :
    d 0 + d 1 ≤ H.totalDegree := by
  have he := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at he

private theorem fam_top {H : A Ω} (hH : H ≠ 0) :
    ∃ d ∈ H.support, d 0 + d 1 = H.totalDegree ∧
      ∀ e ∈ H.support, e ≠ d → d 1 ≤ e 1 → e 0 + e 1 < H.totalDegree := by
  let S := H.support.filter fun d => d 0 + d 1 = H.totalDegree
  have hn : S.Nonempty := by
    obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup H.support
      (MvPolynomial.support_nonempty.mpr hH) (fun d => d.sum fun _ e => e)
    refine ⟨d, Finset.mem_filter.mpr ⟨hd, ?_⟩⟩
    change H.totalDegree = d.sum (fun _ e => e) at he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, eq_comm] at he
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image S (fun d => d 1) hn
  obtain ⟨hd,hd'⟩ := Finset.mem_filter.mp hd
  refine ⟨d, hd, hd', ?_⟩
  intro e he hne hle
  refine (fam_bound_degree he).lt_of_ne ?_
  intro he'
  have := hmax e (Finset.mem_filter.mpr ⟨he,he'⟩)
  apply hne
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

private theorem fam_lower {H : A Ω} {x y : LaurentSeries Ω} {m : ℤ} (hm : m < 0)
    (hx : x.order = m) (hy : m ≤ y.order) (i : ℕ) (hi : i ∈ (family H x y).support) :
    m * (H.totalDegree : ℤ) ≤ ((family H x y).coeff i).order + m * i := by
  let j := ((family H x y).coeff i).order
  have hn : ((family H x y).coeff i).coeff j ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr (mem_support_iff.mp hi)
  rw [fam_exp, HahnSeries.coeff_sum] at hn
  obtain ⟨d,hd,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine le_trans ?_ (famTerm_bound hx hy he).2
  exact mul_le_mul_of_nonpos_left (by exact_mod_cast fam_bound_degree hd) hm.le

private theorem fam_main_term {H : A Ω} {d : Fin 2 →₀ ℕ} (hd : d ∈ H.support)
    {x : LaurentSeries Ω} (y : LaurentSeries Ω) {m : ℤ} (hm : m < 0) (hx : x.order = m) :
    (famTerm H x y (d 1) d).coeff (m * d 0) ≠ 0 := by
  have h0 : x ≠ 0 := by
    intro hz
    rw [hz, HahnSeries.order_zero] at hx
    omega
  have hc : (HahnSeries.C (H.coeff d) : LaurentSeries Ω) ≠ 0 := by
    have hh := MvPolynomial.mem_support_iff.mp hd
    exact (map_ne_zero HahnSeries.C).mpr hh
  simp only [famTerm, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero]
  have ho := HahnSeries.order_mul hc (pow_ne_zero (d 0) h0)
  rw [HahnSeries.order_C, zero_add, HahnSeries.order_pow, hx, nsmul_eq_mul, mul_comm _ m] at ho
  rw [← ho]
  apply HahnSeries.coeff_order_eq_zero.not.mpr
  exact mul_ne_zero hc (pow_ne_zero _ h0)

theorem family_min (H : A Ω) (x y : LaurentSeries Ω) (hH : H ≠ 0) {m : ℤ}
    (hm : m < 0) (hx : x.order = m) (hy : m ≤ y.order) :
    family H x y ≠ 0 ∧
    (∀ i ∈ (family H x y).support, m * (H.totalDegree : ℤ) ≤
      ((family H x y).coeff i).order + m * i) ∧
    (∃ i ∈ (family H x y).support, ((family H x y).coeff i).order + m * i =
      m * (H.totalDegree : ℤ)) := by
  obtain ⟨d,hd,htop,hlt⟩ := fam_top hH
  have hj : ((family H x y).coeff (d 1)).coeff (m * d 0) ≠ 0 := by
    rw [fam_exp, HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem d hd]
    · exact fam_main_term hd y hm hx
    intro e he hne
    by_contra h
    obtain ⟨hle,he'⟩ := famTerm_bound hx hy h
    have hdeg : (e 0 : ℤ) + e 1 < (d 0 : ℤ) + d 1 := by
      exact_mod_cast (hlt e he hne hle).trans_eq htop.symm
    rw [← mul_add] at he'
    exact (mul_lt_mul_of_neg_left hdeg hm).not_ge he'
  have hi := mem_support_iff.mpr (HahnSeries.ne_zero_of_coeff_ne_zero hj)
  refine ⟨by intro he; rw [he, support_zero] at hi; exact Finset.notMem_empty _ hi, fam_lower hm hx hy, d 1, hi, ?_⟩
  refine le_antisymm ?_ (fam_lower hm hx hy _ hi)
  rw [← htop, Nat.cast_add, mul_add]
  exact add_le_add_left (HahnSeries.order_le_of_coeff_ne_zero hj) _

end FibreChart
end

noncomputable section
namespace FibreGrid
open FibreChart HahnSeries

-- Finite poles via the specialization argument in our submission
-- AuditGeneratorSplitDenominator, commit 60ea6c5b5, using Kiselev's pole chart.
variable {k Ω : Type*} [Field k] [Field Ω]
private theorem pole_of_root {K E : Type*} [Field K] [Field E]
    [Algebra K E] [Algebra K Ω] (t u : E) (φ : E →ₐ[K] LaurentSeries Ω) (θ : Ω)
    (ht : φ t = HahnSeries.C θ + single 1 1)
    (f g : Polynomial K) (hc : IsCoprime f g)
    (he : u * Polynomial.aeval t g = Polynomial.aeval t f)
    (hθ : Polynomial.aeval θ g = 0) : (φ u).order < 0 := by
  have hx : Good (φ t) θ := by
    have h1 : Good (single 1 1 : LaurentSeries Ω) 0 :=
      ⟨fun i hi => coeff_single_of_ne (by omega), coeff_single_of_ne (by decide)⟩
    rw [ht]
    simpa only [add_zero] using (Good.C θ).add h1
  by_contra! h
  have hfg := (Good.of_order h).mul (hx.poly g)
  have eq := congrArg φ he
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at eq
  rw [eq, hθ, mul_zero] at hfg
  have h0 := (hx.poly f).2.symm.trans hfg.2
  obtain ⟨a,b,hab⟩ := hc
  have hz := congrArg (Polynomial.aeval θ) hab
  rw [map_add, map_mul, map_mul, h0, hθ, mul_zero, mul_zero, zero_add, map_one] at hz
  exact zero_ne_one hz

private theorem flat_alg {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (p : K) :
    algebraMap K (LaurentSeries Ω) p = HahnSeries.C (algebraMap K Ω p) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C]


-- At infinity evaluate each leading term in a uniformizer of order -1.
private theorem large_poly {x : LaurentSeries Ω} (hx : x.order = -1)
    (f : Polynomial Ω) (hf : f ≠ 0) :
    Polynomial.aeval x f ≠ 0 ∧ (Polynomial.aeval x f).order = -(f.natDegree : ℤ) := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, order_zero] at hx
    omega
  let u : ℕ → LaurentSeries Ω := fun i => HahnSeries.C (f.coeff i) * x ^ i
  have hu (i : ℕ) (hi : i ∈ f.support) :
      u i ≠ 0 ∧ (u i).order = -(i : ℤ) := by
    have hc : (HahnSeries.C (f.coeff i) : LaurentSeries Ω) ≠ 0 :=
      (map_ne_zero HahnSeries.C).mpr (Polynomial.mem_support_iff.mp hi)
    refine ⟨mul_ne_zero hc (pow_ne_zero _ hx0), ?_⟩
    rw [show u i = HahnSeries.C (f.coeff i) * x ^ i from rfl, order_mul hc (pow_ne_zero i hx0),
      order_C, order_pow, zero_add, hx, nsmul_eq_mul, mul_neg_one]
  have hsum : Polynomial.aeval x f = ∑ i ∈ f.support, u i := by
    conv_lhs => rw [f.as_sum_support_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, LaurentSeries.algebraMap_apply]
  have htop := Polynomial.natDegree_mem_support_of_ne_zero hf
  have hj : (Polynomial.aeval x f).coeff (-(f.natDegree : ℤ)) ≠ 0 := by
    rw [hsum, coeff_sum, Finset.sum_eq_single_of_mem f.natDegree htop]
    · rw [← (hu _ htop).2]
      exact coeff_order_eq_zero.not.mpr (hu _ htop).1
    intro i hi hne
    apply coeff_eq_zero_of_lt_order
    rw [(hu i hi).2]
    have := Polynomial.le_natDegree_of_mem_supp i hi
    omega
  have hne := ne_zero_of_coeff_ne_zero hj
  refine ⟨hne, le_antisymm (order_le_of_coeff_ne_zero hj) ?_⟩
  let j := (Polynomial.aeval x f).order
  have hs : (Polynomial.aeval x f).coeff j ≠ 0 := coeff_order_eq_zero.not.mpr hne
  rw [hsum, coeff_sum] at hs
  obtain ⟨i,hi,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  refine le_trans ?_ (order_le_of_coeff_ne_zero he)
  rw [(hu i hi).2]
  have := Polynomial.le_natDegree_of_mem_supp i hi
  omega

private theorem pole_infty {K E : Type*} [Field K] [Field E] [Algebra K E]
    (t u : E) (φ : E →ₐ[K] LaurentSeries K) (ht : (φ t).order = -1)
    (f g : Polynomial K) (hg : g ≠ 0)
    (he : u * Polynomial.aeval t g = Polynomial.aeval t f)
    (hd : g.natDegree < f.natDegree) : (φ u).order < 0 := by
  have hf : f ≠ 0 := by rintro rfl; simp at hd
  have eq := congrArg φ he
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at eq
  obtain ⟨hf0,hfo⟩ := large_poly ht f hf
  obtain ⟨hg0,hgo⟩ := large_poly ht g hg
  rw [← eq] at hf0 hfo
  rw [order_mul (left_ne_zero_of_mul hf0) hg0, hgo] at hfo
  omega

private def chartOK (P Q : A k) (φ : L k →ₐ[k] LaurentSeries (base P)) :=
  (φ (emb k P)).order = 0 ∧ Transcendental k (φ (emb k P)).leadingCoeff ∧
  (φ (emb k Q)).order < 0

private theorem restrict_chart {E : Type*} [Field E] [Algebra k E] (K : IntermediateField k E)
    (P Q : E) (hm : P ∈ K) (hp : Transcendental k P)
    (φ : E →ₐ[K] LaurentSeries K) (hQ : (φ Q).order < 0) :
    ∃ ψ : E →ₐ[k] LaurentSeries K, ((ψ P).order = 0 ∧ Transcendental k (ψ P).leadingCoeff ∧
      (ψ Q).order < 0) ∧ ∀ t, ψ t = φ t := by
  let p : K := ⟨P, hm⟩
  have hp' : Transcendental k p := fun h => hp (IntermediateField.isAlgebraic_iff.mp h)
  have hP := φ.commutes p
  rw [IntermediateField.algebraMap_apply, LaurentSeries.algebraMap_apply] at hP
  let ψ : E →ₐ[k] LaurentSeries K :=
    { φ.toRingHom with
      commutes' := by
        intro x
        change φ (algebraMap k E x) = _
        rw [IsScalarTower.algebraMap_apply k K E, φ.commutes,
          LaurentSeries.algebraMap_apply, flat_alg (Ω := K) (K := k)] }
  refine ⟨ψ, ⟨?_, ?_, hQ⟩, fun _ => rfl⟩
  · change (φ p.val).order = 0
    rw [hP, order_C]
  · change Transcendental k (φ p.val).leadingCoeff
    rw [hP, leadingCoeff_eq, order_C, C_apply, coeff_single_same]
    exact hp'

private theorem finite_chart (P Q : A k) (hp : Transcendental k (emb k P))
    (t : L k) (ht : Transcendental (base P) t)
    (hgen : IntermediateField.adjoin (base P) ({t} : Set (L k)) = ⊤)
    (f g : Polynomial (base P)) (hc : IsCoprime f g)
    (he : emb k Q * Polynomial.aeval t g = Polynomial.aeval t f)
    (θ : base P) (hθ : g.eval θ = 0) :
    ∃ ψ : L k →ₐ[k] LaurentSeries (base P), chartOK P Q ψ ∧
      ψ t = HahnSeries.C θ + single 1 1 := by
  obtain ⟨φ,hφ⟩ := embed (base P) t ht hgen θ
  have hQ := pole_of_root t (emb k Q) φ θ hφ f g hc he (by
    rwa [Polynomial.coe_aeval_eq_eval])
  obtain ⟨ψ,hψ,hh⟩ := restrict_chart (base P) (emb k P) (emb k Q)
    (IntermediateField.mem_adjoin_simple_self k _) hp φ hQ
  exact ⟨ψ,hψ,(hh t).trans hφ⟩

private theorem infinite_chart (P Q : A k) (hp : Transcendental k (emb k P))
    (t : L k) (ht : Transcendental (base P) t)
    (hgen : IntermediateField.adjoin (base P) ({t} : Set (L k)) = ⊤)
    (f g : Polynomial (base P)) (hg : g ≠ 0)
    (he : emb k Q * Polynomial.aeval t g = Polynomial.aeval t f)
    (hd : g.natDegree < f.natDegree) :
    ∃ ψ : L k →ₐ[k] LaurentSeries (base P), chartOK P Q ψ ∧ (ψ t).order = -1 := by
  have hi : Transcendental (base P) t⁻¹ := by
    intro h
    apply ht
    simpa only [inv_inv] using h.inv
  have hg' : IntermediateField.adjoin (base P) ({t⁻¹} : Set (L k)) = ⊤ := by
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_simple_le_iff]
    simpa only [inv_inv] using
      (IntermediateField.adjoin (base P) ({t⁻¹} : Set (L k))).inv_mem
        (IntermediateField.mem_adjoin_simple_self (base P) t⁻¹)
  obtain ⟨φ,hφ⟩ := embed (base P) t⁻¹ hi hg' (0 : base P)
  rw [map_zero, zero_add] at hφ
  have ho : (φ t).order = -1 := by
    have e : φ t * φ t⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ht.ne_zero, map_one]
    have hu := order_mul (left_ne_zero_of_mul_eq_one e) (right_ne_zero_of_mul_eq_one e)
    rw [e, order_one, hφ, order_single one_ne_zero] at hu
    omega
  obtain ⟨ψ,hψ,hh⟩ := restrict_chart (base P) (emb k P) (emb k Q)
    (IntermediateField.mem_adjoin_simple_self k _) hp φ (pole_infty t _ φ ho f g hg he hd)
  exact ⟨ψ,hψ,by rw [hh, ho]⟩

private theorem constant_plus_order (a : Ω) (ha : a ≠ 0) :
    (HahnSeries.C a + single 1 1 : LaurentSeries Ω).order = 0 := by
  have hs : Good (single 1 1 : LaurentSeries Ω) 0 :=
    ⟨fun i hi => coeff_single_of_ne (by omega), coeff_single_of_ne (by decide)⟩
  have h := (Good.C a).add hs
  refine le_antisymm (order_le_of_coeff_ne_zero ?_) h.order_nonneg
  rwa [h.2, add_zero]

private theorem degree_select {U V : A k} :
    U.totalDegree = V.totalDegree ∨ (U-V).totalDegree = V.totalDegree ∨
    U.totalDegree = (U-V).totalDegree := by
  rcases lt_trichotomy U.totalDegree V.totalDegree with h|h|h
  · right; left
    rw [sub_eq_add_neg, add_comm, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rwa [MvPolynomial.totalDegree_neg] : U.totalDegree < (-V).totalDegree),
      MvPolynomial.totalDegree_neg]
  · exact Or.inl h
  · right; right
    rw [sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
      (by rwa [MvPolynomial.totalDegree_neg] : (-V).totalDegree < U.totalDegree)]

private theorem gen_change {E : Type*} [Field E] [Algebra k E] {p t s : E}
    (h : IntermediateField.adjoin k ({p,t} : Set E) = ⊤)
    (hs : ∀ K : IntermediateField k E, s ∈ K → t ∈ K) :
    IntermediateField.adjoin k ({p,s} : Set E) = ⊤ := by
  apply top_unique
  rw [← h, IntermediateField.adjoin_le_iff]
  rintro z (rfl|hz)
  · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  obtain rfl : z = t := hz
  exact hs _ (IntermediateField.subset_adjoin k _ (by simp))

private theorem gen_change_sub {E : Type*} [Field E] [Algebra k E] {p u v : E}
    (hv : v ≠ 0) (h : IntermediateField.adjoin k ({p,u/v} : Set E) = ⊤) :
    IntermediateField.adjoin k ({p,(u-v)/v} : Set E) = ⊤ := by
  rw [← div_sub_one hv]
  refine gen_change h fun K hK => ?_
  simpa only [sub_add_cancel] using K.add_mem hK K.one_mem

private theorem gen_change_div {E : Type*} [Field E] [Algebra k E] {p u v : E}
    (hw : u-v ≠ 0) (h : IntermediateField.adjoin k ({p,u/v} : Set E) = ⊤) :
    IntermediateField.adjoin k ({p,u/(u-v)} : Set E) = ⊤ := by
  refine gen_change h fun K hK => ?_
  have he := K.div_mem hK (K.sub_mem hK K.one_mem)
  rwa [div_sub_one hw, sub_sub_cancel, div_div_div_cancel_right₀ hw] at he

private theorem order_fraction [Algebra k Ω] {E : Type*} [Field E] [Algebra k E]
    (φ : E →ₐ[k] LaurentSeries Ω) {t u v : E} (hu : u ≠ 0) (he : t * v = u) :
    (φ u).order = (φ t).order + (φ v).order := by
  have h : φ t * φ v ≠ 0 := by rw [← map_mul,he];exact (map_ne_zero _).mpr hu
  rw [← he, map_mul, order_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
theorem poles (P Q : A k) (hj : IsUnit (jac P Q))
    (t : L k) (h : IntermediateField.adjoin k ({emb k P,t} : Set (L k)) = ⊤)
    (f g : Polynomial (base P)) (hg : g ≠ 0) (hc : IsCoprime f g)
    (he : emb k Q * Polynomial.aeval t g = Polynomial.aeval t f)
    (h0 : g.eval 0 = 0) (h1 : g.eval 1 = 0) (hd : g.natDegree < f.natDegree) :
    ∃ U V : A k, U ≠ 0 ∧ V ≠ 0 ∧ U.totalDegree = V.totalDegree ∧
      IntermediateField.adjoin k ({emb k P, emb k U / emb k V} : Set (L k)) = ⊤ ∧
      ∃ φ ψ : L k →ₐ[k] LaurentSeries (base P),
        (φ (emb k P)).order = 0 ∧ (ψ (emb k P)).order = 0 ∧
        Transcendental k (φ (emb k P)).leadingCoeff ∧
        Transcendental k (ψ (emb k P)).leadingCoeff ∧
        (φ (emb k Q)).order < 0 ∧ (ψ (emb k Q)).order < 0 ∧
        (φ (emb k V)).order < (φ (emb k U)).order ∧
        (ψ (emb k U)).order < (ψ (emb k V)).order := by
  obtain ⟨hp,ht,hgen⟩ := generate P Q hj t h
  obtain ⟨φ,hφ,eφ⟩ := finite_chart P Q hp t ht hgen f g hc he 0 h0
  obtain ⟨ψ,hψ,eψ⟩ := finite_chart P Q hp t ht hgen f g hc he 1 h1
  obtain ⟨χ,hχ,eχ⟩ := infinite_chart P Q hp t ht hgen f g hg he hd
  obtain ⟨U,V,hv,heq⟩ := IsFractionRing.div_surjective (A k) t
  have hv0 := nonZeroDivisors.ne_zero hv
  have hv1 : emb k V ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hv
  change emb k U / emb k V = t at heq
  have h0t : t ≠ 0 := ht.ne_zero
  have h1t : t - 1 ≠ 0 := by
    intro e
    apply ht
    rw [sub_eq_zero.mp e]
    exact isAlgebraic_one
  have hu : t * emb k V = emb k U := (eq_div_iff hv1).mp heq.symm
  have hw : (t-1) * emb k V = emb k (U-V) := by rw [sub_mul,hu,one_mul,map_sub]
  have hu1 : emb k U ≠ 0 := hu ▸ mul_ne_zero h0t hv1
  have hw1 : emb k (U-V) ≠ 0 := hw ▸ mul_ne_zero h1t hv1
  have hu0 : U ≠ 0 := fun e => hu1 (by rw [e,map_zero])
  have hw0 : U-V ≠ 0 := fun e => hw1 (by rw [e,map_zero])
  have hgen' : IntermediateField.adjoin k ({emb k P, emb k U / emb k V} : Set (L k)) = ⊤ :=
    by rwa [heq]
  have hφu := order_fraction φ hu1 hu
  have hφw := order_fraction φ hw1 hw
  have hψu := order_fraction ψ hu1 hu
  have hψw := order_fraction ψ hw1 hw
  have hχu := order_fraction χ hu1 hu
  rw [eφ, map_zero, zero_add, order_single one_ne_zero] at hφu
  have hoφ : (φ (t-1)).order = 0 := by
    rw [map_sub, map_one, eφ, map_zero, zero_add, sub_eq_add_neg, add_comm]
    simpa only [map_neg,map_one] using
      (constant_plus_order (-1 : base P) (neg_ne_zero.mpr one_ne_zero))
  rw [hoφ] at hφw
  rw [eψ, constant_plus_order _ one_ne_zero] at hψu
  rw [map_sub ψ, map_one, eψ, map_one, add_sub_cancel_left, order_single one_ne_zero] at hψw
  rw [eχ] at hχu
  rcases degree_select (U := U) (V := V) with hd'|hd'|hd'
  · exact ⟨U,V,hu0,hv0,hd',hgen',φ,χ,hφ.1,hχ.1,hφ.2.1,hχ.2.1,
      hφ.2.2,hχ.2.2,by omega,by omega⟩
  · refine ⟨U-V,V,hw0,hv0,hd',?_,ψ,χ,hψ.1,hχ.1,hψ.2.1,hχ.2.1,
      hψ.2.2,hχ.2.2,by omega,?_⟩
    · rw [map_sub]
      exact gen_change_sub hv1 hgen'
    have he' := order_fraction χ hw1 hw
    have hqt : (χ (t-1)).order < 0 := by
      by_contra! hh
      have hh' := ((Good.of_order hh).add (Good.C 1)).order_nonneg
      rw [map_one, map_sub χ, map_one, sub_add_cancel] at hh'
      omega
    omega
  · refine ⟨U,U-V,hu0,hw0,hd',?_,φ,ψ,hφ.1,hψ.1,hφ.2.1,hψ.2.1,
      hφ.2.2,hψ.2.2,by omega,by omega⟩
    rw [map_sub]
    rw [map_sub] at hw1
    exact gen_change_div hw1 hgen'
end FibreGrid
end

noncomputable section
namespace FibreGrid
open FibreChart HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω]

-- Coordinate permutation and evaluation adapted from our earlier
-- AuditGeneratorSplitDenominator submission, commit 60ea6c5b5.
private theorem swappedJac (P Q : A k) (hj : IsUnit (jac P Q)) (i : Fin 2) :
    IsUnit (jac (MvPolynomial.rename (Equiv.swap (0 : Fin 2) i) P)
      (MvPolynomial.rename (Equiv.swap (0 : Fin 2) i) Q)) := by
  let e := Equiv.swap (0 : Fin 2) i
  have h := hj.map (MvPolynomial.rename (R := k) e)
  unfold jac at h
  rw [map_sub,map_mul,map_mul,
    ← MvPolynomial.pderiv_rename e.injective,
    ← MvPolynomial.pderiv_rename e.injective,
    ← MvPolynomial.pderiv_rename e.injective,
    ← MvPolynomial.pderiv_rename e.injective] at h
  fin_cases i
  · exact h
  · have hn := h.neg
    rw [neg_sub] at hn
    exact hn

variable [Algebra k Ω]
private theorem coord_eval (φ : L k →ₐ[k] LaurentSeries Ω) (R : A k) :
    φ (emb k R) = MvPolynomial.aeval (fun i => φ (emb k (MvPolynomial.X i))) R := by
  let F := φ.comp (IsScalarTower.toAlgHom k (A k) (L k))
  exact DFunLike.congr_fun (MvPolynomial.aeval_unique F) R


private theorem family_map_constant (x y : LaurentSeries Ω) (H : A k) :
    (family (MvPolynomial.map (algebraMap k Ω) H) x y).coeff 0 =
      MvPolynomial.aeval ![x,y] H := by
  rw [family, Polynomial.coeff_zero_eq_eval_zero]
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.map_C, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
      Polynomial.eval_C, MvPolynomial.aeval_C, LaurentSeries.algebraMap_apply,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, map_mul, MvPolynomial.map_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i <;> simp

private theorem mapJac (P Q : A k) (hj : IsUnit (jac P Q)) :
    IsUnit (jac (MvPolynomial.map (algebraMap k Ω) P) (MvPolynomial.map (algebraMap k Ω) Q)) := by
  have h := hj.map (MvPolynomial.map (σ := Fin 2) (algebraMap k Ω))
  simpa only [jac, map_sub, map_mul, MvPolynomial.pderiv_map] using h
theorem coordinates (P Q : A k) (hj : IsUnit (jac P Q))
    (φ : L k →ₐ[k] LaurentSeries Ω) (hQ : (φ (emb k Q)).order < 0) :
    ∃ (x y : LaurentSeries Ω) (τ : A k →ₐ[k] A Ω),
      x.order < 0 ∧ x.order ≤ y.order ∧ Function.Injective τ ∧
      (∀ H : A k, (τ H).totalDegree = H.totalDegree) ∧
      IsUnit (jac (τ P) (τ Q)) ∧
      (∀ H : A k, (family (τ H) x y).coeff 0 = φ (emb k H)) ∧
      (∃ i : Fin 2, τ (MvPolynomial.X i) = MvPolynomial.X 0) ∧
      (∀ i : Fin 2, τ (MvPolynomial.X i) = MvPolynomial.X 0 ∨ τ (MvPolynomial.X i) = MvPolynomial.X 1) := by
  let z := fun i : Fin 2 => φ (emb k (MvPolynomial.X i))
  obtain ⟨i,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun i => (z i).order)
    Finset.univ_nonempty
  have hi : (z i).order < 0 := by
    by_contra! hh
    rw [coord_eval] at hQ
    exact hQ.not_ge (Good.mv z (fun j => hh.trans (hmin j (Finset.mem_univ j))) Q)
  let e := Equiv.swap (0 : Fin 2) i
  let x := z i
  let y := z (e.symm 1)
  have hw : ![x,y] = z ∘ e.symm := by
    funext j
    fin_cases j
    · change z i = z (e.symm 0)
      rw [show e.symm 0 = i by simp [e]]
    · rfl
  let τ : A k →ₐ[k] A Ω := (MvPolynomial.mapAlgHom (Algebra.ofId k Ω)).comp (MvPolynomial.rename e)
  have et (H : A k) : τ H = MvPolynomial.map (algebraMap k Ω) (MvPolynomial.rename e H) := rfl
  have ex (j : Fin 2) : τ (MvPolynomial.X j) = MvPolynomial.X (e j) := by
    rw [et, MvPolynomial.rename_X, MvPolynomial.map_X]
  refine ⟨x,y,τ,hi,hmin _ (Finset.mem_univ _),?_,?_,?_,?_,?_,?_⟩
  · intro U V h
    rw [et, et] at h
    apply MvPolynomial.rename_injective e e.injective
    exact MvPolynomial.map_injective _ (algebraMap k Ω).injective h
  · intro H
    rw [et, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _
      (algebraMap k Ω).injective]
    exact MvPolynomial.totalDegree_renameEquiv e H
  · rw [et,et]
    exact mapJac _ _ (swappedJac P Q hj i)
  · intro H
    rw [et, family_map_constant, MvPolynomial.aeval_rename, hw, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, coord_eval]
  · exact ⟨e.symm 0, by rw [ex,e.apply_symm_apply]⟩
  · intro j
    rw [ex]
    generalize e j = a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
end FibreGrid
end

noncomputable section
namespace FibreGrid
open Polynomial hiding map_ne_zero
variable {Ω : Type*} [Field Ω]
section

def Through (D N : ℕ) := ∀ j : ℕ, 1 ≤ j → j ≤ N → j ∣ D

def height (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) (i : ℕ) : ℤ :=
  D * (p.coeff i).order + n * i

def w (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) : ℤ :=
  if hs : p.support.Nonempty then p.support.inf' hs (height D p n) else 0

def B (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) : Polynomial Ω :=
  ∑ i ∈ p.support, monomial i
    (if height D p n i = w D p n then (p.coeff i).leadingCoeff else 0)

variable {D N : ℕ} {p q r : Polynomial (LaurentSeries Ω)} {n : ℤ} {i : ℕ}

theorem Through.factorial (N : ℕ) : Through N.factorial N :=
  fun _ hi hi' => Nat.dvd_factorial hi hi'

theorem w_le (D : ℕ) (n : ℤ) (hi : p.coeff i ≠ 0) : w D p n ≤ height D p n i := by
  have h := mem_support_iff.mpr hi
  rw [w, dite_eq_left (show p.support.Nonempty from ⟨i, h⟩)]
  exact Finset.inf'_le _ h

theorem le_w {a : ℤ} (hp : p ≠ 0) (h : ∀ i, p.coeff i ≠ 0 → a ≤ height D p n i) :
    a ≤ w D p n := by
  rw [w, dite_eq_left (support_nonempty.mpr hp)]
  exact Finset.le_inf' _ _ (fun i hi => h i (mem_support_iff.mp hi))

theorem w_attained (D : ℕ) (n : ℤ) (hp : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧ height D p n i = w D p n := by
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_inf' (support_nonempty.mpr hp) (height D p n)
  exact ⟨i, mem_support_iff.mp hi, by rw [w, dite_eq_left (support_nonempty.mpr hp), hi']⟩

theorem B_coeff (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) (i : ℕ) :
    (B D p n).coeff i =
      if height D p n i = w D p n then (p.coeff i).leadingCoeff else 0 := by
  rw [B, finsetSum_coeff, Finset.sum_eq_single i, coeff_monomial_same]
  · exact fun _ _ h => coeff_monomial_of_ne _ h.symm
  · intro hi
    have h0 := not_ne_iff.mp (mt mem_support_iff.mpr hi)
    simp [h0]

theorem B_coeff_ne : (B D p n).coeff i ≠ 0 ↔
    p.coeff i ≠ 0 ∧ height D p n i = w D p n := by
  rw [B_coeff]
  split <;> simp_all [HahnSeries.leadingCoeff_eq_zero]

theorem B_ne (D : ℕ) (n : ℤ) (hp : p ≠ 0) : B D p n ≠ 0 := by
  obtain ⟨i, hi⟩ := w_attained D n hp
  exact support_nonempty.mp ⟨i, mem_support_iff.mpr (B_coeff_ne.mpr hi)⟩

theorem height_succ (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) (i : ℕ) :
    height D p (n+1) i = height D p n i + i := by simp [height, add_mul, add_assoc]

theorem height_pred (D : ℕ) (p : Polynomial (LaurentSeries Ω)) (n : ℤ) (i : ℕ) :
    height D p (n-1) i = height D p n i - i := by simp [height, sub_mul, add_sub_assoc]

/-- Distinct weight lines cannot reverse their strict order in one step. -/
theorem height_step {j : ℕ} (hD : Through D N) (hi : i ≤ N)
    (h : height D p n i < height D q n j) :
    height D p (n+1) i ≤ height D q (n+1) j := by
  rw [height_succ, height_succ]
  by_cases hij : i ≤ j
  · omega
  have hd : (i : ℤ) - j ∣ (D : ℤ) := by
    rw [← Nat.cast_sub (by omega : j ≤ i), Int.natCast_dvd_natCast]
    exact hD _ (by omega) (by omega)
  have hd' : (i : ℤ) - j ∣ height D q n j - height D p n i := by
    rw [show height D q n j - height D p n i =
      (D : ℤ) * ((q.coeff j).order - (p.coeff i).order) - n * ((i : ℤ) - j) by
        unfold height; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_left _ _)
  have := Int.le_of_dvd (sub_pos.mpr h) hd'
  omega

theorem w_succ (hD : Through D N) (hp : p ≠ 0) (hd : p.natDegree ≤ N) (n : ℤ) :
    w D p (n + 1) - w D p n = ((B D p n).natTrailingDegree : ℤ) := by
  let i := (B D p n).natTrailingDegree
  have hi : (B D p n).coeff i ≠ 0 := coeff_natTrailingDegree_ne_zero.mpr (B_ne D n hp)
  obtain ⟨hi', he⟩ := B_coeff_ne.mp hi
  have hs : height D p (n+1) i = w D p n + i := by rw [height_succ, he]
  change _ = (i : ℤ)
  have hm := w_le D (n+1) hi'
  have hm' : height D p (n+1) i ≤ w D p (n+1) := by
    apply le_w hp
    intro j hj
    rcases (w_le D n hj).eq_or_lt with h|h
    · have hij : i ≤ j := natTrailingDegree_le_of_ne_zero (B_coeff_ne.mpr ⟨hj, h.symm⟩)
      rw [height_succ _ _ _ j, ← h]
      omega
    exact height_step hD ((le_natDegree_of_ne_zero hi').trans hd) (he.trans_lt h)
  omega

theorem w_pred (hD : Through D N) (hp : p ≠ 0) (hd : p.natDegree ≤ N) (n : ℤ) :
    w D p n - w D p (n - 1) = ((B D p n).natDegree : ℤ) := by
  let i := (B D p n).natDegree
  have hi : (B D p n).coeff i ≠ 0 := leadingCoeff_ne_zero.mpr (B_ne D n hp)
  obtain ⟨hi', he⟩ := B_coeff_ne.mp hi
  have hs : height D p (n-1) i = w D p n - i := by rw [height_pred, he]
  change _ = (i : ℤ)
  have hm := w_le D (n-1) hi'
  have hm' : height D p (n-1) i ≤ w D p (n-1) := by
    apply le_w hp
    intro j hj
    by_contra! hlt
    have h := height_step hD ((le_natDegree_of_ne_zero hj).trans hd) hlt
    rw [sub_add_cancel, he] at h
    have he' := h.antisymm (w_le D n hj)
    have hji : j ≤ i := le_natDegree_of_ne_zero (B_coeff_ne.mpr ⟨hj, he'⟩)
    rw [height_pred _ _ _ j, he'] at hlt
    omega
  omega

theorem w_cross (hD : Through D N) (hq : q ≠ 0) (hr : r ≠ 0)
    (hdq : q.natDegree ≤ N) (_hdr : r.natDegree ≤ N)
    (h : w D q n ≤ w D r n) (hs : w D r (n+1) < w D q (n+1)) :
    w D q n = w D r n := by
  refine h.eq_or_lt.resolve_right fun hlt => hs.not_ge ?_
  obtain ⟨i, hi, hi'⟩ := w_attained D n hq
  apply le_w hr
  intro j hj
  exact (w_le D (n+1) hi).trans (height_step hD ((le_natDegree_of_ne_zero hi).trans hdq)
    (hi'.trans_lt (hlt.trans_le (w_le D n hj))))

theorem path_degree {m : ℤ} (hD : Through D N) (hp : p ≠ 0) (hq : q ≠ 0)
    (hdp : p.natDegree ≤ N) (hdq : q.natDegree ≤ N) (hmn : m ≤ n)
    (hall : ∀ j : ℤ, m ≤ j → j ≤ n →
      w D p j < 0 ∧ w D q j < 0 ∧ 0 < (B D p j).natTrailingDegree ∧
      w D p j + w D q j ≤ m + j ∧
      (w D p j + w D q j < m + j →
        w D p j * (B D q j).natTrailingDegree = w D q j * (B D p j).natTrailingDegree))
    (hne : w D p n * w D q m ≠ w D q n * w D p m) :
    (B D p n).natDegree = 1 := by
  have aux (t : ℕ) : ∀ j : ℤ, j = m + t → j ≤ n →
      w D p j * w D q m ≠ w D q j * w D p m →
      w D p j + w D q j = m + j ∧ (B D p j).natDegree = 1 := by
    induction t with
    | zero =>
      intro j hj _ hbad
      have : j = m := by omega
      exact (hbad (by rw [this, mul_comm])).elim
    | succ t ih =>
      intro j hj hjn hbad
      let k := j - 1
      have hk : k = m + t := by dsimp [k]; omega
      have hkj : k + 1 = j := sub_add_cancel _ _
      obtain ⟨hk0, -, hkt, hle, hstrict⟩ := hall k (by omega) (by omega)
      have hsp := w_succ hD hp hdp k
      have hsq := w_succ hD hq hdq k
      rw [hkj] at hsp hsq
      have he : w D p k + w D q k = m + k := by
        refine hle.eq_or_lt.resolve_right fun hlt => ?_
        have hprop : w D p k * w D q j = w D q k * w D p j := by
          have hstep := hstrict hlt
          rw [← hsp, ← hsq] at hstep
          linear_combination hstep
        have heq : w D p k * w D q m = w D q k * w D p m := by
          by_contra h
          exact hlt.ne (ih k hk (by omega) h).1
        apply hbad
        apply mul_left_cancel₀ hk0.ne
        linear_combination w D p j * heq - w D p m * hprop
      have hbound := (hall j (by omega) hjn).2.2.2.1
      have hpred := w_pred hD hp hdp j
      change w D p j - w D p k = _ at hpred
      omega
  exact (aux (n-m).toNat n (by omega) le_rfl hne).2
end

section
variable {D N : ℕ} {p q r : Polynomial (LaurentSeries Ω)} {m n : ℤ}

theorem cross_exists (hD : Through D N) (hD0 : 0 < D)
    (hdq : q.natDegree ≤ N) (hdr : r.natDegree ≤ N)
    (hq : q.coeff 0 ≠ 0) (hr : r.coeff 0 ≠ 0) (hord : (r.coeff 0).order < (q.coeff 0).order)
    (h : w D q m ≤ w D r m) :
    ∃ n : ℤ, m ≤ n ∧ w D q n = w D r n ∧
      (B D r n).natTrailingDegree < (B D q n).natTrailingDegree := by
  have hq' : q ≠ 0 := fun e => hq (by rw [e, coeff_zero])
  have hr' : r ≠ 0 := fun e => hr (by rw [e, coeff_zero])
  let U : ℤ := (D : ℤ) * (r.coeff 0).order
  have hub (n : ℤ) : w D r n ≤ U := by simpa [height, U] using w_le D n hr
  have hbound : ∃ t : ℕ, w D r (m+t) < w D q (m+t) := by
    let t := (U + 1 - w D q m).toNat
    refine ⟨t, ?_⟩
    obtain ⟨i, hi, he⟩ := w_attained D (m+t) hq'
    apply lt_of_le_of_lt (hub _)
    rw [← he]
    by_cases h0 : i = 0
    · simp only [height, h0, Nat.cast_zero, mul_zero, add_zero]
      exact mul_lt_mul_of_pos_left hord (by exact_mod_cast hD0 : 0 < (D : ℤ))
    have ht : U < w D q m + t := by dsimp [t]; omega
    have hx : (t : ℤ) ≤ (t : ℤ) * i :=
      le_mul_of_one_le_right (by omega) (by omega)
    rw [height, add_mul, ← add_assoc]
    exact ht.trans_le (add_le_add (w_le D m hi) hx)
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Nat.find hbound = t + 1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro h0
    have hs := Nat.find_spec hbound
    rw [h0, Nat.cast_zero, add_zero] at hs
    exact h.not_gt hs
  have hs := Nat.find_spec hbound
  rw [ht, Nat.cast_succ, ← add_assoc] at hs
  have hp := le_of_not_gt (Nat.find_min hbound (show t < Nat.find hbound by omega))
  have he := w_cross hD hq' hr' hdq hdr hp hs
  have h₁ := w_succ hD hq' hdq (m+t)
  have h₂ := w_succ hD hr' hdr (m+t)
  exact ⟨m+t, by omega, he, by omega⟩

theorem w_mono (D : ℕ) (hp : p ≠ 0) (h : m ≤ n) : w D p m ≤ w D p n := by
  apply le_w hp
  intro i hi
  exact (w_le D m hi).trans (add_le_add_right (mul_le_mul_of_nonneg_right h
    (Nat.cast_nonneg i)) _)

theorem B_zero_eq (_hp : p.coeff 0 ≠ 0) (ho : (p.coeff 0).order = 0) (hw : w D p n = 0) :
    (B D p n).coeff 0 = (p.coeff 0).leadingCoeff := by
  rw [B_coeff, ite_eq_left (by simp [height, ho, hw])]

theorem B_trail_pos (hp : p.coeff 0 ≠ 0) (ho : (p.coeff 0).order = 0) (hw : w D p n < 0) :
    0 < (B D p n).natTrailingDegree := by
  have hp' : p ≠ 0 := fun e => hp (by rw [e, coeff_zero])
  have h := (B_coeff_ne.mp (coeff_natTrailingDegree_ne_zero.mpr (B_ne D n hp'))).2
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at h
  exact hw.ne (by simpa [height, ho] using h.symm)
end

end FibreGrid
end

noncomputable section
namespace FibreGrid
open HahnSeries FibreChart
variable {Ω : Type*} [Field Ω] {D : ℕ}

theorem family_w (H : A Ω) (x y : LaurentSeries Ω) (hH : H ≠ 0) {m : ℤ}
    (hm : m < 0) (hx : x.order = m) (hy : m ≤ y.order) (D : ℕ) :
    w D (family H x y) (D*m) = D*m*H.totalDegree := by
  obtain ⟨_,hlo,i,hi,he⟩ := family_min H x y hH hm hx hy
  have hheight (j : ℕ) : height D (family H x y) (D*m) j =
      D * (((family H x y).coeff j).order + m * j) := by
    rw [height, mul_add, ← mul_assoc]
  rw [w, dite_eq_left (show (family H x y).support.Nonempty from ⟨i,hi⟩)]
  apply le_antisymm
  · refine (Finset.inf'_le _ hi).trans ?_
    rw [hheight, he, mul_assoc]
  · refine Finset.le_inf' _ _ fun j hj => ?_
    rw [hheight, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo j hj) (Int.natCast_nonneg D)

def coeffHom {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    LaurentSeries R →+* LaurentSeries T where
  toFun x := x.map f
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom

def dil (hD : 0 < D) : LaurentSeries Ω →+* LaurentSeries Ω :=
  embDomainRingHom (AddMonoidHom.mulLeft (D : ℤ))
    (mul_right_injective₀ (by positivity : (D : ℤ) ≠ 0))
    (fun _ _ => mul_le_mul_iff_right₀ (by positivity : 0 < (D : ℤ)))

def dilE (hD : 0 < D) : ℤ ↪o ℤ where
  toFun i := D*i
  inj' := mul_right_injective₀ (by positivity : (D:ℤ) ≠ 0)
  map_rel_iff' := mul_le_mul_iff_right₀ (by positivity : 0 < (D:ℤ))

theorem dil_at (hD : 0 < D) (a : LaurentSeries Ω) (i : ℤ) :
    (dil hD a).coeff (D * i) = a.coeff i :=
  embDomain_coeff (f := dilE hD) (a := i) (x := a)

theorem dil_below (hD : 0 < D) (a : LaurentSeries Ω) (i : ℤ)
    (hi : i < D * a.order) : (dil hD a).coeff i = 0 := by
  by_contra h
  let e := dilE hD
  have h1 : i ∈ (embDomain e a).support := h
  obtain ⟨j,hj,rfl⟩ := support_embDomain_subset h1
  exact hi.not_ge (e.monotone (order_le_of_coeff_ne_zero hj))

def changeVar (hD : 0 < D) (n : ℤ) : Polynomial (LaurentSeries Ω) →+* S Ω :=
  Polynomial.eval₂RingHom ((coeffHom Polynomial.C).comp (dil hD)) (single n Polynomial.X)

theorem exp_change (hD : 0 < D) (n : ℤ) (p : Polynomial (LaurentSeries Ω)) (t : ℤ) :
    (changeVar hD n p).coeff t =
      ∑ i ∈ p.support, Polynomial.monomial i ((dil hD (p.coeff i)).coeff (t - n*i)) := by
  change (Polynomial.eval₂ ((coeffHom Polynomial.C).comp (dil hD)) (single n Polynomial.X) p : S Ω).coeff t = _
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def,coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [single_pow,coeff_mul_single, ← Polynomial.C_mul_X_pow_eq_monomial,
    nsmul_eq_mul,mul_comm (i:ℤ)]
  rfl

theorem change_spec (hD : 0 < D) (n : ℤ) {p : Polynomial (LaurentSeries Ω)}
    (hp : p ≠ 0) :
    changeVar hD n p ≠ 0 ∧ (changeVar hD n p).order = w D p n ∧
      (changeVar hD n p).leadingCoeff = B D p n := by
  have hlo (i : ℕ) (_hi : i ∈ p.support) (t : ℤ) (ht : t < height D p n i) :
      (dil hD (p.coeff i)).coeff (t - n*i) = 0 := by
    apply dil_below
    unfold height at ht
    omega
  have hu : (changeVar hD n p).coeff (w D p n) = B D p n := by
    rw [exp_change,B]
    apply Finset.sum_congr rfl
    intro i hi
    split
    · next he =>
      rw [← he, height,add_sub_cancel_right, dil_at,leadingCoeff_eq]
    · next he =>
      rw [hlo i hi _ (lt_of_le_of_ne (w_le _ _ (Polynomial.mem_support_iff.mp hi)) (Ne.symm he))]
  have hn : (changeVar hD n p).coeff (w D p n) ≠ 0 := hu ▸ B_ne D n hp
  have hc : changeVar hD n p ≠ 0 := by intro h;rw [h] at hn;exact hn rfl
  have he : (changeVar hD n p).order = w D p n := by
    refine le_antisymm (order_le_of_coeff_ne_zero hn) (le_of_not_gt ?_)
    intro ht
    apply coeff_order_eq_zero.not.mpr hc
    rw [exp_change]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hlo i hi _ (ht.trans_le (w_le _ _ (Polynomial.mem_support_iff.mp hi))),map_zero]
  exact ⟨hc,he,by rw [leadingCoeff_eq,he,hu]⟩

private theorem first_prod (a b : Polynomial Ω) :
    (a * (Polynomial.X * Polynomial.derivative b)).coeff
      (a.natTrailingDegree + b.natTrailingDegree) =
    a.trailingCoeff * (b.trailingCoeff * b.natTrailingDegree) := by
  have hc (j : ℕ) : (Polynomial.X * Polynomial.derivative b).coeff j = b.coeff j * (j : Ω) := by
    cases j with
    | zero => simp
    | succ j => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,Nat.cast_succ]
  rw [Polynomial.coeff_mul,Finset.sum_eq_single (a.natTrailingDegree,b.natTrailingDegree)]
  · rw [hc];rfl
  · rintro ⟨i,j⟩ h hn
    change a.coeff i * (Polynomial.X * Polynomial.derivative b).coeff j = 0
    rw [hc]
    have hij : i + j = _ := Finset.HasAntidiagonal.mem_antidiagonal.mp h
    by_cases hi : i < a.natTrailingDegree
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi,zero_mul]
    by_cases hj : j < b.natTrailingDegree
    · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj,zero_mul,mul_zero]
    exact (hn (Prod.ext (by dsimp; omega) (by dsimp; omega))).elim
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

section
variable [CharZero Ω]

theorem proportional {a b : Polynomial Ω} (ha : a ≠ 0) (hb : b ≠ 0)
    (r s : ℤ) (h : (r • a) * Polynomial.derivative b =
      Polynomial.derivative a * (s • b)) :
    r * (b.natTrailingDegree : ℤ) = s * (a.natTrailingDegree : ℤ) := by
  have he : r • (a * (Polynomial.X * Polynomial.derivative b)) =
      s • (b * (Polynomial.X * Polynomial.derivative a)) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc s]
    linear_combination Polynomial.X * h
  have hh := congrArg (fun p : Polynomial Ω =>
    p.coeff (a.natTrailingDegree + b.natTrailingDegree)) he
  rw [AddMonoidAlgebra.coeff_smul_apply,AddMonoidAlgebra.coeff_smul_apply,first_prod,add_comm,first_prod,
    zsmul_eq_mul,zsmul_eq_mul] at hh
  apply Int.cast_injective (α := Ω)
  push_cast
  apply mul_left_cancel₀ (mul_ne_zero (Polynomial.trailingCoeff_ne_zero.mpr ha)
    (Polynomial.trailingCoeff_ne_zero.mpr hb))
  linear_combination hh

omit [CharZero Ω] in
private theorem lower_prod (u v f g : S Ω) (hu : u.support ⊆ f.support)
    (hv : v.support ⊆ g.support) {i : ℤ} (hi : i < f.order + g.order) :
    (u*v).coeff i = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ h
  obtain ⟨ha,hb,hab⟩ := Finset.mem_antidiagonal.mp h
  have h1 : f.order ≤ a := order_le_of_coeff_ne_zero (hu ha)
  have h2 : g.order ≤ b := order_le_of_coeff_ne_zero (hv hb)
  change a + b = i at hab
  omega

def scale (hD : 0 < D) (x : LaurentSeries Ω) : S Ω := coeffHom Polynomial.C (dil hD x)

omit [CharZero Ω] in
theorem dz_scale (hD : 0 < D) (x : LaurentSeries Ω) : Dz (scale hD x) = 0 := by
  apply HahnSeries.ext
  funext i
  rw [coeff_Dz]
  exact Polynomial.derivative_C

omit [CharZero Ω] in
theorem family_eval (hD : 0 < D) (x y : LaurentSeries Ω) (n : ℤ) (P : A Ω) :
    changeVar hD n (family P x y) =
      MvPolynomial.aeval ![scale hD x,scale hD y + single n Polynomial.X] P := by
  unfold family
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C,alg_eq,
      Polynomial.algebraMap_apply, LaurentSeries.algebraMap_apply]
    change Polynomial.eval₂ _ _ _ = _
    rw [Polynomial.eval₂_C,RingHom.comp_apply]
    have he : dil hD (HahnSeries.C c) = HahnSeries.C c := by
      change embDomain (dilE hD) (single 0 c) = single 0 c
      rw [embDomain_single]
      change single (D*(0:ℤ)) c = _
      rw [mul_zero]
    rw [he,C_apply]
    exact HahnSeries.map_single (Polynomial.C (R := Ω)).toZeroHom
  | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,map_add]
  | mul_X _ i h =>
    rw [map_mul,map_mul,h,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    fin_cases i
    · exact congrArg (_ * ·) (Polynomial.eval₂_C _ _)
    · apply congrArg (_ * ·)
      change changeVar hD n (Polynomial.C y + Polynomial.X) = scale hD y + single n Polynomial.X
      rw [map_add]
      exact congrArg₂ (· + ·) (Polynomial.eval₂_C _ _) (Polynomial.eval₂_X _ _)

theorem jac_constraints (hD : 0 < D) {x : LaurentSeries Ω} (hx : x.order < 0)
    (y : LaurentSeries Ω) (P Q : A Ω) (hj : IsUnit (jac P Q)) (n : ℤ)
    (hp : family P x y ≠ 0) (hq : family Q x y ≠ 0) :
    let p := family P x y
    let q := family Q x y
    w D p n + w D q n ≤ D * x.order + n ∧
    (w D p n + w D q n < D * x.order + n →
      w D p n * (B D q n).natTrailingDegree = w D q n * (B D p n).natTrailingDegree) := by
  intro p q
  let f := changeVar hD n p
  let g := changeVar hD n q
  obtain ⟨hfn,hfo,hfl⟩ := change_spec hD n hp
  obtain ⟨hgn,hgo,hgl⟩ := change_spec hD n hq
  let r := (D : ℤ) * x.order
  obtain ⟨c,hc⟩ : ∃ c : Ω, jac P Q = MvPolynomial.C c :=
    ⟨_,MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hj).2⟩
  have hc0 : Polynomial.C c ≠ 0 := by
    have h : c ≠ 0 := fun h => hj.ne_zero (by rw [hc,h,map_zero])
    exact Polynomial.C_ne_zero.mpr h
  have he (i : ℤ) : (Ds f * Dz g - Dz f * Ds g).coeff i =
      Polynomial.C c * ((i-n) • Polynomial.C ((dil hD x).coeff (i-n))) := by
    dsimp only [f,g,p,q]
    rw [family_eval, family_eval, jac_chain, hc, MvPolynomial.aeval_C, alg_eq,
      map_add, dz_scale, dz_scale,Dz_single, Polynomial.derivative_X, zero_add,
      zero_mul,sub_zero,coeff_single_mul,sub_zero,coeff_mul_single,coeff_Ds,mul_one]
    rfl
  have hne : (Ds f * Dz g - Dz f * Ds g).coeff (r+n) ≠ 0 := by
    rw [he,add_sub_cancel_right,dil_at]
    have ht : x ≠ 0 := by intro h; simp [h] at hx
    have hr : r < 0 := mul_neg_of_pos_of_neg (by positivity) hx
    exact mul_ne_zero hc0 (smul_ne_zero hr.ne
      (Polynomial.C_ne_zero.mpr (coeff_order_eq_zero.not.mpr ht)))
  have hh : f.order + g.order ≤ r+n := by
    by_contra! hh
    apply hne
    rw [coeff_sub,lower_prod _ _ _ _ (Ds_support f) (Dz_support g) hh,
      lower_prod _ _ _ _ (Dz_support f) (Ds_support g) hh,sub_zero]
  have hf : f.order = w D p n := hfo
  have hg : g.order = w D q n := hgo
  have hb : f.coeff f.order = B D p n := by rw [← leadingCoeff_eq]; exact hfl
  have hb' : g.coeff g.order = B D q n := by rw [← leadingCoeff_eq]; exact hgl
  refine ⟨by rw [← hf,← hg];exact hh, ?_⟩
  intro ht
  rw [← hf,← hg] at ht ⊢
  have hz := he (f.order+g.order)
  rw [dil_below hD x _ (by omega),map_zero,smul_zero,mul_zero,coeff_sub,
    lead _ _ _ _ (Ds_support f) (Dz_support g), lead _ _ _ _ (Dz_support f) (Ds_support g),
    coeff_Ds,coeff_Dz,coeff_Dz,coeff_Ds,hb,hb'] at hz
  exact proportional (B_ne _ _ hp) (B_ne _ _ hq) _ _ (sub_eq_zero.mp hz)
end

abbrev inc (Ω : Type*) [Field Ω] := algebraMap (Polynomial Ω) (RatFunc Ω)
abbrev extS (Ω : Type*) [Field Ω] := coeffHom (inc Ω)

theorem ext_coeff (a : S Ω) (i : ℤ) : (extS Ω a).coeff i = inc Ω (a.coeff i) := rfl

theorem ext_spec (a : S Ω) (ha : a ≠ 0) :
    extS Ω a ≠ 0 ∧ (extS Ω a).order = a.order ∧
    (extS Ω a).leadingCoeff = inc Ω a.leadingCoeff := by
  have hn : (extS Ω a).coeff a.order ≠ 0 := by
    rw [ext_coeff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (coeff_order_eq_zero.not.mpr ha)
  have hu : extS Ω a ≠ 0 := by intro h; rw [h] at hn; exact hn rfl
  have he : (extS Ω a).order = a.order := by
    refine le_antisymm (order_le_of_coeff_ne_zero hn) (le_of_not_gt ?_)
    intro h
    apply coeff_order_eq_zero.not.mpr hu
    rw [ext_coeff,coeff_eq_zero_of_lt_order h,map_zero]
  exact ⟨hu,he,by rw [leadingCoeff_eq,he,ext_coeff,leadingCoeff_eq]⟩

variable {k : Type*} [Field k] [Algebra k Ω]

def shifted (hD : 0 < D) (x y : LaurentSeries Ω) (n : ℤ)
    (τ : A k →ₐ[k] A Ω) : A k →ₐ[k] LaurentSeries (RatFunc Ω) where
  toRingHom := (extS Ω).comp
    ((MvPolynomial.aeval ![scale hD x,scale hD y + single n Polynomial.X]).toRingHom.comp
      τ.toRingHom)
  commutes' a := by
    change extS Ω (MvPolynomial.aeval _ (τ _)) = _
    rw [τ.commutes, IsScalarTower.algebraMap_apply k Ω (A Ω), MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, alg_eq,
      HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C,C_apply]
    have he : algebraMap k (RatFunc Ω) a = RatFunc.C (algebraMap k Ω a) := by
      rw [IsScalarTower.algebraMap_apply k Ω (RatFunc Ω)]
      rfl
    rw [he,← RatFunc.algebraMap_C]
    exact HahnSeries.map_single (inc Ω).toZeroHom

theorem shifted_eq (hD : 0 < D) (x y : LaurentSeries Ω) (n : ℤ)
    (τ : A k →ₐ[k] A Ω) (H : A k) :
    shifted hD x y n τ H = extS Ω (changeVar hD n (family (τ H) x y)) := by
  rw [family_eval];rfl

theorem lift_path (hD : 0 < D) {x y : LaurentSeries Ω} (hx : x.order < 0)
    (hy : x.order ≤ y.order) (n : ℤ) (τ : A k →ₐ[k] A Ω) (hτ : Function.Injective τ) :
    ∃ φ : L k →ₐ[k] LaurentSeries (RatFunc Ω),
      (∀ H : A k, φ (emb k H) = shifted hD x y n τ H) ∧
      ∀ H : A k, H ≠ 0 →
        (φ (emb k H)).order = w D (family (τ H) x y) n ∧
        (φ (emb k H)).leadingCoeff = inc Ω (B D (family (τ H) x y) n) := by
  have hg (H : A k) (hH : H ≠ 0) :
      shifted hD x y n τ H ≠ 0 ∧
      (shifted hD x y n τ H).order = w D (family (τ H) x y) n ∧
      (shifted hD x y n τ H).leadingCoeff = inc Ω (B D (family (τ H) x y) n) := by
    have h' := (family_min (τ H) x y ((map_ne_zero_iff τ hτ).mpr hH) hx rfl hy).1
    obtain ⟨hc,ho,hl⟩ := change_spec hD n h'
    obtain ⟨he,he',he''⟩ := ext_spec _ hc
    rw [shifted_eq]
    exact ⟨he,he'.trans ho,he''.trans (congrArg _ hl)⟩
  have hin : Function.Injective (shifted hD x y n τ) := by
    intro a b hab
    by_contra he
    exact (hg (a-b) (sub_ne_zero.mpr he)).1 (by rw [map_sub,hab,sub_self])
  let φ : L k →ₐ[k] LaurentSeries (RatFunc Ω) := IsFractionRing.liftAlgHom hin
  have hφ (H : A k) : φ (emb k H) = shifted hD x y n τ H := by
    unfold φ
    rw [IsFractionRing.liftAlgHom_apply,emb,IsFractionRing.lift_algebraMap]
    rfl
  exact ⟨φ,hφ,fun H hH => by rw [hφ];exact (hg H hH).2⟩

theorem min_coords (hD : 0 < D) {x y : LaurentSeries Ω} (hx : x.order < 0)
    (hy : x.order ≤ y.order) {n : ℤ} (hn : (D:ℤ)*x.order < n)
    (τ : A k →ₐ[k] A Ω) (h0 : ∃ i : Fin 2, τ (MvPolynomial.X i) = MvPolynomial.X 0)
    (hs : ∀ i : Fin 2, τ (MvPolynomial.X i) = MvPolynomial.X 0 ∨ τ (MvPolynomial.X i) = MvPolynomial.X 1)
    (φ : L k →ₐ[k] LaurentSeries (RatFunc Ω))
    (hφ : ∀ H : A k, φ (emb k H) = shifted hD x y n τ H) :
    let z := fun i : Fin 2 => emb k (MvPolynomial.X i)
    ∃ m : ℤ, m < 0 ∧ (∀ i, m ≤ (φ (z i)).order) ∧ (∃ i, (φ (z i)).order = m) ∧
      ∀ i, (φ (z i)).order = m → ∃ c : Ω, c ≠ 0 ∧ (φ (z i)).leadingCoeff = RatFunc.C c := by
  classical
  intro z
  let u := fun i : Fin 2 => if τ (MvPolynomial.X i) = MvPolynomial.X 0 then x else y
  have hu (i : Fin 2) : x.order ≤ (u i).order := by unfold u; split <;> first | exact hy | exact le_rfl
  have hcoeff (i : Fin 2) (j : ℤ) (hj : j < n) :
      (φ (z i)).coeff j = RatFunc.C ((dil hD (u i)).coeff j) := by
    rw [show z i = _ from rfl, hφ, shifted_eq, family_eval, ext_coeff, ← RatFunc.algebraMap_C]
    by_cases hi : τ (MvPolynomial.X i) = MvPolynomial.X 0
    · rw [hi, MvPolynomial.aeval_X, show u i = x from ite_eq_left hi, Matrix.cons_val_zero]
      rfl
    · rw [(hs i).resolve_left hi, MvPolynomial.aeval_X, show u i = y from ite_eq_right hi]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, coeff_add, coeff_single_of_ne hj.ne, add_zero]
      rfl
  let m := (D : ℤ) * x.order
  have hm : m < 0 := mul_neg_of_pos_of_neg (by positivity) hx
  have hl (i : Fin 2) : m ≤ (φ (z i)).order := by
    by_contra! h
    have hne : φ (z i) ≠ 0 := by intro e; rw [e, order_zero] at h; exact hm.not_ge h.le
    apply coeff_order_eq_zero.not.mpr hne
    rw [hcoeff i _ (h.trans hn), dil_below hD _ _ (h.trans_le
      (mul_le_mul_of_nonneg_left (hu i) (Nat.cast_nonneg D))), map_zero]
  refine ⟨m, hm, hl, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h0
    refine ⟨i, le_antisymm (order_le_of_coeff_ne_zero ?_) (hl i)⟩
    rw [hcoeff i _ hn, show u i = x from ite_eq_left hi, dil_at]
    have hne : x ≠ 0 := by intro e; simp [e] at hx
    exact (map_ne_zero_iff _ RatFunc.C_injective).mpr (coeff_order_eq_zero.not.mpr hne)
  · intro i hi
    have he : (φ (z i)).leadingCoeff = RatFunc.C ((dil hD (u i)).coeff m) := by
      rw [leadingCoeff_eq, hi, hcoeff i _ hn]
    refine ⟨_, ?_, he⟩
    intro e
    rw [e, map_zero] at he
    rw [leadingCoeff_eq_zero.mp he, order_zero] at hi
    exact hm.ne hi.symm


end FibreGrid
end
noncomputable section
namespace FibreGrid
open Polynomial hiding map_ne_zero
variable {κ : Type*} [Field κ]

theorem trailing_ratio {U V : Polynomial κ} (hu : U ≠ 0) (hv : V ≠ 0) :
    let R := algebraMap (Polynomial κ) (RatFunc κ) U / algebraMap (Polynomial κ) (RatFunc κ) V
    (U.natTrailingDegree:ℤ) - V.natTrailingDegree =
      (R.num.natTrailingDegree:ℤ) - R.denom.natTrailingDegree := by
  intro R
  have hr : R ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hu) (RatFunc.algebraMap_ne_zero hv)
  have hcross : R.num * V = U * R.denom := by
    apply IsFractionRing.injective (Polynomial κ) (RatFunc κ)
    rw [map_mul, map_mul]
    exact (div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R))
      (RatFunc.algebraMap_ne_zero hv)).mp R.num_div_denom
  have he := congrArg Polynomial.natTrailingDegree hcross
  rw [natTrailingDegree_mul (RatFunc.num_ne_zero hr) hv,
    natTrailingDegree_mul hu R.denom_ne_zero] at he
  omega

theorem transcendental_ratio {U V : Polynomial κ} (hu : U ≠ 0) (hv : V ≠ 0)
    (hne : U.natTrailingDegree ≠ V.natTrailingDegree) :
    Transcendental κ
      (algebraMap (Polynomial κ) (RatFunc κ) U / algebraMap (Polynomial κ) (RatFunc κ) V) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c, hc⟩
  have he := trailing_ratio hu hv
  dsimp only at he
  rw [hc, RatFunc.num_C, RatFunc.denom_C, natTrailingDegree_C, natTrailingDegree_one] at he
  omega

-- This construction specializes the valuation argument used in our
-- two-pole proof, following PJOnePole.crit_value_root by Daniil Kiselev
-- (AuditGeneratorOnePole.CriticalValues, commit 7ac2df3d5).
-- A zero of a transcendental parameter can be chosen by extending the
-- proper principal ideal of the parameter in its polynomial subalgebra.
private theorem simple_zero {L : Type*} [Field L] [Algebra κ L] {t : L}
    (ht : Transcendental κ t) :
    ∃ V : ValuationSubring L, V.valuation.IsTrivialOn κ ∧ V.valuation t < 1 := by
  classical
  let A := (Algebra.adjoin κ {t}).toSubring
  have htA : t ∈ A := Algebra.subset_adjoin rfl
  let I : Ideal A := Ideal.span {⟨t, htA⟩}
  have hI : I ≠ ⊤ := by
    intro htop
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨⟨u, hu⟩, hu'⟩ := isUnit_iff_exists_inv.mp htop
    have hmem : u ∈ Algebra.adjoin κ {t} := hu
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    change aeval t q = u at hq
    apply not_isUnit_X (R := κ)
    refine IsUnit.of_mul_eq_one q ?_
    apply transcendental_iff_injective.mp ht
    rw [map_mul, aeval_X, hq, map_one]
    exact congrArg Subtype.val hu'
  obtain ⟨V, hV, hIV⟩ := I.image_subset_nonunits_valuationSubring hI
  refine ⟨V, ⟨?_⟩, ?_⟩
  · intro c hc
    have hb (x : κ) : V.valuation (algebraMap κ L x) ≤ 1 := by
      rw [V.valuation_le_one_iff]
      exact hV ((Algebra.adjoin κ {t}).algebraMap_mem x)
    refine le_antisymm (hb c) ?_
    have he : V.valuation (algebraMap κ L c) * V.valuation (algebraMap κ L c⁻¹) = 1 := by
      rw [← Valuation.map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    exact he.ge.trans (mul_le_of_le_one_right' (hb c⁻¹))
  · rw [← ValuationSubring.mem_nonunits_iff]
    exact hIV ⟨⟨t, htA⟩, Ideal.subset_span rfl, rfl⟩

private theorem zero_order {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc κ) Γ) [v.IsTrivialOn κ] (hx : v RatFunc.X < 1)
    {r : RatFunc κ} :
    (0 < r.num.natTrailingDegree → v r < 1) ∧
    (0 < r.denom.natTrailingDegree → 1 < v r) := by
  let ι := algebraMap (Polynomial κ) (RatFunc κ)
  have hle (p : Polynomial κ) : v (ι p) ≤ 1 :=
    valuation_le_one_of_valuation_X_le_one κ hx.le p
  have hlt (p : Polynomial κ) (h : 0 < p.natTrailingDegree) : v (ι p) < 1 := by
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr (coeff_eq_zero_of_lt_natTrailingDegree h)
    rw [hq, map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle q)) (by rwa [RatFunc.algebraMap_X])
  have hbad (h₁ : v (ι r.num) < 1) (h₂ : v (ι r.denom) < 1) : False := by
    obtain ⟨u, w, huw⟩ := r.isCoprime_num_denom
    have h : v (ι (u*r.num+w*r.denom)) < 1 := by
      rw [map_add]
      refine v.map_add_lt ?_ ?_
      · rw [map_mul, Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle u)) h₁
      · rw [map_mul, Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hle w)) h₂
    rw [huw, map_one, map_one] at h
    exact lt_irrefl _ h
  have he : v (ι r.num) = v r * v (ι r.denom) := by
    rw [← Valuation.map_mul, ← (div_eq_iff (RatFunc.algebraMap_ne_zero r.denom_ne_zero)).mp
      r.num_div_denom]
  constructor
  · intro hn
    have h := hlt _ hn
    by_contra! hr
    exact hbad h ((le_mul_of_one_le_left' hr).trans_lt (he.symm.trans_lt h))
  · intro hd
    have h := hlt _ hd
    by_contra! hr
    exact hbad (he.trans_lt ((mul_le_of_le_one_left' hr).trans_lt h)) h

private theorem pole_identity {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc κ) Γ) [v.IsTrivialOn κ]
    {R : RatFunc κ} {a b : Polynomial κ} {d : ℕ} {c : κ}
    (hr : 1 < v R) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : RatFunc.X ^ d * aeval R a = RatFunc.C c * aeval R b) :
    v RatFunc.X ^ d * v R ^ a.natDegree = v R ^ b.natDegree := by
  have he := congrArg v h
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    ← RatFunc.algebraMap_eq_C, Valuation.IsTrivialOn.eq_one _ hc, one_mul,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X R hr ha,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X R hr hb] at he
  exact he

-- At the zero of X, S has a pole and hence deg b < deg a.
-- At a pole of R, X cannot vanish, so deg a ≤ deg b.
theorem rational_absurd {R S : RatFunc κ} {a b : Polynomial κ} {d : ℕ} {c e : κ}
    (hR : Transcendental κ R) (_hS : Transcendental κ S)
    (hr : R.denom.natTrailingDegree < R.num.natTrailingDegree)
    (hs : S.num.natTrailingDegree < S.denom.natTrailingDegree)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : 0 < d) (hc : c ≠ 0) (he : e ≠ 0)
    (h₁ : RatFunc.X ^ d * aeval R a = RatFunc.C c * aeval R b)
    (h₂ : RatFunc.X ^ d * aeval S a = RatFunc.C e * aeval S b) : False := by
  have hdeg : b.natDegree < a.natDegree := by
    obtain ⟨V, hV, hX⟩ := simple_zero (RatFunc.transcendental_X (K := κ))
    let _ := hV
    have hv : 1 < V.valuation S :=
      (zero_order V.valuation hX (r := S)).2 (lt_of_le_of_lt (Nat.zero_le _) hs)
    have eq := pole_identity V.valuation hv ha hb he h₂
    apply (pow_lt_pow_iff_right₀ hv).mp
    rw [← eq]
    exact mul_lt_of_lt_one_left (pow_pos (zero_lt_one.trans hv) _)
      (pow_lt_one₀ zero_le hX hd.ne')
  have ht : Transcendental κ R⁻¹ := by
    intro h
    exact hR (by simpa only [inv_inv] using h.inv)
  obtain ⟨V, hV, hzero⟩ := simple_zero ht
  let _ := hV
  have hr0 : R ≠ 0 := fun h => hR (h.symm ▸ isAlgebraic_zero)
  have hv : 1 < V.valuation R := by
    rw [Valuation.map_inv] at hzero
    exact (inv_lt_one₀ (V.valuation.pos_iff.mpr hr0)).mp hzero
  have hX : 1 ≤ V.valuation RatFunc.X := by
    by_contra! hx
    exact hv.not_ge ((zero_order V.valuation hx (r := R)).1
      (lt_of_le_of_lt (Nat.zero_le _) hr)).le
  have eq := pole_identity V.valuation hv ha hb hc h₁
  exact (pow_lt_pow_right₀ hv hdeg).not_ge
    ((le_mul_of_one_le_left' (one_le_pow₀ hX)).trans_eq eq)

end FibreGrid
end

noncomputable section
namespace FibreGrid
variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra k L]
open Polynomial hiding map_ne_zero
theorem repr2 (F s : L) (h : IntermediateField.adjoin k ({F,s} : Set L) = ⊤)
    (H : L) (hH : H ≠ 0) :
    ∃ P Q : Polynomial (Polynomial k), P ≠ 0 ∧ Q ≠ 0 ∧
      H = P.eval₂ (aeval F).toRingHom s / Q.eval₂ (aeval F).toRingHom s := by
  have hgen (x : L) (hx : x ∈ Algebra.adjoin k ({F,s} : Set L)) :
      ∃ p : Polynomial (Polynomial k), p.eval₂ (aeval F).toRingHom s = x := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact ⟨C X, by rw [eval₂_C]; exact aeval_X _⟩
      · exact ⟨X, eval₂_X _ _⟩
    | algebraMap r => exact ⟨C (C r), by rw [eval₂_C]; exact aeval_C _ _⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨a,rfl⟩ := h₁
      obtain ⟨b,rfl⟩ := h₂
      exact ⟨a+b, eval₂_add _ _⟩
    | mul x y _ _ h₁ h₂ =>
      obtain ⟨a,rfl⟩ := h₁
      obtain ⟨b,rfl⟩ := h₂
      exact ⟨a*b, eval₂_mul _ _⟩
  obtain ⟨a,ha,b,hb,e⟩ := IntermediateField.mem_adjoin_iff_div.mp
    (show H ∈ IntermediateField.adjoin k ({F,s} : Set L) by rw [h]; trivial)
  obtain ⟨P,rfl⟩ := hgen _ ha
  obtain ⟨Q,rfl⟩ := hgen _ hb
  exact ⟨P, Q, fun h => hH (by simp [e,h]), fun h => hH (by simp [e,h]), e⟩

theorem phi_repr2 {A : Type*} [Field A] [Algebra k A] (φ : L →ₐ[k] A)
    (F s : L) (P : Polynomial (Polynomial k)) :
    φ (P.eval₂ (aeval F).toRingHom s) = P.eval₂ (aeval (φ F)).toRingHom (φ s) := by
  rw [← AlgHom.coe_toRingHom, hom_eval₂]
  have e : φ.toRingHom.comp (aeval F : Polynomial k →ₐ[k] L).toRingHom =
      (aeval (φ F)).toRingHom := by
    ext x <;> simp [φ.commutes]
  exact congrArg (fun f : Polynomial k →+* A => P.eval₂ f (φ s)) e

private theorem read_coeff {M : Type*} [Field M] {z : LaurentSeries M} {i : ℤ} {c : M}
    (h : z.coeff i = c) (hc : c ≠ 0) (hl : ∀ t < i, z.coeff t = 0) :
    z.order = i ∧ z.leadingCoeff = c := by
  have hz : z ≠ 0 := by intro hz; apply hc; rw [← h, hz]; rfl
  have he : z.order = i := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (h.trans_ne hc))
    (le_of_not_gt (fun ht => HahnSeries.coeff_order_eq_zero.not.mpr hz (hl _ ht)))
  exact ⟨he, by rw [HahnSeries.leadingCoeff_eq, he, h]⟩

private theorem read_pow {M : Type*} [Field M] (z : LaurentSeries M) (i : ℕ) :
    (z ^ i).leadingCoeff = z.leadingCoeff ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]

theorem read_zero {R M : Type*} [CommRing R] [Field M]
    (f : R →+* LaurentSeries M) (g : R →+* M)
    (h : ∀ r : R, (f r).order = 0 ∧ (f r).leadingCoeff = g r)
    {z : LaurentSeries M} (hz : z.order = 0)
    (P : Polynomial R) (hP : P.eval₂ g z.leadingCoeff ≠ 0) :
    (P.eval₂ f z).order = 0 ∧ (P.eval₂ f z).leadingCoeff = P.eval₂ g z.leadingCoeff := by
  have ht (i : ℕ) : (f (P.coeff i) * z ^ i).order = 0 := by
    by_cases he : f (P.coeff i) * z ^ i = 0
    · simp [he]
    rw [HahnSeries.order_mul (left_ne_zero_of_mul he) (right_ne_zero_of_mul he), (h _).1,
      HahnSeries.order_pow, hz, smul_zero, add_zero]
  refine read_coeff ?_ hP ?_
  · rw [eval₂_eq_sum, eval₂_eq_sum, sum_def, sum_def, HahnSeries.coeff_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← ht i, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_mul, read_pow, (h _).2]
  · intro t ht'
    rw [eval₂_eq_sum, sum_def, HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero (fun i _ => HahnSeries.coeff_eq_zero_of_lt_order (ht'.trans_eq (ht i).symm))

theorem read_aeval_zero {M : Type*} [Field M] [Algebra k M]
    {z : LaurentSeries M} (hz : z.order = 0) (ht : Transcendental k z.leadingCoeff)
    (P : Polynomial k) :
    (aeval z P).order = 0 ∧ (aeval z P).leadingCoeff = aeval z.leadingCoeff P := by
  by_cases hp : P = 0
  · simp [hp]
  have hn : aeval z.leadingCoeff P ≠ 0 := fun e => ht ⟨P,hp,e⟩
  apply read_zero (algebraMap k (LaurentSeries M)) (algebraMap k M) _ hz P hn
  intro r
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C,
    HahnSeries.leadingCoeff_eq, HahnSeries.order_C,
    HahnSeries.C_apply]
  simp

private theorem read_neg {R M : Type*} [CommRing R] [Field M]
    (f : R →+* LaurentSeries M) (g : R →+* M)
    (h : ∀ r : R, r ≠ 0 → (f r).order = 0 ∧ (f r).leadingCoeff = g r ∧ g r ≠ 0)
    {z : LaurentSeries M} (hz : z.order < 0)
    (P : Polynomial R) (hP : P ≠ 0) :
    (P.eval₂ f z).order = P.natDegree * z.order ∧
    (P.eval₂ f z).leadingCoeff = g P.leadingCoeff * z.leadingCoeff ^ P.natDegree := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hc := leadingCoeff_ne_zero.mpr hP
  have hd : P.natDegree ∈ P.support := mem_support_iff.mpr hc
  have ht (i : ℕ) (hi : i ∈ P.support) :
      (f (P.coeff i) * z ^ i).order = i * z.order := by
    obtain ⟨h₁,h₂,h₃⟩ := h _ (mem_support_iff.mp hi)
    have hn' := HahnSeries.leadingCoeff_ne_zero.mp (h₂.trans_ne h₃)
    rw [HahnSeries.order_mul hn' (pow_ne_zero _ hn), h₁, HahnSeries.order_pow, nsmul_eq_mul, zero_add]
  refine read_coeff ?_ (mul_ne_zero (h _ hc).2.2 (pow_ne_zero _
    (HahnSeries.leadingCoeff_ne_zero.mpr hn))) ?_
  · rw [eval₂_eq_sum, sum_def, HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem _ hd]
    · rw [← ht _ hd, ← HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_mul, read_pow,
        coeff_natDegree, (h _ hc).2.1]
    · intro i hi hi'
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [ht _ hi]
      exact mul_lt_mul_of_neg_right (Nat.cast_lt.mpr
        (lt_of_le_of_ne (le_natDegree_of_ne_zero (mem_support_iff.mp hi)) hi')) hz
  · intro t ht'
    rw [eval₂_eq_sum, sum_def, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero
    intro i hi
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [ht _ hi]
    exact ht'.trans_le (mul_le_mul_of_nonpos_right (Nat.cast_le.mpr
      (le_natDegree_of_ne_zero (mem_support_iff.mp hi))) hz.le)
theorem read_at (Ω : Type*) [Field Ω] [Algebra k Ω] (F s : L)
    (h : IntermediateField.adjoin k ({F,s} : Set L) = ⊤)
    (H : L) (hH : H ≠ 0) :
    ∃ (d : ℤ) (a b : Polynomial Ω), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ (φ : L →ₐ[k] LaurentSeries (RatFunc Ω)), (φ F).order < 0 → (φ s).order = 0 →
      Transcendental Ω (φ s).leadingCoeff →
      (φ H).order = d * (φ F).order ∧
      (φ H).leadingCoeff * Polynomial.aeval (φ s).leadingCoeff b =
        (φ F).leadingCoeff ^ d * Polynomial.aeval (φ s).leadingCoeff a := by
  obtain ⟨P,Q,hP,hQ,hrepr⟩ := repr2 s F (k := k) (by rw [Set.pair_comm]; exact h) H hH
  refine ⟨(P.natDegree : ℤ) - Q.natDegree, P.leadingCoeff.map (algebraMap k Ω),
    Q.leadingCoeff.map (algebraMap k Ω), Polynomial.map_ne_zero (leadingCoeff_ne_zero.mpr hP),
    Polynomial.map_ne_zero (leadingCoeff_ne_zero.mpr hQ), ?_⟩
  intro φ hF hs ht
  have htr : Transcendental k (φ s).leadingCoeff := by
    rintro ⟨p,hp,he⟩
    exact ht ⟨p.map (algebraMap k Ω), Polynomial.map_ne_zero hp,
      by rw [aeval_map_algebraMap, he]⟩
  let f := (aeval (φ s) : Polynomial k →ₐ[k] _).toRingHom
  let g := (aeval (φ s).leadingCoeff : Polynomial k →ₐ[k] _).toRingHom
  have hfg (p : Polynomial k) (hp : p ≠ 0) :
      (f p).order = 0 ∧ (f p).leadingCoeff = g p ∧ g p ≠ 0 :=
    ⟨(read_aeval_zero hs htr p).1, (read_aeval_zero hs htr p).2, fun e => htr ⟨p,hp,e⟩⟩
  have hmul : φ H * Q.eval₂ f (φ F) = P.eval₂ f (φ F) := by
    have hd : Q.eval₂ (aeval s).toRingHom F ≠ 0 := fun he => hH (by rw [hrepr, he, div_zero])
    have he := congrArg φ ((eq_div_iff hd).mp hrepr)
    rwa [map_mul, phi_repr2, phi_repr2] at he
  have hf : φ F ≠ 0 := by intro e; simp [e] at hF
  have hff := HahnSeries.leadingCoeff_ne_zero.mpr hf
  obtain ⟨hvP,heP⟩ := read_neg f g hfg hF _ hP
  obtain ⟨hvQ,heQ⟩ := read_neg f g hfg hF _ hQ
  have hneQ := HahnSeries.leadingCoeff_ne_zero.mp (heQ.trans_ne
    (mul_ne_zero (hfg _ (leadingCoeff_ne_zero.mpr hQ)).2.2 (pow_ne_zero _ hff)))
  constructor
  · have he := congrArg HahnSeries.order hmul
    rw [HahnSeries.order_mul ((map_ne_zero_iff φ φ.injective).mpr hH) hneQ, hvQ, hvP] at he
    rw [sub_mul]
    exact eq_sub_of_add_eq he
  · have he := congrArg HahnSeries.leadingCoeff hmul
    rw [HahnSeries.leadingCoeff_mul, heP, heQ, ← mul_assoc] at he
    rw [aeval_map_algebraMap, aeval_map_algebraMap, zpow_sub₀ hff, zpow_natCast, zpow_natCast,
      div_mul_eq_mul_div, mul_comm ((φ F).leadingCoeff ^ P.natDegree)]
    exact (eq_div_iff (pow_ne_zero _ hff)).mpr he
end FibreGrid
end

noncomputable section
namespace FibreGrid
open Polynomial hiding map_ne_zero
variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra k L]

-- At the X-adic place the coefficients are units, since their reductions
-- are nonzero polynomials in the transcendental constant term of B.
private theorem read_unit {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc Ω) Γ) [v.IsTrivialOn Ω] (hx : v RatFunc.X < 1)
    {B : Polynomial Ω} (hp : Transcendental k (B.coeff 0)) (p : Polynomial k) (h : p ≠ 0) :
    v (aeval (algebraMap (Polynomial Ω) (RatFunc Ω) B) p) = 1 := by
  have h₀ : (aeval B p).coeff 0 ≠ 0 := by
    let e : Polynomial Ω →ₐ[k] Ω := (aeval (0:Ω)).restrictScalars k
    have he (a : Polynomial Ω) : e a = a.coeff 0 := by
      change aeval (0:Ω) a = _
      simp [aeval_def, coeff_zero_eq_eval_zero]
    rw [← he, ← aeval_algHom_apply, he]
    exact fun hz => h ((transcendental_iff_injective.mp hp) (hz.trans (map_zero _).symm))
  rw [aeval_algebraMap_apply]
  let q := aeval B p
  let ι := algebraMap (Polynomial Ω) (RatFunc Ω)
  have hlt : v (ι (X*q.divX)) < 1 := by
    rw [map_mul, Valuation.map_mul]
    have hq : v (ι q.divX) ≤ 1 := valuation_le_one_of_valuation_X_le_one Ω hx.le _
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (by rwa [RatFunc.algebraMap_X])
  have hc : v (ι (C (q.coeff 0))) = 1 := by
    change v (RatFunc.C (q.coeff 0)) = 1
    rw [← RatFunc.algebraMap_eq_C]
    exact Valuation.IsTrivialOn.eq_one _ h₀
  change v (ι q) = 1
  conv_lhs => rw [← X_mul_divX_add q, map_add]
  exact (v.map_add_eq_of_lt_right (hlt.trans_eq hc.symm)).trans hc

-- An extremal nonzero term of P has strictly greater valuation than
-- all the others, for either sign of the order of r at zero.
omit [Algebra k Ω] in
private theorem read_dominate {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation (RatFunc Ω) Γ)
    (f : Polynomial k →+* RatFunc Ω) (hf : ∀ p, p ≠ 0 → v (f p) = 1)
    {r : RatFunc Ω} (h₀ : 0 < v r) (h₁ : v r ≠ 1)
    {P : Polynomial (Polynomial k)} (hP : P ≠ 0) :
    P.eval₂ f r ≠ 0 := by
  obtain ⟨i, hi, hmax⟩ := P.support.exists_max_image (fun j => v r ^ j)
    (support_nonempty.mpr hP)
  have hh (j : ℕ) (hj : j ∈ P.support) : v (f (P.coeff j) * r^j) = v r ^ j := by
    rw [Valuation.map_mul, hf _ (mem_support_iff.mp hj), one_mul, Valuation.map_pow]
  have hv : v (P.eval₂ f r) = v r ^ i := by
    rw [eval₂_eq_sum, Polynomial.sum_def]
    refine (v.map_sum_eq_of_lt hi ?_).trans (hh i hi)
    intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_sdiff.mp hj
    rw [hh j hj, hh i hi]
    exact lt_of_le_of_ne (hmax j hj) (fun e =>
      hji (Finset.mem_singleton.mpr ((pow_right_inj₀ h₀ h₁).mp e)))
  intro hz
  rw [hz, map_zero] at hv
  exact (pow_pos h₀ i).ne hv

theorem regular_at (F s : L) (h : IntermediateField.adjoin k ({F,s} : Set L) = ⊤)
    (φ : L →ₐ[k] LaurentSeries (RatFunc Ω)) (B : Polynomial Ω)
    (hp : Transcendental k (B.coeff 0))
    (hF : (φ F).order = 0) (hB : (φ F).leadingCoeff = algebraMap (Polynomial Ω) (RatFunc Ω) B)
    (hs : (φ s).order = 0)
    (hR : (φ s).leadingCoeff.num.natTrailingDegree ≠ (φ s).leadingCoeff.denom.natTrailingDegree)
    (H : L) (hH : H ≠ 0) : (φ H).order = 0 := by
  obtain ⟨V, hV, hx⟩ := simple_zero (RatFunc.transcendental_X (K := Ω))
  let _ := hV
  let r := (φ s).leadingCoeff
  have hr : r ≠ 0 := by
    intro hr
    apply hR
    change r.num.natTrailingDegree = r.denom.natTrailingDegree
    rw [hr, RatFunc.num_zero, RatFunc.denom_zero, natTrailingDegree_zero, natTrailingDegree_one]
  have h₀ := V.valuation.pos_iff.mpr hr
  have h₁ : V.valuation r ≠ 1 := by
    have ho := zero_order V.valuation hx (r := r)
    rcases lt_or_gt_of_ne hR with hlt|hlt
    · exact (ho.2 (lt_of_le_of_lt (Nat.zero_le _) hlt)).ne'
    · exact (ho.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)).ne
  have hf (p : Polynomial k) (hpn : p ≠ 0) :
      V.valuation (aeval (φ F).leadingCoeff p) = 1 := by
    rw [hB]
    exact read_unit V.valuation hx hp p hpn
  have ht : Transcendental k (φ F).leadingCoeff := by
    rintro ⟨p, hpn, he⟩
    have hval := hf p hpn
    rw [he, map_zero] at hval
    exact zero_ne_one hval
  have eval_good (P : Polynomial (Polynomial k)) (hP : P ≠ 0) :
      (φ (P.eval₂ (aeval F).toRingHom s)).order = 0 ∧ φ (P.eval₂ (aeval F).toRingHom s) ≠ 0 := by
    rw [phi_repr2]
    have hne := read_dominate V.valuation (aeval (φ F).leadingCoeff).toRingHom hf h₀ h₁ hP
    have hg := read_zero (aeval (φ F)).toRingHom (aeval (φ F).leadingCoeff).toRingHom
      (read_aeval_zero hF ht) hs P hne
    exact ⟨hg.1, HahnSeries.leadingCoeff_ne_zero.mp (hg.2.symm ▸ hne)⟩
  obtain ⟨P, Q, hP, hQ, heq⟩ := repr2 F s h H hH
  obtain ⟨hp', _⟩ := eval_good P hP
  obtain ⟨hq', hqne⟩ := eval_good Q hQ
  have he := congrArg φ heq
  rw [map_div₀, eq_div_iff hqne] at he
  have hne : φ H ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hH
  have ho := congrArg HahnSeries.order he
  rw [HahnSeries.order_mul hne hqne, hq', hp', add_zero] at ho
  exact ho

end FibreGrid
end

noncomputable section
namespace FibreGrid
variable {k L Ω : Type*} [Field k] [Field L] [Field Ω] [Algebra k Ω] [Algebra k L]

def Endpoint (F s : L) (x : Fin 2 → L) (φ : L →ₐ[k] LaurentSeries (RatFunc Ω)) : Prop :=
  (φ F).order < 0 ∧ (φ s).order = 0 ∧ Transcendental Ω (φ s).leadingCoeff ∧
  (∃ c : Ω, c ≠ 0 ∧ (φ F).leadingCoeff = RatFunc.C c * RatFunc.X) ∧
  ∃ m : ℤ, m < 0 ∧ (∀ i, m ≤ (φ (x i)).order) ∧ (∃ i, (φ (x i)).order = m) ∧
    ∀ i, (φ (x i)).order = m → ∃ c : Ω, c ≠ 0 ∧ (φ (x i)).leadingCoeff = RatFunc.C c

private theorem isolate_power {A B : RatFunc Ω} {u v : Ω} {d : ℤ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : 0 < d)
    (he : RatFunc.C v * B = (RatFunc.C u * RatFunc.X)^d * A) :
    ∃ c : Ω, c ≠ 0 ∧ RatFunc.X ^ d.toNat * A = RatFunc.C c * B := by
  have hne : RatFunc.C u ≠ 0 := (map_ne_zero_iff _ RatFunc.C.injective).mpr hu
  refine ⟨v / u^d.toNat, div_ne_zero hv (pow_ne_zero _ hu), ?_⟩
  rw [← Int.toNat_of_nonneg hd.le, zpow_natCast, mul_pow] at he
  rw [map_div₀, map_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hne), he]
  ring

theorem collision (F s : L) (x : Fin 2 → L)
    (h : IntermediateField.adjoin k ({F,s} : Set L) = ⊤)
    (φ ψ : L →ₐ[k] LaurentSeries (RatFunc Ω)) (hp : Endpoint F s x φ) (hq : Endpoint F s x ψ)
    (hr : (φ s).leadingCoeff.denom.natTrailingDegree < (φ s).leadingCoeff.num.natTrailingDegree)
    (hs : (ψ s).leadingCoeff.num.natTrailingDegree < (ψ s).leadingCoeff.denom.natTrailingDegree) :
    False := by
  obtain ⟨hF, hS, hR, ⟨u, hu, hφ⟩, m, hm, hmin, ⟨i, hi⟩, hconst⟩ := hp
  obtain ⟨hF', hS', hR', ⟨u', hu', hψ⟩, m', hm', hmin', ⟨j, hj⟩, hconst'⟩ := hq
  have hxi : x i ≠ 0 := by
    intro he
    rw [he, map_zero, HahnSeries.order_zero] at hi
    exact hm.ne hi.symm
  have hxj : x j ≠ 0 := by
    intro he
    rw [he, map_zero, HahnSeries.order_zero] at hj
    exact hm'.ne hj.symm
  obtain ⟨d, a, b, ha, hb, hread⟩ := read_at Ω F s h (x i) hxi
  obtain ⟨d', _, _, _, _, hread'⟩ := read_at Ω F s h (x j) hxj
  obtain ⟨hi₁, hi₂⟩ := hread φ hF hS hR
  obtain ⟨hi₁', hi₂'⟩ := hread ψ hF' hS' hR'
  have hj₁ := (hread' φ hF hS hR).1
  have hj₁' := (hread' ψ hF' hS' hR').1
  have hd : 0 < d := by
    by_contra! hd
    have hnonneg := mul_nonneg_of_nonpos_of_nonpos hd hF.le
    rw [← hi₁, hi] at hnonneg
    exact hm.not_ge hnonneg
  -- The order of F is negative in each chart, so the maximizing
  -- exponent of F selects a common coordinate of minimum order.
  have hdd : d' ≤ d := by
    by_contra! hlt
    have he := mul_lt_mul_of_neg_right hlt hF
    rw [← hj₁, ← hi₁, hi] at he
    exact (hmin j).not_gt he
  have hi' : (ψ (x i)).order = m' := by
    apply le_antisymm _ (hmin' i)
    rw [hi₁', ← hj, hj₁']
    exact mul_le_mul_of_nonpos_right hdd hF'.le
  obtain ⟨v, hv, hvφ⟩ := hconst i hi
  obtain ⟨v', hv', hvψ⟩ := hconst' i hi'
  rw [hvφ, hφ] at hi₂
  rw [hvψ, hψ] at hi₂'
  obtain ⟨c, hc, h₁⟩ := isolate_power hu hv hd hi₂
  obtain ⟨e, he, h₂⟩ := isolate_power hu' hv' hd hi₂'
  exact rational_absurd hR hR' hr hs ha hb (by omega : 0 < d.toNat) hc he h₁ h₂

end FibreGrid
end

noncomputable section
namespace FibreGrid
open FibreChart HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω] [CharZero Ω] [Algebra k Ω]

omit [CharZero Ω] in
private theorem select_weight {D N : ℕ} (hD : Through D N) (hD0 : 0 < D)
    (u v : Polynomial (LaurentSeries Ω)) (hdu : u.natDegree ≤ N)
    (hdv : v.natDegree ≤ N) (hu : u.coeff 0 ≠ 0) (hv : v.coeff 0 ≠ 0)
    (hne : (v.coeff 0).order ≠ (u.coeff 0).order)
    {m : ℤ} (he : w D u m = w D v m) :
    ∃ n : ℤ, m ≤ n ∧ w D u n = w D v n ∧
      (B D v n).natTrailingDegree ≠ (B D u n).natTrailingDegree ∧
      ((B D v n).natTrailingDegree < (B D u n).natTrailingDegree ↔
         (v.coeff 0).order < (u.coeff 0).order) := by
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨n,hm,h',hh⟩ := cross_exists hD hD0 hdu hdv hu hv hl he.le
    exact ⟨n,hm,h',hh.ne,iff_of_true hh hl⟩
  · obtain ⟨n,hm,h',hh⟩ := cross_exists hD hD0 hdv hdu hv hu hl he.ge
    exact ⟨n,hm,h'.symm,hh.ne',iff_of_false hh.not_gt hl.not_gt⟩

omit [CharZero Ω] in
private theorem at_ratio (u v : LaurentSeries (RatFunc Ω)) (hu : u ≠ 0) (hv : v ≠ 0)
    (U V : Polynomial Ω) (he : u.order = v.order)
    (hU : u.leadingCoeff = inc Ω U) (hV : v.leadingCoeff = inc Ω V)
    (hl : V.natTrailingDegree ≠ U.natTrailingDegree) :
    let R := (u/v).leadingCoeff
    (u/v).order = 0 ∧ Transcendental Ω R ∧
    R.denom.natTrailingDegree ≠ R.num.natTrailingDegree ∧
    (R.denom.natTrailingDegree < R.num.natTrailingDegree ↔
      V.natTrailingDegree < U.natTrailingDegree) := by
  have huv := div_ne_zero hu hv
  have hm := div_mul_cancel₀ u hv
  have h := congrArg HahnSeries.order hm
  rw [order_mul huv hv,he] at h
  have h' := congrArg HahnSeries.leadingCoeff hm
  rw [leadingCoeff_mul,hU,hV] at h'
  have h1 := leadingCoeff_ne_zero.mpr hu
  have h2 := leadingCoeff_ne_zero.mpr hv
  rw [hU] at h1
  rw [hV] at h2
  have hl' : (u/v).leadingCoeff = inc Ω U / inc Ω V := (eq_div_iff h2).mpr h'
  have h3 := ne_zero_of_map h1
  have h4 := ne_zero_of_map h2
  refine ⟨by omega, ?_, ?_⟩
  · rw [hl']
    exact transcendental_ratio h3 h4 hl.symm
  · have ht : (U.natTrailingDegree:ℤ) - V.natTrailingDegree =
        ((u/v).leadingCoeff.num.natTrailingDegree : ℤ) - (u/v).leadingCoeff.denom.natTrailingDegree := by
      rw [hl']
      exact trailing_ratio h3 h4
    omega

private theorem slope_diff {m a b r s d : ℤ} {i j : ℕ}
    (hm : m < 0) (hr : r < 0) (ha : a = m * i) (hb : b = m * j)
    (hs : s = d * r) (hnd : ¬ i ∣ j) : r * b ≠ s * a := by
  subst a b s
  intro h
  have he : (j:ℤ) = d * i := by
    apply mul_left_cancel₀ (mul_ne_zero hr.ne hm.ne)
    linear_combination h
  exact hnd (by exact_mod_cast (show (i:ℤ) ∣ j from ⟨d,he.trans (mul_comm d _)⟩))

omit [CharZero Ω] in
private theorem read_pair {D : ℕ} (hD : 0 < D) (n : ℤ)
    (P Q : L k) (hQ : Q ≠ 0)
    (s : L k) (hgen : IntermediateField.adjoin k ({P,s} : Set (L k)) = ⊤)
    (ψ : L k →ₐ[k] LaurentSeries (RatFunc Ω)) (hs : (ψ s).order = 0)
    (hR : Transcendental Ω (ψ s).leadingCoeff)
    (hl : (ψ s).leadingCoeff.denom.natTrailingDegree ≠ (ψ s).leadingCoeff.num.natTrailingDegree)
    (p q : Polynomial (LaurentSeries Ω)) (hp : p.coeff 0 ≠ 0) (ho : (p.coeff 0).order = 0)
    (ht : Transcendental k (p.coeff 0).leadingCoeff) (hq : (q.coeff 0).order < 0)
    (hp' : (ψ P).order = w D p n) (hc : (ψ P).leadingCoeff = inc Ω (B D p n))
    (hq' : (ψ Q).order = w D q n) :
    w D p n < 0 ∧ w D q n < 0 ∧ ∃ d : ℤ, w D q n = d * w D p n := by
  have hq0 : q.coeff 0 ≠ 0 := by intro h; simp [h] at hq
  have hqn := w_le D n hq0
  have hpn := w_le D n hp
  simp only [height,ho,Nat.cast_zero,mul_zero,add_zero] at hpn hqn
  have hqn' := hqn.trans_lt (mul_neg_of_pos_of_neg (by positivity) hq)
  have hu : w D p n < 0 := by
    by_contra! h
    have h0 := hpn.antisymm h
    have hz := regular_at P s hgen ψ (B D p n)
      (by rw [B_zero_eq hp ho h0];exact ht) (hp'.trans h0) hc hs hl.symm Q hQ
    exact hqn'.ne (hq'.symm.trans hz)
  obtain ⟨d,a,b,_,_,g⟩ := read_at Ω P s hgen Q hQ
  refine ⟨hu,hqn',d,?_⟩
  rw [← hq',← hp']
  exact (g ψ (hp'.trans_lt hu) hs hR).1

omit [CharZero Ω] in
private theorem linear_form {b : Polynomial Ω} (h : b.natDegree = 1)
    (h0 : 0 < b.natTrailingDegree) :
    ∃ c : Ω, c ≠ 0 ∧ inc Ω b = RatFunc.C c * RatFunc.X := by
  have hb : b ≠ 0 := by intro he; simp [he] at h
  have he : b.degree = 1 := by rw [Polynomial.degree_eq_natDegree hb,h];rfl
  refine ⟨b.leadingCoeff,Polynomial.leadingCoeff_ne_zero.mpr hb,?_⟩
  have hp := Polynomial.eq_X_add_C_of_degree_eq_one he
  rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h0,map_zero,add_zero] at hp
  conv_lhs => rw [hp]
  rw [inc,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X]

private theorem go_linear {D N : ℕ} (hDN : Through D N) (hD : 0 < D)
    (x y : LaurentSeries Ω) (hx : x.order < 0) (P Q : A Ω) (hj : IsUnit (jac P Q))
    (p q : Polynomial (LaurentSeries Ω)) (hpf : p = family P x y) (hqf : q = family Q x y)
    (hp : p ≠ 0) (hq : q ≠ 0) (hdp : p.natDegree ≤ N) (hdq : q.natDegree ≤ N)
    (hp0 : p.coeff 0 ≠ 0) (hp1 : (p.coeff 0).order = 0)
    {n : ℤ} (hn : D * x.order ≤ n) (hp' : w D p n < 0) (hq' : w D q n < 0)
    (hne : w D p n * w D q (D*x.order) ≠ w D q n * w D p (D*x.order)) :
    D*x.order < n ∧ ∃ c : Ω, c ≠ 0 ∧ inc Ω (B D p n) = RatFunc.C c * RatFunc.X := by
  refine ⟨hn.lt_of_ne (by intro h; rw [h] at hne; exact hne (mul_comm _ _)), ?_⟩
  apply linear_form _ (B_trail_pos hp0 hp1 hp')
  apply path_degree hDN hp hq hdp hdq hn _ hne
  intro j _ hjn
  have hv := (w_mono D hp hjn).trans_lt hp'
  refine ⟨hv,(w_mono D hq hjn).trans_lt hq',B_trail_pos hp0 hp1 hv,?_⟩
  subst p q
  exact jac_constraints hD hx y P Q hj j hp hq
theorem row (P Q : A k) (hj : IsUnit (jac P Q))
    (U V : A k) (hu : U ≠ 0) (hv : V ≠ 0) (hdeg : U.totalDegree = V.totalDegree)
    (hgen : IntermediateField.adjoin k ({emb k P, emb k U / emb k V} : Set (L k)) = ⊤)
    (φ : L k →ₐ[k] LaurentSeries Ω) (hP : (φ (emb k P)).order = 0)
    (htr : Transcendental k (φ (emb k P)).leadingCoeff)
    (hQ : (φ (emb k Q)).order < 0)
    (hord : (φ (emb k V)).order ≠ (φ (emb k U)).order)
    (hnd : ¬ P.totalDegree ∣ Q.totalDegree) :
    ∃ ψ : L k →ₐ[k] LaurentSeries (RatFunc Ω),
      Endpoint (emb k P) (emb k U / emb k V) (fun i => emb k (MvPolynomial.X i)) ψ ∧
      let R := (ψ (emb k U / emb k V)).leadingCoeff
      R.denom.natTrailingDegree ≠ R.num.natTrailingDegree ∧
      (R.denom.natTrailingDegree < R.num.natTrailingDegree ↔
        (φ (emb k V)).order < (φ (emb k U)).order) := by
  obtain ⟨x,y,τ,hx,hy,hτ,htot,hjac,hconst,hx0,hxs⟩ := coordinates P Q hj φ hQ
  let T := fun H : A k => family (τ H) x y
  have ht (H : A k) : (T H).coeff 0 = φ (emb k H) := hconst H
  have hι := IsFractionRing.injective (A k) (L k)
  have hm (H : A k) (h : H ≠ 0) : φ (emb k H) ≠ 0 :=
    (map_ne_zero_iff φ φ.injective).mpr ((map_ne_zero_iff _ hι).mpr h)
  have hp : P ≠ 0 := by
    intro e
    apply htr.ne_zero
    rw [e,map_zero,map_zero,leadingCoeff_zero]
  have hq : Q ≠ 0 := by intro e; simp [e] at hQ
  have hT (H : A k) (h : H ≠ 0) : T H ≠ 0 := by
    intro e
    exact hm H h (by rw [← ht,e];rfl)
  let N := (T U).natDegree + (T V).natDegree + (T P).natDegree + (T Q).natDegree
  let D := N.factorial
  have hD : 0 < D := Nat.factorial_pos _
  have hl : Through D N := Through.factorial _
  let m := (D:ℤ) * x.order
  have hm0 : m < 0 := mul_neg_of_pos_of_neg (by positivity) hx
  have hwt (H : A k) (h : H ≠ 0) : w D (T H) m = m * H.totalDegree := by
    rw [← htot H]
    exact family_w _ _ _ ((map_ne_zero_iff _ hτ).mpr h) hx rfl hy D
  obtain ⟨n,hmn,he,hne,hcmp⟩ := select_weight hl hD (T U) (T V)
    (by unfold N;omega) (by unfold N;omega)
    (by rw [ht];exact hm U hu) (by rw [ht];exact hm V hv) (by rwa [ht,ht])
    (m := m) (by rw [hwt U hu,hwt V hv,hdeg])
  rw [ht,ht] at hcmp
  obtain ⟨ψ,hψ,hψ'⟩ := lift_path hD hx hy n τ hτ
  have htψ (H : A k) (h : H ≠ 0) : ψ (emb k H) ≠ 0 :=
    (map_ne_zero_iff ψ ψ.injective).mpr ((map_ne_zero_iff _ hι).mpr h)
  let s := emb k U / emb k V
  have hr : (ψ s).order = 0 ∧ Transcendental Ω (ψ s).leadingCoeff ∧
      (ψ s).leadingCoeff.denom.natTrailingDegree ≠ (ψ s).leadingCoeff.num.natTrailingDegree ∧
      ((ψ s).leadingCoeff.denom.natTrailingDegree < (ψ s).leadingCoeff.num.natTrailingDegree ↔
        (φ (emb k V)).order < (φ (emb k U)).order) := by
    unfold s
    rw [map_div₀,← hcmp]
    exact at_ratio _ _ (htψ U hu) (htψ V hv) _ _
      (((hψ' U hu).1.trans he).trans (hψ' V hv).1.symm) (hψ' U hu).2 (hψ' V hv).2 hne
  obtain ⟨hs,hR,htrn,hiff⟩ := hr
  have hp0 : (T P).coeff 0 ≠ 0 := by rw [ht];exact hm P hp
  have hp1 : ((T P).coeff 0).order = 0 := by rwa [ht]
  obtain ⟨hpn,hqn,d,hd⟩ := read_pair hD n (emb k P) (emb k Q)
    ((map_ne_zero_iff _ hι).mpr hq) s hgen ψ hs hR htrn (T P) (T Q) hp0 hp1
    (by rwa [ht]) (by rwa [ht]) (hψ' P hp).1 (hψ' P hp).2 (hψ' Q hq).1
  have hb := slope_diff hm0 hpn (hwt P hp) (hwt Q hq) hd hnd
  obtain ⟨hn,hlin⟩ := go_linear hl hD x y hx _ _ hjac (T P) (T Q) rfl rfl
    (hT P hp) (hT Q hq) (by unfold N;omega) (by unfold N;omega) hp0 hp1 hmn hpn hqn hb
  refine ⟨ψ,⟨(hψ' P hp).1.trans_lt hpn,hs,hR,?_,min_coords hD hx hy hn τ hx0 hxs ψ hψ⟩,
    htrn,hiff⟩
  rw [(hψ' P hp).2]
  exact hlin
end FibreGrid
end

private theorem FibreThreePoles : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let _Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let L := FractionRing A
    let emb := algebraMap A L
    ∀ P Q : A, IsUnit (J P Q) →
    let K := IntermediateField.adjoin k ({emb P} : Set L)
    ∀ t : L, IntermediateField.adjoin k ({emb P, t} : Set L) = ⊤ →
    ∀ f g : Polynomial K, g ≠ 0 → IsCoprime f g →
      emb Q * Polynomial.aeval t g = Polynomial.aeval t f →
      g.eval 0 = 0 → g.eval 1 = 0 → g.natDegree < f.natDegree →
      P.totalDegree ∣ Q.totalDegree) := by
  classical
  intro k _ _ _ _A _X _J _Inv _L _emb P Q hj _K t h f g hg hc he h0 h1 hd
  obtain ⟨U, V, hU, hV, huv, hgen, φ, ψ, hφP, hψP, htφ, htψ, hφQ, hψQ, hφ, hψ⟩ :=
    FibreGrid.poles P Q hj t h f g hg hc he h0 h1 hd
  by_contra hnd
  obtain ⟨φ', hp, _, hl⟩ :=
    FibreGrid.row P Q hj U V hU hV huv hgen φ hφP htφ hφQ hφ.ne hnd
  obtain ⟨ψ', hq, hn, hr⟩ :=
    FibreGrid.row P Q hj U V hU hV huv hgen ψ hψP htψ hψQ hψ.ne' hnd
  refine FibreGrid.collision _ _ _ hgen φ' ψ' hp hq (hl.mpr hφ) ?_
  exact lt_of_le_of_ne (not_lt.mp fun hlt => hψ.not_gt (hr.mp hlt)) hn.symm

noncomputable section
namespace Fibre
open PJOnePole
open Polynomial hiding map_ne_zero
abbrev emb {k : Type*} [Field k] := algebraMap (Poly2 k) (FunField k)
def Inv {k : Type*} [Field k] (F : Fin 2 → Poly2 k) : Prop :=
  ∃ G : Fin 2 → Poly2 k, (fun i => MvPolynomial.bind₁ F (G i)) = MvPolynomial.X ∧
    (fun i => MvPolynomial.bind₁ G (F i)) = MvPolynomial.X
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/- The base case uses QuadraticComponent (@zhupengshao-star, 79ca25d5d).
   Each descent uses DegreeLoweringShear (@irosphis, fb0972b49). -/
omit [IsAlgClosed k] in
theorem descend (P Q : Poly2 k) (hj : IsKeller P Q)
    (h : ∀ R : Poly2 k, IsKeller P R → Inv ![P,R] ∨ P.totalDegree ∣ R.totalDegree) :
    Inv ![P,Q] := by
  by_cases hp : P.totalDegree ≤ 2
  · exact Conjectures.PlanarJacobian.QuadraticComponent k P Q hp hj
  suffices all : ∀ (n : ℕ) (R : Poly2 k), R.totalDegree = n → IsKeller P R → Inv ![P,R] from
    all _ Q rfl hj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro R rfl hr
    rcases h R hr with hinv | hd
    · exact hinv
    obtain ⟨c, _, hlt, heq, he⟩ := Conjectures.PlanarJacobian.DegreeLoweringShear k P R
      (by omega) (Nat.le_of_dvd (totalDegree_pos_right_of_isKeller hr) hd) (by omega) hd hr
    apply he.mp
    refine ih _ hlt _ rfl ?_
    exact (congrArg IsUnit heq).mpr hr

private theorem cancel_turn {K L : Type*} [Field K] [Field L] [Algebra K L] {u G : L}
    {F H : Polynomial K} (hf : F ≠ 0) (hg : H ≠ 0) (hlt : H.natDegree < F.natDegree)
    (he : G * aeval u H = aeval u F) (hh : aeval u H ≠ 0) :
    ∃ p q : Polynomial K, q ≠ 0 ∧ IsCoprime p q ∧
      G * aeval u q = aeval u p ∧ q.natDegree < p.natDegree := by
  let : NormalizedGCDMonoid (Polynomial K) := Classical.arbitrary _
  let d := GCDMonoid.gcd F H
  have hd : d ≠ 0 := gcd_ne_zero_of_right hg
  have hdf : d * (F / d) = F := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_left _ _)
  have hdg : d * (H / d) = H := EuclideanDomain.mul_div_cancel' hd (gcd_dvd_right _ _)
  have hnf : F / d ≠ 0 := left_div_gcd_ne_zero hf
  have hng : H / d ≠ 0 := right_div_gcd_ne_zero hg
  refine ⟨F / d, H / d, hng, isCoprime_div_gcd_div_gcd hg, ?_, ?_⟩
  · have hdu : aeval u d ≠ 0 := by
      intro e
      exact hh (by rw [← hdg, map_mul, e, zero_mul])
    apply mul_left_cancel₀ hdu
    rw [mul_left_comm, ← map_mul, hdg, ← map_mul, hdf, he]
  · have he₁ := congrArg natDegree hdf
    have he₂ := congrArg natDegree hdg
    rw [natDegree_mul hd hnf] at he₁
    rw [natDegree_mul hd hng] at he₂
    omega

theorem turn {K L : Type*} [Field K] [Field L] [Algebra K L] {t G : L}
    (ht : Transcendental K t) {f g : Polynomial K} (hg : g ≠ 0) (hc : IsCoprime f g)
    (h : G * aeval t g = aeval t f) (a : K) (ha : g.eval a = 0) :
    let u := (t - algebraMap K L a)⁻¹
    ∃ p q : Polynomial K, q ≠ 0 ∧ IsCoprime p q ∧
      G * aeval u q = aeval u p ∧ q.natDegree < p.natDegree := by
  intro u
  let x := t - algebraMap K L a
  have hx : x ≠ 0 := sub_ne_zero.mpr fun e => ht (e ▸ isAlgebraic_algebraMap a)
  let : Invertible x := invertibleOfNonzero hx
  let N := max f.natDegree g.natDegree
  let T (r : Polynomial K) := reflect N (taylor a r)
  have hev (r : Polynomial K) (hr : r.natDegree ≤ N) :
      aeval u (T r) * x ^ N = aeval t r := by
    have he := eval₂_reflect_mul_pow (algebraMap K L) x N (taylor a r)
      (by rwa [natDegree_taylor])
    rw [invOf_eq_inv] at he
    change aeval u (T r) * x ^ N = aeval x (taylor a r) at he
    rwa [taylor_apply, aeval_comp, map_add, aeval_X, aeval_C, show x + _ = t from sub_add_cancel _ _] at he
  have hfa : f.eval a ≠ 0 := by
    have hc' : IsCoprime (f.eval a) (g.eval a) := hc.map (evalRingHom a)
    rw [ha] at hc'
    exact (hc'.isUnit_of_dvd (dvd_zero _)).ne_zero
  have hN (r : Polynomial K) : (T r).coeff N = r.eval a := by
    rw [show T r = reflect N _ from rfl, coeff_reflect, revAt_le le_rfl, Nat.sub_self,
      taylor_coeff_zero]
  have hf : T f ≠ 0 := by intro e; apply hfa; rw [← hN, e, coeff_zero]
  have hgn : T g ≠ 0 := fun e => hg ((taylor_eq_zero a g).mp (reflect_eq_zero_iff.mp e))
  have hlt : (T g).natDegree < (T f).natDegree := by
    have hle : (T g).natDegree ≤ N :=
      natDegree_reflect_le.trans (max_le le_rfl (by rw [natDegree_taylor]; exact le_max_right _ _))
    apply lt_of_lt_of_le _ (le_natDegree_of_ne_zero ((hN f).trans_ne hfa))
    apply lt_of_le_of_ne hle
    intro e
    exact (leadingCoeff_ne_zero.mpr hgn) (by
      rw [leadingCoeff, e, hN, ha])
  have he : G * aeval u (T g) = aeval u (T f) := by
    apply mul_right_cancel₀ (pow_ne_zero N hx)
    rw [mul_assoc, hev _ (le_max_right _ _), hev _ (le_max_left _ _)]
    exact h
  apply cancel_turn hf hgn hlt he
  intro e
  have hv := hev g (le_max_right _ _)
  rw [e, zero_mul] at hv
  exact ht ⟨g, hg, hv.symm⟩

theorem const_poly {K L : Type*} [Field K] [Field L] [Algebra K L]
    {t G : L} {f g : Polynomial K} (hg : g ≠ 0) (h : G * aeval t g = aeval t f)
    (hd : g.natDegree = 0) : ∃ p : Polynomial K, G = aeval t p := by
  have h0 : g.coeff 0 ≠ 0 := by
    intro hh
    exact hg ((eq_C_of_natDegree_eq_zero hd).trans (by rw [hh, C_0]))
  refine ⟨f * C (g.coeff 0)⁻¹, ?_⟩
  rw [eq_C_of_natDegree_eq_zero hd, aeval_C] at h
  rw [map_mul, aeval_C, map_inv₀, ← h, mul_assoc,
    mul_inv_cancel₀ ((map_ne_zero _).mpr h0), mul_one]

-- If a is the only finite pole, splitting writes the denominator as
-- a scalar times a power of X-a. Coprimality keeps the new constant term nonzero.
private theorem single_pole {K L : Type*} [Field K] [Field L] [Algebra K L]
    {t G : L} {f g : Polynomial K} (hg : g ≠ 0) (hc : IsCoprime f g)
    (h : G * aeval t g = aeval t f) (hd : g.natDegree < f.natDegree) (hs : g.Splits)
    (hn : g.natDegree ≠ 0) (a : K) (ha : g.eval a = 0)
    (honly : ∀ b : K, g.eval b = 0 → b = a) :
    ∃ (v : L) (n : ℕ) (r : Polynomial K),
      1 ≤ n ∧ n < r.natDegree ∧ r.eval 0 ≠ 0 ∧ G * v ^ n = aeval v r := by
  have hfa : f.eval a ≠ 0 := by
    intro h0
    obtain ⟨p,q,hpq⟩ := hc
    have hh := congrArg (eval a) hpq
    rw [eval_add, eval_mul, eval_mul, h0, ha, mul_zero, mul_zero, add_zero, eval_one] at hh
    exact zero_ne_one hh
  have hroots : g.roots = Multiset.replicate g.natDegree a :=
    Multiset.eq_replicate.mpr ⟨splits_iff_card_roots.mp hs,
      fun b hb => honly b ((mem_roots hg).mp hb)⟩
  have he := hs.eq_prod_roots
  rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at he
  have hu := leadingCoeff_ne_zero.mpr hg
  let v := t - algebraMap K L a
  refine ⟨v, g.natDegree, (f.comp (X + C a)) * C g.leadingCoeff⁻¹,
    Nat.one_le_iff_ne_zero.mpr hn, ?_, ?_, ?_⟩
  · rw [mul_comm, natDegree_C_mul (inv_ne_zero hu), natDegree_comp, natDegree_X_add_C, mul_one]
    exact hd
  · rw [eval_mul, eval_comp, eval_add, eval_X, eval_C, zero_add, eval_C]
    exact mul_ne_zero hfa (inv_ne_zero hu)
  · have hv : aeval v (X + C a) = t := by rw [map_add, aeval_X, aeval_C, sub_add_cancel]
    rw [he, map_mul, aeval_C, map_pow, map_sub, aeval_X, aeval_C] at h
    rw [map_mul, aeval_comp, hv, aeval_C, map_inv₀, ← h, mul_assoc, mul_comm (algebraMap K L _),
      mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).mpr hu), mul_one]

-- Normalize two different finite poles to 0 and 1. The affine change
-- preserves generation, coprimality, and both degrees.
private theorem two_finite {k L : Type*} [Field k] [Field L] [Algebra k L]
    {P t G : L} (K : IntermediateField k L)
    (hK : K = IntermediateField.adjoin k ({P} : Set L))
    (ht : IntermediateField.adjoin k ({P,t} : Set L) = ⊤)
    {f g : Polynomial K} (hc : IsCoprime f g)
    (h : G * aeval t g = aeval t f) (hd : g.natDegree < f.natDegree)
    (hn : g.natDegree ≠ 0) (a b : K) (ha : g.eval a = 0) (hb : g.eval b = 0) (hne : b ≠ a) :
    ∃ (v : L) (p q : Polynomial K), IntermediateField.adjoin k ({P,v} : Set L) = ⊤ ∧
      q ≠ 0 ∧ IsCoprime p q ∧ G * aeval v q = aeval v p ∧
      q.eval 0 = 0 ∧ q.eval 1 = 0 ∧ q.natDegree < p.natDegree := by
  let r := C (b-a) * X + C a
  let v := (t - algebraMap K L a) / algebraMap K L (b-a)
  have h0 : b-a ≠ 0 := sub_ne_zero.mpr hne
  have hu : algebraMap K L (b-a) ≠ 0 := (map_ne_zero _).mpr h0
  have he : algebraMap K L (b-a) * v + algebraMap K L a = t := by
    rw [mul_div_cancel₀ _ hu, sub_add_cancel]
  have hv : aeval v r = t := by rw [map_add, map_mul, aeval_X, aeval_C, aeval_C, he]
  have hr : r.natDegree = 1 := by rw [natDegree_add_C, natDegree_C_mul_X _ h0]
  refine ⟨v,f.comp r,g.comp r,?_,?_,hc.map (compRingHom r),?_,?_,?_,?_⟩
  · let J := IntermediateField.adjoin k ({P,v} : Set L)
    have hp : P ∈ J := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
    have hsub : K ≤ J := by rw [hK, IntermediateField.adjoin_simple_le_iff]; exact hp
    have hin (c : K) : algebraMap K L c ∈ J := hsub c.property
    have hv' : v ∈ J := IntermediateField.subset_adjoin k _ (by simp)
    apply top_unique
    rw [← ht, IntermediateField.adjoin_le_iff]
    rintro x (rfl|hx)
    · exact hp
    obtain rfl : x = t := hx
    exact he ▸ J.add_mem (J.mul_mem (hin _) hv') (hin _)
  · intro hz
    have := congrArg natDegree hz
    rw [natDegree_comp, hr, mul_one, natDegree_zero] at this
    exact hn this
  · rw [aeval_comp, aeval_comp, hv, h]
  · rw [eval_comp, eval_add, eval_mul, eval_X, mul_zero, zero_add, eval_C, ha]
  · rw [eval_comp, eval_add, eval_mul, eval_X, mul_one, eval_C, eval_C, sub_add_cancel, hb]
  · rw [natDegree_comp, natDegree_comp, hr, mul_one, mul_one]
    exact hd
theorem classify (P Q : Poly2 k) (hj : IsKeller P Q) (t : FunField k)
    (ht : IntermediateField.adjoin k ({emb P,t} : Set (FunField k)) = ⊤)
    (f g : Polynomial (baseField P)) (hg : g ≠ 0) (hc : IsCoprime f g)
    (h : emb Q * aeval t g = aeval t f) (hd : g.natDegree < f.natDegree) (hs : g.Splits) :
    Inv ![P,Q] ∨ P.totalDegree ∣ Q.totalDegree := by
  by_cases hn : g.natDegree = 0
  · obtain ⟨p,hp⟩ := const_poly hg h hn
    exact Or.inl (Conjectures.PlanarJacobian.AuditGeneratorOnePole k P Q hj t ht p hp)
  obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero (by simp [degree_eq_natDegree hg, hn])
  by_cases he : ∀ b, g.eval b = 0 → b = a
  · exact False.elim (Conjectures.PlanarJacobian.AuditLaurentTwoPoles k P Q hj
      (single_pole hg hc h hd hs hn a ha he))
  push Not at he
  obtain ⟨b,hb,hne⟩ := he
  obtain ⟨v,p,q,hv,hq,hc',he',h0,h1,hd'⟩ :=
    two_finite (baseField P) rfl ht hc h hd hn a b ha hb hne
  exact Or.inr (FibreThreePoles k P Q hj v hv
    p q hq hc' he' h0 h1 hd')

omit [CharZero k] [IsAlgClosed k] in
private theorem change_gen (P : Poly2 k) (t : FunField k)
    (ht : IntermediateField.adjoin k ({emb P,t} : Set (FunField k)) = ⊤)
    (a : baseField P) :
    IntermediateField.adjoin k ({emb P, (t - algebraMap (baseField P) (FunField k) a)⁻¹} :
      Set (FunField k)) = ⊤ := by
  let u := (t - algebraMap (baseField P) (FunField k) a)⁻¹
  let M := IntermediateField.adjoin k ({emb P,u} : Set (FunField k))
  have hp : emb P ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hu : u ∈ M := IntermediateField.subset_adjoin k _ (by simp)
  have hk : baseField P ≤ M := IntermediateField.adjoin_simple_le_iff.mpr hp
  have ha : algebraMap (baseField P) (FunField k) a ∈ M := hk a.property
  have hm : t ∈ M := by
    have hh := M.add_mem (M.inv_mem hu) ha
    unfold u at hh
    rwa [inv_inv,sub_add_cancel] at hh
  apply top_unique
  rw [← ht,IntermediateField.adjoin_le_iff]
  rintro x (rfl|hx)
  · exact hp
  obtain rfl : x = t := hx
  exact hm

private theorem poleCases (P Q : Poly2 k) (hj : IsKeller P Q)
    (t : FunField k) (ht : IntermediateField.adjoin k ({emb P,t} : Set (FunField k)) = ⊤) :
    Inv ![P,Q] ∨ P.totalDegree ∣ Q.totalDegree := by
  have htop := adjoin_generator_eq_top (F := P) ht
  have htr := transcendental_generator htop
    (transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hj))
  obtain ⟨f,g,hg,hc,h⟩ := exists_coprime_ratio htop htr (emb Q)
  by_cases hd : g.natDegree = 0
  · obtain ⟨p,hp⟩ := const_poly hg h hd
    exact Or.inl (Conjectures.PlanarJacobian.AuditGeneratorOnePole k P Q hj t ht p hp)
  have hs : g.Splits := Conjectures.PlanarJacobian.AuditGeneratorSplitDenominator k P Q hj t ht f g hg hc h
  obtain ⟨a,ha⟩ := hs.exists_eval_eq_zero (by
    rw [degree_eq_natDegree hg];exact_mod_cast hd)
  obtain ⟨p,q,hq,hcop,he,hdeg⟩ := turn htr hg hc h a ha
  have ht' := change_gen P t ht a
  exact classify P Q hj _ ht' p q hq hcop he hdeg
    (Conjectures.PlanarJacobian.AuditGeneratorSplitDenominator k P Q hj _ ht' p q hq hcop he)

end Fibre
end


theorem Conjectures.PlanarJacobian.AuditFieldGeneratorInverse : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let L := FractionRing A
    let emb := algebraMap A L
    ∀ P Q : A, IsUnit (J P Q) →
    (∃ t : L, IntermediateField.adjoin k ({emb P,t} : Set L) = ⊤) → Inv ![P,Q]) := by
  classical
  intro k _ _ _ _A _X _J _Inv _L _emb P Q hj
  rintro ⟨t,ht⟩
  exact Fibre.descend P Q hj (fun R hr => Fibre.poleCases P R hr t ht)
