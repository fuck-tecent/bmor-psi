import Mathlib

/- Independent proof following the pole and Jacobian argument in
Kiselev, Plane Keller maps whose first coordinate is a field generator,
https://zenodo.org/records/24946576. Work at a root in the algebraic closure
of the base using a formal parameter. Normalize a coordinate with a pole
by a change of parameter. Keeping the first nonconstant coefficient as an
indeterminate in a finite Laurent polynomial preserves every initial form.
The two derivations then force the constant term of P to have degree one,
so all leading coefficients descend, including the chosen root. -/

noncomputable section
namespace PoleChart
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

private theorem alg_eq (c : k) :
    algebraMap k (S k) c = HahnSeries.single 0 (Polynomial.C c) := by
  exact (HahnSeries.algebraMap_apply' ℤ (R := Polynomial k) c).trans (by
    rw [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply])

private theorem chain (d : S k →+ S k)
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

private theorem jac_chain (x y : S k) (P Q : A k) :
    Ds (MvPolynomial.aeval ![x,y] P) * Dz (MvPolynomial.aeval ![x,y] Q) -
      Dz (MvPolynomial.aeval ![x,y] P) * Ds (MvPolynomial.aeval ![x,y] Q) =
      MvPolynomial.aeval ![x,y] (jac P Q) * (Ds x * Dz y - Dz x * Ds y) := by
  have hs (c : k) : Ds (algebraMap k (S k) c) = 0 := by simp [alg_eq,Ds_single]
  have hz (c : k) : Dz (algebraMap k (S k) c) = 0 := by simp [alg_eq,Dz_single]
  rw [chain Ds hs Ds_mul, chain Dz hz Dz_mul, chain Dz hz Dz_mul, chain Ds hs Ds_mul]
  simp only [jac, map_sub, map_mul]
  ring

private theorem lead (u v f g : S k) (hu : u.support ⊆ f.support)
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

private theorem at_first (f g : S k) (hf : f.order = 0) :
    (Ds f * Dz g - Dz f * Ds g).coeff g.order =
      -(Polynomial.derivative (f.coeff 0) * (g.order • g.coeff g.order)) := by
  have a := lead _ _ _ _ (Ds_support f) (Dz_support g)
  have b := lead _ _ _ _ (Dz_support f) (Ds_support g)
  rw [hf, zero_add] at a b
  rw [coeff_sub, a, b, coeff_Ds, coeff_Dz, coeff_Ds, zero_smul, zero_mul, zero_sub, coeff_Dz]

private theorem const_det (P Q : A k) (hj : IsUnit (jac P Q)) (x y : S k)
    (m n : ℤ) (hx : x = single m 1) (hy : Dz y = single n 1) (r : ℤ) :
    ((MvPolynomial.aeval ![x,y] (jac P Q) * (Ds x * Dz y - Dz x * Ds y)).coeff r).natDegree = 0 := by
  obtain ⟨c,hc⟩ : ∃ c : k, jac P Q = MvPolynomial.C c :=
    ⟨_,MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hj).2⟩
  rw [hc, MvPolynomial.aeval_C, alg_eq, hx, hy, Ds_single, Dz_single,
    Polynomial.derivative_one, map_zero, zero_mul, sub_zero,
    single_mul_single, single_mul_single, zero_add, mul_one, mul_smul_comm,
    mul_one, HahnSeries.coeff_single]
  split
  · exact Nat.eq_zero_of_le_zero (le_trans (Polynomial.natDegree_smul_le _ _)
      (Polynomial.natDegree_C _).le)
  · exact Polynomial.natDegree_zero

variable [CharZero k]
theorem simple_top (P Q : A k) (hj : IsUnit (jac P Q)) (x y : S k)
    (m n : ℤ) (_hm : m < 0)
    (hx : x = single m 1)
    (hy : Dz y = single n 1)
    (f g : S k)
    (hf : f = MvPolynomial.aeval ![x,y] P)
    (hg : g = MvPolynomial.aeval ![x,y] Q)
    (hf0 : f.order = 0) (hp : 0 < (f.coeff 0).natDegree)
    (hg0 : g.order < 0) :
    (f.coeff 0).natDegree = 1 := by
  have hd : ((Ds f * Dz g - Dz f * Ds g).coeff g.order).natDegree = 0 := by
    rw [hf, hg, jac_chain]
    exact const_det P Q hj x y m n hx hy _
  have h0 : g ≠ 0 := by
    intro h
    simp [h] at hg0
  have h1 : g.coeff g.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr h0
  have h2 : g.order • g.coeff g.order ≠ 0 :=
    smul_ne_zero hg0.ne h1
  have h3 : Polynomial.derivative (f.coeff 0) ≠ 0 :=
    Polynomial.derivative_eq_zero.not.mpr hp.ne'
  rw [at_first f g hf0, Polynomial.natDegree_neg, Polynomial.natDegree_mul h3 h2,
    Polynomial.natDegree_derivative] at hd
  omega

end PoleChart
end

noncomputable section
namespace PoleChart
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

end PoleChart
end

noncomputable section
namespace PoleChart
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

end PoleChart
end

noncomputable section
namespace PoleChart
open HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

private theorem coeff_base (z : Fin 2 → LaurentSeries Ω)
    (hz : ∀ j i, (z j).coeff i ∈ (⊥ : Subalgebra k Ω)) (P : A k) :
    ∀ i, (MvPolynomial.aeval z P).coeff i ∈ (⊥ : Subalgebra k Ω) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    intro i
    rw [MvPolynomial.aeval_C]
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, PowerSeries.coe_C, C_apply]
    rw [coeff_single]
    split
    · exact Subalgebra.algebraMap_mem _ _
    · exact zero_mem _
  | add P Q hp hq =>
    intro i
    rw [map_add, coeff_add]
    exact add_mem (hp i) (hq i)
  | mul_X P j hp =>
    intro i
    rw [map_mul, MvPolynomial.aeval_X, coeff_mul]
    exact Subalgebra.sum_mem _ fun v _ => mul_mem (hp v.1) (hz j v.2)

theorem first [IsAlgClosed k] (P : A k)
    (m : ℤ) (y : LaurentSeries Ω) (p : Ω)
    (hp : Transcendental k p)
    (hP : MvPolynomial.aeval ![single m 1,y] P = HahnSeries.C p)
    : ∃ n : ℤ, Transcendental k (y.coeff n) ∧
      ∃ c : ℤ → k, ∀ i < n, algebraMap k Ω (c i) = y.coeff i := by
  classical
  let S := (⊥ : Subalgebra k Ω)
  have hex : ∃ i, y.coeff i ∉ S := by
    by_contra! h
    have hz : ∀ j i, (![single m 1,y] j).coeff i ∈ S := by
      intro j i
      fin_cases j
      · change (single m (1:Ω)).coeff i ∈ S
        rw [coeff_single]
        split
        · exact one_mem S
        · exact zero_mem S
      · exact h i
    have hv := coeff_base ![single m 1,y] hz P 0
    rw [hP, C_apply, coeff_single_same] at hv
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hv
    exact hp (ha ▸ isAlgebraic_algebraMap a)
  have hbd : ∃ b, ∀ i, y.coeff i ∉ S → b ≤ i := by
    refine ⟨y.order, fun i hi => le_of_not_gt fun h => hi ?_⟩
    rw [coeff_eq_zero_of_lt_order h]
    exact zero_mem S
  obtain ⟨n, hn, hmin⟩ := Int.exists_least_of_bdd hbd hex
  refine ⟨n, ?_, ?_⟩
  · intro ha
    let u : algebraicClosure k Ω := ⟨y.coeff n, mem_algebraicClosure_iff.mpr ha⟩
    obtain ⟨a, ha'⟩ :=
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := algebraicClosure k Ω)).2 u
    exact hn (Algebra.mem_bot.mpr ⟨a, congrArg (fun v : algebraicClosure k Ω => (v : Ω)) ha'⟩)
  · have hc (i : ℤ) : ∃ a : k, i < n → algebraMap k Ω a = y.coeff i := by
      by_cases hi : i < n
      · have hi' : y.coeff i ∈ S := by
          by_contra h
          exact hi.not_ge (hmin i h)
        obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hi'
        exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    exact ⟨fun i => (hc i).choose, fun i => (hc i).choose_spec⟩

end PoleChart
end

noncomputable section
namespace PoleChart
open HahnSeries
variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
abbrev D (k : Type*) [Field k] := AddMonoidAlgebra (Polynomial k) ℤ

def shifts (R : Type*) [CommRing R] : Multiplicative ℤ →* LaurentSeries R where
  toFun i := single i.toAdd 1
  map_one' := single_zero_one
  map_mul' i j := by
    change single (i.toAdd + j.toAdd) _ = single i.toAdd _ * single j.toAdd _
    rw [single_mul_single,one_mul]

def ev (z : LaurentSeries R) : D k →+* LaurentSeries R :=
  AddMonoidAlgebra.liftNCRingHom (Polynomial.aeval z).toRingHom (shifts R)
    (fun _ _ => Commute.all _ _)

theorem ev_single (z : LaurentSeries R) (i : ℤ) (a : Polynomial k) :
    ev z (AddMonoidAlgebra.single i a) = single i 1 * Polynomial.aeval z a := by
  rw [mul_comm]
  exact AddMonoidAlgebra.liftNC_single _ _ i a

theorem ev_sum (z : LaurentSeries R) (h : D k) :
    ev z h = ∑ i ∈ h.coeff.support, single i 1 * Polynomial.aeval z (h.coeff i) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single h]
  rw [Finsupp.sum, map_sum]
  simp only [ev_single]

def formal : D k →+* S k := ev (HahnSeries.C Polynomial.X)

theorem formal_single (i : ℤ) (a : Polynomial k) :
    formal (AddMonoidAlgebra.single i a) = single i a := by
  have hc : Polynomial.aeval (HahnSeries.C Polynomial.X : S k) a = HahnSeries.C a := by
    let φ : Polynomial k →+* S k :=
      (Polynomial.aeval (HahnSeries.C Polynomial.X : S k)).toRingHom
    have e : φ = HahnSeries.C := by
      apply Polynomial.ringHom_ext
      · intro c
        change Polynomial.aeval _ (Polynomial.C c) = _
        rw [Polynomial.aeval_C, alg_eq, C_apply]
      · exact Polynomial.aeval_X _
    exact DFunLike.congr_fun e a
  rw [formal, ev_single, hc, C_apply, single_mul_single,add_zero,one_mul]

theorem formal_coeff (h : D k) (j : ℤ) : (formal h).coeff j = h.coeff j := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single h]
  rw [Finsupp.sum, map_sum, coeff_sum]
  simp only [formal_single, coeff_single]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · intro hj
    simp [Finsupp.notMem_support_iff.mp hj]

variable {Ω : Type*} [Field Ω] [Algebra k Ω]

theorem transfer {z : LaurentSeries Ω} {w : Ω} (hz : Good z w)
    (hw : Transcendental k w) (h : D k) :
    (ev z h).order = (formal h).order ∧
    (ev z h).leadingCoeff = Polynomial.aeval w (formal h).leadingCoeff := by
  classical
  by_cases h0 : formal h = 0
  · have h1 : h = 0 := by
      ext i
      rw [← formal_coeff,h0]
      rfl
    simp [h1]
  let r := (formal h).order
  have hr : h.coeff r ≠ 0 := by
    rw [← formal_coeff]
    exact coeff_order_eq_zero.not.mpr h0
  have hi (i : ℤ) (hi : i ∈ h.coeff.support) : r ≤ i := by
    apply order_le_of_coeff_ne_zero
    rwa [formal_coeff, ← Finsupp.mem_support_iff]
  have hlow (j : ℤ) (hj : j < r) : (ev z h).coeff j = 0 := by
    rw [ev_sum,coeff_sum]
    apply Finset.sum_eq_zero
    intro i his
    rw [coeff_single_mul, one_mul]
    exact (hz.poly _).1 _ (sub_neg.mpr (hj.trans_le (hi i his)))
  have htop : (ev z h).coeff r = Polynomial.aeval w (h.coeff r) := by
    rw [ev_sum,coeff_sum,Finset.sum_eq_single_of_mem r (Finsupp.mem_support_iff.mpr hr)]
    · rw [coeff_single_mul, one_mul, sub_self]
      exact (hz.poly _).2
    · intro i his hne
      rw [coeff_single_mul, one_mul]
      exact (hz.poly _).1 _ (sub_neg.mpr (lt_of_le_of_ne (hi i his) hne.symm))
  have hn : (ev z h).coeff r ≠ 0 := by
    rw [htop, ← map_zero (Polynomial.aeval w (R := k))]
    exact (transcendental_iff_injective.mp hw).ne hr
  have he : (ev z h).order = r := by
    refine le_antisymm (order_le_of_coeff_ne_zero hn) (le_of_not_gt ?_)
    intro hl
    have he := coeff_order_eq_zero.mp (hlow _ hl)
    exact hn (by rw [he];rfl)
  refine ⟨he, ?_⟩
  rw [leadingCoeff_eq, he, htop, leadingCoeff_eq, formal_coeff]

end PoleChart
end

noncomputable section
namespace PoleChart
open HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

theorem const_series (c : k) :
    algebraMap k (LaurentSeries Ω) c = single 0 (algebraMap k Ω c) :=
  (HahnSeries.algebraMap_apply' ℤ (R := Ω) c).trans (by
    rw [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, C_apply])

theorem trunk (y : LaurentSeries Ω) (n : ℤ) (c : ℤ → k)
    (hc : ∀ i < n, algebraMap k Ω (c i) = y.coeff i) :
    ∃ (z : LaurentSeries Ω) (v : D k), Good z (y.coeff n) ∧ ev z v = y ∧
      Dz (formal v) = single n 1 := by
  classical
  let I := Finset.Ico y.order n
  let u : D k := ∑ i ∈ I, AddMonoidAlgebra.single i (Polynomial.C (c i))
  let b : LaurentSeries Ω := ∑ i ∈ I, single i (algebraMap k Ω (c i))
  let z : LaurentSeries Ω := single (-n) 1 * (y - b)
  refine ⟨z, u + AddMonoidAlgebra.single n Polynomial.X, ?_, ?_, ?_⟩
  · have hb (i : ℤ) : b.coeff i = if i ∈ I then algebraMap k Ω (c i) else 0 := by
      simp only [b,coeff_sum, coeff_single]
      by_cases hi : i ∈ I
      · rw [Finset.sum_eq_single_of_mem i hi,ite_eq_left hi,ite_eq_left rfl]
        intro j _ hj
        simp [Ne.symm hj]
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro j hj
        exact ite_eq_right (fun e : i = j => hi (e.symm ▸ hj))
    have hlow (i : ℤ) (hi : i < n) : (y-b).coeff i = 0 := by
      rw [coeff_sub,hb, sub_eq_zero]
      by_cases ha : y.order ≤ i
      · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨ha,hi⟩),hc _ hi]
      · rw [ite_eq_right (fun h => ha (Finset.mem_Ico.mp h).1)]
        exact coeff_eq_zero_of_lt_order (lt_of_not_ge ha)
    constructor
    · intro i hi
      dsimp only [z]
      rw [coeff_single_mul, one_mul]
      apply hlow
      omega
    · dsimp only [z]
      rw [coeff_single_mul,one_mul,zero_sub,neg_neg,coeff_sub,hb,
        ite_eq_right (by simp [I]),sub_zero]
  · have hu : ev z u = b := by
      simp only [u,b,map_sum,ev_single,Polynomial.aeval_C,const_series,
        single_mul_single,add_zero,one_mul]
    rw [map_add,hu,ev_single,Polynomial.aeval_X]
    dsimp only [z]
    rw [← mul_assoc,single_mul_single,add_neg_cancel,one_mul,single_zero_one,
      one_mul,add_sub_cancel]
  · simp only [u,map_sum,map_add,formal_single,Dz_single,
      Polynomial.derivative_C,Polynomial.derivative_X,single_eq_zero,
      Finset.sum_const_zero,zero_add]

theorem specialize (z : LaurentSeries Ω) (v : D k) (m : ℤ) (H : A k) :
    ∃ a : D k, ev z a = MvPolynomial.aeval ![single m 1,ev z v] H ∧
      formal a = MvPolynomial.aeval ![single m 1,formal v] H := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    refine ⟨AddMonoidAlgebra.single 0 (Polynomial.C c),?_,?_⟩
    · rw [ev_single, single_zero_one, one_mul, Polynomial.aeval_C, MvPolynomial.aeval_C]
    · rw [formal_single, MvPolynomial.aeval_C, alg_eq]
  | add _ _ hp hq =>
    obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨b,hb,hb'⟩ := hq
    exact ⟨a+b,by rw [map_add, ha, hb, map_add],by rw [map_add,ha',hb',map_add]⟩
  | mul_X _ i hp =>
    obtain ⟨a,ha,ha'⟩ := hp
    fin_cases i
    · refine ⟨a * AddMonoidAlgebra.single m 1,?_,?_⟩
      · rw [map_mul,ha,ev_single,map_one (Polynomial.aeval z (R := k)),mul_one,map_mul,MvPolynomial.aeval_X]; rfl
      · rw [map_mul,ha',formal_single,map_mul,MvPolynomial.aeval_X]; rfl
    · refine ⟨a*v,?_,?_⟩
      · rw [map_mul,ha,map_mul,MvPolynomial.aeval_X]; rfl
      · rw [map_mul,ha',map_mul,MvPolynomial.aeval_X]; rfl
end PoleChart
end

noncomputable section
namespace PoleChart
open HahnSeries
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [IsAlgClosed k]
omit [CharZero k] [IsAlgClosed k] in
private theorem lin_mem {w p : Ω} (a : Polynomial k) (ha : a.natDegree = 1)
    (K : IntermediateField k Ω) (hp : p ∈ K) (he : p = Polynomial.aeval w a) :
    w ∈ K := by
  have hn : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hd : a.degree = 1 := by rw [Polynomial.degree_eq_natDegree hn,ha]; rfl
  have hc : algebraMap k Ω a.leadingCoeff ≠ 0 :=
    (map_ne_zero (algebraMap k Ω)).mpr (Polynomial.leadingCoeff_ne_zero.mpr hn)
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, map_add, map_mul,
    Polynomial.aeval_C,Polynomial.aeval_X,Polynomial.aeval_C] at he
  have hx : w = (p - algebraMap k Ω (a.coeff 0)) / algebraMap k Ω a.leadingCoeff := by
    rw [he, add_sub_cancel_right, mul_comm, mul_div_cancel_right₀ _ hc]
  rw [hx]
  exact K.div_mem (K.sub_mem hp (K.algebraMap_mem _)) (K.algebraMap_mem _)

omit [CharZero k] [IsAlgClosed k] in
private theorem spec_mem {w : Ω} (K : IntermediateField k Ω) (hw : w ∈ K) (a : Polynomial k) :
    Polynomial.aeval w a ∈ K := by
  rw [Polynomial.as_sum_range_C_mul_X_pow a, map_sum]
  apply K.sum_mem
  intro i _
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  exact K.mul_mem (K.algebraMap_mem _) (pow_mem hw i)

theorem chart (P Q : A k) (hj : IsUnit (jac P Q))
    (m : ℤ) (hm : m < 0) (y : LaurentSeries Ω) (p : Ω)
    (hp : Transcendental k p)
    (hP : MvPolynomial.aeval ![single m 1,y] P = HahnSeries.C p)
    (hQ : (MvPolynomial.aeval ![single m 1,y] Q).order < 0)
    (K : IntermediateField k Ω) (hK : p ∈ K) (H : A k) :
    (MvPolynomial.aeval ![single m 1,y] H).leadingCoeff ∈ K := by
  obtain ⟨n,hw,c,hc⟩ := first P m y p hp hP
  obtain ⟨z,v,hz,hv,hd⟩ := trunk y n c hc
  obtain ⟨a,ha,ha'⟩ := specialize z v m P
  obtain ⟨b,hb,hb'⟩ := specialize z v m Q
  obtain ⟨d,he,_⟩ := specialize z v m H
  rw [hv,hP] at ha
  rw [hv] at hb he
  obtain ⟨hr,hc0⟩ := transfer hz hw a
  rw [ha, C_apply, order_single hp.ne_zero] at hr
  have hf := hr.symm
  rw [ha, C_apply,leadingCoeff_eq, order_single hp.ne_zero, coeff_single_same,
    leadingCoeff_eq, hf] at hc0
  have hp0 : 0 < ((formal a).coeff 0).natDegree := by
    by_contra! heq
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero heq),
      Polynomial.aeval_C] at hc0
    exact hp (hc0.symm ▸ isAlgebraic_algebraMap _ : IsAlgebraic k p)
  have hq : (formal b).order < 0 := by
    rw [← (transfer hz hw b).1,hb]
    exact hQ
  have ha1 := simple_top P Q hj _ _ m n hm rfl hd _ _ ha' hb' hf hp0 hq
  have hmem := lin_mem _ ha1 K hK hc0
  rw [← he, (transfer hz hw d).2]
  exact spec_mem K hmem _
end PoleChart
end

namespace PoleChart

open PowerSeries LaurentSeries

variable {Ω : Type*} [Field Ω]

private theorem unit_root [CharZero Ω] [IsAlgClosed Ω] (u : PowerSeries Ω)
    (hu : IsUnit u) {m : ℕ} (hm : 0 < m) :
    ∃ v : PowerSeries Ω, IsUnit v ∧ v^m = u := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (constantCoeff u) hm
  have hau : IsUnit a :=
    (isUnit_pow_iff hm.ne').mp (ha.symm ▸ (isUnit_iff_constantCoeff.mp hu))
  let f : Polynomial (PowerSeries Ω) := Polynomial.X^m - Polynomial.C u
  let I : Ideal (PowerSeries Ω) := Ideal.span {X}
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  have hf0 : f.eval (C a) ∈ I := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    simp [f,ha]
  have hdf : IsUnit (f.derivative.eval (C a)) := by
    rw [isUnit_iff_constantCoeff]
    simp only [f,Polynomial.derivative_sub,Polynomial.derivative_C,Polynomial.derivative_X_pow,
      sub_zero,Polynomial.eval_mul,Polynomial.eval_natCast,Polynomial.eval_pow,Polynomial.eval_X,
      map_mul,map_natCast,map_pow,constantCoeff_C]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')).mul (hau.pow _)
  obtain ⟨v,hv,_⟩ := HenselianRing.is_henselian (I := I) f hf (C a) hf0
    (hdf.map (Ideal.Quotient.mk I))
  have he : v^m = u := by simpa [Polynomial.IsRoot,f,sub_eq_zero] using hv
  exact ⟨v,(isUnit_pow_iff hm.ne').mp (he.symm ▸ hu),he⟩


private theorem part_unit {x : LaurentSeries Ω} (hx : x ≠ 0) : IsUnit x.powerSeriesPart := by
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,
    powerSeriesPart_coeff,Nat.cast_zero,add_zero]
  exact HahnSeries.coeff_order_eq_zero.not.mpr hx

private theorem order_unit {v : PowerSeries Ω} (hv : IsUnit v) :
    (v : LaurentSeries Ω).order = 0 := by
  have h0 : (v : LaurentSeries Ω).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_coe]
    simpa using (isUnit_iff_constantCoeff.mp hv).ne_zero
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0)
  by_contra! hh
  have h : (v : LaurentSeries Ω).coeff (v : LaurentSeries Ω).order = 0 := by
    rw [PowerSeries.coeff_coe,ite_eq_left hh]
  exact h0 (by rw [HahnSeries.coeff_order_eq_zero.mp h]; rfl)

private theorem order_inv {v : LaurentSeries Ω} (hv : v ≠ 0) :
    (v⁻¹).order = -v.order := by
  have h := HahnSeries.order_mul (inv_ne_zero hv) hv
  rw [inv_mul_cancel₀ hv,HahnSeries.order_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private theorem order_all (φ : LaurentSeries Ω →ₐ[Ω] LaurentSeries Ω)
    (hu : ∀ v : PowerSeries Ω, IsUnit v → (φ (v : LaurentSeries Ω)).order = 0)
    (hx : (φ (HahnSeries.single 1 1)).order = 1) (x : LaurentSeries Ω) :
    (φ x).order = x.order := by
  by_cases h : x = 0
  · simp [h]
  have he : ∀ i : ℤ, (φ (HahnSeries.single i 1)).order = i := by
    intro i
    rw [RatFunc.single_zpow,map_zpow₀]
    have hn : φ (HahnSeries.single 1 1) ≠ 0 :=
      (map_ne_zero_iff φ φ.injective).mpr (HahnSeries.single_ne_zero one_ne_zero)
    match i with
    | (n : ℕ) => rw [zpow_natCast,HahnSeries.order_pow,hx]; simp
    | -(n+1 : ℕ) =>
      rw [zpow_neg,zpow_natCast,order_inv (pow_ne_zero _ hn),HahnSeries.order_pow,hx]
      simp
  have hh : (v : PowerSeries Ω) → IsUnit v → φ (v : LaurentSeries Ω) ≠ 0 :=
    fun v hv => (hv.map ((φ.toRingHom).comp (HahnSeries.ofPowerSeries ℤ Ω))).ne_zero
  calc
    _ = (φ (HahnSeries.single x.order 1) * φ (x.powerSeriesPart : LaurentSeries Ω)).order :=
      by rw [← map_mul,single_order_mul_powerSeriesPart]
    _ = _ := by
      rw [HahnSeries.order_mul ((map_ne_zero_iff φ φ.injective).mpr
        (HahnSeries.single_ne_zero one_ne_zero)) (hh _ (part_unit h)),he,hu _ (part_unit h),add_zero]

private theorem chartUniformizer (v : PowerSeries Ω) (hv : IsUnit v) :
    ∃ φ : LaurentSeries Ω →ₐ[Ω] LaurentSeries Ω,
      φ ((X*v : PowerSeries Ω) : LaurentSeries Ω) = HahnSeries.single 1 1 ∧
      ∀ x : LaurentSeries Ω, (φ x).order = x.order := by
  let P := X*v
  have hc : constantCoeff P = 0 := by simp [P]
  have h1 : IsUnit (coeff 1 P) := by
    rw [show coeff 1 P = constantCoeff v from
      (coeff_succ_X_mul 0 v).trans (coeff_zero_eq_constantCoeff_apply _)]
    exact isUnit_iff_constantCoeff.mp hv
  let T := P.substInvOfIsUnit h1
  have hT : HasSubst T := HasSubst.substInvOfIsUnit P h1
  let f : PowerSeries Ω →ₐ[Ω] PowerSeries Ω := substAlgHom hT
  have hP : f P = X := by
    unfold f
    rw [coe_substAlgHom]
    exact subst_substInvOfIsUnit_right P hc h1
  have hx : f X ≠ 0 := by
    intro h
    have he : f (X*v) = X := hP
    rw [map_mul,h,zero_mul] at he
    exact X_ne_zero he.symm
  let g := (HahnSeries.ofPowerSeries ℤ Ω).comp f.toRingHom
  have hg : ∀ y : Submonoid.powers (X : PowerSeries Ω), IsUnit (g y) := by
    rintro ⟨_,n,rfl⟩
    change IsUnit (g (X^n))
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff (HahnSeries.ofPowerSeries ℤ Ω) HahnSeries.ofPowerSeries_injective).mpr hx)).pow n
  let r : LaurentSeries Ω →+* LaurentSeries Ω := IsLocalization.lift hg
  have hr (w : PowerSeries Ω) : r (w : LaurentSeries Ω) = (f w : LaurentSeries Ω) :=
    IsLocalization.lift_eq (S := LaurentSeries Ω) (g := g) hg w
  let φ : LaurentSeries Ω →ₐ[Ω] LaurentSeries Ω :=
    { r with
      commutes' := by
        intro a
        change r (algebraMap Ω (LaurentSeries Ω) a) = _
        rw [LaurentSeries.algebraMap_apply,← PowerSeries.coe_C,hr]
        exact congrArg (HahnSeries.ofPowerSeries ℤ Ω) (f.commutes a) }
  have hf (w : PowerSeries Ω) : φ (w : LaurentSeries Ω) = (f w : LaurentSeries Ω) :=
    hr w
  have hn : φ (P : LaurentSeries Ω) = HahnSeries.single 1 1 := by
    rw [hf,hP,PowerSeries.coe_X]
  have hu (w : PowerSeries Ω) (hw : IsUnit w) : (φ (w : LaurentSeries Ω)).order = 0 :=
    hf w ▸ order_unit (hw.map f)
  refine ⟨φ,hn,order_all φ hu ?_⟩
  have he : φ (HahnSeries.single 1 1) * φ (v : LaurentSeries Ω) = HahnSeries.single 1 1 := by
    rw [← map_mul,← PowerSeries.coe_X,← PowerSeries.coe_mul]
    rw [PowerSeries.coe_X]
    exact hn
  have h := congrArg HahnSeries.order he
  rw [HahnSeries.order_mul (left_ne_zero_of_mul (he ▸ HahnSeries.single_ne_zero one_ne_zero))
      (right_ne_zero_of_mul (he ▸ HahnSeries.single_ne_zero one_ne_zero)),
    hu v hv,add_zero,HahnSeries.order_single one_ne_zero] at h
  exact h


theorem normalize [CharZero Ω] [IsAlgClosed Ω] (x : LaurentSeries Ω) (hx : x.order < 0) :
    ∃ φ : LaurentSeries Ω →ₐ[Ω] LaurentSeries Ω,
      φ x = HahnSeries.single x.order 1 ∧ ∀ z : LaurentSeries Ω, (φ z).order = z.order := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hi := order_inv hx0
  let m := (x⁻¹).order.toNat
  have hm : 0 < m := by dsimp [m]; omega
  have he : (m : ℤ) = (x⁻¹).order := Int.toNat_of_nonneg (by omega)
  obtain ⟨v,hv,hv'⟩ := unit_root _ (part_unit (inv_ne_zero hx0)) hm
  obtain ⟨φ,hφ,hord⟩ := chartUniformizer v hv
  refine ⟨φ,?_,hord⟩
  have hh : ((X*v : PowerSeries Ω) : LaurentSeries Ω)^m = x⁻¹ := by
    rw [← PowerSeries.coe_pow,mul_pow,hv']
    exact X_order_mul_powerSeriesPart he
  apply inv_injective
  rw [← map_inv₀,← hh,map_pow,hφ,← RatFunc.single_one_eq_pow,he,hi,HahnSeries.inv_single,inv_one]

end PoleChart

namespace PoleChart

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

end PoleChart

noncomputable section
namespace PoleChart
open HahnSeries

variable {k Ω : Type*} [Field k] [Field Ω]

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

private theorem leading_θ (ψ : LaurentSeries Ω →ₐ[Ω] LaurentSeries Ω)
    (ho : ∀ x, (ψ x).order = x.order) {θ : Ω} (hθ : θ ≠ 0) :
    (ψ (C θ + single 1 1)).leadingCoeff = θ := by
  have hc : ψ (C θ) = C θ := by
    rw [← LaurentSeries.algebraMap_apply,ψ.commutes]
  have he : (C θ : LaurentSeries Ω).orderTop < (ψ (single 1 1)).orderTop := by
    rw [← order_eq_orderTop_of_ne_zero (C_ne_zero hθ),order_C,WithTop.coe_zero]
    apply zero_lt_orderTop_of_order
    rw [ho,order_single one_ne_zero]
    exact zero_lt_one
  rw [map_add,hc,leadingCoeff_add_eq_left he,leadingCoeff_eq,order_C,C_apply,coeff_single]
  simp

variable [Algebra k Ω] [CharZero k] [IsAlgClosed k]

private theorem lead_coord (P Q : A k) (hj : IsUnit (jac P Q))
    (z : Fin 2 → LaurentSeries Ω) (p : Ω) (hp : Transcendental k p)
    (hP : MvPolynomial.aeval z P = C p)
    (hQ : (MvPolynomial.aeval z Q).order < 0)
    (K : IntermediateField k Ω) (hK : p ∈ K)
    (i : Fin 2) (hn : (z i).order < 0) (hh : z i = single (z i).order 1) (H : A k) :
    (MvPolynomial.aeval z H).leadingCoeff ∈ K := by
  let e := Equiv.swap (0 : Fin 2) i
  let w : Fin 2 → LaurentSeries Ω := ![single (z i).order 1, z (e.symm 1)]
  have hw : w = z ∘ e.symm := by
    funext j
    fin_cases j
    · change single (z i).order 1 = z (e.symm 0)
      simpa only [e,Equiv.symm_swap,Equiv.swap_apply_left] using hh.symm
    · rfl
  have he (R : A k) : MvPolynomial.aeval w (MvPolynomial.rename e R) = MvPolynomial.aeval z R := by
    rw [MvPolynomial.aeval_rename,hw,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
  have hf : MvPolynomial.aeval w (MvPolynomial.rename e P) = C p := (he P).trans hP
  have hg : (MvPolynomial.aeval w (MvPolynomial.rename e Q)).order < 0 := by rw [he]; exact hQ
  rw [← he H]
  exact chart _ _ (swappedJac P Q hj i) _ hn _ _ hp hf hg K hK _

omit [CharZero k] [IsAlgClosed k] in
private theorem coord_eval (φ : L k →ₐ[k] LaurentSeries Ω) (R : A k) :
    φ (emb k R) = MvPolynomial.aeval (fun i => φ (emb k (MvPolynomial.X i))) R := by
  let F := φ.comp (IsScalarTower.toAlgHom k (A k) (L k))
  exact DFunLike.congr_fun (MvPolynomial.aeval_unique F) R

theorem descend [CharZero Ω] [IsAlgClosed Ω] (P Q : A k) (hj : IsUnit (jac P Q))
    (t : L k) (φ : L k →ₐ[k] LaurentSeries Ω) (θ p : Ω) (hθ : θ ≠ 0)
    (hp : Transcendental k p) (hP : φ (emb k P) = HahnSeries.C p)
    (hQ : (φ (emb k Q)).order < 0) (ht : φ t = HahnSeries.C θ + single 1 1)
    (K : IntermediateField k Ω) (hK : p ∈ K) : θ ∈ K := by
  let z := fun i : Fin 2 => φ (emb k (MvPolynomial.X i))
  obtain ⟨i,hi⟩ : ∃ i, (z i).order < 0 := by
    by_contra! hn
    rw [coord_eval] at hQ
    exact hQ.not_ge (Good.mv z hn Q)
  obtain ⟨ψ,hψ,ho⟩ := normalize _ hi
  have := IsScalarTower.of_algebraMap_eq (R := k) (S := Ω) (A := LaurentSeries Ω)
    (fun r => by rw [LaurentSeries.algebraMap_apply,HahnSeries.algebraMap_apply',
      PowerSeries.algebraMap_apply,PowerSeries.coe_C])
  let Φ := (ψ.restrictScalars k).comp φ
  let w := fun i : Fin 2 => Φ (emb k (MvPolynomial.X i))
  have hw (j : Fin 2) : w j = ψ (z j) := rfl
  have hP' : MvPolynomial.aeval w P = C p := by
    rw [← coord_eval]
    change ψ (φ (emb k P)) = _
    rw [hP,← LaurentSeries.algebraMap_apply,ψ.commutes]
  have hQ' : (MvPolynomial.aeval w Q).order < 0 := by
    rw [← coord_eval]
    change (ψ (φ (emb k Q))).order < 0
    rw [ho]
    exact hQ
  have hall (H : A k) : (Φ (emb k H)).leadingCoeff ∈ K := by
    rw [coord_eval]
    apply lead_coord P Q hj w p hp hP' hQ' K hK i
    · rw [hw,ho]
      exact hi
    · rw [hw,ho]
      exact hψ
  have hθ' : (Φ t).leadingCoeff = θ := by
    change (ψ (φ t)).leadingCoeff = _
    rw [ht]
    exact leading_θ ψ ho hθ
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A k) t
  have hn : emb k b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (A k) (L k))).mpr (nonZeroDivisors.ne_zero hb)
  have hne : Φ (emb k b) ≠ 0 := (map_ne_zero_iff _ Φ.injective).mpr hn
  have hm : t * emb k b = emb k a := (eq_div_iff hn).mp he.symm
  have heq := congrArg HahnSeries.leadingCoeff (congrArg Φ hm)
  rw [map_mul,leadingCoeff_mul,hθ'] at heq
  rw [(eq_div_iff (leadingCoeff_ne_zero.mpr hne)).mpr heq]
  exact K.div_mem (hall a) (hall b)

end PoleChart
end

noncomputable section
namespace PoleChart
open HahnSeries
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

private theorem chart_const {K Ω E : Type*} [Field K] [Field Ω] [Field E]
    [Algebra K Ω] [Algebra K E] (φ : E →ₐ[K] LaurentSeries Ω) (p : K) :
    φ (algebraMap K E p) = HahnSeries.C (algebraMap K Ω p) :=
  (φ.commutes p).trans (flat_alg _)

private theorem splits_via_roots {K : Type*} [Field K] (f : Polynomial K)
    (h : ∀ θ : AlgebraicClosure K, θ ≠ 0 → Polynomial.aeval θ f = 0 →
      θ ∈ (algebraMap K (AlgebraicClosure K)).range) : f.Splits := by
  refine Polynomial.Splits.of_splits_algebraMap (A := AlgebraicClosure K)
    (IsAlgClosed.splits _) ?_
  intro θ hz
  by_cases hθ : θ = 0
  · exact ⟨0,(map_zero _).trans hθ.symm⟩
  exact h θ hθ (Polynomial.mem_rootSet.mp hz).2

private theorem chart_data {E : Type*} [Field E] [Algebra k E]
    (P Q t : E) (K : IntermediateField k E) (hP' : P ∈ K)
    (hp : Transcendental k P)
    (ht : Transcendental K t)
    (hgen : IntermediateField.adjoin K ({t} : Set E) = ⊤)
    (f g : Polynomial K) (hc : IsCoprime f g)
    (he : Q * Polynomial.aeval t g = Polynomial.aeval t f)
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω]
    (θ : Ω) (hz : Polynomial.aeval θ g = 0) :
    ∃ (φ : E →ₐ[k] LaurentSeries Ω) (p : Ω) (J : IntermediateField k Ω),
      Transcendental k p ∧ φ P = HahnSeries.C p ∧ (φ Q).order < 0 ∧
      φ t = HahnSeries.C θ + single 1 1 ∧ p ∈ J ∧
      (θ ∈ J → θ ∈ (algebraMap K Ω).range) := by
  let e := IsScalarTower.toAlgHom k K Ω
  let p : K := ⟨P,hP'⟩
  have hp' : Transcendental k (e p) := by
    intro h
    exact hp (IntermediateField.isAlgebraic_iff.mp
      ((isAlgebraic_algHom_iff e e.injective).mp h))
  obtain ⟨φ,hφ⟩ := embed K t ht hgen θ
  have hQ := pole_of_root t Q φ θ hφ f g hc he hz
  have hP := chart_const φ p
  rw [IntermediateField.algebraMap_apply] at hP
  let ψ : E →ₐ[k] LaurentSeries Ω :=
    { φ.toRingHom with
      commutes' := by
        intro x
        change φ (algebraMap k E x) = _
        rw [IsScalarTower.algebraMap_apply k K E, φ.commutes,
          flat_alg (Ω := Ω) (K := K), flat_alg (Ω := Ω) (K := k),
          ← IsScalarTower.algebraMap_apply k K Ω] }
  refine ⟨ψ,e p,e.fieldRange,hp',hP,hQ,hφ,?_,?_⟩
  · exact AlgHom.mem_fieldRange.mpr ⟨p,rfl⟩
  · intro hu
    exact AlgHom.mem_fieldRange.mp hu

variable [CharZero k] [IsAlgClosed k]

private theorem split_aux (P Q : A k) (hj : IsUnit (jac P Q)) (t : L k)
    (K : IntermediateField k (L k)) (hP' : emb k P ∈ K)
    (hp : Transcendental k (emb k P))
    (ht : Transcendental K t)
    (hgen : IntermediateField.adjoin K ({t} : Set (L k)) = ⊤)
    (f g : Polynomial K) (hc : IsCoprime f g)
    (he : emb k Q * Polynomial.aeval t g = Polynomial.aeval t f) : g.Splits := by
  apply splits_via_roots
  intro θ hθ hz
  obtain ⟨φ,p,J,hp1,hP,hQ,hφ,hJ,hout⟩ :=
    chart_data (emb k P) (emb k Q) t K hP' hp ht hgen f g hc he θ hz
  exact hout (descend P Q hj t φ θ p hθ hp1 hP hQ hφ J hJ)

theorem split (P Q : A k) (hj : IsUnit (jac P Q)) (t : L k)
    (h : IntermediateField.adjoin k ({emb k P,t} : Set (L k)) = ⊤)
    (f g : Polynomial (base P)) (hc : IsCoprime f g)
    (he : emb k Q * Polynomial.aeval t g = Polynomial.aeval t f) : g.Splits := by
  obtain ⟨hp,ht,hgen⟩ := generate P Q hj t h
  exact split_aux P Q hj t (base P) (IntermediateField.subset_adjoin k _
    (Set.mem_singleton _)) hp ht hgen f g hc he

end PoleChart
end



theorem Conjectures.PlanarJacobian.AuditGeneratorSplitDenominator : (by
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
    let K := IntermediateField.adjoin k ({emb P} : Set L)
    ∀ t : L, IntermediateField.adjoin k ({emb P, t} : Set L) = ⊤ →
    ∀ f g : Polynomial K, g ≠ 0 → IsCoprime f g →
      emb Q * Polynomial.aeval t g = Polynomial.aeval t f →
      g.Splits) := by
  classical
  intro k _ _ _ A X J _Inv L emb P Q hj K t h f g _ hc he
  exact PoleChart.split P Q hj t h f g hc he
