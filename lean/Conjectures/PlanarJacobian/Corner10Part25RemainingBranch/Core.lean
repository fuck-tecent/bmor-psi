import Conjectures.PlanarJacobian.NewtonLatticeHomothety
import Conjectures.PlanarJacobian.WeightedLeadingBracket
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Conjectures.PlanarJacobian.CoordinateComponent
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib

namespace Corner1025Face
open MvPolynomial Finsupp
variable {k : Type*} [Field k] [CharZero k]
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev Idx := Fin 2 →₀ ℕ

noncomputable def index (e : ℕ × ℕ) : Idx := single 0 e.1 + single 1 e.2
def wt (w : Fin 2 → ℤ) (e : Idx) : ℤ := w 0 * e 0 + w 1 * e 1

def edge (P : A k) (w : Fin 2 → ℤ) (d : ℤ) (a b : ℕ × ℕ) : Prop :=
  index a ∈ P.support ∧ index b ∈ P.support ∧ wt w (index a) = d ∧ wt w (index b) = d ∧
  ∀ e ∈ P.support, wt w e ≤ d ∧ (wt w e = d → a.2 ≤ e 1 ∧ e 1 ≤ b.2)

theorem weight_eq_wt (w : Fin 2 → ℤ) (e : Idx) : weight w e = wt w e := by
  simp only [wt,weight_eq_sum,Fin.sum_univ_two,nsmul_eq_mul]
  ring

/-- Integer-weight version of the coefficient projection in WeightedLeadingBracket.
    The upper bounds are supplied by the supporting edges. -/
private theorem face_product (w : Fin 2 → ℤ) (m n : ℤ) (P Q : A k)
    (hp : ∀ e ∈ P.support, weight w e ≤ m) (hq : ∀ e ∈ Q.support, weight w e ≤ n)
    (i j : Fin 2) (d : Idx) :
    (pderiv i (weightedHomogeneousComponent w m P) *
      pderiv j (weightedHomogeneousComponent w n Q)).coeff d =
    if weight w d + w i + w j = m + n then (pderiv i P * pderiv j Q).coeff d else 0 := by
  classical
  simp only [coeff_mul]
  have term (x : Idx × Idx) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
      (pderiv i (weightedHomogeneousComponent w m P)).coeff x.1 *
        (pderiv j (weightedHomogeneousComponent w n Q)).coeff x.2 =
      if weight w d + w i + w j = m + n then
        (pderiv i P).coeff x.1 * (pderiv j Q).coeff x.2 else 0 := by
    have eq := congrArg (weight w) (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    rw [map_add] at eq
    simp only [coeff_pderiv,coeff_weightedHomogeneousComponent,map_add,weight_single,one_smul]
    by_cases eP : P.coeff (x.1 + single i 1) = 0
    · simp [eP,apply_ite]
    by_cases eQ : Q.coeff (x.2 + single j 1) = 0
    · simp [eQ,apply_ite]
    have a := hp _ (MvPolynomial.mem_support_iff.mpr eP)
    have b := hq _ (MvPolynomial.mem_support_iff.mpr eQ)
    simp only [map_add,weight_single,one_smul] at a b
    split_ifs <;> first | rfl | omega | simp_all
  rw [Finset.sum_congr rfl term]
  split <;> simp_all

theorem signed_face_bracket (w : Fin 2 → ℤ) (m n : ℤ) (P Q : A k)
    (hp : ∀ e ∈ P.support, weight w e ≤ m) (hq : ∀ e ∈ Q.support, weight w e ≤ n)
    (h : w 0 + w 1 < m+n)
    (hj : IsUnit (pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q)) :
    let P₀ := weightedHomogeneousComponent w m P
    let Q₀ := weightedHomogeneousComponent w n Q
    pderiv 0 P₀ * pderiv 1 Q₀ - pderiv 1 P₀ * pderiv 0 Q₀ = 0 := by
  classical
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  ext d
  change (_ - _ : A k).coeff d = 0
  rw [coeff_sub,face_product w m n P Q hp hq,face_product w m n P Q hp hq]
  have eq : weight w d + w 1 + w 0 = weight w d + w 0 + w 1 := by omega
  simp only [eq]
  split_ifs with t
  · have hd : d ≠ 0 := by rintro rfl; simp at t; omega
    have eqc := congrArg (fun R : A k => R.coeff d) hc
    simpa only [coeff_sub,coeff_C_of_ne_zero hd] using eqc
  · simp

theorem lattice_parameters {P : A k} {m : ℕ}
    (eP : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m)) (d : Idx)
    (hd : d ∈ P.support) (ht : wt ![4,-1] d = 15*(m:ℤ)) :
    ∃ i ≤ 6*m, d 0 = 4*m+i ∧ d 1 = m+4*i := by
  obtain ⟨low,high⟩ := (eP.2.2.2.2 _ hd).2 ht
  change m ≤ d 1 at low
  change d 1 ≤ 25*m at high
  change 4*(d 0:ℤ) + -1*(d 1:ℤ) = 15*(m:ℤ) at ht
  exact ⟨d 0 - 4*m,by omega,by omega,by omega⟩

theorem original_grid_obstruction (m n : ℕ) (hc : Nat.Coprime m n) :
    ¬ (4 ∣ 21*m ∧ 4 ∣ 21*n) := by
  rintro ⟨hm, hn⟩
  have h : 4 ∣ m := by omega
  have h' : 4 ∣ n := by omega
  have hh := Nat.dvd_gcd h h'
  rw [hc.gcd_eq_one] at hh
  omega

theorem frozen_edge_bracket (P Q : A k) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hp : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q)) :
    let P₀ := weightedHomogeneousComponent ![(4:ℤ),-1] (15*(m:ℤ)) P
    let Q₀ := weightedHomogeneousComponent ![(4:ℤ),-1] (15*(n:ℤ)) Q
    pderiv 0 P₀ * pderiv 1 Q₀ - pderiv 1 P₀ * pderiv 0 Q₀ = 0 := by
  apply signed_face_bracket _ _ _ P Q _ _ _ hj
  · intro e he; rw [weight_eq_wt]; exact (hp.2.2.2.2 e he).1
  · intro e he; rw [weight_eq_wt]; exact (hq.2.2.2.2 e he).1
  · change (4:ℤ) + (-1) < 15*m + 15*n
    omega


def hull₀ (P : A k) : Set (ℚ × ℚ) :=
  convexHull ℚ (insert (0,0)
    ((fun e : Idx => ((e 0 : ℚ), (e 1 : ℚ))) '' (P.support : Set _)))
def scaledHull (S : Finset (ℕ × ℕ)) (t : ℕ) : Set (ℚ × ℚ) :=
  convexHull ℚ ((fun e : ℕ × ℕ =>
    (((t*e.1 : ℕ) : ℚ), ((t*e.2 : ℕ) : ℚ))) '' (S : Set _))

private theorem degree_lower_bound (P : A k) (m : ℕ)
    (hp : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m)) :
    35*m ≤ P.totalDegree := by
  have hd := le_totalDegree hp.2.1
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
  simpa [index, Finsupp.single_apply, show 10*m + 25*m=35*m by omega] using hd

theorem newton_window (P Q : A k) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hcop : Nat.Coprime m n) (hr : P.totalDegree*n = Q.totalDegree*m)
    (hp : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q)) :
    ∃ S : Finset (ℕ × ℕ), hull₀ P=scaledHull S m ∧ hull₀ Q=scaledHull S n := by
  have dp := degree_lower_bound P m hp
  have dq := degree_lower_bound Q n hq
  have dvs : m ∣ P.totalDegree*n := hr ▸ dvd_mul_left _ _
  obtain ⟨b,hb⟩ := hcop.dvd_of_dvd_mul_right dvs
  have eq : Q.totalDegree = n*b := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < m by omega)
    calc Q.totalDegree*m = P.totalDegree*n := hr.symm
         _ = (n*b)*m := by rw [hb]; ring
  have bn : b ≠ 0 := by intro h; rw [h,mul_zero] at hb; omega
  have eqg : Nat.gcd P.totalDegree Q.totalDegree = b := by
    rw [hb,eq,Nat.gcd_mul_right,hcop.gcd_eq_one]
    simp
  obtain ⟨S,h₁,h₂⟩ := Conjectures.PlanarJacobian.NewtonLatticeHomothety k P Q
    (by omega) (by omega) hj
  have hₘ : P.totalDegree / Nat.gcd P.totalDegree Q.totalDegree = m := by
    rw [eqg,hb,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero bn)]
  have hₙ : Q.totalDegree / Nat.gcd P.totalDegree Q.totalDegree = n := by
    rw [eqg,eq,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero bn)]
  exact ⟨S,by simpa only [hull₀,scaledHull,hₘ] using h₁,by simpa only [hull₀,scaledHull,hₙ] using h₂⟩

end Corner1025Face

namespace CornerChartWronskian
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]
private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
private noncomputable def J (p q : A k) := pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q

private theorem pullback (f z : A k) (P Q : Polynomial k) (i j : ℕ)
    (hf : f ≠ 0) (hd : J f z ≠ 0)
    (h : J (f^(i+1)*Polynomial.aeval z P) (f^(j+1)*Polynomial.aeval z Q) = 0) :
    Polynomial.aeval z (Polynomial.C ((i:k)+1)*P*Q.derivative -
      Polynomial.C ((j:k)+1)*P.derivative*Q) = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero i hf) (pow_ne_zero j hf))
    (mul_ne_zero hf hd))
  simp only [J,pderiv_mul,pderiv_pow,Nat.add_one_sub_one,Derivation.map_aeval,
    smul_eq_mul,Nat.cast_add,Nat.cast_one] at h
  simp only [pow_succ] at h
  simp only [map_sub,map_mul,map_add,map_natCast,map_one,J,mul_zero]
  linear_combination h

theorem wronskian_of_edge_bracket (P Q : Polynomial k) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    let x : A k := X 0
    let y : A k := X 1
    let z := x * y^4
    let f := x^4 * y
    let E := f^m * Polynomial.aeval z P
    let F := f^n * Polynomial.aeval z Q
    pderiv 0 E * pderiv 1 F - pderiv 1 E * pderiv 0 F = 0 →
      Polynomial.C (m:k)*P*Q.derivative = Polynomial.C (n:k)*P.derivative*Q := by
  intro x y z f E F h
  have hx : x ≠ 0 := X_ne_zero 0
  have hy : y ≠ 0 := X_ne_zero 1
  have hf : f ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hy
  have det : J f z = 15*x^4*y^4 := by
    simp [J,x,y,z,f,pderiv_X]
    ring
  have hd : J f z ≠ 0 := det ▸ mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
    (pow_ne_zero _ hy)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have val := pullback f z P Q i j hf hd h
  let ρ : A k →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X,1]
  have left : ρ z = Polynomial.X := by simp [ρ,z,x,y]
  have eq := congrArg ρ val
  rw [← Polynomial.aeval_algHom_apply,left,Polynomial.aeval_X_left_apply,map_zero] at eq
  simpa only [Nat.cast_succ] using sub_eq_zero.mp eq

end CornerChartWronskian

namespace CornerEdgeRepresentation
open MvPolynomial

noncomputable def grid (m j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (4*m+j) + Finsupp.single 1 (m+4*j)

@[simp] theorem grid_zero (m j : ℕ) : grid m j 0 = 4*m+j := by simp [grid]
@[simp] theorem grid_one (m j : ℕ) : grid m j 1 = m+4*j := by simp [grid]

theorem representation {k : Type*} [Field k] (R : MvPolynomial (Fin 2) k) (m : ℕ)
    (hs : ∀ d ∈ R.support, ∃ j ≤ 6*m, d 0 = 4*m+j ∧ d 1 = m+4*j)
    (hl : R.coeff (grid m 0) ≠ 0) (hr : R.coeff (grid m (6*m)) ≠ 0) :
    ∃ p : Polynomial k, p.coeff 0 ≠ 0 ∧ p.natDegree = 6*m ∧
      R = ((X 0)^4 * X 1)^m * Polynomial.aeval (X 0 * (X 1)^4) p := by
  classical
  let I := Finset.range (6*m+1)
  let a := fun j => R.coeff (grid m j)
  let p := ∑ j ∈ I, Polynomial.monomial j (a j)
  have coeff (j : ℕ) : p.coeff j = if j ∈ I then a j else 0 := by
    simp [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
  have low : p.coeff 0 ≠ 0 := by simpa [coeff,I,a] using hl
  have high : p.coeff (6*m) ≠ 0 := by simpa [coeff,I,a] using hr
  have deg : p.natDegree = 6*m := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ high
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    rw [coeff,if_neg]
    simp [I]
    omega
  have inj : Function.Injective (grid m) := by
    intro j l eq
    simpa using DFunLike.congr_fun eq (0 : Fin 2)
  have subset : R.support ⊆ I.image (grid m) := by
    intro d hd
    obtain ⟨j,hj,h0,h1⟩ := hs d hd
    refine Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),?_⟩
    ext i
    fin_cases i <;> simp [h0,h1]
  have expansion : R = ∑ j ∈ I, monomial (grid m j) (a j) := by
    calc
      R = ∑ v ∈ R.support, monomial v (R.coeff v) := R.as_sum
      _ = ∑ v ∈ I.image (grid m), monomial v (R.coeff v) :=
        Finset.sum_subset subset (fun v _ hv => by simp [notMem_support_iff.mp hv])
      _ = _ := Finset.sum_image (fun _ _ _ _ h => inj h)
  refine ⟨p,low,deg,?_⟩
  rw [expansion,show p = ∑ j ∈ I, Polynomial.monomial j (a j) from rfl,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.aeval_monomial,← C_eq_algebraMap]
  change monomial (grid m j) (a j) =
    ((X (0 : Fin 2))^4*X 1)^m * (C (a j) * (X 0*(X 1)^4)^j)
  rw [grid,monomial_add_single,← C_mul_X_pow_eq_monomial]
  simp only [mul_pow,← pow_mul,pow_add]
  ring

end CornerEdgeRepresentation

namespace CornerEdgePower
open Polynomial UniqueFactorizationMonoid
variable {k : Type*} [Field k] [CharZero k]

private theorem associated_of_wronskian (P Q : Polynomial k) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : wronskian P Q = 0) : Associated P Q := by
  classical
  letI := Classical.arbitrary (NormalizedGCDMonoid (Polynomial k))
  obtain ⟨p,q,hp,hq,hu⟩ := extract_gcd P Q
  let g := GCDMonoid.gcd P Q
  change P = g * p at hp
  change Q = g * q at hq
  have hg : g ≠ 0 := fun hz => hP (by simp [hp,hz])
  have hp0 : p ≠ 0 := fun hz => hP (by simp [hp,hz])
  have hq0 : q ≠ 0 := fun hz => hQ (by simp [hq,hz])
  have hc : IsRelPrime p q := fun _ ha hb => isUnit_of_dvd_unit (dvd_gcd ha hb) hu
  have hw : wronskian p q = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [hp,hq,wronskian,derivative_mul,derivative_mul] at h
    unfold wronskian
    linear_combination h
  obtain ⟨pd,qd⟩ := hc.isCoprime.wronskian_eq_zero_iff.mp hw
  have unit (a : Polynomial k) (ha : a ≠ 0) (hd : a.derivative = 0) : IsUnit a := by
    have eq := eq_C_of_derivative_eq_zero hd
    have nz : a.coeff 0 ≠ 0 := fun hz => ha (by simpa [hz] using eq)
    exact eq ▸ (isUnit_iff_ne_zero.mpr nz).map C
  rw [hp,hq]
  exact Associated.mul_left g ((associated_one_iff_isUnit.mpr (unit p hp0 pd)).trans
    (associated_one_iff_isUnit.mpr (unit q hq0 qd)).symm)

theorem common_face (P Q : Polynomial k) (m n width : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (nz : P ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree = width*m)
    (h : C (m : k)*P*Q.derivative = C (n : k)*P.derivative*Q) :
    ∃ (H : Polynomial k) (a b : k), H.natDegree = width ∧
      a ≠ 0 ∧ b ≠ 0 ∧ P = C a * H^m ∧ Q = C b * H^n := by
  classical
  have hw : wronskian (P^n) (Q^m) = 0 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [wronskian,derivative_pow_succ,derivative_pow_succ]
    simp only [Nat.cast_succ,pow_succ] at h ⊢
    linear_combination P^j * Q^i * h
  have assoc := associated_of_wronskian _ _ (pow_ne_zero n nz) (pow_ne_zero m hQ) hw
  let S := normalizedFactors P
  let T := normalizedFactors Q
  have he := (associated_iff_normalizedFactors_eq_normalizedFactors
    (pow_ne_zero n nz) (pow_ne_zero m hQ)).mp assoc
  rw [normalizedFactors_pow, normalizedFactors_pow] at he
  have counts (x) : n*S.count x = m*T.count x := by
    simpa only [Multiset.count_nsmul] using congrArg (Multiset.count x) he
  have div (x) : m ∣ S.count x := hc.dvd_of_dvd_mul_left (counts x ▸ dvd_mul_right _ _)
  let Z := S.toFinset ∪ T.toFinset
  let H := ∏ x ∈ Z, x ^ (S.count x / m)
  have ep : H^m = S.prod := by
    rw [Finset.prod_multiset_count_of_subset S Z Finset.subset_union_left]
    dsimp only [H]
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun x _ => by rw [← pow_mul, Nat.div_mul_cancel (div x)])
  have eq : H^n = T.prod := by
    rw [Finset.prod_multiset_count_of_subset T Z Finset.subset_union_right]
    dsimp only [H]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro x _
    rw [← pow_mul]
    congr 1
    apply Nat.eq_of_mul_eq_mul_left hm
    calc
      m * (S.count x / m * n) = n*(S.count x/m*m) := by ring
      _ = n * S.count x := by rw [Nat.div_mul_cancel (div x)]
      _ = m * T.count x := counts x
  have ap : Associated (H^m) P := ep ▸ prod_normalizedFactors nz
  have aq : Associated (H^n) Q := eq ▸ prod_normalizedFactors hQ
  obtain ⟨u,hu⟩ := ap
  obtain ⟨v,hv⟩ := aq
  obtain ⟨a,ha,ea⟩ := Polynomial.isUnit_iff.mp u.isUnit
  obtain ⟨b,hb,eb⟩ := Polynomial.isUnit_iff.mp v.isUnit
  have Pform : P = C a * H^m := by rw [← hu,← ea,mul_comm]
  have Qform : Q = C b * H^n := by rw [← hv,← eb,mul_comm]
  rw [Pform,natDegree_C_mul_of_isUnit ha,natDegree_pow,Nat.mul_comm width] at hdeg
  exact ⟨H,a,b,Nat.eq_of_mul_eq_mul_left hm hdeg,ha.ne_zero,hb.ne_zero,Pform,Qform⟩

theorem common_sextic (P Q : Polynomial k) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : m.Coprime n) (hP : P.coeff 0 ≠ 0) (hQ : Q ≠ 0) (hdeg : P.natDegree = 6*m)
    (h : C (m : k)*P*Q.derivative = C (n : k)*P.derivative*Q) :
    ∃ (H : Polynomial k) (a b : k), H.natDegree = 6 ∧ H.coeff 0 ≠ 0 ∧
      a ≠ 0 ∧ b ≠ 0 ∧ P = C a * H^m ∧ Q = C b * H^n := by
  have nz : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨H,a,b,deg,ha,hb,Pform,Qform⟩ := common_face P Q m n 6 hm hn hc nz hQ hdeg h
  refine ⟨H,a,b,deg,?_,ha,hb,Pform,Qform⟩
  intro hz
  apply hP
  rw [Pform,coeff_C_mul,coeff_zero_eq_eval_zero,eval_pow,← coeff_zero_eq_eval_zero,
    hz,zero_pow hm.ne',mul_zero]

end CornerEdgePower

namespace Corner1025Face
open MvPolynomial CornerEdgeRepresentation
variable {k : Type*} [Field k] [CharZero k]

theorem frozen_representation (P : A k) (m : ℕ)
    (hp : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m)) :
    ∃ p : Polynomial k, p.coeff 0 ≠ 0 ∧ p.natDegree = 6*m ∧
      weightedHomogeneousComponent ![(4:ℤ),-1] (15*(m:ℤ)) P =
        ((X 0)^4 * X 1)^m * Polynomial.aeval (X 0 * (X 1)^4) p := by
  classical
  apply representation
  · intro d hd
    rw [MvPolynomial.mem_support_iff,coeff_weightedHomogeneousComponent,weight_eq_wt] at hd
    split at hd
    · exact lattice_parameters hp d (MvPolynomial.mem_support_iff.mpr hd) ‹_›
    · contradiction
  · have eq₀ : grid m 0 = index (4*m,m) := by simp [grid,index]
    rw [eq₀,coeff_weightedHomogeneousComponent,weight_eq_wt,if_pos hp.2.2.1]
    exact MvPolynomial.mem_support_iff.mp hp.1
  · have eq₁ : grid m (6*m) = index (10*m,25*m) := by
      have hx : 4*m+6*m=10*m := by omega
      have hy : m+4*(6*m)=25*m := by omega
      simp only [grid,index,hx,hy]
    rw [eq₁,coeff_weightedHomogeneousComponent,weight_eq_wt,if_pos hp.2.2.2.1]
    exact MvPolynomial.mem_support_iff.mp hp.2.1

theorem frozen_sextic (P Q : A k) (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hc : m.Coprime n) (hp : edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q)) :
    ∃ (H : Polynomial k) (a b : k), H.natDegree = 6 ∧ H.coeff 0 ≠ 0 ∧
      a ≠ 0 ∧ b ≠ 0 ∧
      let B := ((X 0 : A k)^4 * X 1) * Polynomial.aeval (X 0 * (X 1)^4) H
      weightedHomogeneousComponent ![(4:ℤ),-1] (15*(m:ℤ)) P = C a * B^m ∧
      weightedHomogeneousComponent ![(4:ℤ),-1] (15*(n:ℤ)) Q = C b * B^n := by
  obtain ⟨p,pl,pd,pe⟩ := frozen_representation P m hp
  obtain ⟨q,ql,_,qe⟩ := frozen_representation Q n hq
  have hJ := frozen_edge_bracket P Q m n hm hn hp hq hj
  dsimp only at hJ
  rw [pe,qe] at hJ
  have rel := CornerChartWronskian.wronskian_of_edge_bracket p q m n (by omega) (by omega) hJ
  have nq : q ≠ 0 := by rintro rfl; simp at ql
  obtain ⟨H,a,b,deg,nonzero,ha,hb,ep,eq⟩ :=
    CornerEdgePower.common_sextic p q m n (by omega) (by omega) hc pl nq pd rel
  refine ⟨H,a,b,deg,nonzero,ha,hb,?_⟩
  dsimp only
  rw [pe,qe,ep,eq]
  simp only [map_mul,map_pow,Polynomial.aeval_C,← C_eq_algebraMap,mul_pow]
  constructor <;> ring

end Corner1025Face

namespace Corner1025Chart
open MvPolynomial
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] [CharZero k]
private noncomputable def phi : A k →ₐ[k] A k := bind₁ ![X 1,X 0*X 1^4]
private theorem phi_C (a:k) : phi (C a : A k) = C a := by simp [phi]
private theorem phi_X0 : phi (X 0 : A k) = X 1 := by simp [phi]
private theorem phi_X1 : phi (X 1 : A k) = X 0*X 1^4 := by simp [phi]

private theorem phi_inj : Function.Injective (phi (k:=k)) := by
  let L := FractionRing (A k)
  let f : A k →+* L := algebraMap (A k) L
  have hf : Function.Injective f := IsFractionRing.injective (A k) L
  have hx : f (X 0) ≠ 0 := (map_ne_zero_iff f hf).mpr (X_ne_zero _)
  let g : A k →+* L := eval₂Hom (f.comp C) ![f (X 1)/(f (X 0))^4,f (X 0)]
  have undo (P : A k) : g (phi P) = f P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [g,phi]
    | add p q hp hq => simp [map_add,hp,hq]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul]
      congr 1
      fin_cases i
      · simp [phi,g]
      · simp [phi,g,hx]
  intro U V h
  exact hf ((undo U).symm.trans ((congrArg g h).trans (undo V)))

noncomputable def chart (D : ℕ) (P : A k) : A k :=
  ∑ e ∈ P.support, C (P.coeff e) * X 0 ^ (D+e 1-4*e 0) * X 1^(e 0)

theorem chart_pull (D : ℕ) (P : A k) (bound : ∀ e ∈ P.support, 4*e 0 ≤ D+e 1) :
    phi (chart D P) = X 1^D*P := by
  classical
  calc
    _ = ∑ e ∈ P.support, X 1^D * monomial e (P.coeff e) := by
      simp only [chart,map_sum]
      apply Finset.sum_congr rfl
      intro e he
      simp only [map_mul,map_pow,phi_C,phi_X0,phi_X1,monomial_fin_two,mul_pow,←pow_mul]
      have expand : X 1^(D+e 1-4*e 0)*(X 1^(4*e 0) : A k) = X 1^D*X 1^(e 1) := by
        rw [←pow_add, Nat.sub_add_cancel (bound e he),pow_add]
      linear_combination C (P.coeff e)*X 0^(e 0)*expand
    _ = X 1^D*P := by rw [←Finset.mul_sum,← P.as_sum]

private theorem dx_phi (P : A k) : pderiv 0 (phi P) = X 1^4*phi (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [phi]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]
  | mul_X p i hp =>
    fin_cases i <;> simp [pderiv_mul,phi_X0,phi_X1,hp,pderiv_X,Pi.single_apply] <;> ring

noncomputable def J (P Q : A k) := pderiv 0 P*pderiv 1 Q-pderiv 1 P*pderiv 0 Q

theorem pull_bracket (P Q : A k) :
    J (phi P) (phi Q) = -(X 1^4) * phi (J P Q) := by
  let F : Fin 2 → A k := ![X 1,X 0 * X 1^4]
  have h := PlaneCoordinate.det_comp F ![P,Q]
  change J (phi P) (phi Q) = PlaneCoordinate.detJ F * phi (J P Q) at h
  rw [show PlaneCoordinate.detJ F = -(X 1^4) by simp [PlaneCoordinate.detJ,F,pderiv_X,Pi.single_apply]] at h
  exact h

/-- On t=y, z=xy⁴ the two normalized polynomials satisfy an ordinary
polynomial differential identity, including at t=0. -/
theorem chart_keller (m n : ℕ) (P Q : A k) (c : k)
    (hp : ∀ e ∈ P.support, 4*e 0 ≤ (m+1)+e 1)
    (hq : ∀ e ∈ Q.support, 4*e 0 ≤ (n+1)+e 1)
    (hn : 3 ≤ (m+1)+(n+1))
    (hj : J P Q = C c) :
    let A := chart (m+1) P
    let B := chart (n+1) Q
    (X 0*pderiv 0 A-(m+1 : Corner1025Chart.A k)*A)*pderiv 1 B -
      pderiv 1 A*(X 0*pderiv 0 B-(n+1 : Corner1025Chart.A k)*B) =
      -(C c * X 0^((m+1)+(n+1)-3)) := by
  intro A B
  have eqA : phi A = X 1^(m+1)*P := chart_pull _ _ hp
  have eqB : phi B = X 1^(n+1)*Q := chart_pull _ _ hq
  have dxA := dx_phi A
  have dxB := dx_phi B
  rw [eqA] at dxA
  rw [eqB] at dxB
  have e := pull_bracket A B
  rw [eqA,eqB] at e
  apply phi_inj
  apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (1:Fin 2) : (X 1 : Corner1025Chart.A k) ≠ 0))
  have aux : (X 1 : Corner1025Chart.A k)^4*X 1^((m+1)+(n+1)-3) = X 1 * (X 1^(m+1)*X 1^(n+1)) := by
    rw [←pow_add,←pow_add,←pow_succ']
    congr 1
    omega
  simp only [map_sub,map_mul,map_add,map_natCast,map_one,map_neg,map_pow,phi_C,phi_X0,eqA,eqB]
  simp only [J,map_sub,map_mul] at e hj
  simp only [pderiv_mul,pderiv_pow,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,
    pderiv_X,Pi.single_apply,Fin.zero_ne_one,(show (1 : Fin 2) ≠ 0 by decide),if_true,if_false,
    mul_zero,zero_mul,mul_one,add_zero,zero_add] at e dxA dxB
  rw [pow_succ (X 1) m,pow_succ (X 1) n] at *
  linear_combination (norm := ring_nf)
    X 1*e + (m+1 : Corner1025Chart.A k)*(X 1^m*X 1)*P*dxB -
    (n+1 : Corner1025Chart.A k)*(X 1^n*X 1)*Q*dxA -
    X 1*(X 1^m*X 1)*(X 1^n*X 1)*hj + C c*aux

end Corner1025Chart


namespace Corner1025Chart
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

noncomputable def cover (D : ℕ) (P : A k) : A k :=
  ∑ e ∈ P.support, C (P.coeff e) * X 0 ^ (D+e 1-4*e 0) * X 1^(e 1)

private noncomputable def chi : A k →ₐ[k] A k := bind₁ ![X 0*X 1,X 1^4]

private theorem chi_chart (D : ℕ) (P : A k) (bound : ∀ e ∈ P.support, 4*e 0 ≤ D+e 1) :
    chi (chart D P) = X 1^D*cover D P := by
  classical
  simp only [chart,cover,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [chi,map_mul,map_pow,bind₁_X_right,bind₁_C_right,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_pow,←pow_mul]
  have pw : X 1^(D+e 1-4*e 0)*(X 1^(4*e 0) : A k)=X 1^D * X 1^(e 1) := by
    rw [←pow_add,Nat.sub_add_cancel (bound e he),pow_add]
  linear_combination C (P.coeff e)*X 0^(D+e 1-4*e 0)*pw

private theorem chi_diff (F : A k) (i : Fin 2) :
    pderiv i (chi F) =
    pderiv i (X 0*X 1 : A k) * chi (pderiv 0 F) +
    pderiv i (X 1^4 : A k) * chi (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [chi]
  | add p q hp hq => simp only [map_add,hp,hq]; ring
  | mul_X p j hp =>
    unfold chi at hp ⊢
    fin_cases i <;> fin_cases j <;> simp [pderiv_mul,pderiv_X,Pi.single_apply] at hp ⊢ <;>
      rw [hp] <;> ring

private noncomputable def twisted (D E : ℕ) (P Q : A k) : A k :=
  (X 0*pderiv 0 P-(D:A k)*P)*pderiv 1 Q - pderiv 1 P*(X 0*pderiv 0 Q-(E:A k)*Q)

private theorem chi_twisted (D E : ℕ) (F G : A k) :
    4 * X 1^4 * chi (twisted D E F G) =
      X 1*twisted D E (chi F) (chi G) +
      X 0*((D:A k)*chi F*pderiv 0 (chi G)-(E:A k)*pderiv 0 (chi F)*chi G) := by
  simp only [twisted,map_sub,map_mul,map_natCast,chi_diff]
  have chiX : chi (X 0 : A k) = X 0*X 1 := by simp [chi]
  simp [chiX,pderiv_mul,pderiv_X,Pi.single_apply]
  ring

theorem cover_keller (m n : ℕ) (P Q : A k) (c : k)
    (hp : ∀ e ∈ P.support, 4*e 0 ≤ m+1+e 1)
    (hq : ∀ e ∈ Q.support, 4*e 0 ≤ n+1+e 1)
    (hn : 3 ≤ m+1+(n+1)) (hj : J P Q=C c) :
    twisted (m+1) (n+1) (cover (m+1) P) (cover (n+1) Q) =
      -(4 * C c * X 0^(m+1+(n+1)-3)) := by
  let U := cover (m+1) P
  let V := cover (n+1) Q
  have e := chi_twisted (m+1) (n+1) (chart (m+1) P) (chart (n+1) Q)
  have base : twisted (m+1) (n+1) (chart (m+1) P) (chart (n+1) Q) =
      -(C c*X 0^(m+1+(n+1)-3)) := by simpa [twisted] using chart_keller m n P Q c hp hq hn hj
  have phi0 : chi (X 0 : A k)=X 0*X 1 := by simp [chi]
  have phic : chi (C c : A k)=C c := by simp [chi]
  rw [base,chi_chart _ _ hp,chi_chart _ _ hq,map_neg,map_mul,map_pow,phic,phi0,mul_pow] at e
  change twisted _ _ U V = _
  change _ = X 1*twisted _ _ (X 1^(m+1)*U) (X 1^(n+1)*V) + _ at e
  have pw : (X 1 : A k)^4*X 1^(m+1+(n+1)-3)=X 1*(X 1^(m+1)*X 1^(n+1)) := by
    rw [←pow_add,←pow_add,←pow_succ']; congr 1; omega
  dsimp only [U,V] at *
  simp only [twisted,pderiv_mul,pderiv_pow,Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one,
    pderiv_X,Pi.single_apply,Fin.zero_ne_one,(show (1 : Fin 2) ≠ 0 by decide),
    if_true,if_false,mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add] at e
  apply mul_left_cancel₀ (pow_ne_zero (1+(m+1)+(n+1)) (X_ne_zero 1 : (X 1 : A k) ≠ 0))
  simp only [pow_add,pow_one]
  unfold twisted
  rw [pow_succ (X 1) m, pow_succ (X 1) n] at *
  push_cast
  linear_combination (norm := ring_nf) -e - (4*C c*X 0^(m+1+(n+1)-3))*pw

end Corner1025Chart


namespace Corner1025Chart
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

noncomputable def shrink (v u off : ℕ) (P : A k) : A k :=
  ∑ e ∈ P.support, C (P.coeff e) * X 0^(v*e 0+u*e 1-off)*X 1^(e 1)

private noncomputable def resub (v u : ℕ) : A k →ₐ[k] A k :=
  bind₁ ![X 0^v,X 0^u*X 1]

theorem shrink_pull (v u h : ℕ) (P : A k) (bound : ∀ e ∈ P.support, h ≤ v*e 0+u*e 1) :
    resub v u P = X 0^h*shrink v u h P := by
  classical
  conv_lhs => rw [P.as_sum]
  simp only [shrink,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [monomial_fin_two,resub,map_mul,map_pow,bind₁_X_right,bind₁_C_right,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,mul_pow,←pow_mul]
  have p : (X 0 : A k)^h * X 0^(v*e 0+u*e 1-h) = X 0^(v*e 0)*X 0^(u*e 1) := by
    rw [←pow_add,Nat.add_sub_of_le (bound e he),pow_add]
  linear_combination -(C (P.coeff e)*X 1^(e 1))*p

private theorem eu_pow (r : ℕ) :
    (X 0 : A k)*pderiv 0 (X 0^r) = (r:A k)*X 0^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pderiv_mul]
    simp only [pderiv_X_self,mul_one,Nat.cast_succ]
    linear_combination X 0*ih

private theorem resub_chain (v u : ℕ) (P : A k) (i : Fin 2) :
    pderiv i (resub v u P) = pderiv i (X 0^v : A k)*resub v u (pderiv 0 P) +
      pderiv i (X 0^u * X 1 : A k)*resub v u (pderiv 1 P) := by
  let F : Fin 2 → A k := ![X 0^v,X 0^u*X 1]
  have chain (G : Fin 2 → A k) (R : A k) : pderiv i (bind₁ G R) =
      pderiv i (G 0)*bind₁ G (pderiv 0 R)+pderiv i (G 1)*bind₁ G (pderiv 1 R) := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add,hp,hq]; ring
    | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring
  exact chain F P

private theorem resub_euler (v u : ℕ) (P : A k) :
    X 0*pderiv 0 (resub v u P) = (v:A k)*resub v u (X 0*pderiv 0 P) +
      (u:A k)*X 1*pderiv 1 (resub v u P) := by
  rw [resub_chain,resub_chain]
  have h0 : resub v u (X 0 : A k)=X 0^v := by simp [resub]
  have hz (r : ℕ) : pderiv 1 ((X 0 : A k)^r)=0 := by simp [pderiv_pow,pderiv_X,Pi.single_apply]
  simp only [pderiv_mul,hz,map_mul,h0,zero_mul,zero_add,pderiv_X,
    Pi.single_apply,(show (1:Fin 2) ≠ 0 by decide),if_true,if_false,mul_one,mul_zero,add_zero]
  linear_combination (resub v u (pderiv 0 P))*eu_pow (k:=k) v +
    (X 1*resub v u (pderiv 1 P))*eu_pow (k:=k) u

private theorem resub_dz (v u : ℕ) (P : A k) :
    pderiv 1 (resub v u P) = X 0^u*resub v u (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [resub]
  | add p q hp hq => simp [hp,hq,mul_add]
  | mul_X p i hp =>
    have H (j : Fin 2) : resub v u (X j : A k) = ![X 0^v,X 0^u*X 1] j := by simp [resub]
    fin_cases i <;> simp [pderiv_mul,pderiv_X,Pi.single_apply,hp,H] <;> ring

theorem reweight_jac (v u D E : ℕ) (P Q : A k) :
    twisted (v*D) (v*E) (resub v u P) (resub v u Q) =
      (v:A k)*X 0^u*resub v u (twisted D E P Q) := by
  rw [twisted,resub_euler,resub_euler,resub_dz,resub_dz]
  simp only [twisted,map_sub,map_mul,map_natCast,Nat.cast_mul]
  ring

private theorem factor_twisted (D E off₁ off₂ : ℕ) (P Q : A k) :
    twisted (D+off₁) (E+off₂) (X 0^off₁*P) (X 0^off₂*Q) =
      X 0^(off₁+off₂)*twisted D E P Q := by
  have eu (r : ℕ) := eu_pow (k:=k) r
  simp only [twisted,pderiv_mul,Nat.cast_add]
  have dz (r : ℕ) : pderiv 1 ((X 0 : A k)^r)=0 := by simp [pderiv_pow,pderiv_X,Pi.single_apply]
  simp only [dz, zero_mul,zero_add,pow_add]
  have ex (r : ℕ) (R : A k) :
      X 0*(pderiv 0 (X 0^r)*R+X 0^r*pderiv 0 R) =
        ((r:A k)*X 0^r)*R+X 0^r*(X 0*pderiv 0 R) := by
    linear_combination R*eu r
  rw [ex,ex]
  ring

theorem shrink_keller (v u D E N p q : ℕ) (P Q : A k) (c : k)
    (hp : ∀ e ∈ P.support, p ≤ v*e 0+u*e 1)
    (hq : ∀ e ∈ Q.support, q ≤ v*e 0+u*e 1)
    (hd : p ≤ v*D) (he : q ≤ v*E) (hn : p+q ≤ u+v*N)
    (hj : twisted D E P Q = C c*X 0^N) :
    twisted (v*D-p) (v*E-q) (shrink v u p P) (shrink v u q Q) =
      C ((v:k)*c)*X 0^(u+v*N-(p+q)) := by
  have eq := reweight_jac v u D E P Q
  rw [hj,shrink_pull v u p P hp,shrink_pull v u q Q hq] at eq
  have h₁ : v*D = (v*D-p)+p := (Nat.sub_add_cancel hd).symm
  have h₂ : v*E = (v*E-q)+q := (Nat.sub_add_cancel he).symm
  conv at eq => lhs; rw [h₁,h₂,factor_twisted]
  apply mul_left_cancel₀ (pow_ne_zero (p+q) (X_ne_zero 0 : (X 0 : A k) ≠ 0))
  rw [eq]
  have power : X 0^(p+q)*(X 0^(u+v*N-(p+q)) : A k) = X 0^u*X 0^(v*N) := by
    rw [←pow_add,Nat.add_sub_of_le hn,pow_add]
  simp [resub,←pow_mul]
  linear_combination -((v:A k)*C c)*power

end Corner1025Chart

namespace Corner1025Chart
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

noncomputable def translate (z : k) : A k →ₐ[k] A k := bind₁ ![X 0,X 1+C z]

private theorem translate_partial (z : k) (Q : A k) (i : Fin 2) :
    pderiv i (translate z Q) = translate z (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [translate]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp =>
    fin_cases j <;> fin_cases i <;>
      simp only [map_mul,pderiv_mul,map_add,hp] <;> simp [translate,pderiv_X,Pi.single_apply]

theorem translate_jac (D E n : ℕ) (P Q : A k) (c z : k)
    (h : twisted D E P Q = C c * X 0^n) :
    twisted D E (translate z P) (translate z Q) = C c * X 0^n := by
  have eq := congrArg (translate z) h
  unfold twisted at *
  simp only [translate_partial,map_sub,map_mul,map_pow,map_natCast] at *
  simpa [translate] using eq
end Corner1025Chart

namespace Corner1025Critical
open MvPolynomial Finsupp
open PlanarNewtonHomothetyProof.NewtonLeading (euler_coeff)
abbrev Idx := Fin 2 →₀ ℕ
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k] [CharZero k]

private noncomputable def eu (i : Fin 2) (P : A k) := X i * pderiv i P

/-- A nonzero constant Jacobian gives two actual support points on the
low-y rows. The statement also applies after a ramified change of coordinates. -/
theorem low_rows (P Q : A k) (D E u : ℕ) (c : k) (hc : c≠0)
    (eq : (X 0*pderiv 0 P-(D:A k)*P)*pderiv 1 Q - pderiv 1 P*(X 0*pderiv 0 Q-(E:A k)*Q)
      = C c*X 0^u) :
    ∃ i ∈ P.support, ∃ j ∈ Q.support, i 0+j 0=u ∧ i 1+j 1=1 := by
  classical
  let w : Idx := single 0 u + single 1 1
  have hpoly : (eu 0 P - C (D : k)*P)*eu 1 Q - eu 1 P*(eu 0 Q-C (E:k)*Q) =
      monomial w c := by
    have mono : monomial w c = C c * X 0^u * (X 1 : A k) := by
      simp [monomial_fin_two,w,single_apply]
    rw [mono]
    simp only [eu,map_natCast]
    linear_combination X 1*eq
  by_contra h
  push_neg at h
  have bad (a : Idx × Idx) (ha : a ∈ Finset.HasAntidiagonal.antidiagonal w) :
      P.coeff a.1=0 ∨ Q.coeff a.2=0 := by
    by_contra! hcoef
    obtain ⟨hP,hQ⟩ := hcoef
    have e := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    have ex : a.1 0 + a.2 0=u := by simpa [w,single_apply] using DFunLike.congr_fun e (0 : Fin 2)
    have ey : a.1 1 + a.2 1=1 := by simpa [w,single_apply] using DFunLike.congr_fun e (1 : Fin 2)
    exact h _ (MvPolynomial.mem_support_iff.mpr hP) _ (MvPolynomial.mem_support_iff.mpr hQ) ex ey
  have v := congrArg (fun r : A k => r.coeff w) hpoly
  rw [coeff_sub,coeff_mul _ _ w,coeff_mul (eu 1 P) _ w] at v
  simp only [coeff_sub,eu,euler_coeff,coeff_C_mul,coeff_monomial,if_pos rfl] at v
  rw [Finset.sum_eq_zero (fun a ha => by rcases bad a ha with h|h <;> simp [h]),
      Finset.sum_eq_zero (fun a ha => by rcases bad a ha with h|h <;> simp [h])] at v
  exact hc (by simpa using v.symm)

private theorem missed_integer {a b l m n : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hb : 0 < b) (pos : l < a*(m+n))
    (above : a < l*b) (width : l*b ≤ a+b) (i : ℕ) :
    (b*(m+n)-1)*i ≠ (a*(m+n)-l)*(b*m) := by
  let v := b*(m+n)-1
  let u := a*(m+n)-l
  have bN : 0 < b*(m+n) := Nat.mul_pos hb (by omega)
  have ev : v+1=b*(m+n) := by dsimp [v]; omega
  have eu : u+l=a*(m+n) := by dsimp [u]; omega
  have lo : m*(l*b-a) < v := by
    have delta : l*b-a ≤ b := by omega
    have a1 := Nat.mul_le_mul_left m delta
    have nb : 1 < b*n := by nlinarith only [Nat.mul_le_mul_right n (show 1 ≤ b by omega),hn]
    dsimp [v]
    rw [Nat.mul_add,Nat.mul_comm b m]
    omega
  have delta_pos : 0 < m*(l*b-a) := Nat.mul_pos (by omega) (Nat.sub_pos_of_lt above)
  have bridge : v*(a*m) = u*(b*m)+m*(l*b-a) := by
    have rem : l*b-a+a=l*b := Nat.sub_add_cancel (by omega)
    nlinarith only [congrArg (fun x : ℕ => x*(a*m)) ev,
      congrArg (fun x : ℕ => x*(b*m)) eu,congrArg (fun x : ℕ => x*m) rem]
  intro h
  change v*i = u*(b*m) at h
  rw [←h] at bridge
  have hi : i < a*m := by
    by_contra! hx
    have hv := Nat.mul_le_mul_left v hx
    omega
  have hv := Nat.mul_le_mul_left v (show i+1 ≤ a*m by omega)
  rw [Nat.mul_add,Nat.mul_one] at hv
  omega

theorem earlier_point (P Q : A k) (a b l m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hb : 0 < b) (pos : l < a*(m+n)) (above : a < l*b) (width : l*b ≤ a+b)
    (c : k) (hc : c≠0)
    (eq : (X 0*pderiv 0 P-((a*m : ℕ):A k)*P)*pderiv 1 Q -
      pderiv 1 P*(X 0*pderiv 0 Q-((a*n : ℕ):A k)*Q) = C c*X 0^(a*(m+n)-l)) :
    let u := a*(m+n)-l
    let v := b*(m+n)-1
    (∃ e ∈ P.support, v*e 0+u*e 1 < u*(b*m)) ∨
    (∃ f ∈ Q.support, v*f 0+u*f 1 < u*(b*n)) := by
  intro u v
  obtain ⟨e,he,f,hf,ex,ey⟩ := low_rows P Q (a*m) (a*n) u c hc eq
  by_contra! z
  obtain ⟨p,q⟩ := z
  have p' := p e he
  have q' := q f hf
  have bv : v+1=b*(m+n) := by
    have hpos := Nat.mul_pos hb (show 0 < m+n by omega)
    dsimp [v]; omega
  have x : v*(e 0+f 0) + u*(e 1+f 1) = u*(b*m)+u*(b*n) := by
    rw [ex,ey,Nat.mul_one]
    have eq' := congrArg (fun t : ℕ => u*t) bv
    change u*(v+1)=u*(b*(m+n)) at eq'
    linear_combination eq'
  simp only [Nat.mul_add] at x
  have e1 : e 1 = 0 ∨ f 1 = 0 := by omega
  rcases e1 with h|h
  · apply missed_integer hm hn hb pos above width (e 0)
    change v*e 0=u*(b*m)
    simp only [h,mul_zero,add_zero] at p'
    rw [h,mul_zero] at x
    omega
  · have pos' : l < a*(n+m) := by simpa [Nat.add_comm] using pos
    apply missed_integer hn hm hb pos' above width (f 0)
    rw [Nat.add_comm n m]
    change v*f 0=u*(b*n)
    simp only [h,mul_zero,add_zero] at q'
    rw [h,mul_zero] at x
    omega
end Corner1025Critical

namespace Corner1025Critical
open MvPolynomial
variable {k : Type*} [Field k] [CharZero k]

/-- Minimize t-order divided by the drop in z-order across both polynomials. -/
theorem first_slope (P Q : A k) (M N U V : ℕ) (hV : 0 < V)
    (hP : ∀ e ∈ P.support, e 0 = 0 → M ≤ e 1)
    (hQ : ∀ e ∈ Q.support, e 0 = 0 → N ≤ e 1)
    (earlier : (∃ e ∈ P.support, V*e 0+U*e 1 < U*M) ∨
      (∃ e ∈ Q.support, V*e 0+U*e 1 < U*N)) :
    ∃ slope : ℚ, 0 < slope ∧ slope < (U:ℚ)/V ∧
      (∀ e ∈ P.support, slope*M ≤ (e 0:ℚ)+slope*e 1) ∧
      (∀ e ∈ Q.support, slope*N ≤ (e 0:ℚ)+slope*e 1) ∧
      ((∃ e ∈ P.support, e 1 < M ∧ slope*M=(e 0:ℚ)+slope*e 1) ∨
       (∃ e ∈ Q.support, e 1 < N ∧ slope*N=(e 0:ℚ)+slope*e 1)) := by
  classical
  let cuts (R : A k) (d : ℕ) : Finset ℚ :=
    ((R.support.filter fun e => e 1 < d).image (fun e => (e 0:ℚ)/((d:ℚ)-e 1)))
  let T := cuts P M ∪ cuts Q N
  have cut_below {R : A k} {d : ℕ} (ex : ∃ e ∈ R.support, V*e 0+U*e 1<U*d) :
      ∃ q ∈ cuts R d, q < (U:ℚ)/V := by
    obtain ⟨e,he,h⟩ := ex
    have hd : e 1 < d := by
      by_contra! hle
      have := Nat.mul_le_mul_left U hle
      omega
    refine ⟨_,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hd⟩,rfl⟩,?_⟩
    apply (div_lt_div_iff₀ (show (0:ℚ)<d-e 1 by exact sub_pos.mpr (by exact_mod_cast hd))
      (show (0:ℚ)<V by exact_mod_cast hV)).mpr
    have hc : (V:ℚ)*e 0+U*e 1<U*d := by exact_mod_cast h
    linarith
  obtain ⟨q,hq,hqlt⟩ : ∃ q ∈ T, q < (U:ℚ)/V := by
    rcases earlier with ex | ex
    · obtain ⟨q,hq,hl⟩ := cut_below ex; exact ⟨q,Finset.mem_union_left _ hq,hl⟩
    · obtain ⟨q,hq,hl⟩ := cut_below ex; exact ⟨q,Finset.mem_union_right _ hq,hl⟩
  let s := T.min' ⟨q,hq⟩
  have mem : s ∈ T := Finset.min'_mem _ _
  have least (x : ℚ) (hx : x ∈ T) : s ≤ x := Finset.min'_le _ _ hx
  have att {R : A k} {d : ℕ} (hh : s ∈ cuts R d) :
      ∃ e ∈ R.support, e 1 < d ∧ s*((d:ℚ)-e 1)=e 0 := by
    obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hh
    obtain ⟨hs,hd⟩ := Finset.mem_filter.mp he
    exact ⟨e,hs,hd,((div_eq_iff (ne_of_gt (sub_pos.mpr (by exact_mod_cast hd)))).mp eq).symm⟩
  have pos {R : A k} {d : ℕ} (hh : s ∈ cuts R d)
      (ord : ∀ e ∈ R.support, e 0=0 → d≤e 1) : 0 < s := by
    obtain ⟨e,he,hd,hh⟩ := att hh
    have ex : e 0 ≠ 0 := fun hz => (Nat.not_lt_of_ge (ord e he hz)) hd
    have pos₁ : (0:ℚ)<e 0 := by exact_mod_cast Nat.pos_of_ne_zero ex
    have pos₂ : (0:ℚ)<(d:ℚ)-e 1 := sub_pos.mpr (by exact_mod_cast hd)
    exact (pos_of_mul_pos_left (hh ▸ pos₁) pos₂.le)
  have hs : 0 < s := (Finset.mem_union.mp mem).elim (fun h=>pos h hP) (fun h=>pos h hQ)
  have bounds {R : A k} {d : ℕ} (sub : cuts R d ⊆ T) (e : Idx) (he : e ∈ R.support) :
      s*d ≤ (e 0:ℚ)+s*e 1 := by
    by_cases h : e 1 < d
    · have le := least _ (sub (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,rfl⟩))
      have q := (le_div_iff₀ (sub_pos.mpr (show (e 1:ℚ)<d by exact_mod_cast h))).mp le
      linarith
    · have le : (d:ℚ)≤ e 1 := by exact_mod_cast Nat.le_of_not_lt h
      linarith [mul_le_mul_of_nonneg_left le hs.le, Nat.cast_nonneg (α:=ℚ) (e 0)]
  refine ⟨s,hs,(least q hq).trans_lt hqlt,bounds Finset.subset_union_left,bounds Finset.subset_union_right,?_⟩
  rcases Finset.mem_union.mp mem with H | H
  · obtain ⟨e,he,hd,hv⟩ := att H
    exact Or.inl ⟨e,he,hd,by linarith⟩
  · obtain ⟨e,he,hd,hv⟩ := att H
    exact Or.inr ⟨e,he,hd,by linarith⟩
end Corner1025Critical

namespace CornerEuler
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

/-- A polynomial eigenvector of the Euler derivation is a monomial. -/
theorem euler_monomial (f : K[X]) (n : ℕ)
    (h : X*derivative f=C (n:K)*f) : f=C (f.coeff n)*X^n := by
  ext i
  rw [coeff_C_mul_X_pow]
  by_cases hi : n=i
  · simp [hi]
  simp only [ite_eq_right (Ne.symm hi)]
  have eq := congrArg (fun p : K[X] => p.coeff i) h
  have hmul : (i:K)*f.coeff i=(n:K)*f.coeff i := by
    cases i with
    | zero => simpa [coeff_C_mul] using eq
    | succ i => simpa [coeff_X_mul,coeff_derivative,coeff_C_mul,mul_comm] using eq
  exact (mul_eq_zero.mp (show ((i:K)-(n:K))*f.coeff i = 0 by linear_combination hmul)).resolve_left
    (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hi))

/-- The translated Euler equation restricts an entire edge polynomial to a single root. -/
theorem shifted_euler (f : K[X]) (s : K) (n : ℕ)
    (h : (X-C s)*derivative f=C (n:K)*f) :
    ∃ c : K, f=C c*(X-C s)^n := by
  let g := f.comp (X+C s)
  have eq := congrArg (fun p : K[X] => p.comp (X+C s)) h
  have hg : X*derivative g=C (n:K)*g := by
    simpa [g,derivative_comp,sub_comp] using eq
  obtain hmono := euler_monomial g n hg
  refine ⟨g.coeff n, ?_⟩
  have result := congrArg (fun p : K[X] => p.comp (X-C s)) hmono
  simpa [g,comp_assoc] using result

/-- The two terms of the weight-three auxiliary polynomial give the edge
    equation with parameter `s`. Evaluating at zero removes the unknown scalar. -/
theorem edge_shape (f : K[X]) (m : ℕ) (a b u : K) (hb : b ≠ 0)
    (hf : f.coeff 0 ≠ 0)
    (h : C (3:K)*X*(C a+C b*X)*derivative f -
      (C (3*(m:K)*a)+C (18*(m:K)*b)*X)*f = C u*f) :
    ∃ c : K, f=C c*(X-C (-a/b))^(6*m) := by
  have hzero := congrArg (fun p : K[X] => p.eval 0) h
  simp [← coeff_zero_eq_eval_zero] at hzero
  have hu : u = -(3*(m:K)*a) := by
    apply mul_right_cancel₀ hf
    linear_combination -hzero
  rw [hu] at h
  apply shifted_euler
  have hn : C (3*b)*X ≠ (0:K[X]) := mul_ne_zero
    (C_ne_zero.mpr (mul_ne_zero (by norm_num) hb)) X_ne_zero
  apply mul_left_cancel₀ hn
  have ee : b*(-a/b) = -a := by field_simp
  simp only [map_mul,map_neg,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat] at h ⊢
  have ec := congrArg (C : K →+* K[X]) ee
  simp only [map_mul,map_neg] at ec
  linear_combination h - 3*X*derivative f*ec

end CornerEuler

namespace CornerResidue
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

/-- Differentiate the coefficients while keeping the series parameter fixed. -/
noncomputable def dCoeff (D : Derivation ℚ K K) (p : K⟦X⟧) : K⟦X⟧ :=
  mk fun n => D (coeff n p)

@[simp] theorem coeff_dCoeff (D : Derivation ℚ K K) (n : ℕ) (p : K⟦X⟧) :
    coeff n (dCoeff D p)=D (coeff n p) := coeff_mk ..

theorem dCoeff_add (D : Derivation ℚ K K) (f g : K⟦X⟧) :
    dCoeff D (f+g) = dCoeff D f+dCoeff D g := by ext; simp

theorem dCoeff_sub (D : Derivation ℚ K K) (f g : K⟦X⟧) :
    dCoeff D (f-g) = dCoeff D f-dCoeff D g := by ext; simp

theorem dCoeff_mul (D : Derivation ℚ K K) (f g : K⟦X⟧) :
    dCoeff D (f*g) = dCoeff D f*g+f*dCoeff D g := by
  ext n
  simp only [coeff_dCoeff,coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,map_add]
  rw [Finset.sum_add_distrib,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring

@[simp] theorem dCoeff_C (D : Derivation ℚ K K) (p : K) : dCoeff D (C p)=C (D p) := by
  ext n; cases n <;> simp

theorem dCoeff_pow_succ (D : Derivation ℚ K K) (f : K⟦X⟧) (n : ℕ) :
    dCoeff D (f^(n+1)) = (n+1 : K⟦X⟧)*f^n*dCoeff D f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),dCoeff_mul,ih,pow_succ f n,Nat.cast_succ]
    ring

/-- Euler differentiation in the series parameter. -/
noncomputable def euler (p : K⟦X⟧) : K⟦X⟧ := X * derivative p

theorem coeff_euler (n : ℕ) (p : K⟦X⟧) : coeff n (euler p) = n*coeff n p := by
  cases n with
  | zero => simp [euler,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [euler, mul_comm, ← pow_one (X : K⟦X⟧),coeff_mul_X_pow,coeff_derivative]
    push_cast
    ring

omit [CharZero K] in
theorem euler_mul (f g : K⟦X⟧) : euler (f*g)=euler f*g+f*euler g := by
  simp [euler,Derivation.leibniz,smul_eq_mul]
  ring

omit [CharZero K] in
@[simp] theorem euler_C (p : K) : euler (C p)=0 := by simp [euler]

omit [CharZero K] in
theorem euler_pow_succ (f : K⟦X⟧) (n : ℕ) :
    euler (f^(n+1)) = (n+1:K⟦X⟧)*f^n*euler f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),euler_mul,ih,pow_succ f n,Nat.cast_succ]
    ring

theorem dCoeff_euler (D : Derivation ℚ K K) (p : K⟦X⟧) :
    dCoeff D (euler p)=euler (dCoeff D p) := by
  ext n; simp [coeff_euler,Derivation.leibniz,smul_eq_mul]

private theorem binomial_pow (x : ℚ) (n : ℕ) :
    (binomialSeries K x)^n=binomialSeries K (n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,binomialSeries_add]

theorem normalized_root (A : K⟦X⟧) (p : K) (hA : constantCoeff A=p) (hp : p ≠ 0)
    (d : ℕ) (hd : d ≠ 0) : ∃ H : K⟦X⟧, constantCoeff H=1 ∧ A=C p*H^d := by
  let T := C p⁻¹*A-1
  have hT : constantCoeff T=0 := by simp [T,hA,hp]
  let sub := substAlgHom (R:=K) (HasSubst.of_constantCoeff_zero' hT)
  let B := binomialSeries K ((d:ℚ)⁻¹)
  refine ⟨sub B,?_,?_⟩
  · simp only [sub,coe_substAlgHom]
    have he := constantCoeff_subst_of_constantCoeff_zero (R:=K) hT B
    rw [constantCoeff_eq]
    simpa [B] using he
  · rw [← map_pow,show B^d=1+X by
        dsimp only [B]
        rw [binomial_pow,mul_inv_cancel₀ (by exact_mod_cast hd)]
        simpa using (binomialSeries_nat (A:=K) (R:=ℚ) 1)]
    simp only [map_add,map_one,substAlgHom_X,sub,T]
    ring_nf
    rw [← map_mul,mul_inv_cancel₀ hp,map_one,one_mul]


/-- For first pole order `l + gap + 1`, extracting coefficient `e+l+1`
of the normalized Keller equation yields a differential equation on its leading term. -/
theorem residue_ode (D : Derivation ℚ K K) (A B : K⟦X⟧) (p c : K) (l e gap : ℕ)
    (p0 : constantCoeff A=p) (hp : p ≠ 0)
    (jac : dCoeff D A*(euler B-(e:K⟦X⟧)*B) - (euler A-((l:K⟦X⟧)+(gap:K⟦X⟧)+1)*A)*dCoeff D B =
      C c*X^(e+(l+1))) :
    ∃ g : K, ((l:K)+(gap:K)+1)*p*D g -(gap:K)*D p*g=c*p := by
  obtain ⟨H,H0,hA⟩ := normalized_root A p p0 hp (l+gap+1) (by omega)
  let Y := euler B - e*B
  let M := dCoeff D B*H^(l+1)
  let Z := C (D p)*H^(l+1)*Y+
    C p*((l:K⟦X⟧)+(gap:K⟦X⟧)+1)*H^l*(dCoeff D H*Y - euler H*dCoeff D B)+
    C p*((l:K⟦X⟧)+(gap:K⟦X⟧)+1)*H^(l+1)*dCoeff D B
  have factor : H^gap*Z = C c*X^(e+(l+1)) := by
    rw [← jac,hA]
    simp only [Z,Y,dCoeff_mul,dCoeff_C,euler_mul,euler_C,zero_mul,zero_add,
      dCoeff_pow_succ,euler_pow_succ,Nat.cast_add]
    simp only [pow_succ,pow_add]
    ring
  have unit : IsUnit (H^gap) := (isUnit_iff_constantCoeff.mpr (H0 ▸ isUnit_one)).pow gap
  obtain ⟨V,vV⟩ := unit
  have eqZ : Z= (↑(V⁻¹):K⟦X⟧)*C c*X^(e+(l+1)) := by
    rw [mul_assoc,←factor,←vV,←mul_assoc,Units.inv_mul,one_mul]
  have iv : constantCoeff (↑(V⁻¹):K⟦X⟧)=1 := by
    simpa only [map_mul,vV,map_pow,H0,one_pow,mul_one,map_one] using congrArg constantCoeff V.inv_mul
  have rz : coeff (e+(l+1)) Z = c := by
    rw [eqZ]
    have hcoeff := coeff_mul_X_pow (↑(V⁻¹)*C c : K⟦X⟧) (e+(l+1)) 0
    simpa [coeff_mul_C,coeff_zero_eq_constantCoeff_apply,iv] using hcoeff
  have dy : dCoeff D Y=euler (dCoeff D B)-(e:K⟦X⟧)*dCoeff D B := by
    change dCoeff D (euler B - e*B)=_
    rw [dCoeff_sub,dCoeff_euler,← map_natCast (C : K →+* K⟦X⟧) e,dCoeff_mul,dCoeff_C,D.map_natCast,
      map_zero,zero_mul,zero_add]
  have ibp :
      C p*((l:K⟦X⟧)+(gap:K⟦X⟧)+1)*dCoeff D (Y*H^(l+1))+(l+1:K⟦X⟧)*C (D p)*(Y*H^(l+1)) =
      (l+1:K⟦X⟧)*Z+C p*((l:K⟦X⟧)+(gap:K⟦X⟧)+1)*(euler M-((e:K⟦X⟧)+(l+1))*M) := by
    simp only [M,Z,dCoeff_mul,dy,dCoeff_pow_succ,euler_mul,euler_pow_succ]
    simp only [pow_succ]
    ring
  let L := coeff (e+(l+1)) (Y*H^(l+1))
  have ib := congrArg (coeff (e+(l+1))) ibp
  simp only [map_add] at ib
  have r (s : K) (T : K⟦X⟧) : coeff (e+(l+1)) (C s*T)=s*coeff (e+(l+1)) T :=
    coeff_C_mul ..
  have dser : ((l:K⟦X⟧)+(gap:K⟦X⟧)+1)=C ((l:K)+(gap:K)+1) := by simp
  have hser : (l+1:K⟦X⟧)=C (l+1:K) := by simp
  have nser : ((e:K⟦X⟧)+(l+1))=C ((e:K)+(l+1)) := by simp
  rw [nser] at ib
  simp only [dser,hser,mul_assoc,r,map_sub,coeff_euler,coeff_dCoeff,rz,
    Nat.cast_add,Nat.cast_one] at ib
  have im : p*(l+gap+1)*D L + (l+1)*D p*L=(l+1)*c := by
    dsimp only [L]
    linear_combination ib
  have hpos : (l+1:K) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  refine ⟨(l+1:K)⁻¹*(p*L),?_⟩
  have zD : D (l+1:K)=0 := by rw [← Nat.cast_succ]; exact D.map_natCast _
  rw [D.leibniz,D.leibniz_inv,zD,D.leibniz]
  simp only [smul_eq_mul,mul_zero,add_zero]
  field_simp
  linear_combination im


section Bivariate
variable {k : Type*} [Field k]

/-- Send the first coordinate to the series variable, the second to the chosen
    element `z` of the coefficient field. -/
noncomputable def expandAt (ι : k →+* K) (z : K) :
    MvPolynomial (Fin 2) k →+* K⟦X⟧ :=
  MvPolynomial.eval₂Hom ((C : K →+* K⟦X⟧).comp ι) ![X,C z]

omit [CharZero K] in
@[simp] theorem expandAt_C (ι : k →+* K) (z : K) (c : k) :
    expandAt ι z (MvPolynomial.C c) = C (ι c) := MvPolynomial.eval₂Hom_C ..

omit [CharZero K] in
@[simp] theorem expandAt_X₀ (ι : k →+* K) (z : K) :
    expandAt ι z (MvPolynomial.X 0) = X := MvPolynomial.eval₂Hom_X' ..

omit [CharZero K] in
@[simp] theorem expandAt_X₁ (ι : k →+* K) (z : K) :
    expandAt ι z (MvPolynomial.X 1) = C z := MvPolynomial.eval₂Hom_X' ..

@[simp] theorem dCoeff_X (D : Derivation ℚ K K) : dCoeff D (X : K⟦X⟧)=0 := by
  ext n
  simp only [coeff_dCoeff,coeff_X,map_zero]
  split <;> simp

theorem expandAt_second (ι : k →+* K) (z : K) (D : Derivation ℚ K K)
    (hc : ∀ c, D (ι c)=0) (hz : D z=1) (P : MvPolynomial (Fin 2) k) :
    expandAt ι z (MvPolynomial.pderiv 1 P) = dCoeff D (expandAt ι z P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp [hc]
  | add p q hp hq => simp only [map_add,dCoeff_add,hp,hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [dCoeff_mul,hp,hz,MvPolynomial.pderiv_X] <;> ring

omit [CharZero K] in
theorem expandAt_first (ι : k →+* K) (z : K) (P : MvPolynomial (Fin 2) k) :
    expandAt ι z (MvPolynomial.pderiv 0 P) = derivative (expandAt ι z P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [hp,MvPolynomial.pderiv_X,Derivation.leibniz,smul_eq_mul]

omit [CharZero K] in
theorem expandAt_constant (ι : k →+* K) (z : K) (P : MvPolynomial (Fin 2) k) :
    constantCoeff (expandAt ι z P)=MvPolynomial.eval₂Hom ι ![0,z] P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

/-- A polynomial form of the residue lemma. It takes the actual bivariate
    Jacobian identity after the monomial change of coordinates. -/
theorem polynomial_ode (ι : k →+* K) (z : K) (D : Derivation ℚ K K)
    (hc : ∀ c, D (ι c)=0) (hz : D z=1)
    (A B : MvPolynomial (Fin 2) k) (d e gap : ℕ) (c : k) (hd : gap<d)
    (hp : MvPolynomial.eval₂Hom ι ![0,z] A ≠ 0)
    (jac :
      (MvPolynomial.X 0*MvPolynomial.pderiv 0 A-(d : MvPolynomial (Fin 2) k)*A)*
        MvPolynomial.pderiv 1 B -
        MvPolynomial.pderiv 1 A*(MvPolynomial.X 0*MvPolynomial.pderiv 0 B-
          (e : MvPolynomial (Fin 2) k)*B) =
        -MvPolynomial.C c*MvPolynomial.X 0^(d+e-gap)) :
    ∃ g : K, (d:K)*MvPolynomial.eval₂Hom ι ![0,z] A*D g-
      (gap:K)*D (MvPolynomial.eval₂Hom ι ![0,z] A)*g=ι c*MvPolynomial.eval₂Hom ι ![0,z] A := by
  let l := d-gap-1
  have hdeg : l+gap+1=d := by dsimp [l];omega
  have hnum : e+(l+1)=d+e-gap := by omega
  have he := congrArg (expandAt ι z) jac
  simp only [map_mul,map_sub,map_pow,map_neg,map_natCast,expandAt_X₀,expandAt_C,
    expandAt_first,expandAt_second ι z D hc hz] at he
  have hs₁ : (l:K⟦X⟧)+(gap:K⟦X⟧)+1=(d:K⟦X⟧) := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:K⟦X⟧)) hdeg
  have hs₂ : (l:K)+(gap:K)+1=(d:K) := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n:K)) hdeg
  obtain ⟨g,hg⟩ := residue_ode D (expandAt ι z A) (expandAt ι z B)
    (MvPolynomial.eval₂Hom ι ![0,z] A) (ι c) l e gap (expandAt_constant ..) hp (by
      rw [hnum,hs₁]
      unfold euler
      linear_combination -he)
  exact ⟨g,by simpa only [hs₂] using hg⟩
end Bivariate

end CornerResidue

namespace CornerEuler
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

private noncomputable def E (f : K[X]) : K[X] := X*derivative f

private theorem E_coeff (p : K[X]) (n : ℕ) : (E p).coeff n=n*p.coeff n := by
  cases n with
  | zero => simp [E]
  | succ n => simp [E,coeff_X_mul,coeff_derivative,mul_comm]

private theorem E_deg (p : K[X]) : (E p).natDegree ≤ p.natDegree := by
  by_cases h : p.natDegree=0
  · simp [E,derivative_eq_zero.mpr h]
  have hi := natDegree_mul_le (p:= (X : K[X])) (q:=derivative p)
  rw [natDegree_X,natDegree_derivative] at hi
  dsimp [E]
  omega

omit [CharZero K] in
private theorem E_mul (f g : K[X]) : E (f*g)=E f*g+f*E g := by
  simp only [E,derivative_mul]
  ring

private theorem E_Xpow (n : ℕ) : E (X^n : K[X])=C (n:K)*X^n := by
  cases n with
  | zero => simp [E]
  | succ n =>
    rw [E,derivative_pow]
    simp only [Nat.add_sub_cancel,Nat.cast_succ, map_add,map_one,derivative_X,mul_one]
    rw [pow_succ X n]
    simp [map_natCast]
    ring

private theorem G_linear (f G : K[X]) (m : ℕ) (c : K)
    (hm : m ≠ 0) (hdf : f.natDegree=6*m)
    (eq : C (3*(m:K))*(f*G) + C (15*(m:K))*(f*E G) - C 3*(E f*G)=C c*f) :
    G.natDegree ≤ 1 := by
  by_contra high
  have hf : f≠0 := by intro he; simp [he] at hdf; omega
  have hG : G≠0 := by intro he; simp [he] at high
  have i := congrArg (fun q : K[X] => q.coeff (f.natDegree+G.natDegree)) eq
  have gg : G.natDegree>1 := by omega
  have rz := coeff_eq_zero_of_natDegree_lt (p:=f)
    (show f.natDegree < f.natDegree+G.natDegree by omega)
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (le_refl f.natDegree)
    (le_refl G.natDegree),coeff_mul_add_eq_of_natDegree_le (le_refl f.natDegree) (E_deg G),
    coeff_mul_add_eq_of_natDegree_le (E_deg f) (le_refl G.natDegree),E_coeff,rz,mul_zero] at i
  have ind : (f.coeff f.natDegree)*(G.coeff G.natDegree) ≠ 0 :=
    mul_ne_zero (by simpa using leadingCoeff_ne_zero.mpr hf) (by simpa using leadingCoeff_ne_zero.mpr hG)
  have ef : (f.natDegree:K)=6*m := by exact_mod_cast hdf
  rw [ef] at i
  have prod : ((15:K)*(m:K)*((G.natDegree:K)-1))*
      (f.coeff f.natDegree*G.coeff G.natDegree)=0 := by linear_combination i
  have one := (mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ind)).resolve_left
    (mul_ne_zero (by norm_num : (15:K)≠0) (Nat.cast_ne_zero.mpr hm))
  have hGdeg : G.natDegree = 1 := by exact_mod_cast sub_eq_zero.mp one
  omega

/-- An actual polynomial solution to the residue equation with the frozen
    endpoints forces a single translated power, before any further change of chart. -/
theorem from_ode (f g : K[X]) (m : ℕ) (c : K) (hm : m ≠ 0) (hc : c ≠ 0)
    (hf : f.coeff 0 ≠ 0) (hdf : f.natDegree=6*m)
    (ode : C (15*(m:K))*(X^(4*m)*f)*derivative g -
       C 3*derivative (X^(4*m)*f)*g=C c*(X^(4*m)*f)) :
    ∃ s a : K, s≠0 ∧ a≠0 ∧ f=C a*(X-C s)^(6*m) := by
  have raw : C (15*(m:K))*f*E g-C 3*(C (4*(m:K))*f+E f)*g=C c*X*f := by
    have nz := pow_ne_zero (4*m) (X_ne_zero (R:=K))
    apply mul_left_cancel₀ nz
    have k : C (15*(m:K))*(X^(4*m)*f)*E g -
      C 3*E (X^(4*m)*f)*g=C c*X*(X^(4*m)*f) := by
      unfold E
      linear_combination X*ode
    rw [E_mul,E_Xpow] at k
    push_cast at k ⊢
    linear_combination k
  have yg : g.coeff 0=0 := by
    have y := congrArg (fun q : K[X] => q.eval 0) raw
    simp [E,← coeff_zero_eq_eval_zero] at y
    exact y.resolve_left (not_or_intro hm hf)
  obtain ⟨G,rfl⟩ := X_dvd_iff.mpr yg
  have red : C (3*(m:K))*(f*G)+C (15*(m:K))*(f*E G)-C 3*(E f*G)=C c*f := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K))
    rw [E_mul,show E (X : K[X])=X by simp [E]] at raw
    simp only [map_mul,map_ofNat] at raw ⊢
    linear_combination raw
  obtain ⟨b,a,hG⟩ := exists_eq_X_add_C_of_natDegree_le_one (G_linear f G m c hm hdf red)
  have h : C (3:K)*X*(C a+C b*X)*derivative f -
      (C (3*(m:K)*a)+C (18*(m:K)*b)*X)*f = C (-c)*f := by
    rw [hG] at red
    simp [E,derivative_mul,map_mul,map_ofNat] at red
    simp only [map_mul,map_natCast,map_ofNat,map_neg]
    linear_combination -red
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [map_zero,zero_mul,add_zero,mul_zero] at h
    have hc0 := congrArg (fun q : K[X] => q.eval 0) h
    simp [← coeff_zero_eq_eval_zero] at hc0
    have ha : 3*(m:K)*a=c := hc0.resolve_right hf
    rw [ha] at h
    simp only [map_neg] at h
    have van : C (3:K)*X*C a*derivative f=0 := by linear_combination h
    have an : a ≠ 0 := by rintro rfl; simp at ha; exact hc ha.symm
    have dn : derivative f ≠ 0 := derivative_ne_zero.mpr (by rw [hdf]; omega)
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by norm_num)) X_ne_zero)
      (C_ne_zero.mpr an)) dn) van
  obtain ⟨v,hv⟩ := edge_shape f m a b (-c) hb hf h
  have vn : v ≠ 0 := by rintro rfl; simp at hv; simp [hv] at hf
  have rootn : -a/b ≠ 0 := by
    intro he
    rw [he] at hv
    have := congrArg (fun q : K[X] => q.eval 0) hv
    simp [← coeff_zero_eq_eval_zero,hm] at this
    exact hf this
  exact ⟨_,_,rootn,vn,hv⟩

/-- The residue equation at a root determines the slope of its companion.
    In particular, the multiplicity cannot be the ratio of the weights. -/
theorem local_slope (p g : K[X]) (d gap : ℕ) (c x : K) (hp : p ≠ 0)
    (hg : gap ≠ 0) (hx : p.IsRoot x)
    (ode : C (d:K)*p*derivative g-C (gap:K)*derivative p*g=C c*p) :
    g.IsRoot x ∧ ((d:K)-(gap:K)*(p.rootMultiplicity x:K))*(derivative g).eval x=c := by
  obtain ⟨u,pu,nu⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp x
  have un : u.eval x ≠ 0 := fun h => nu ((dvd_iff_isRoot).mpr h)
  have hn := (rootMultiplicity_pos hp).mpr hx
  generalize hr : p.rootMultiplicity x = t at pu hn ⊢
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let v : K[X] := X-C x
  change p=v^(n+1)*u at pu
  have dv : derivative v=1 := by simp [v]
  have ev : v.eval x=0 := by simp [v]
  have lin : C (d:K)*v*u*derivative g -
      C (gap:K)*(C ((n:K)+1)*u + v*derivative u)*g=C c*v*u := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_sub_C_ne_zero x))
    rw [pu,derivative_mul,derivative_pow] at ode
    simp only [dv,mul_one,pow_succ,Nat.add_sub_cancel,Nat.cast_succ,map_add,map_one,
      map_natCast] at ode ⊢
    linear_combination ode
  have z := congrArg (fun f : K[X] => f.eval x) lin
  simp [ev,hg,un] at z
  have zn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have gz : g.eval x=0 := by simpa [zn] using z
  refine ⟨gz,?_⟩
  have s := congrArg (fun f : K[X] => (derivative f).eval x) lin
  simp only [map_sub,derivative_mul,derivative_C,derivative_add,dv,eval_mul,eval_sub,
    eval_C,eval_add,ev,gz,zero_mul,mul_zero,zero_add,add_zero,
    one_mul,mul_one] at s
  apply mul_right_cancel₀ un
  push_cast
  linear_combination s


theorem degree_balance (p g : K[X]) (d gap : ℕ) (c : K) (hp : p ≠ 0)
    (hg : 1<g.natDegree)
    (ode : C (d:K)*p*derivative g-C (gap:K)*derivative p*g=C c*p) :
    d*g.natDegree=gap*p.natDegree := by
  have gn : g ≠ 0 := by rintro rfl; simp at hg
  have ex : C (d:K)*(p*E g)-C (gap:K)*(E p*g)=C c*(X*p) := by
    unfold E
    linear_combination X*ode
  have h := congrArg (fun q : K[X] => q.coeff (p.natDegree+g.natDegree)) ex
  have hz : (X*p).coeff (p.natDegree+g.natDegree)=0 := coeff_eq_zero_of_natDegree_lt (by
    rw [natDegree_X_mul hp]; omega)
  simp only [coeff_sub,coeff_C_mul,coeff_mul_add_eq_of_natDegree_le (le_refl p.natDegree)
    (E_deg g),coeff_mul_add_eq_of_natDegree_le (E_deg p) (le_refl g.natDegree),
    E_coeff,hz,mul_zero] at h
  have non : p.coeff p.natDegree*g.coeff g.natDegree ≠ 0 :=
    mul_ne_zero (by simpa using leadingCoeff_ne_zero.mpr hp) (by simpa using leadingCoeff_ne_zero.mpr gn)
  have k : (d:K)*g.natDegree=(gap:K)*p.natDegree := by
    apply mul_right_cancel₀ non
    linear_combination h
  exact_mod_cast k

theorem heavy_root [IsAlgClosed K] (p g : K[X]) (d gap : ℕ) (c : K)
    (hp : p.natDegree ≠ 0) (gap_pos : gap ≠ 0) (hc : c ≠ 0)
    (deg_eq : d*g.natDegree=gap*p.natDegree)
    (ode : C (d:K)*p*derivative g-C (gap:K)*derivative p*g=C c*p) :
    ∃ x : K, p.IsRoot x ∧ d<gap*p.rootMultiplicity x := by
  classical
  have pn : p ≠ 0 := by rintro rfl; simp at hp
  have gn : g ≠ 0 := by rintro rfl; simp [pn,hc] at ode
  have roots := (IsAlgClosed.splits p).natDegree_eq_card_roots
  have ne : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    exact Multiset.card_pos.mp (by omega)
  by_contra! no
  have small (x : K) (hx : x ∈ p.roots.toFinset) : gap*p.rootMultiplicity x<d := by
    have xr := (mem_roots pn).mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨_,sl⟩ := local_slope p g d gap c x pn gap_pos xr ode
    have le := no x xr
    refine lt_of_le_of_ne le ?_
    intro h
    have eq : (gap:K)*(p.rootMultiplicity x:K)=(d:K) := by exact_mod_cast h
    rw [eq,sub_self,zero_mul] at sl
    exact hc sl.symm
  have sub : p.roots.toFinset ⊆ g.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots gn).mpr
      (local_slope p g d gap c x pn gap_pos ((mem_roots pn).mp (Multiset.mem_toFinset.mp hx)) ode).1)
  have bd := (Finset.card_le_card sub).trans (g.roots.toFinset_card_le.trans g.card_roots')
  have total := Finset.sum_lt_sum_of_nonempty ne small
  rw [← Finset.mul_sum,Finset.sum_const,Nat.nsmul_eq_mul] at total
  simp only [← count_roots,Multiset.toFinset_sum_count_eq,← roots] at total
  exact (Nat.not_lt_of_ge (show d*g.natDegree ≥ p.roots.toFinset.card*d by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left d bd)) (deg_eq ▸ total)


end CornerEuler

namespace CornerEulerNoPole
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

theorem no_pole (g : RatFunc k) (p c : Polynomial k) (d D : ℕ)
    (hp : p ≠ 0) (hd : 0 < d) (hD : 0 < D)
    (h : C (d : k)*p*(g.num.derivative*g.denom - g.num*g.denom.derivative)
        - C (D : k)*p.derivative*g.num*g.denom = c*p*g.denom^2) :
    algebraMap (Polynomial k) (RatFunc k) g.num = g := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hD.ne'
  let F := p^(j+1)*g.denom^(i+1)
  have nz : F ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ g.denom_ne_zero)
  have div : F ∣ F.derivative*g.num := by
    refine ⟨C ((i:k)+1)*g.num.derivative-c*g.denom,?_⟩
    dsimp only [F]
    rw [derivative_mul,derivative_pow_succ,derivative_pow_succ]
    simp only [Nat.cast_succ,pow_succ] at h ⊢
    linear_combination -(p^j * g.denom^i) * h
  have deg : g.denom.degree = 0 := by
    by_contra nonconst
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g.denom nonconst
    have hf : F.IsRoot a := by simp [F,IsRoot,show g.denom.eval a = 0 from ha]
    have hu := isRoot_of_isRoot_of_dvd_derivative_mul nz div hf
    obtain ⟨s,t,eq⟩ := g.isCoprime_num_denom
    have contra := congrArg (Polynomial.eval a) eq
    simpa [show g.num.eval a = 0 from hu,show g.denom.eval a = 0 from ha] using contra
  have hv : g.denom = 1 := eq_one_of_monic_natDegree_zero g.monic_denom
    (by simpa [degree_eq_natDegree g.denom_ne_zero] using deg)
  simpa [hv] using g.num_div_denom

theorem no_pole_of_euler (δ : Derivation ℚ (RatFunc k) (RatFunc k))
    (compat : ∀ f : Polynomial k, δ (algebraMap _ _ f) = algebraMap _ _ f.derivative)
    (g : RatFunc k) (p c : Polynomial k) (d D : ℕ)
    (hp : p ≠ 0) (hd : 0 < d) (hD : 0 < D)
    (h : (d : RatFunc k) * algebraMap _ _ p * δ g -
        (D : RatFunc k) * δ (algebraMap _ _ p) * g = algebraMap _ _ c * algebraMap _ _ p) :
    algebraMap (Polynomial k) (RatFunc k) g.num = g := by
  apply no_pole g p c d D hp hd hD
  apply IsFractionRing.injective (Polynomial k) (RatFunc k)
  let φ := algebraMap (Polynomial k) (RatFunc k)
  have hv : φ g.denom ≠ 0 := fun e =>
    g.denom_ne_zero ((IsFractionRing.injective (Polynomial k) (RatFunc k)).eq_iff.mp
      (e.trans (map_zero φ).symm))
  rw [← g.num_div_denom,δ.leibniz_div,compat,compat,compat] at h
  simp only [smul_eq_mul] at h
  change (d:RatFunc k) * φ p * ((φ g.denom)⁻¹ ^ 2 *
    (φ g.denom * φ g.num.derivative - φ g.num * φ g.denom.derivative)) -
    (D:RatFunc k) * φ p.derivative * (φ g.num / φ g.denom) = φ c * φ p at h
  field_simp [hv] at h
  change φ _ = φ _
  simp only [map_sub,map_mul,map_pow,Polynomial.C_eq_natCast,map_natCast]
  linear_combination h

theorem polynomial_solution (δ : Derivation ℚ (RatFunc k) (RatFunc k))
    (compat : ∀ f : Polynomial k, δ (algebraMap _ _ f) = algebraMap _ _ f.derivative)
    (p c : Polynomial k) (d D : ℕ) (hp : p ≠ 0) (hd : 0 < d) (hD : 0 < D)
    (hex : ∃ g : RatFunc k, (d : RatFunc k) * algebraMap _ _ p * δ g -
      (D : RatFunc k) * δ (algebraMap _ _ p) * g = algebraMap _ _ c * algebraMap _ _ p) :
    ∃ u : Polynomial k, (d : Polynomial k) * p * u.derivative -
      (D : Polynomial k) * p.derivative * u = c*p := by
  obtain ⟨g,hg⟩ := hex
  obtain he := no_pole_of_euler δ compat g p c d D hp hd hD hg
  refine ⟨g.num,?_⟩
  apply IsFractionRing.injective (Polynomial k) (RatFunc k)
  conv at hg => lhs; rw [← he,compat,compat]
  simpa only [map_sub,map_mul,map_natCast] using hg

end CornerEulerNoPole

namespace CornerRatDerivative
open Polynomial
variable {k : Type*} [Field k] [CharZero k]
noncomputable section
private abbrev emb : Polynomial k →+* RatFunc k := algebraMap _ _

private def fracD (p q : Polynomial k) : RatFunc k :=
  (emb p.derivative * emb q - emb p * emb q.derivative) / (emb q)^2

private theorem scale {p q a : Polynomial k} (hq : q ≠ 0) (ha : a ≠ 0) :
    fracD (a*p) (a*q) = fracD p q := by
  have eq : emb q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have ea : emb a ≠ 0 := RatFunc.algebraMap_ne_zero ha
  simp only [fracD,derivative_mul,map_add,map_mul]
  field_simp
  ring

private def diff (x : RatFunc k) : RatFunc k :=
  x.liftOn' fracD (fun hq ha => scale hq ha)

private theorem diff_div (p q : Polynomial k) : diff (emb p / emb q) = fracD p q := by
  apply RatFunc.liftOn'_div
  simp [fracD]

private theorem diff_add (x y : RatFunc k) : diff (x+y) = diff x + diff y := by
  induction x using RatFunc.induction_on with | f p q hq
  induction y using RatFunc.induction_on with | f r s hs
  change diff (emb p / emb q + emb r / emb s) = diff (emb p / emb q) + diff (emb r / emb s)
  have eq : emb q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have es : emb s ≠ 0 := RatFunc.algebraMap_ne_zero hs
  rw [div_add_div _ _ eq es,← map_mul,← map_mul,← map_add,← map_mul]
  rw [diff_div,diff_div,diff_div]
  simp only [fracD,map_add,map_mul,derivative_mul]
  field_simp
  ring

private theorem diff_mul (x y : RatFunc k) : diff (x*y) = x * diff y + y * diff x := by
  induction x using RatFunc.induction_on with | f p q hq
  induction y using RatFunc.induction_on with | f r s hs
  change diff ((emb p / emb q) * (emb r / emb s)) = _
  have eq : emb q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have es : emb s ≠ 0 := RatFunc.algebraMap_ne_zero hs
  rw [div_mul_div_comm,← map_mul,← map_mul]
  change diff (emb (p*r) / emb (q*s)) = emb p / emb q * diff (emb r / emb s) +
    emb r / emb s * diff (emb p / emb q)
  rw [diff_div,diff_div,diff_div]
  simp only [fracD,map_add,map_mul,derivative_mul]
  field_simp
  ring

theorem diff_embed (p : Polynomial k) : diff (emb p) = emb p.derivative := by
  simpa [fracD] using diff_div p 1

private def dAdd : RatFunc k →+ RatFunc k where
  toFun := diff
  map_add' := diff_add
  map_zero' := by simpa using diff_embed (0 : Polynomial k)

def deriv : Derivation ℚ (RatFunc k) (RatFunc k) :=
  Derivation.mk' dAdd.toRatLinearMap (by intro x y; exact diff_mul x y)

theorem deriv_poly (p : Polynomial k) :
    deriv (k := k) (algebraMap _ _ p) = algebraMap _ _ p.derivative := diff_embed p

end
end CornerRatDerivative

namespace CornerEulerBridge
open MvPolynomial

noncomputable def base {k : Type*} [Field k] (A : MvPolynomial (Fin 2) k) : Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C ![0,Polynomial.X] A

theorem polynomial_euler {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (A B : MvPolynomial (Fin 2) k) (d e gap : ℕ) (c : k)
    (hd : gap < d) (hgap : 0 < gap) (hp : base A ≠ 0)
    (jac : (X 0*pderiv 0 A-(d : MvPolynomial (Fin 2) k)*A)*pderiv 1 B -
      pderiv 1 A*(X 0*pderiv 0 B-(e : MvPolynomial (Fin 2) k)*B) =
      -C c*X 0^(d+e-gap)) :
    ∃ g : Polynomial k, (d : Polynomial k)*base A*g.derivative -
      (gap : Polynomial k)*(base A).derivative*g = Polynomial.C c*base A := by
  let φ := algebraMap (Polynomial k) (RatFunc k)
  let ι := φ.comp Polynomial.C
  let z := φ Polynomial.X
  let δ := CornerRatDerivative.deriv (k := k)
  have hc (a : k) : δ (ι a) = 0 := by
    change δ (φ (Polynomial.C a)) = 0
    simpa only [Polynomial.derivative_C,map_zero] using
      CornerRatDerivative.deriv_poly (Polynomial.C a)
  have hz : δ z = 1 := by
    simpa only [Polynomial.derivative_X,map_one] using
      CornerRatDerivative.deriv_poly (Polynomial.X : Polynomial k)
  have ep : φ (base A) = eval₂Hom ι ![0,z] A := by
    unfold base
    rw [map_eval₂Hom]
    congr 2
    funext i
    fin_cases i <;> simp [z]
  have hn : eval₂Hom ι ![0,z] A ≠ 0 := ep ▸ RatFunc.algebraMap_ne_zero hp
  have hex := CornerResidue.polynomial_ode ι z δ hc hz A B d e gap c hd hn jac
  rw [← ep] at hex
  exact CornerEulerNoPole.polynomial_solution δ CornerRatDerivative.deriv_poly _ _ _ _
    hp (by omega) hgap hex

end CornerEulerBridge

namespace CornerEulerProjection
open Polynomial
variable {k : Type*} [Field k]

private noncomputable def project (v : ℕ) (u : Polynomial k) : Polynomial k :=
  ∑ j ∈ u.support, Polynomial.monomial j (if j ≡ 1 [MOD v] then u.coeff j else 0)

private theorem project_coeff (v j : ℕ) (u : Polynomial k) :
    (project v u).coeff j = if j ≡ 1 [MOD v] then u.coeff j else 0 := by
  classical
  by_cases h : j ∈ u.support
  · simp [project,Finsupp.single_apply,h]
  · have hz := Polynomial.notMem_support_iff.mp h
    simp [project,Finsupp.single_apply,h,hz]

private theorem first (v r : ℕ) (p u : Polynomial k)
    (hp : ∀ j, p.coeff j ≠ 0 → j ≡ r [MOD v]) (n : ℕ) :
    (p*(project v u).derivative).coeff n =
      if n ≡ r [MOD v] then (p*u.derivative).coeff n else 0 := by
  classical
  simp only [Polynomial.coeff_mul]
  trans ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
    if n ≡ r [MOD v] then p.coeff x.1 * u.derivative.coeff x.2 else 0
  · apply Finset.sum_congr rfl
    intro x hx
    have hn := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hz : p.coeff x.1 = 0
    · simp [hz]
    have ha := hp _ hz
    have iff : (x.2+1 ≡ 1 [MOD v]) ↔ n ≡ r [MOD v] := by
      rw [← hn]
      constructor
      · intro eq
        have eq' : x.2 ≡ 0 [MOD v] := Nat.ModEq.add_right_cancel' 1 (by simpa using eq)
        simpa using ha.add eq'
      · intro eq
        have eq' : x.2 ≡ 0 [MOD v] := ha.add_left_cancel (by simpa using eq)
        simpa using eq'.add_right 1
    by_cases H : n ≡ r [MOD v]
    · simp [coeff_derivative,project_coeff,H,iff.mpr H]
    · simp only [coeff_derivative,project_coeff,if_neg (mt iff.mp H),if_neg H,zero_mul,mul_zero]
  · split <;> simp_all

private theorem second (v r : ℕ) (p u : Polynomial k)
    (hp : ∀ j, p.coeff j ≠ 0 → j ≡ r [MOD v]) (n : ℕ) :
    (p.derivative*project v u).coeff n =
      if n ≡ r [MOD v] then (p.derivative*u).coeff n else 0 := by
  classical
  simp only [Polynomial.coeff_mul]
  trans ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
    if n ≡ r [MOD v] then p.derivative.coeff x.1 * u.coeff x.2 else 0
  · apply Finset.sum_congr rfl
    intro x hx
    have hn := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases hz : p.coeff (x.1+1) = 0
    · simp [coeff_derivative,hz]
    have ha := hp _ hz
    have iff : (x.2 ≡ 1 [MOD v]) ↔ n ≡ r [MOD v] := by
      rw [← hn]
      exact ⟨fun eq => (eq.add_left x.1).trans ha,
        fun eq => Nat.ModEq.add_left_cancel' x.1 (eq.trans ha.symm)⟩
    by_cases H : n ≡ r [MOD v]
    · simp [project_coeff,H,iff.mpr H]
    · simp only [project_coeff,if_neg (mt iff.mp H),if_neg H,mul_zero]
  · split <;> simp_all

theorem project_euler (v r : ℕ) (p u : Polynomial k) (d D c : k)
    (hp : ∀ j, p.coeff j ≠ 0 → j ≡ r [MOD v])
    (h : C d*p*u.derivative - C D*p.derivative*u = C c*p) :
    ∃ g : Polynomial k, (∀ j, g.coeff j ≠ 0 → j ≡ 1 [MOD v]) ∧
      C d*p*g.derivative - C D*p.derivative*g = C c*p := by
  classical
  refine ⟨project v u,?_,?_⟩
  · intro j hj
    by_contra hn
    simp [project_coeff,hn] at hj
  · ext n
    have orig := congrArg (fun f : Polynomial k => f.coeff n) h
    simp only [mul_assoc,coeff_sub,coeff_C_mul] at orig ⊢
    rw [first v r p u hp,second v r p u hp]
    by_cases H : n ≡ r [MOD v]
    · simpa [H] using orig
    · have hn : p.coeff n = 0 := by by_contra h'; exact H (hp n h')
      simp [H,hn]

theorem power_support (v r m : ℕ) (H : Polynomial k)
    (hH : ∀ j, H.coeff j ≠ 0 → j ≡ r [MOD v]) :
    ∀ j, (H^m).coeff j ≠ 0 → j ≡ m*r [MOD v] := by
  induction m with
  | zero =>
    intro j hj
    by_cases hz : j = 0
    · simpa [hz] using (Nat.ModEq.refl (n := v) 0)
    · simp [hz,coeff_one] at hj
  | succ m ih =>
    intro j hj
    rw [pow_succ,Polynomial.coeff_mul] at hj
    obtain ⟨⟨a,b⟩,hab,hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    have hp := (ih a (left_ne_zero_of_mul hprod)).add (hH b (right_ne_zero_of_mul hprod))
    have hs : a+b=j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    simpa only [hs,Nat.succ_mul] using hp

theorem project_power_euler (v r m : ℕ) (H u : Polynomial k) (a d D c : k)
    (hH : ∀ j, H.coeff j ≠ 0 → j ≡ r [MOD v])
    (h : C d*(C a*H^m)*u.derivative - C D*(C a*H^m).derivative*u = C c*(C a*H^m)) :
    ∃ g : Polynomial k, (∀ j, g.coeff j ≠ 0 → j ≡ 1 [MOD v]) ∧
      C d*(C a*H^m)*g.derivative - C D*(C a*H^m).derivative*g = C c*(C a*H^m) := by
  apply project_euler v (m*r) _ u _ _ _ _ h
  intro j hj
  rw [coeff_C_mul] at hj
  exact power_support v r m H hH j (right_ne_zero_of_mul hj)

end CornerEulerProjection

namespace CornerFrozenBase
open MvPolynomial Corner1025Chart CornerEulerBridge
variable {k : Type*} [Field k] [CharZero k]

private theorem extract (P : MvPolynomial (Fin 2) k) (m : ℕ)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m)) (i : Fin 2) :
    let x : Fin 2 → Polynomial k := fun j => if j=i then Polynomial.X else 1
    let R := weightedHomogeneousComponent ![(4:ℤ),-1] (15*(m:ℤ)) P
    base (∑ e ∈ P.support, C (P.coeff e) * X 0 ^ (15*m+e 1-4*e 0) * X 1^(e i)) =
      MvPolynomial.aeval x R := by
  classical
  intro x R
  unfold base R
  simp only [weightedHomogeneousComponent_apply,map_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  have hbound := (hp.2.2.2.2 _ he).1
  change 4*(e 0:ℤ)+(-1)*(e 1:ℤ) ≤ 15*(m:ℤ) at hbound
  have edge : Finsupp.weight ![(4:ℤ),-1] e = 15*(m:ℤ) ↔ 15*m+e 1-4*e 0 = 0 := by
    rw [Corner1025Face.weight_eq_wt]
    change 4*(e 0:ℤ)+(-1)*(e 1:ℤ) = 15*(m:ℤ) ↔ _
    omega
  simp only [map_mul,map_pow,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  by_cases hz : 15*m+e 1-4*e 0 = 0
  · rw [if_pos (edge.mpr hz),hz,monomial_fin_two]
    fin_cases i <;> simp [x]
  · rw [if_neg (mt edge.mp hz),zero_pow hz]
    simp

theorem bases (P : MvPolynomial (Fin 2) k) (m : ℕ) (p : Polynomial k)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (pe : weightedHomogeneousComponent ![(4:ℤ),-1] (15*(m:ℤ)) P =
      ((X 0)^4*X 1)^m * Polynomial.aeval (X 0*(X 1)^4) p) :
    base (chart (15*m) P) = Polynomial.X^(4*m)*p ∧
    base (cover (15*m) P) = Polynomial.X^m*Polynomial.aeval (Polynomial.X^4) p := by
  have e₀ := extract P m hp 0
  have e₁ := extract P m hp 1
  dsimp only at e₀ e₁
  rw [pe] at e₀ e₁
  simp only [map_mul,map_pow,← Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X,
    ite_true,ite_false,Fin.zero_ne_one,(show (1 : Fin 2) ≠ 0 by decide),one_pow,one_mul,mul_one,
    Polynomial.aeval_X_left_apply,← pow_mul] at e₀ e₁
  exact ⟨e₀,e₁⟩

theorem frozen_pure_base [IsAlgClosed k] (P Q : MvPolynomial (Fin 2) k)
    (m n : ℕ) (hm : 1 < m) (hn : 1 < n)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : Corner1025Face.edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (Corner1025Chart.J P Q)) :
    ∃ (s a : k), s ≠ 0 ∧ a ≠ 0 ∧
      base (chart (15*m) P) =
        Polynomial.X^(4*m) * (Polynomial.C a*(Polynomial.X-Polynomial.C s)^(6*m)) ∧
      base (cover (15*m) P) =
        Polynomial.X^m * (Polynomial.C a*(Polynomial.X^4-Polynomial.C s)^(6*m)) := by
  obtain ⟨p,hp₀,hdeg,rep⟩ := Corner1025Face.frozen_representation P m hp
  obtain ⟨ec,ev⟩ := bases P m p hp rep
  have bound {R : MvPolynomial (Fin 2) k} {t : ℕ}
      (ht : Corner1025Face.edge R ![4,-1] (15*(t:ℤ)) (4*t,t) (10*t,25*t))
      (e) (he : e ∈ R.support) : 4*e 0 ≤ 15*t+e 1 := by
    have le := (ht.2.2.2.2 _ he).1
    change 4*(e 0:ℤ)+(-1)*(e 1:ℤ) ≤ 15*(t:ℤ) at le
    omega
  obtain ⟨c,hc,ej⟩ := isUnit_iff_eq_C_of_isReduced.mp hj
  let i := 15*m-1
  let j := 15*n-1
  have hi : i+1=15*m := by dsimp [i]; omega
  have hj' : j+1=15*n := by dsimp [j]; omega
  have chartJ := chart_keller i j P Q c (by simpa only [hi] using bound hp)
    (by simpa only [hj'] using bound hq)
    (by omega) ej
  dsimp only at chartJ
  have np : base (chart (15*m) P) ≠ 0 := by
    rw [ec]
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (by rintro rfl; simp at hp₀)
  obtain ⟨g,hg⟩ := polynomial_euler (chart (15*m) P) (chart (15*n) Q) (15*m) (15*n) 3 c
    (by omega) (by omega) np (by simpa only [← Nat.cast_add_one,hi,hj',neg_mul] using chartJ)
  rw [ec] at hg
  have ode : Polynomial.C (15*(m:k))*(Polynomial.X^(4*m)*p)*g.derivative -
      Polynomial.C 3*(Polynomial.X^(4*m)*p).derivative*g =
      Polynomial.C c*(Polynomial.X^(4*m)*p) := by
    simpa only [map_mul,map_ofNat,map_natCast,Nat.cast_mul,Nat.cast_ofNat] using hg
  obtain ⟨s,a,hs,ha,ep⟩ := CornerEuler.from_ode p g m c (by omega) hc.ne_zero hp₀ hdeg ode
  refine ⟨s,a,hs,ha,?_,?_⟩
  · rw [ec,ep]
  · rw [ev,ep]
    simp

end CornerFrozenBase

namespace CornerTiltBase
open MvPolynomial
variable {k : Type*} [Field k]
abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k
abbrev E := Fin 2 →₀ ℕ

/-- Definitionally equal to the specialization at the new exceptional line
    of `Corner1025Chart.shrink v u (u*M) P`. -/
noncomputable def face (v u M : ℕ) (P : A k) : Polynomial k :=
  eval₂Hom Polynomial.C ![0,Polynomial.X]
    (∑ e ∈ P.support, C (P.coeff e)*X 0^(v*e 0+u*e 1-u*M)*X 1^(e 1))

theorem coeff_face (v u M j : ℕ) (P : A k)
    (bounds : ∀ e ∈ P.support, u*M ≤ v*e 0+u*e 1) :
    (face v u M P).coeff j =
      ∑ e ∈ P.support, if v*e 0+u*e 1=u*M ∧ e 1=j then P.coeff e else 0 := by
  classical
  simp only [face,map_sum,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e he
  by_cases eq : v*e 0+u*e 1=u*M
  · rw [eq,Nat.sub_self,pow_zero,mul_one,Polynomial.coeff_C_mul_X_pow]
    by_cases ej : e 1=j
    · simp [ej]
    · simp [ej,Ne.symm ej]
  · have hn : v*e 0+u*e 1-u*M ≠ 0 := by have h := bounds e he; omega
    simp [zero_pow hn,eq]

private theorem unique_index {v u M : ℕ} (hv : 0<v) (e f : E)
    (E₁ : v*e 0+u*e 1=u*M) (E₂ : v*f 0+u*f 1=u*M) (hy : e 1=f 1) : e=f := by
  rw [hy] at E₁
  have he : e 0=f 0 := Nat.eq_of_mul_eq_mul_left hv (by omega)
  ext i
  fin_cases i <;> assumption

theorem coeff_at_contact (v u M : ℕ) (hv : 0<v) (P : A k)
    (bounds : ∀ e ∈ P.support, u*M ≤ v*e 0+u*e 1)
    (f : E) (hf : f ∈ P.support) (eq : v*f 0+u*f 1=u*M) :
    (face v u M P).coeff (f 1)=P.coeff f := by
  rw [coeff_face v u M _ P bounds]
  rw [Finset.sum_eq_single_of_mem f hf]
  · simp [eq]
  · intro e he ne
    exact ite_eq_right (fun h => ne (unique_index hv e f h.1 eq h.2))

theorem coeff_ne_zero_iff (v u M j : ℕ) (hv : 0<v) (P : A k)
    (bounds : ∀ e ∈ P.support, u*M ≤ v*e 0+u*e 1) :
    (face v u M P).coeff j≠0 ↔ ∃ e ∈ P.support, v*e 0+u*e 1=u*M ∧ e 1=j := by
  classical
  constructor
  · intro hn
    by_contra! h
    apply hn
    rw [coeff_face v u M _ P bounds]
    apply Finset.sum_eq_zero
    intro e he
    exact ite_eq_right (fun t => h e he t.1 t.2)
  · rintro ⟨e,he,hw,rfl⟩
    rw [coeff_at_contact v u M hv P bounds _ he hw]
    exact mem_support_iff.mp he

theorem degree_and_support (v u M : ℕ) (hv : 0<v) (hu : 0<u) (cop : v.Coprime u) (P : A k)
    (bounds : ∀ e ∈ P.support, u*M ≤ v*e 0+u*e 1)
    (top : P.coeff (Finsupp.single 1 M) ≠ 0) :
    (face v u M P).natDegree=M ∧
      (∀ j ∈ (face v u M P).support, j ≡ M [MOD v]) := by
  have point (j) : (face v u M P).coeff j≠0 ↔ _ := coeff_ne_zero_iff v u M j hv P bounds
  have topnz : (face v u M P).coeff M≠0 := by
    apply (point M).mpr
    exact ⟨_,mem_support_iff.mpr top,by simp,by simp⟩
  constructor
  · apply (Polynomial.le_natDegree_of_ne_zero topnz).antisymm'
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_contra h
    obtain ⟨e,he,ew,rfl⟩ := (point _).mp h
    exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left (show u*e 1 ≤ u*M by omega) hu)) hj
  · intro j hj
    obtain ⟨e,he,ew,rfl⟩ := (point _).mp (Polynomial.mem_support_iff.mp hj)
    apply Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one
    change u*e 1 % v=u*M % v
    rw [←ew,Nat.add_mod]
    simp

theorem nonmonomial (v u M : ℕ) (hv : 0<v) (P : A k)
    (bounds : ∀ e ∈ P.support, u*M ≤ v*e 0+u*e 1)
    (top : P.coeff (Finsupp.single 1 M) ≠ 0)
    (more : ∃ e ∈ P.support, e 1<M ∧ v*e 0+u*e 1=u*M) :
    ∀ (c : k) (n : ℕ), face v u M P ≠ Polynomial.C c*Polynomial.X^n := by
  obtain ⟨i,hi,hm,hw⟩ := more
  have topnz : (face v u M P).coeff M≠0 := by
    apply (coeff_ne_zero_iff v u M M hv P bounds).mpr
    exact ⟨_,mem_support_iff.mpr top,by simp,by simp⟩
  have sec : (face v u M P).coeff (i 1)≠0 :=
    (coeff_at_contact v u M hv P bounds i hi hw).symm ▸ (mem_support_iff.mp hi)
  intro c n eq
  rw [eq,Polynomial.coeff_C_mul_X_pow] at topnz sec
  by_cases h : M=n <;> simp_all

end CornerTiltBase

namespace CornerSparse
open Polynomial
variable {k : Type*} [Field k] [CharZero k]

theorem order_pow (f : Polynomial k) (hf : f≠0) (x : k) (n : ℕ) :
    (f^n).rootMultiplicity x=n*f.rootMultiplicity x := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero,IsRoot]
  | succ n ih => rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf),ih,Nat.succ_mul]

theorem order_expand {v : ℕ} (hv : 0<v) (H : Polynomial k) (hH : H≠0) {x : k}
    (hx : x≠0) : (expand k v H).rootMultiplicity x=H.rootMultiplicity (x^v) := by
  classical
  obtain ⟨q,eq,nq⟩ := H.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hH (x^v)
  let b : Polynomial k := X^v-C (x^v)
  have bz : b≠0 := X_pow_sub_C_ne_zero hv _
  have pos : 0<b.rootMultiplicity x := (rootMultiplicity_pos bz).2 (by simp [b,IsRoot])
  have not_two : ¬1<b.rootMultiplicity x := by
    intro two
    have rh := ((one_lt_rootMultiplicity_iff_isRoot bz).mp two).2
    simp [b,IsRoot,derivative_pow,hx,hv.ne'] at rh
  have one : b.rootMultiplicity x=1 := by omega
  have qnon : q≠0 := by rintro rfl; simp at nq
  have eqnon : expand k v q≠0 := (expand_ne_zero hv).mpr qnon
  have eQ : ¬ (expand k v q).IsRoot x := by
    rw [IsRoot.def,expand_eval]
    exact fun h => nq (dvd_iff_isRoot.mpr h)
  have hfac :expand k v H=b^(H.rootMultiplicity (x^v)) * expand k v q := by
    conv_lhs => rw [eq]
    simp [b]
  rw [hfac,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ bz) eqnon),rootMultiplicity_eq_zero eQ,
    order_pow b bz,one,mul_one,add_zero]

theorem sparse_multiplicity {v b : ℕ} (hv : 0<v) {f : Polynomial k} (fn : f≠0)
    (support : ∀ i∈f.support, b ≤ i ∧ i ≡ b [MOD v]) {x : k} (hx : x≠0) :
    v*f.rootMultiplicity x+b ≤ f.natDegree := by
  classical
  have div : X^b∣f := X_pow_dvd_iff.mpr (fun i hi => by
    by_contra nz
    exact (Nat.not_le_of_lt hi) (support i (mem_support_iff.mpr nz)).1)
  obtain ⟨g,hf⟩ := div
  have gn : g≠0 := by rintro rfl; simp_all
  let h := contract v g
  have eg : expand k v h=g := by
    ext j
    rw [coeff_expand hv]
    split_ifs with hj
    · rw [coeff_contract hv.ne',Nat.div_mul_cancel hj]
    · by_contra hn
      have gnj : g.coeff j ≠ 0 := Ne.symm hn
      have fj : f.coeff (j+b)≠0 := by rwa [hf,coeff_X_pow_mul]
      have modj := (support (j+b) (mem_support_iff.mpr fj)).2.symm
      have divis := (Nat.modEq_iff_dvd' (Nat.le_add_left b j)).mp modj
      exact hj (by simpa using divis)
  have hn : h≠0 := by rintro hz; rw [hz,map_zero] at eg; exact gn eg.symm
  have xz : ¬(X^b : Polynomial k).IsRoot x := by simp [IsRoot,hx]
  have root_eq : f.rootMultiplicity x=h.rootMultiplicity (x^v) := by
    rw [hf,rootMultiplicity_mul (hf ▸ fn),rootMultiplicity_eq_zero xz,zero_add,←eg,order_expand hv h hn hx]
  have degree_eq : f.natDegree=b+h.natDegree*v := by
    rw [hf,natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow,← eg,natDegree_expand]
  have rbound : h.rootMultiplicity (x^v)≤h.natDegree := by
    have := natDegree_le_of_dvd (h.pow_rootMultiplicity_dvd (x^v)) hn
    rwa [natDegree_pow,natDegree_X_sub_C,Nat.mul_one] at this
  rw [root_eq,degree_eq,Nat.mul_comm,Nat.add_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right v rbound) b

theorem sparse_power_bound {v b m : ℕ} (hv : 0<v) {H : Polynomial k} (hn : H≠0)
    {a : k} (ha : a≠0) {f : Polynomial k} (shape : f = C a*H^m)
    (support : ∀ i∈f.support, b ≤ i ∧ i ≡ b [MOD v]) {x : k} (hx : x≠0) :
    v*(m*H.rootMultiplicity x)+b ≤ f.natDegree := by
  have fn : f≠0 := shape ▸ mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)
  have bound := sparse_multiplicity hv fn support hx
  rwa [shape,rootMultiplicity_C_mul ha,order_pow H hn,←shape] at bound

end CornerSparse

namespace CornerSparse
open Polynomial
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- A scalar times a positive power with cyclically homogeneous support
    already has a cyclically homogeneous polynomial root. -/
theorem support_of_power {v m M : ℕ} (hv : 0<v) (hm : 0 < m)
    {H f : Polynomial k} (hn : H≠0) {a : k} (ha : a≠0) (shape : f=C a*H^m)
    (sp : ∀ i∈f.support, i ≡ M [MOD v]) :
    ∀ j∈H.support, j ≡ H.natDegree [MOD v] := by
  classical
  letI : NeZero (v : k) := ⟨Nat.cast_ne_zero.mpr hv.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k v
  have zn : z≠0 := (hz.isUnit hv.ne').ne_zero
  have epow (i j : ℕ) : z^i=z^j ↔ i ≡ j [MOD v] := by
    rw [hz.eq_orderOf]
    exact (hz.isOfFinOrder hv.ne').pow_eq_pow_iff_modEq
  have e : (H^m).comp (C z*X) = C (z^M)*H^m := by
    ext i
    rw [comp_C_mul_X_coeff,coeff_C_mul]
    by_cases h : (H^m).coeff i=0
    · simp [h]
    · have mem : i ∈ f.support := mem_support_iff.mpr (by
        rw [shape,coeff_C_mul]
        exact mul_ne_zero ha h)
      rw [(epow i M).mpr (sp i mem),mul_comm]
  rw [pow_comp] at e
  have associated : Associated H (H.comp (C z*X)) := by
    apply (Associated.pow_iff hm.ne').mp
    rw [e]
    exact (associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero _ zn)))).symm
  obtain ⟨u,hu⟩ := associated
  obtain ⟨t,-,et⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [←et] at hu
  have coef_eq (j : ℕ) (jmem : j∈H.support) : z^j=t := by
    have eq := congrArg (fun p : Polynomial k => p.coeff j) hu
    simp only [coeff_mul_C,comp_C_mul_X_coeff] at eq
    exact (mul_left_cancel₀ (mem_support_iff.mp jmem) eq).symm
  intro j jmem
  exact (epow j _).mp ((coef_eq j jmem).trans
    (coef_eq _ (natDegree_mem_support_of_ne_zero hn)).symm)

end CornerSparse

namespace CornerEuler
open Polynomial
variable {k : Type*} [Field k] [CharZero k]

/-- A root of multiplicity m rules out an Euler polynomial at the resonant
exponent 1/m.  Only the first two coefficients at the root are needed. -/
theorem no_resonance {m : ℕ} (hm : 0 < m) (P H G : k[X]) (c : k) (hc : c ≠ 0)
    (hP : P = X^m * H) (hH : H.eval 0 ≠ 0)
    (he : C (m : k) * P * G.derivative - P.derivative * G = C c * P) : False := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let M : k := (n: k)+1
  have hM : M ≠ 0 := by
    change (n : k)+1 ≠ 0
    norm_cast
  subst P
  have first : C M * X * H * G.derivative -
      (C M * H + X*H.derivative) * G = C c * X * H := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero : (X : k[X]) ≠ 0))
    rw [derivative_mul,derivative_pow_succ] at he
    simp only [derivative_X,mul_one,pow_succ,Nat.cast_succ] at he
    dsimp [M]
    linear_combination he
  have g0 : G.eval 0 = 0 := by
    have ev := congrArg (eval (0:k)) first
    simpa [hM,hH] using ev
  obtain ⟨g,hg⟩ := X_dvd_iff.mpr ((coeff_zero_eq_eval_zero G).trans g0)
  rw [hg,derivative_mul,derivative_X,one_mul] at first
  have second : X * (C M*H*g.derivative-H.derivative*g)=C c*H := by
    apply mul_left_cancel₀ (X_ne_zero : (X : k[X]) ≠ 0)
    linear_combination first
  have ev := congrArg (eval (0:k)) second
  simp [hc,hH] at ev

/-- The height gap forces the denominator of the next slope to divide
6−b. Projecting the Euler polynomial onto the degree-one characters
forces the same denominator to divide e−1. -/
theorem directions {r u e b : ℕ} (hr : 0<r) (he : 1<e) (hb : b<6)
    (hwidth : r ∣ 6-b) (hchar : r ∣ e-1)
    (hpos : 2*u<7*r)
    (hdeg : (e : ℚ)*(21*r-6*u)=6*(4*r-u))
    (hres : b=1 → e≠6) :
    (r=1 ∧ u=3) ∨ (r=3 ∧ u=10) := by
  have hr6 : r≤6 := (Nat.le_of_dvd (by omega) hwidth).trans (Nat.sub_le ..)
  let d := 7*r-2*u
  have hd : 0<d := by dsimp [d]; omega
  have eqd : d*(e-1)=r := by
    have er : ((d:ℕ) : ℚ)*((e-1:ℕ):ℚ)=r := by
      simp only [d,Nat.cast_sub (by omega : 2*u≤7*r),Nat.cast_sub (by omega : 1≤e),
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      linarith only [hdeg]
    exact_mod_cast er
  obtain ⟨v,hv⟩ := hchar
  have dv : d*v=1 := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [Nat.mul_one]
    calc
      r*(d*v)= d*(r*v) := by ring
      _ = r := hv ▸ eqd
  have d1 := Nat.eq_one_of_dvd_one (show d ∣ 1 from ⟨v,dv.symm⟩)
  have e1 : e-1=r := by simpa [d1] using eqd
  have eu : 7*r=2*u+1 := by dsimp [d] at d1; omega
  interval_cases r <;> omega

theorem ode_degree {P G : k[X]} {d gap c : k} (hc : c≠0) (hgap : gap≠0)
    (hP : P≠0) {x y : k} (hxy : x≠y) (hx : P.IsRoot x) (hy : P.IsRoot y)
    (eqn : C d * P * G.derivative - C gap * P.derivative * G = C c * P) :
    1 < G.natDegree ∧ d*(G.natDegree : k)=gap*(P.natDegree : k) := by
  classical
  have hG : G≠0 := by
    rintro rfl
    simp [hc,hP] at eqn
  have hpd : 0<P.natDegree := by
    by_contra! h
    have h0 := eq_C_of_natDegree_eq_zero (by omega : P.natDegree=0)
    rw [h0] at hx hP
    exact (C_ne_zero.mp hP) (by simpa [IsRoot] using hx)
  have dv : P ∣ P.derivative*G := by
    refine ⟨C gap⁻¹ * (C d*G.derivative - C c), ?_⟩
    have ci : (C gap : k[X])*C gap⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ hgap,map_one]
    linear_combination -C gap⁻¹*eqn - (P.derivative*G)*ci
  have hsub : ({x,y} : Finset k).val ⊆ G.roots := by
    intro z hz
    apply (mem_roots hG).mpr
    apply isRoot_of_isRoot_of_dvd_derivative_mul hP dv
    simp only [Finset.mem_val,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hdg : 1<G.natDegree := by
    have htwo : 2≤G.natDegree := by
      simpa [Finset.card_insert_of_notMem, hxy] using card_le_degree_of_subset_roots hsub
    omega
  let N := P.natDegree+(G.natDegree-1)
  have dP : P.derivative.natDegree+G.natDegree=N := by
    simp only [N,natDegree_derivative]
    omega
  have dG : P.natDegree+G.derivative.natDegree=N := by simp [N,natDegree_derivative]
  have cp : P.coeff N=0 := coeff_eq_zero_of_natDegree_lt (by dsimp [N]; omega)
  have c1 : (P*G.derivative).coeff N=P.leadingCoeff*G.derivative.leadingCoeff := by
    rw [← dG,coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
    rfl
  have c2 : (P.derivative*G).coeff N=P.derivative.leadingCoeff*G.leadingCoeff := by
    rw [← dP,coeff_mul_add_eq_of_natDegree_le le_rfl le_rfl]
    rfl
  have cf := congrArg (fun f : k[X] => f.coeff N) eqn
  simp only [mul_assoc,coeff_sub,coeff_C_mul,c1,c2,cp,mul_zero,leadingCoeff_derivative] at cf
  refine ⟨hdg,?_⟩
  apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hG))
  linear_combination cf

/-- The degree identity and the cyclic support condition force the
height to divide the degree of the Euler polynomial at a primitive vertex. -/
theorem coprime_degree {a b l r u e : ℕ} (hab : a.Coprime b) (hr : 0<r) (he : 0<e)
    (hchar : r ∣ e-1)
    (eqn : (e : ℚ)*(a*r-u*b)=b*(l*r-u)) : b ∣ e := by
  obtain ⟨v,hv⟩ := hchar
  apply hab.symm.dvd_of_dvd_mul_left
  refine ⟨l+u*v,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hr
  have hv' : (e : ℚ)=1+(r:ℚ)*v := by exact_mod_cast (show e=1+r*v by omega)
  exact_mod_cast (show (r : ℚ)*(a*e)=r*(b*(l+u*v)) by
    linear_combination eqn + (b*u)*hv')

private theorem euler_pow (H : k[X]) (j : ℕ) :
    H * (H^j).derivative = C (j : k)*H^j*H.derivative := by
  cases j with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ,pow_succ,Nat.cast_succ]
    ring

theorem no_multiroot_degree_multiple {P G H : k[X]} {m i : ℕ} {α c d gap : k}
    (hp : P≠0) (hh : H≠0) (hd : d≠0) (hg : gap≠0) (hc : c≠0)
    (pform : P=C α*H^m) {x y : k} (hxy : x≠y) (hx : P.IsRoot x) (hy : P.IsRoot y)
    (eqn : C d * P * G.derivative - C gap * P.derivative * G = C c * P)
    (hei : G.natDegree=i*H.natDegree) (weight : d*(i : k)=gap*(m : k)) : False := by
  have hgdeg := ode_degree hc hg hp hxy hx hy eqn
  have hGn : G≠0 := by intro hz; simp [hz] at hgdeg
  let B := H^i
  have nb : B≠0 := pow_ne_zero i hh
  have eb : B.natDegree=G.natDegree := by simp [B,natDegree_pow,hei]
  have homogeneous : C d*P*B.derivative-C gap*P.derivative*B=0 := by
    apply mul_left_cancel₀ hh
    rw [pform,derivative_mul,derivative_C,zero_mul,zero_add,mul_zero]
    have eqc : (C d : k[X])*C (i:k) = C gap*C (m:k) := by simpa using congrArg C weight
    dsimp [B]
    linear_combination (C d*C α*H^m)*(euler_pow H i)
      - (C gap*C α*H^i)*(euler_pow H m) + (C α*H^m*H^i*H.derivative)*eqc
  let β := G.leadingCoeff / B.leadingCoeff
  have hβ : β≠0 := div_ne_zero (leadingCoeff_ne_zero.mpr hGn) (leadingCoeff_ne_zero.mpr nb)
  have ncb : C β*B≠0 := mul_ne_zero (C_ne_zero.mpr hβ) nb
  have ed : G.degree=(C β*B).degree := by
    rw [degree_eq_natDegree hGn,degree_eq_natDegree ncb,natDegree_C_mul hβ,eb]
  have elc : G.leadingCoeff=(C β*B).leadingCoeff := by
    rw [leadingCoeff_mul,leadingCoeff_C]
    exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr nb)).symm
  have lower := degree_sub_lt_left ed hGn elc
  let G' := G-C β*B
  have newode : C d*P*G'.derivative-C gap*P.derivative*G'=C c*P := by
    simp only [G',derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    linear_combination eqn - C β*homogeneous
  have deg' := ode_degree hc hg hp hxy hx hy newode
  have same : G'.natDegree=G.natDegree := by
    exact_mod_cast (mul_left_cancel₀ hd (deg'.2.trans hgdeg.2.symm))
  have ng' : G'≠0 := by intro hz; simp [hz] at deg'
  change G'.degree<G.degree at lower
  rw [degree_eq_natDegree ng',degree_eq_natDegree hGn,same] at lower
  exact (lt_irrefl _ lower)

theorem no_multiroot_coprime {P G H : k[X]} {m a b l r u : ℕ} {α c : k}
    (hp : P≠0) (hh : H≠0) (hm : 0 < m) (hr : 0 < r) (hb : H.natDegree=b)
    (hab : a.Coprime b) (pform : P=C α*H^m)
    {x y : k} (hxy : x≠y) (hx : P.IsRoot x) (hy : P.IsRoot y)
    (D K : ℕ) (hD : 0<D) (hK : 0<K) (hc : c≠0)
    (wD : (D : ℚ) = m*(a*r-u*b)) (wK : (K : ℚ)=l*r-u)
    (eqn : C (D:k)*P*G.derivative - C (K:k)*P.derivative*G=C c*P)
    (hchar : r ∣ G.natDegree-1) : False := by
  have d0 : (D:k) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have k0 : (K:k) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  obtain ⟨de,relation⟩ := ode_degree hc k0 hp hxy hx hy eqn
  have α0 : α≠0 := by rintro rfl; simp [pform] at hp
  have dp : P.natDegree=m*b := by rw [pform,natDegree_C_mul α0,natDegree_pow,hb,Nat.mul_comm]
  rw [dp] at relation
  have rel : (D:ℚ)*G.natDegree=K*(m*b) := by
    exact_mod_cast (show D*G.natDegree=K*(m*b) by exact_mod_cast relation)
  have degQ : (G.natDegree : ℚ)*(a*r-u*b)=b*(l*r-u) := by
    apply mul_left_cancel₀ (show (m : ℚ)≠0 by exact_mod_cast hm.ne')
    rw [wD,wK] at rel
    linear_combination rel
  obtain ⟨i,hi⟩ := coprime_degree hab hr (by omega) hchar degQ
  have b0 : (b : k)≠0 := by
    apply Nat.cast_ne_zero.mpr
    intro bz
    simp [bz] at hi
    omega
  apply no_multiroot_degree_multiple hp hh d0 k0 hc pform hxy hx hy eqn
    (i := i) (by rw [hb,hi,Nat.mul_comm])
  apply mul_right_cancel₀ b0
  rw [hi] at relation
  push_cast at relation
  linear_combination relation

omit [CharZero k] in
theorem projected_degree {r : ℕ} {G : k[X]} (hG : G≠0)
    (hc : ∀ i,G.coeff i≠0 → i≡1 [MOD r]) : r ∣ G.natDegree-1 :=
  (hc _ (leadingCoeff_ne_zero.mpr hG)).symm.dvd'

theorem pure_root_slope {r n : ℕ} (hn : 0<n) (P : k[X]) (c x : k)
    (hc : c≠0) (hx : x≠0) (hp : P=C c*(X-C x)^n)
    (hclass : ∀ i,P.coeff i≠0 → i≡n [MOD r]) : r=1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hj : P.coeff j≠0 := by
    rw [hp,coeff_C_mul,sub_eq_add_neg,←map_neg,coeff_X_add_C_pow]
    simp [hc,hx,Nat.choose_succ_self_right]
    norm_cast
  exact Nat.dvd_one.mp (by simpa using (hclass j hj).dvd')

theorem directions15 {r u e b : ℕ} (hr : 0<r) (he : 1<e) (hb : b<6)
    (hwidth : r ∣ 6-b) (hchar : r ∣ e-1) (hpos : 2*u<5*r)
    (hdeg : (e : ℚ)*(15*r-6*u)=6*(3*r-u))
    (hres : b=1 → e≠6) :
    (r=1 ∧ u=2) ∨ (r=3 ∧ u=7) := by
  have H := directions (u := u+r) hr he hb hwidth hchar (by omega) (by
    push_cast
    linear_combination hdeg) hres
  omega

/-- This form is invariant under all integral translations before the
first edge with two root values. Initially (a,b,l)=(15,6,3). -/
theorem first_edge {a l r u e B : ℕ} (hstate : a+3=6*l) (hr : 0<r) (he : 1<e)
    (hB : B<6) (hwidth : r∣6-B) (hchar : r∣e-1)
    (hpositive : 6*u<a*r) (hdeg : (e:ℚ)*(a*r-6*u)=6*(l*r-u))
    (hres : B=1 → e≠6) :
    (r=1 ∧ l*r=u+1 ∧ a*r=6*u+3) ∨ (r=3 ∧ l*r=u+2 ∧ a*r=6*u+3) := by
  have r6 : r≤6 := (Nat.le_of_dvd (by omega) hwidth).trans (Nat.sub_le ..)
  have cstate : (a:ℚ)+3=6*l := by exact_mod_cast hstate
  let d := a*r-6*u
  have hd : 0<d := by dsimp [d]; omega
  have de : d*(e-1)=3*r := by
    have er : ((d:ℕ):ℚ)*((e-1:ℕ):ℚ)=3*r := by
      simp only [d,Nat.cast_sub hpositive.le,Nat.cast_sub (by omega : 1≤e),Nat.cast_mul,
        Nat.cast_ofNat,Nat.cast_one]
      linear_combination hdeg - (r:ℚ)*cstate
    exact_mod_cast er
  obtain ⟨v,hv⟩ := hchar
  have vd : d*v=3 := by
    apply Nat.eq_of_mul_eq_mul_left hr
    calc
      r*(d*v)=d*(r*v) := by ring
      _=3*r := hv ▸ de
      _=r*3 := Nat.mul_comm .. 
  have dd : 3 ∣ d := by
    have ha : 3∣a := by omega
    exact Nat.dvd_sub (dvd_mul_of_dvd_left ha r) (dvd_mul_of_dvd_left (by decide : 3∣6) u)
  have d3 : d=3 := by
    have hle := Nat.le_of_dvd (by decide : 0<3) (show d∣3 from ⟨v,vd.symm⟩)
    have hge := Nat.le_of_dvd hd dd
    omega
  have e1 : e=r+1 := by rw [d3] at de; omega
  have ar : a*r=6*u+3 := by dsimp [d] at d3; omega
  have scaled : a*r+3*r=6*(l*r) := by nlinarith [congrArg (·*r) hstate]
  interval_cases r <;> omega

/-- Coordinates after choosing the high-multiplicity root.  At zero
the low endpoint stays on the old lattice. At a nonzero root the
new lattice is ramified by r, and its root multiplicity is bounded by
the horizontal polynomial in Y^r. -/
theorem first_children {a l r u B A' B' L' : ℕ}
    (he : (r=1 ∧ l*r=u+1 ∧ a*r=6*u+3) ∨ (r=3 ∧ l*r=u+2 ∧ a*r=6*u+3))
    (hheight : B'<6) (hpositive : a*r-6*u < (l*r-u)*B')
    (hwidth : r∣6-B)
    (hroot : (B'=B ∧ r*A'=a*r-6*u+u*B' ∧ L'=l) ∨
      (B'≤(6-B)/r ∧ A'=a*r-6*u ∧ L'=l*r-u)) :
    A'.Coprime B' ∧ 2≤B' ∧ A'<L'*B' ∧ L'*B'≤A'+2 := by
  rcases he with ⟨rfl,hgap,har⟩ | ⟨rfl,hgap,har⟩
  · simp only [Nat.mul_one] at hgap har hpositive hroot
    have hgap1 : l-u=1 := by omega
    have ha3 : a-6*u=3 := by omega
    rw [ha3,hgap1,one_mul] at hpositive
    have Bs : B'=4 ∨ B'=5 := by omega
    rcases hroot with ⟨_,hx,rfl⟩ | ⟨_,rfl,rfl⟩
    · rw [Nat.one_mul,ha3] at hx
      subst A'
      rcases Bs with rfl | rfl <;> constructor
      · rw [Nat.coprime_add_mul_right_left]; decide
      · omega
      · rw [Nat.coprime_add_mul_right_left]; decide
      · omega
    · rw [ha3,hgap1]
      rcases Bs with rfl | rfl <;> decide
  · have hgap2 : l*3-u=2 := by omega
    have ha3 : a*3-6*u=3 := by omega
    rw [ha3,hgap2] at hpositive
    rcases hroot with ⟨rfl,hx,rfl⟩ | ⟨hcap,rfl,rfl⟩
    · have ee : B'=3 := by omega
      subst B'
      rw [ha3] at hx
      have ax : A'+1=3*L' := by omega
      have hcop : A'.Coprime 3 := by
        apply Nat.Coprime.symm
        apply (Nat.prime_three.coprime_iff_not_dvd).mpr
        omega
      exact ⟨hcop,by omega,by omega,by omega⟩
    · have cap : B'≤2 := hcap.trans (Nat.div_le_div_right (Nat.sub_le 6 B))
      have ee : B'=2 := by omega
      rw [ha3,hgap2,ee]
      decide

theorem pure_state {a b l u : ℕ} (hu : 0<u) (hK : u<l) (hD : u*b<a)
    (hcop : a.Coprime b) :
    (a-u*b).Coprime b ∧ l-u<l ∧ (l-u)*b-(a-u*b)=l*b-a := by
  have sum : (a-u*b)+u*b=a := Nat.sub_add_cancel hD.le
  have cop := hcop
  rw [←sum,Nat.coprime_add_mul_right_left] at cop
  rw [Nat.sub_mul]
  exact ⟨cop,by omega,by omega⟩

/-- Descent for the two stages. `S` can carry the actual transformed
Keller pair and its finite support data. Integral translations decrease
the positive Jacobian exponent; a split from the first stage reaches a
primitive vertex, whose splits have already been excluded. -/
theorem two_stage_descent (S : ℕ → ℕ → ℕ → Prop)
    (first : ∀ a l, a+3=6*l → S a 6 l →
      (∃ A L, L<l ∧ A+3=6*L ∧ S A 6 L) ∨
        ∃ A B L, A.Coprime B ∧ 2≤B ∧ A<L*B ∧ L*B≤A+2 ∧ S A B L)
    (primitive : ∀ a b l : ℕ, a.Coprime b → 2≤b → a<l*b → l*b≤a+2 →
      S a b l → ∃ A L, L<l ∧ A.Coprime b ∧ A<L*b ∧ L*b≤A+2 ∧ S A b L) :
    ¬ S 15 6 3 := by
  have empty (l : ℕ) : ∀ a b : ℕ,
      a.Coprime b → 2≤b → a<l*b → l*b≤a+2 → ¬S a b l := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro a b cp b2 lo hi hS
      obtain ⟨A,L,dec,cp',lo',hi',hs⟩ := primitive _ _ _ cp b2 lo hi hS
      exact ih L dec A b cp' b2 lo' hi' hs
  have initial (l : ℕ) : ∀ a : ℕ, a+3=6*l → ¬S a 6 l := by
    induction l using Nat.strong_induction_on with
    | ind l ih =>
      intro a eqn hS
      rcases first a l eqn hS with ⟨A,L,dec,eq',hs⟩ | ⟨A,B,L,cp,b2,lo,hi,hs⟩
      · exact ih L dec A eq' hs
      · exact empty L A B cp b2 lo hi hs
  exact initial 3 15 rfl

/-- When the zero root is ramified too, the sole imprimitive child is
(3,3,2), reached with ramification index exactly three. -/
theorem ramified_children {a l r u B B' : ℕ}
    (he : (r=1 ∧ l*r=u+1 ∧ a*r=6*u+3) ∨ (r=3 ∧ l*r=u+2 ∧ a*r=6*u+3))
    (hheight : B'<6) (hpositive : a*r-6*u < (l*r-u)*B') (hwidth : r∣6-B)
    (hroot : B'=B ∨ B'≤(6-B)/r) :
    let A' := a*r-6*u
    let L' := l*r-u
    (A'.Coprime B' ∧ 2≤B' ∧ A'<L'*B' ∧ L'*B'≤A'+2) ∨
      (r=3 ∧ B'=B ∧ A'=3 ∧ B'=3 ∧ L'=2) := by
  dsimp only
  rcases he with ⟨rfl,hg,ha⟩ | ⟨rfl,hg,ha⟩
  · have g : l*1-u=1 := by omega
    have d : a*1-6*u=3 := by omega
    rw [g,d] at hpositive ⊢
    have bs : B'=4 ∨ B'=5 := by omega
    rcases bs with rfl | rfl <;> exact Or.inl (by decide)
  · have g : l*3-u=2 := by omega
    have d : a*3-6*u=3 := by omega
    rw [g,d] at hpositive ⊢
    rcases hroot with hl | hm
    · have eb : B'=3 := by omega
      exact Or.inr ⟨rfl,hl,rfl,eb,rfl⟩
    · have cap : B'≤2 := hm.trans (Nat.div_le_div_right (Nat.sub_le 6 B))
      have eb : B'=2 := by omega
      subst B'
      exact Or.inl (by decide)

/-- For a zero-root substitution, a transformed numerator monomial
has e+N = 3i+s·j. Thus its two endpoints satisfy this congruence,
independently of the common exponent N removed in the chart. -/
theorem zero_chart_lattice {s N x T B i j : ℕ}
    (hi : N=3*i+s*T) (hj : x+N=3*j+s*B) :
    x+s*T ≡ s*B [MOD 3] := by
  simp only [Nat.ModEq]
  omega

/-- After the exceptional zero-root ramification, the exponent congruences
for both polynomials exclude the final candidate (r,u)=(3,2).  Here x is
the first-coordinate increment per m (or per n) between the endpoints. -/
theorem special_no_multiroot {m n r u e B x s : ℕ}
    (hcop : m.Coprime n) (hu : 0<u) (hq : u<r) (he : 1<e) (hB : B<3)
    (hwidth : r∣3-B) (hx : r*x=u*(3-B)) (hchar : r∣e-1)
    (hdeg : (e:ℚ)*(3*r-3*u)=3*(2*r-u)) (hres : B=1 → e≠3)
    (hgridP : m*x+s*(3*m) ≡ s*(B*m) [MOD 3])
    (hgridQ : n*x+s*(3*n) ≡ s*(B*n) [MOD 3]) : False := by
  have hr3 : r≤3 := (Nat.le_of_dvd (by omega) hwidth).trans (Nat.sub_le ..)
  let d := r-u
  have hd : 0<d := by dsimp [d]; omega
  have de : d*(e-1)=r := by
    have er : ((d:ℕ):ℚ)*((e-1:ℕ):ℚ)=r := by
      simp only [d,Nat.cast_sub hq.le,Nat.cast_sub (by omega : 1≤e),Nat.cast_one]
      linear_combination hdeg/3
    exact_mod_cast er
  obtain ⟨v,hv⟩ := hchar
  have eqv : d*v=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<r)
    rw [Nat.mul_one]
    calc
      r*(d*v)=d*(r*v) := by ring
      _=r := hv ▸ de
  have d1 := Nat.dvd_one.mp (show d∣1 from ⟨v,eqv.symm⟩)
  have e1 : e-1=r := by simpa [d1] using de
  have d1' : r-u=1 := d1
  have rr : r=3 := by
    by_contra nr
    have r2 : r=2 := by omega
    rw [r2] at hwidth e1
    omega
  have uu : u=2 := by omega
  rw [rr,uu] at hx
  rw [rr] at hwidth
  have b0 : B=0 := by omega
  subst B
  have x2 : x=2 := by omega
  subst x
  have factor (z : ℕ) (hz : z*2+s*(3*z) ≡ s*(0*z) [MOD 3]) : 3∣z := by
    have hs : s*(3*z)=3*(s*z) := by ring
    have dz : 3∣z*2 := by
      apply Nat.modEq_zero_iff_dvd.mp
      simpa [hs,Nat.ModEq,Nat.add_mod] using hz
    exact (Nat.prime_three.dvd_mul.mp dz).resolve_right (by decide)
  have h := Nat.dvd_gcd (factor m hgridP) (factor n hgridQ)
  rw [hcop.gcd_eq_one] at h
  omega

/-- Ensure the residue lemma's strict exponent bound by using the
larger of m,n (at least three). Normalization of both endpoints gives
the denominator bound v≤b. -/
theorem primitive_pole_gt_gap {a b l r u m D K : ℕ}
    (hb : 2≤b) (hm : 3 ≤ m) (hr : r≤b) (hΔ : l*b≤a+2)
    (hD : 0<D) (ed : a*r=u*b+D) (ek : l*r=u+K) : K < m*D := by
  have gapBound : b*K≤D+2*r := by nlinarith [Nat.mul_le_mul_right r hΔ,congrArg (·*b) ek]
  by_contra! hn
  have large : 3*D≤K := (Nat.mul_le_mul_right D hm).trans hn
  have din : b≤b*D := by simpa using Nat.mul_le_mul_left b hD
  nlinarith [Nat.mul_le_mul_left b large,Nat.mul_le_mul_right D hb]

/-- Direct version for the zero endpoint of a face, in the exact
normalization of the coefficient-residue ODE. -/
theorem no_equal_order_zero {P G : k[X]} {D K M : ℕ} {c : k} (hp : P≠0)
    (hM : 0<M) (hK : 0<K) (hc : c≠0) (hord : P.rootMultiplicity 0=M)
    (hD : D=K*M)
    (eqn : C (D:k)*P*G.derivative-C (K:k)*P.derivative*G=C c*P) : False := by
  obtain ⟨H,hpH,hn⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  have hH : H.eval 0 ≠ 0 := by
    intro hroot
    apply hn
    exact dvd_iff_isRoot.mpr hroot
  have kn : (K:k) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  apply no_resonance hM P H G (c/(K:k)) (div_ne_zero hc kn)
    (by simpa [hord] using hpH) hH
  apply mul_left_cancel₀ (C_ne_zero.mpr kn : (C (K:k) : k[X])≠0)
  have ck : (C (K:k) : k[X])*C (c/(K:k))=C c := by
    rw [←map_mul,mul_comm,div_mul_cancel₀ c kn]
  rw [hD,Nat.cast_mul,map_mul] at eqn
  linear_combination eqn - P*ck

end CornerEuler

namespace CornerChartGrid
open MvPolynomial
variable {k : Type*} [Field k]

/-- Recovers an actual preimage exponent of a monomial in the zero-root
ramified chart, so the lattice congruence persists under cancellation. -/
theorem shrink_support (v u off : ℕ) (P : MvPolynomial (Fin 2) k)
    (bound : ∀ i ∈ P.support, off≤v*i 0+u*i 1)
    (e : Fin 2 →₀ ℕ)
    (he : e ∈ (∑ i ∈ P.support, C (P.coeff i) *
      X 0^(v*i 0+u*i 1-off)*X 1^(i 1) : MvPolynomial (Fin 2) k).support) :
    ∃ i ∈ P.support, e 0+off=v*i 0+u*i 1 ∧ e 1=i 1 := by
  classical
  have nz := mem_support_iff.mp he
  rw [coeff_sum] at nz
  obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  let a := v*i 0+u*i 1-off
  let f : Fin 2 →₀ ℕ := Finsupp.single 0 a+Finsupp.single 1 (i 1)
  have f0 : f 0=a := by simp [f,Finsupp.single_apply]
  have f1 : f 1=i 1 := by simp [f,Finsupp.single_apply]
  have eq : (monomial f (P.coeff i) : MvPolynomial (Fin 2) k)=C (P.coeff i)*X 0^a*X 1^(i 1) := by
    rw [monomial_fin_two,f0,f1]
  change (C (P.coeff i)*X 0^a*X 1^(i 1) : MvPolynomial (Fin 2) k).coeff e ≠ 0 at hn
  rw [←eq,coeff_monomial] at hn
  have ef : f=e := by by_contra h; simp [h] at hn
  subst e
  exact ⟨i,hi,by rw [f0]; exact Nat.sub_add_cancel (bound i hi),f1⟩
end CornerChartGrid

namespace CornerFrozenStart
open MvPolynomial CornerEulerBridge Corner1025Chart
variable {k : Type*} [Field k] [CharZero k]

theorem common_cover [IsAlgClosed k] (P Q : MvPolynomial (Fin 2) k)
    (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : Corner1025Face.edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (Corner1025Chart.J P Q)) :
    ∃ (s a b : k), s ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧
      base (cover (15*m) P) = Polynomial.X^m *
        (Polynomial.C a*(Polynomial.X^4-Polynomial.C s)^(6*m)) ∧
      base (cover (15*n) Q) = Polynomial.X^n *
        (Polynomial.C b*(Polynomial.X^4-Polynomial.C s)^(6*n)) := by
  obtain ⟨s,a,hs,ha,cp,vp⟩ := CornerFrozenBase.frozen_pure_base P Q m n hm hn hp hq hj
  have swap : Corner1025Chart.J Q P = -Corner1025Chart.J P Q := by
    unfold Corner1025Chart.J; ring
  obtain ⟨t,b,_,hb,cq,vq⟩ :=
    CornerFrozenBase.frozen_pure_base Q P n m hn hm hq hp (swap ▸ hj.neg)
  obtain ⟨H,a',b',_,_,ha',hb',ep,eq⟩ := Corner1025Face.frozen_sextic P Q m n hm hn cop hp hq hj
  have calcBase (R : MvPolynomial (Fin 2) k) (t : ℕ) (u : k)
      (edge : Corner1025Face.edge R ![4,-1] (15*(t:ℤ)) (4*t,t) (10*t,25*t))
      (face : weightedHomogeneousComponent ![(4:ℤ),-1] (15*(t:ℤ)) R =
        C u*(((X 0)^4*X 1)*Polynomial.aeval (X 0*(X 1)^4) H)^t) :
      base (chart (15*t) R) = Polynomial.X^(4*t)*(Polynomial.C u*H^t) := by
    apply (CornerFrozenBase.bases R t _ edge _).1
    rw [face]
    simp only [map_mul,map_pow,Polynomial.aeval_C,← C_eq_algebraMap,mul_pow]
    ring
  have pEq := (calcBase P m a' hp ep).symm.trans cp
  have qEq := (calcBase Q n b' hq eq).symm.trans cq
  have vanish : H.eval s = 0 := by
    have hh := congrArg (Polynomial.eval s) pEq
    simpa [hs,ha',show m ≠ 0 by omega,show 6*m ≠ 0 by omega] using hh
  have same : s=t := by
    have hh := congrArg (Polynomial.eval s) qEq
    have : s-t=0 := by simpa [vanish,hs,hb,show n≠0 by omega] using hh.symm
    exact sub_eq_zero.mp this
  exact ⟨s,a,b,hs,ha,hb,vp,same ▸ vq⟩

noncomputable def shift (ell : k) (P : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  bind₁ ![X 0,X 1+C ell] P

theorem base_shift (ell : k) (P : MvPolynomial (Fin 2) k) :
    base (shift ell P) = (base P).comp (Polynomial.X+Polynomial.C ell) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [shift,base]
  | add p q hp hq =>
    simpa only [shift,base,map_add,Polynomial.add_comp] using congrArg₂ (·+·) hp hq
  | mul_X p i hp =>
    simp only [base,shift,map_mul,Polynomial.mul_comp] at hp ⊢
    rw [hp]
    congr 1
    fin_cases i <;> simp

theorem base_coeff (P : MvPolynomial (Fin 2) k) (j : ℕ) :
    (base P).coeff j = P.coeff (Finsupp.single (1 : Fin 2) j) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa [base] using congrArg₂ (·+·) hp hq
  | monomial e a =>
    rw [coeff_monomial,monomial_fin_two]
    simp only [base,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    by_cases h : e 0 = 0
    · have eq : e = Finsupp.single (1:Fin 2) (e 1) := by ext i; fin_cases i <;> simp [h]
      rw [h,pow_zero,mul_one,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
      by_cases hj : e 1 = j
      · have he : e = Finsupp.single 1 j := eq.trans (congrArg (Finsupp.single 1) hj)
        simp [he]
      · have he : e ≠ Finsupp.single 1 j := fun h =>
          hj (by simpa using DFunLike.congr_fun h (1 : Fin 2))
        simp [Ne.symm hj,he]
    · have ne : e ≠ Finsupp.single 1 j := by
        intro hh; have := DFunLike.congr_fun hh (0 : Fin 2); simp [h] at this
      simp [zero_pow h,ne,Ne.symm ne]

theorem shift_axis_of_multiplicity (A : MvPolynomial (Fin 2) k) (ell : k) (M : ℕ)
    (hp : base A ≠ 0) (hM : (base A).rootMultiplicity ell = M) :
    (shift ell A).coeff (Finsupp.single 1 M) ≠ 0 ∧
      ∀ j < M, (shift ell A).coeff (Finsupp.single 1 j) = 0 := by
  obtain ⟨q,fac,rem⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (base A) hp ell
  rw [hM] at fac
  have limit : q.eval ell ≠ 0 :=
    fun ez => rem (Polynomial.dvd_iff_isRoot.mpr (show q.IsRoot ell from ez))
  let T := q.comp (Polynomial.X + Polynomial.C ell)
  have nz : T.coeff 0 ≠ 0 := by
    simpa [T,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp] using limit
  have eq : base (shift ell A) = Polynomial.X^M*T := by
    rw [base_shift,fac,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.sub_comp,
      Polynomial.X_comp,Polynomial.C_comp,add_sub_cancel_right]
  constructor
  · rw [← base_coeff,eq,Polynomial.coeff_X_pow_mul']
    simpa using nz
  · intro j hj
    rw [← base_coeff,eq,Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.mpr hj]

theorem shift_order (P : MvPolynomial (Fin 2) k) (m : ℕ) (s a ell : k)
    (ha : a ≠ 0) (hs : s ≠ 0) (hpow : ell^4=s)
    (form : base P = Polynomial.X^m*(Polynomial.C a*(Polynomial.X^4-Polynomial.C s)^(6*m))) :
    let U := shift ell P
    (base U).rootMultiplicity 0 = 6*m ∧
      U.coeff (Finsupp.single 1 (6*m)) ≠ 0 ∧
      ∀ j < 6*m, U.coeff (Finsupp.single 1 j) = 0 := by
  intro U
  have lne : ell ≠ 0 := by rintro rfl; simp at hpow; exact hs hpow.symm
  let Z : Polynomial k := Polynomial.X
  let L : Polynomial k := Polynomial.C ell
  let E := Z^3+4*L*Z^2+6*L^2*Z+4*L^3
  let T := (Z+L)^m*(Polynomial.C a*E^(6*m))
  have bin : (Z+L)^4-Polynomial.C s = Z*E := by
    rw [← hpow,map_pow]; dsimp [L,E]; ring
  have expansion : base U = T*Polynomial.X^(6*m) := by
    dsimp only [U]; rw [base_shift,form]
    simp only [Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.C_comp,Polynomial.X_comp,
      Polynomial.sub_comp]
    change (Z+L)^m * (Polynomial.C a*((Z+L)^4-Polynomial.C s)^(6*m)) = _
    rw [bin,mul_pow]; dsimp [T,Z]; ring
  have nz : T.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [T,E,Z,L,ha,lne]
  have nt : T ≠ 0 := by rintro ee; simp [ee] at nz
  have rt : T.rootMultiplicity 0 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot,← Polynomial.coeff_zero_eq_eval_zero] using nz)
  constructor
  · rw [expansion]
    simpa [rt] using (Polynomial.rootMultiplicity_mul_X_sub_C_pow (a:=0) (n:=6*m) nt)
  constructor
  · rw [← base_coeff,expansion,Polynomial.coeff_mul_X_pow']
    simpa using nz
  · intro j hj
    rw [← base_coeff,expansion,Polynomial.coeff_mul_X_pow']
    simp [Nat.not_le.mpr hj]

theorem start_cover [IsAlgClosed k] (P Q : MvPolynomial (Fin 2) k)
    (m n : ℕ) (hm : 1 < m) (hn : 1 < n) (cop : m.Coprime n)
    (hp : Corner1025Face.edge P ![4,-1] (15*(m:ℤ)) (4*m,m) (10*m,25*m))
    (hq : Corner1025Face.edge Q ![4,-1] (15*(n:ℤ)) (4*n,n) (10*n,25*n))
    (hj : IsUnit (Corner1025Chart.J P Q)) :
    ∃ (ell : k), ell ≠ 0 ∧
      let U := shift ell (cover (15*m) P)
      let V := shift ell (cover (15*n) Q)
      ((base U).rootMultiplicity 0 = 6*m ∧ U.coeff (Finsupp.single 1 (6*m)) ≠ 0 ∧
        ∀ j < 6*m, U.coeff (Finsupp.single 1 j) = 0) ∧
      ((base V).rootMultiplicity 0 = 6*n ∧ V.coeff (Finsupp.single 1 (6*n)) ≠ 0 ∧
        ∀ j < 6*n, V.coeff (Finsupp.single 1 j) = 0) := by
  obtain ⟨s,a,b,hs,ha,hb,p,q⟩ := common_cover P Q m n hm hn cop hp hq hj
  obtain ⟨ell,hpow⟩ := IsAlgClosed.exists_pow_nat_eq s (by decide : 0 < 4)
  refine ⟨ell,fun ez => hs (hpow ▸ by simp [ez]),shift_order _ m s a ell ha hs hpow p,
    shift_order _ n s b ell hb hs hpow q⟩

end CornerFrozenStart

namespace CornerContactRoot
open Polynomial
variable {k : Type*} [Field k] [IsAlgClosed k]

theorem of_nonmonomial_face {p q H : Polynomial k} {m n v : ℕ} {a b : k}
    (hH : H ≠ 0) (hp : p = C a * H^m) (hq : q = C b * H^n)
    (contact : (∀ c d, p ≠ C c*X^d) ∨ (∀ c d, q ≠ C c*X^d))
    (cyclic : ∀ j ∈ H.support, j ≡ H.natDegree [MOD v]) :
    H.rootMultiplicity 0 < H.natDegree ∧
    v ∣ H.natDegree-H.rootMultiplicity 0 ∧
    ∃ x : k, x ≠ 0 ∧ H.IsRoot x := by
  classical
  have nonmon (c : k) (d : ℕ) : H ≠ C c * X^d := by
    intro h
    have expand (a : k) (i : ℕ) :
        C a*H^i = C (a*c^i)*X^(d*i) := by
      rw [h,mul_pow,map_mul,map_pow,pow_mul,mul_assoc]
    rcases contact with f | f
    · exact f _ _ (hp.trans (expand a m))
    · exact f _ _ (hq.trans (expand b n))
  have lt : H.natTrailingDegree < H.natDegree := by
    by_contra! no
    apply nonmon H.leadingCoeff H.natDegree
    ext i
    rw [coeff_C_mul_X_pow]
    split_ifs with eq
    · subst i; rfl
    · by_contra nz
      have u := le_natDegree_of_ne_zero nz
      have l := natTrailingDegree_le_of_ne_zero nz
      omega
  have div := (Nat.modEq_iff_dvd' lt.le).mp
    (cyclic H.natTrailingDegree (natTrailingDegree_mem_support_of_ne_zero hH))
  rw [rootMultiplicity_eq_natTrailingDegree']
  refine ⟨lt,div,?_⟩
  by_contra! none
  have e : H.roots=Multiset.replicate H.roots.card 0 :=
    Multiset.eq_replicate_card.mpr fun x hx => by
      by_contra nz
      exact none x nz ((mem_roots hH).mp hx)
  apply nonmon H.leadingCoeff H.roots.card
  calc
    H = C H.leadingCoeff * (H.roots.map (X - C ·)).prod := (IsAlgClosed.splits H).eq_prod_roots
    _ = _ := by conv_lhs => rw [e]; simp

end CornerContactRoot
