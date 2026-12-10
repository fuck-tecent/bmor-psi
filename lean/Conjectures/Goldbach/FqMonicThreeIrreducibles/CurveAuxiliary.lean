import Conjectures.Goldbach.FqMonicThreeIrreducibles.PlaneBezoutKernel
import Conjectures.Goldbach.FqMonicThreeIrreducibles.PlaneImplicitBranch
import Mathlib.LinearAlgebra.Dimension.Constructions
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HasseFrobeniusJets
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

noncomputable def planeEval (F : Polynomial (Polynomial k)) (x y : k) : k :=
  (F.map (evalRingHom x)).eval y

noncomputable def planeFibre [Fintype k] (F : Polynomial (Polynomial k)) (x : k) : Finset k := by
  classical
  exact Finset.univ.filter (fun y => planeEval F x y = 0)

noncomputable def singularFibre [Fintype k] (F : Polynomial (Polynomial k)) (x : k) : Finset k := by
  classical
  exact (planeFibre F x).filter (fun y => planeEval F.derivative x y = 0)

noncomputable def simpleFibre [Fintype k] (F : Polynomial (Polynomial k)) (x : k) : Finset k := by
  classical
  exact (planeFibre F x).filter (fun y => planeEval F.derivative x y ≠ 0)

theorem fibreCardLe [Fintype k] (F : Polynomial (Polynomial k)) (hm : F.Monic) (x : k) :
    (planeFibre F x).card ≤ F.natDegree := by
  classical
  apply le_trans (b := (F.map (evalRingHom x)).natDegree)
  · apply card_le_degree_of_subset_roots
    intro y hy
    exact (mem_roots (hm.map _).ne_zero).mpr (Finset.mem_filter.mp hy).2
  · exact natDegree_map_le

theorem commonRootResultantEval (F H : Polynomial (Polynomial k)) (dpos : F.natDegree ≠ 0)
    (x y : k) (hf : planeEval F x y = 0) (hh : planeEval H x y = 0) :
    (F.resultant H).eval x = 0 := by
  obtain ⟨A, B, _, _, he⟩ := exists_mul_add_mul_eq_C_resultant F H le_rfl le_rfl (Or.inl dpos)
  have e := congrArg (fun t => planeEval t x y) he
  change (F.map (evalRingHom x)).eval y = 0 at hf
  change (H.map (evalRingHom x)).eval y = 0 at hh
  simpa only [planeEval, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, hf, hh,
    zero_mul, zero_add, map_C, eval_C, coe_evalRingHom] using e.symm

theorem derivativePlaneDegree (F : Polynomial (Polynomial k))
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (j : ℕ) (hn : F.derivative.coeff j ≠ 0) :
    (F.derivative.coeff j).natDegree + j ≤ F.natDegree - 1 := by
  rw [coeff_derivative] at hn ⊢
  have h := hF (j+1) (fun e => hn (by rw [e, zero_mul]))
  have hc : ((j : Polynomial k) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ, natDegree_natCast]
  have hp := natDegree_mul_le (p := F.coeff (j+1)) (q := (j : Polynomial k) + 1)
  rw [hc, add_zero] at hp
  omega

theorem singularFibreCount [Fintype k] (F : Polynomial (Polynomial k)) (hm : F.Monic)
    (hi : Irreducible F) (hd : F.derivative ≠ 0)
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree) :
    (∑ x : k, (singularFibre F x).card) ≤ (F.natDegree * (F.natDegree-1)) * F.natDegree := by
  classical
  have hdpos : F.natDegree ≠ 0 := by
    intro e
    obtain ⟨v, hv⟩ := natDegree_eq_zero.mp e
    rw [← hv, derivative_C] at hd
    exact hd rfl
  have hnot : ¬ F ∣ F.derivative := by
    intro h
    exact (natDegree_derivative_lt hdpos).not_ge (natDegree_le_of_dvd h hd)
  let R := F.resultant F.derivative
  have hR : R ≠ 0 := resultantNonzeroOfMonicIrreducible F F.derivative hm hi hnot
  have hdeg : R.natDegree ≤ F.natDegree * (F.natDegree - 1) :=
    planeResultantDegree F F.derivative _ hF (derivativePlaneDegree F hF)
  let T : Finset k := Finset.univ.filter (fun x => R.eval x = 0)
  have hT : T.card ≤ R.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    exact (mem_roots hR).mpr (Finset.mem_filter.mp hx).2
  have hz (x : k) (hx : x ∉ T) : (singularFibre F x).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hf, hy'⟩ := Finset.mem_filter.mp hy
    have hey := (Finset.mem_filter.mp hf).2
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x,
      commonRootResultantEval F F.derivative hdpos x y hey hy'⟩)
  calc
    _ = ∑ x ∈ T, (singularFibre F x).card :=
      (Finset.sum_subset (Finset.subset_univ T) (fun x _ hx => hz x hx)).symm
    _ ≤ ∑ _x ∈ T, F.natDegree := Finset.sum_le_sum (fun x _ =>
      (Finset.card_le_card (Finset.filter_subset _ (planeFibre F x))).trans (fibreCardLe F hm x))
    _ = T.card * F.natDegree := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hT.trans hdeg)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem singleBranchOrderBound {k : Type*} [Field k] [Fintype k]
    (F H : Polynomial (Polynomial k)) (hm : F.Monic) (hi : Irreducible F)
    (hHn : H ≠ 0) (hHd : H.natDegree < F.natDegree) (t : ℕ)
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (hH : ∀ j, H.coeff j ≠ 0 → (H.coeff j).natDegree + j ≤ t)
    (x : k) (y : PowerSeries k) (he : (F.map (branchTranslate x)).eval y = 0) :
    ((H.map (branchTranslate x)).eval y).order ≤ (↑(F.natDegree * t) : ℕ∞) := by
  classical
  let S : k → Finset Unit := fun z => if z = x then {()} else ∅
  have root (z : k) (i : Unit) (hi' : i ∈ S z) : (F.map (branchTranslate z)).eval y = 0 := by
    by_cases hz : z = x
    · simpa only [hz] using he
    · simp [S, hz] at hi'
  have h := planeBezoutOnBranches F H hm hi (not_dvd_of_natDegree_lt hHn hHd) t hF hH
    S (fun _ _ => y) (fun _ _ _ _ _ _ => Subsingleton.elim _ _) root
  have hs : (∑ z : k, ∑ _i ∈ S z, ((H.map (branchTranslate z)).eval y).order) =
      ((H.map (branchTranslate x)).eval y).order := by
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x) (fun z _ hzx => by simp [S, hzx])]
    simp [S]
  rwa [hs] at h

theorem distinctJetRepresentatives {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (L : V →ₗ[k] PowerSeries k) (t : ℕ)
    (hb : ∀ v, v ≠ 0 → (L v).order ≤ (t : ℕ∞)) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (t+1) ∧ Module.finrank k V ≤ I.card ∧
      ∃ f : ℕ → V, ∀ i ∈ I, (L (f i)).order = (i : ℕ∞) := by
  classical
  let I : Finset ℕ := (Finset.range (t+1)).filter (fun i : ℕ => ∃ v, (L v).order = (i : ℕ∞))
  let L' : V →ₗ[k] (I → k) := LinearMap.pi (fun i => (PowerSeries.coeff i.val).comp L)
  have hinj : Function.Injective L' := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra hn
    have ht := hb v hn
    have hn' : L v ≠ 0 := by
      intro hz
      simp [hz] at ht
    let j := (L v).order.toNat
    have he : (L v).order = (j : ℕ∞) := (PowerSeries.coe_toNat_order hn').symm
    have hj : j ≤ t := ENat.natCast_le_natCast.mp (he ▸ ht)
    have hm : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), v, he⟩
    have hvj := congrFun hv ⟨j, hm⟩
    exact (PowerSeries.order_eq_nat.mp he).1 hvj
  have hdim : Module.finrank k V ≤ I.card := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
      (LinearMap.finrank_le_finrank_of_injective hinj)
  have hex (i : ℕ) (hi : i ∈ I) : ∃ v, (L v).order = (i : ℕ∞) := (Finset.mem_filter.mp hi).2
  refine ⟨I, Finset.filter_subset _ _, hdim, fun i => if hi : i ∈ I then
    (hex i hi).choose else 0, ?_⟩
  intro i hi
  simpa only [dite_eq_left hi] using (hex i hi).choose_spec

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k]

theorem allSimpleBranches (F : Polynomial (Polynomial k)) (hm : F.Monic) :
    ∃ Y : k → k → PowerSeries k, ∀ x, ∀ y ∈ simpleFibre F x,
      PowerSeries.constantCoeff (Y x y) = y ∧ (F.map (branchTranslate x)).eval (Y x y) = 0 := by
  classical
  have ex (x y : k) (hm' : y ∈ simpleFibre F x) :
      ∃ U : PowerSeries k, PowerSeries.constantCoeff U = y ∧ (F.map (branchTranslate x)).eval U = 0 :=
    simpleFormalBranch F hm x y (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2
      (Finset.mem_filter.mp hm').2
  refine ⟨fun x y => if h : y ∈ simpleFibre F x then (ex x y h).choose else 0, ?_⟩
  intro x y hy
  simpa only [dite_eq_left hy] using (ex x y hy).choose_spec

theorem planeCountFromAuxiliary (F H : Polynomial (Polynomial k)) (hm : F.Monic)
    (hi : Irreducible F) (hd : F.derivative ≠ 0) (hn : ¬ F ∣ H) (t J : ℕ)
    (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + j ≤ F.natDegree)
    (hH : ∀ j, H.coeff j ≠ 0 → (H.coeff j).natDegree + j ≤ t)
    (hjet : ∀ x, ∀ y ∈ simpleFibre F x, ∀ U : PowerSeries k,
      PowerSeries.constantCoeff U = y → (F.map (branchTranslate x)).eval U = 0 →
      ∀ r < J, PowerSeries.coeff r ((H.map (branchTranslate x)).eval U) = 0) :
    J * (∑ x : k, (planeFibre F x).card) ≤
      F.natDegree * t + J * (F.natDegree * (F.natDegree - 1) * F.natDegree) := by
  classical
  obtain ⟨Y, hy⟩ := allSimpleBranches F hm
  have hinj (x : k) : Set.InjOn (fun i => PowerSeries.constantCoeff (Y x i))
      (simpleFibre F x : Set k) := fun i hi j hj h => by
    simpa only [(hy x i hi).1, (hy x j hj).1] using h
  have hBez := planeBezoutOnBranches F H hm hi hn t hF hH (simpleFibre F) Y hinj
    (fun x y h => (hy x y h).2)
  have hpoint (x y : k) (h : y ∈ simpleFibre F x) :
      (J : ℕ∞) ≤ ((H.map (branchTranslate x)).eval (Y x y)).order :=
    PowerSeries.nat_le_order _ _ (hjet x y h (Y x y) (hy x y h).1 (hy x y h).2)
  have hsum : (J : ℕ∞) * (↑(∑ x : k, (simpleFibre F x).card) : ℕ∞) ≤ (↑(F.natDegree * t) : ℕ∞) := by
    calc
      _ = ∑ x : k, ∑ _y ∈ simpleFibre F x, (J : ℕ∞) := by
        push_cast
        simp [Finset.mul_sum, mul_comm]
      _ ≤ _ := (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y hy' => hpoint x y hy'))).trans hBez
  have hs : J * (∑ x : k, (simpleFibre F x).card) ≤ F.natDegree * t :=
    ENat.natCast_le_natCast.mp (by simpa only [Nat.cast_mul] using hsum)
  have hsplit (x : k) : (planeFibre F x).card =
      (simpleFibre F x).card + (singularFibre F x).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (fun b => planeEval F.derivative x b = 0)).symm
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Nat.mul_add]
  exact Nat.add_le_add hs (Nat.mul_le_mul_left _ (singularFibreCount F hm hi hd hF))

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

noncomputable def rowPolynomial {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) : Polynomial R :=
  ∑ j, monomial j.val (v j)

theorem rowPolynomialCoeff {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) (j : ℕ) :
    (rowPolynomial v).coeff j = if hj : j < n then v ⟨j,hj⟩ else 0 := by
  classical
  rw [rowPolynomial, finsetSum_coeff]
  by_cases hj : j < n
  · rw [dite_eq_left hj, Finset.sum_eq_single_of_mem (⟨j,hj⟩ : Fin n) (Finset.mem_univ _)]
    · exact coeff_monomial_same _ _
    · intro z _ hz
      exact coeff_monomial_of_ne _ (fun e => hz (Fin.ext e.symm))
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro z _
    exact coeff_monomial_of_ne _ (fun e => hj (e ▸ z.isLt))

theorem rowPolynomialDegree {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) :
    (rowPolynomial v).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rowPolynomialCoeff, dite_eq_right (by omega)]

noncomputable def rectPolynomial {k : Type*} [Field k] {d A : ℕ} (v : Fin d × Fin A → k) :
    Polynomial (Polynomial k) :=
  rowPolynomial fun j => rowPolynomial fun i => v (j,i)

theorem rectPolynomialNonzero {k : Type*} [Field k] {d A : ℕ}
    (v : Fin d × Fin A → k) (hn : v ≠ 0) : rectPolynomial v ≠ 0 := by
  intro h
  apply hn
  funext z
  obtain ⟨j,i⟩ := z
  have hz := congrArg (fun P : Polynomial (Polynomial k) => (P.coeff j.val).coeff i.val) h
  simpa [rectPolynomial, rowPolynomialCoeff, j.isLt, i.isLt] using hz

theorem rectPolynomialTotal {k : Type*} [Field k] {d A : ℕ} (v : Fin d × Fin A → k)
    (j : ℕ) (hn : (rectPolynomial v).coeff j ≠ 0) :
    ((rectPolynomial v).coeff j).natDegree + j ≤ A + d := by
  have hj : j < d := by
    by_contra h
    simp [rectPolynomial, rowPolynomialCoeff, h] at hn
  rw [rectPolynomial, rowPolynomialCoeff, dite_eq_left hj]
  have h := rowPolynomialDegree (fun i : Fin A => v (⟨j,hj⟩,i))
  omega

noncomputable def rectangleJet {k : Type*} [Field k] (d A : ℕ) (x : k) (y : PowerSeries k) :
    (Fin d × Fin A → k) →ₗ[k] PowerSeries k where
  toFun v := ∑ j : Fin d, ∑ i : Fin A, v (j,i) • ((branchTranslate x X)^i.val * y^j.val)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem rectangleJetEq {k : Type*} [Field k] {d A : ℕ} (x : k) (y : PowerSeries k)
    (v : Fin d × Fin A → k) :
    (rectPolynomial v |>.map (branchTranslate x)).eval y = rectangleJet d A x y v := by
  classical
  have hC (c : k) : branchTranslate x (C c) = PowerSeries.C c := by
    change ((taylor x (C c) : Polynomial k) : PowerSeries k) = _
    rw [taylor_C, coe_C]
  rw [rectPolynomial, rowPolynomial, Polynomial.map_sum, eval_finsetSum]
  change _ = ∑ j : Fin d, ∑ i : Fin A, v (j,i) • ((branchTranslate x X)^i.val * y^j.val)
  apply Finset.sum_congr rfl
  intro j _
  rw [map_monomial, eval_monomial, rowPolynomial, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hC, PowerSeries.smul_eq_C_mul, mul_assoc]

theorem rectangleBranchPivots {k : Type*} [Field k] [Fintype k]
    (F : Polynomial (Polynomial k)) (hm : F.Monic) (hi : Irreducible F)
    (hd : 0 < F.natDegree) (hF : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree+j ≤ F.natDegree)
    (A : ℕ) (x : k) (y : PowerSeries k) (he : (F.map (branchTranslate x)).eval y = 0) :
    ∃ I : Finset ℕ, I ⊆ Finset.range (F.natDegree * (A + F.natDegree) + 1) ∧
      F.natDegree * A ≤ I.card ∧ ∃ f : ℕ → (Fin F.natDegree × Fin A → k), ∀ i ∈ I,
      (((rectPolynomial (f i)).map (branchTranslate x)).eval y).order = (i : ℕ∞) := by
  have hb (v : Fin F.natDegree × Fin A → k) (hn : v ≠ 0) :
      (rectangleJet F.natDegree A x y v).order ≤ (↑(F.natDegree * (A+F.natDegree)) : ℕ∞) := by
    rw [← rectangleJetEq]
    apply singleBranchOrderBound F (rectPolynomial v) hm hi (rectPolynomialNonzero v hn) _ _ hF
      (rectPolynomialTotal v) x y he
    have h := rowPolynomialDegree (fun j : Fin F.natDegree => rowPolynomial (fun i : Fin A => v (j,i)))
    change (rectPolynomial v).natDegree ≤ F.natDegree-1 at h
    omega
  obtain ⟨I, hI, hdim, f, hf⟩ := distinctJetRepresentatives _ _ hb
  refine ⟨I,hI,?_,f,fun i h => ?_⟩
  · simpa using hdim
  · rw [rectangleJetEq]
    exact hf i h

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

def planeBudget (P : Polynomial (Polynomial k)) (t : ℕ) : Prop :=
  ∀ j, P.coeff j ≠ 0 → (P.coeff j).natDegree + j ≤ t

theorem planeBudgetMono {P : Polynomial (Polynomial k)} {a b : ℕ}
    (h : planeBudget P a) (hab : a ≤ b) : planeBudget P b := fun j hj => (h j hj).trans hab

theorem planeBudgetSub {P Q : Polynomial (Polynomial k)} {t : ℕ}
    (hp : planeBudget P t) (hq : planeBudget Q t) : planeBudget (P - Q) t := by
  intro j hn
  rw [coeff_sub] at hn ⊢
  by_cases ha : P.coeff j = 0
  · have hb : Q.coeff j ≠ 0 := fun he => hn (by rw [ha,he,sub_self])
    simpa only [ha, zero_sub, natDegree_neg] using hq j hb
  by_cases hb : Q.coeff j = 0
  · simpa only [hb, sub_zero] using hp j ha
  have h := natDegree_sub_le (P.coeff j) (Q.coeff j)
  have hp' := hp j ha
  have hq' := hq j hb
  omega

theorem planeBudgetMul {P Q : Polynomial (Polynomial k)} {a b : ℕ}
    (hp : planeBudget P a) (hq : planeBudget Q b) : planeBudget (P * Q) (a + b) := by
  classical
  intro j hn
  rw [coeff_mul] at hn ⊢
  have hterm (i r : ℕ) (he : i+r=j) (hz : P.coeff i * Q.coeff r ≠ 0) :
      (P.coeff i * Q.coeff r).natDegree + j ≤ a+b := by
    have ha := hp i (left_ne_zero_of_mul hz)
    have hb := hq r (right_ne_zero_of_mul hz)
    have hd := natDegree_mul_le (p := P.coeff i) (q := Q.coeff r)
    omega
  obtain ⟨⟨i,r⟩, hir, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hj := hterm i r (Finset.mem_antidiagonal.mp hir) ht
  have hall : (∑ z ∈ Finset.antidiagonal j, P.coeff z.1 * Q.coeff z.2).natDegree ≤ a+b-j := by
    apply natDegree_sum_le_of_forall_le
    intro z hz
    by_cases hzero : P.coeff z.1 * Q.coeff z.2 = 0
    · simp [hzero]
    · have h := hterm z.1 z.2 (Finset.mem_antidiagonal.mp hz) hzero
      omega
  omega

theorem planeBudgetMonomial (c : Polynomial k) (n : ℕ) :
    planeBudget (monomial n c) (n + c.natDegree) := by
  intro j h
  by_cases he : n = j
  · subst j
    rw [coeff_monomial_same, Nat.add_comm]
  · exact (h (coeff_monomial_of_ne _ (Ne.symm he))).elim

theorem planeBudgetRemainder (F : Polynomial (Polynomial k)) (hm : F.Monic)
    (hF : planeBudget F F.natDegree) (P : Polynomial (Polynomial k)) (t : ℕ)
    (hP : planeBudget P t) : planeBudget (P %ₘ F) t := by
  classical
  by_cases hz : P = 0
  · rw [hz, zero_modByMonic]
    intro _ h
    exact (h (coeff_zero _)).elim
  by_cases hdeg : P.degree < F.degree
  · simpa only [(modByMonic_eq_self_iff hm).mpr hdeg] using hP
  have hdeg' : F.degree ≤ P.degree := le_of_not_gt hdeg
  have hy : F.natDegree ≤ P.natDegree := by
    simpa only [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hz, Nat.cast_le] using hdeg'
  let n := P.natDegree - F.natDegree
  let U : Polynomial (Polynomial k) := C P.leadingCoeff * X^n
  let R := P - F * U
  have hlead := hP P.natDegree (by simpa only [coeff_natDegree] using (leadingCoeff_ne_zero.mpr hz))
  rw [coeff_natDegree] at hlead
  have hU : planeBudget U (n + P.leadingCoeff.natDegree) := by
    simpa only [U,C_mul_X_pow_eq_monomial] using planeBudgetMonomial P.leadingCoeff n
  have hprod := planeBudgetMul hF hU
  have ha : F.natDegree + (n + P.leadingCoeff.natDegree) ≤ t := by dsimp [n]; omega
  have hr : planeBudget R t := planeBudgetSub hP (planeBudgetMono hprod ha)
  have heq : P %ₘ F = R %ₘ F := by
    apply modByMonic_eq_of_dvd_sub hm
    exact ⟨U, by simp [R]⟩
  rw [heq]
  exact planeBudgetRemainder F hm hF R t hr
termination_by P.degree
decreasing_by exact div_wf_lemma ⟨hdeg', hz⟩ hm

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

theorem simultaneousJetKernel {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι]
    (F : Polynomial (Polynomial k)) (hm : F.Monic) (hd : 0 < F.natDegree)
    (hF : planeBudget F F.natDegree)
    (L : ι → V →ₗ[k] Polynomial (Polynomial k)) (t : ι → ℕ)
    (hdeg : ∀ r v, planeBudget (L r v) (t r))
    (hsize : (∑ r, F.natDegree * (t r+1)) < Module.finrank k V) :
    ∃ v : V, v ≠ 0 ∧ ∀ r, F ∣ L r v := by
  classical
  let I := Σ r : ι, Fin F.natDegree × Fin (t r+1)
  let M : Polynomial (Polynomial k) →ₗ[k] Polynomial (Polynomial k) :=
    (modByMonicHom F).restrictScalars k
  let Q (j i : ℕ) : Polynomial (Polynomial k) →ₗ[k] k :=
    (lcoeff k i).comp ((lcoeff (Polynomial k) j).restrictScalars k)
  let E : V →ₗ[k] (I → k) := LinearMap.pi fun z =>
    (Q z.2.1.val z.2.2.val).comp (M.comp (L z.1))
  have hcard : Fintype.card I = ∑ r, F.natDegree * (t r+1) := by simp [I]
  have hninj : ¬Function.Injective E := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hh
    exact (not_lt_of_ge hh) hsize
  have hex : ∃ v : V, v ≠ 0 ∧ E v = 0 := by
    by_contra! hn
    apply hninj
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    by_contra h
    exact hn v h hv
  obtain ⟨v, hv, hev⟩ := hex
  refine ⟨v,hv,fun r => (modByMonic_eq_zero_iff_dvd hm).mp ?_⟩
  let R := (L r v) %ₘ F
  have hr : planeBudget R (t r) := planeBudgetRemainder F hm hF _ _ (hdeg r v)
  have hdegR : R.natDegree < F.natDegree := natDegree_modByMonic_lt _ hm (fun e => by
    simp only [e, natDegree_one, lt_irrefl] at hd)
  change R = 0
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_zero]
  by_cases hj : j < F.natDegree
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [coeff_zero]
    by_cases hi : i < t r+1
    · exact congrFun hev (⟨r,⟨j,hj⟩,⟨i,hi⟩⟩ : I)
    · by_cases hzero : R.coeff j = 0
      · rw [hzero, coeff_zero]
      · have h := hr j hzero
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k]

theorem planeBudgetNeg {P : Polynomial (Polynomial k)} {t : ℕ}
    (h : planeBudget P t) : planeBudget (-P) t := by
  intro j hj
  rw [coeff_neg, neg_ne_zero] at hj
  simpa only [coeff_neg, natDegree_neg] using h j hj

theorem planeBudgetAdd {P Q : Polynomial (Polynomial k)} {t : ℕ}
    (hp : planeBudget P t) (hq : planeBudget Q t) : planeBudget (P+Q) t := by
  simpa only [sub_neg_eq_add] using planeBudgetSub hp (planeBudgetNeg hq)

theorem planeBudgetZero (t : ℕ) : planeBudget (0 : Polynomial (Polynomial k)) t := by
  intro j hn
  exact (hn (coeff_zero j)).elim

theorem planeBudgetSum {ι : Type*} (S : Finset ι) (P : ι → Polynomial (Polynomial k))
    (t : ℕ) (h : ∀ i ∈ S, planeBudget (P i) t) : planeBudget (∑ i ∈ S, P i) t := by
  classical
  induction S using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using planeBudgetZero (k := k) t
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact planeBudgetAdd (h i (Finset.mem_insert_self i S))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem planeBudgetPow {P : Polynomial (Polynomial k)} {t : ℕ}
    (h : planeBudget P t) (n : ℕ) : planeBudget (P^n) (n*t) := by
  induction n with
  | zero =>
    have h1 := planeBudgetMonomial (1 : Polynomial k) 0
    simpa using h1
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using planeBudgetMul ih h

noncomputable def rectLinear {d B : ℕ} :
    (Fin d × Fin B → k) →ₗ[k] Polynomial (Polynomial k) where
  toFun := rectPolynomial
  map_add' v w := by simp [rectPolynomial, rowPolynomial, Finset.sum_add_distrib]
  map_smul' c v := by simp [rectPolynomial, rowPolynomial, Finset.smul_sum, smul_monomial]

noncomputable def rectWeightedRows {ι : Type*} [Fintype ι] (d B : ℕ)
    (W : ι → Polynomial (Polynomial k)) :
    (ι → Fin d × Fin B → k) →ₗ[k] Polynomial (Polynomial k) where
  toFun c := ∑ i, W i * rectLinear (c i)
  map_add' c c' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' b c := by simp [Finset.smul_sum]

theorem nonzeroRectangleConstraints {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (F : Polynomial (Polynomial k)) (hm : F.Monic) (hd : 0 < F.natDegree)
    (hF : planeBudget F F.natDegree) (B : ℕ)
    (W : ρ → ι → Polynomial (Polynomial k)) (t : ρ → ℕ)
    (hw : ∀ r i, planeBudget (W r i) (t r))
    (hsize : (∑ r, F.natDegree * (t r + (B + F.natDegree) + 1)) <
      Fintype.card ι * (F.natDegree * B)) :
    ∃ c : ι → Fin F.natDegree × Fin B → k, (∃ i, c i ≠ 0) ∧
      ∀ r, F ∣ ∑ i, W r i * rectPolynomial (c i) := by
  let L r := rectWeightedRows F.natDegree B (W r)
  let T r := t r + (B + F.natDegree)
  have hdeg (r : ρ) (v : ι → Fin F.natDegree × Fin B → k) : planeBudget (L r v) (T r) := by
    apply planeBudgetSum
    exact fun i _ => planeBudgetMul (hw _ i) (rectPolynomialTotal (v i))
  have hn : (∑ r, F.natDegree * (T r+1)) <
      Module.finrank k (ι → Fin F.natDegree × Fin B → k) := by
    simpa [T, Module.finrank_pi_fintype] using hsize
  obtain ⟨c,hc,hdiv⟩ := simultaneousJetKernel F hm hd hF L T hdeg hn
  refine ⟨c,?_,hdiv⟩
  by_contra! h
  exact hc (funext h)

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k]

noncomputable def branchValueHom (x : k) (U : PowerSeries k) :
    Polynomial (Polynomial k) →+* PowerSeries k :=
  (evalRingHom U).comp (mapRingHom (branchTranslate x))

omit [Fintype k] in
theorem constantBranchValue (x : k) (U : PowerSeries k) (G : Polynomial (Polynomial k)) :
    PowerSeries.constantCoeff (branchValueHom x U G) =
      planeEval G x (PowerSeries.constantCoeff U) := by
  have h := Polynomial.eval_map_apply (p := G.map (branchTranslate x))
    (f := (PowerSeries.constantCoeff : PowerSeries k →+* k)) U
  rw [map_map, constantTranslateHom] at h
  exact h.symm

noncomputable def frobeniusAux {ι : Type*} [Fintype ι]
    (f h : ι → Polynomial (Polynomial k)) : Polynomial (Polynomial k) :=
  ∑ i, f i * (h i)^Fintype.card k

theorem auxDegreeBudget {ι : Type*} [Fintype ι] (f h : ι → Polynomial (Polynomial k))
    {a b : ℕ} (hf : ∀ i, planeBudget (f i) a) (hh : ∀ i, planeBudget (h i) b) :
    planeBudget (frobeniusAux f h) (a + Fintype.card k*b) :=
  planeBudgetSum _ _ _ fun i _ => planeBudgetMul (hf i) (planeBudgetPow (hh i) _)

theorem auxNotMultiple {ι : Type*} [Fintype ι] (F : Polynomial (Polynomial k))
    (f h : ι → Polynomial (Polynomial k)) (x : k) (U : PowerSeries k) (he : branchValueHom x U F = 0)
    (u : ι → ℕ) (hu : ∀ i, (branchValueHom x U (f i)).order = (u i : ℕ∞))
    (hb : ∀ i, u i < Fintype.card k) (hd : Function.Injective u)
    (hn : ∃ i, branchValueHom x U (h i) ≠ 0) : ¬F ∣ frobeniusAux f h := by
  have nz := auxNonzeroOfDistinctJets Finset.univ (fun i => branchValueHom x U (f i))
    (fun i => branchValueHom x U (h i)) u (fun i _ => hu i) (fun i _ => hb i) hd.injOn
    (by simpa only [Finset.mem_univ, true_and] using hn)
  intro hh
  obtain ⟨G, hg⟩ := hh
  have hz := congrArg (branchValueHom x U) hg
  rw [map_mul, he, zero_mul] at hz
  simp only [frobeniusAux, map_sum, map_mul, map_pow] at hz
  exact nz hz

theorem actualAuxiliaryJets {ι : Type*} [Fintype ι] (F : Polynomial (Polynomial k))
    (f h : ι → Polynomial (Polynomial k)) (J : ℕ) (hJ : J ≤ Fintype.card k)
    (W : Fin J → ι → Polynomial (Polynomial k))
    (hw : ∀ r, F ∣ ∑ i, W r i * h i)
    (hspec : ∀ x, ∀ y ∈ simpleFibre F x, ∀ U : PowerSeries k,
      PowerSeries.constantCoeff U = y → branchValueHom x U F = 0 →
      ∀ (r : Fin J) i, planeEval (W r i) x y =
        (planeEval F.derivative x y)^(2*r.val) * PowerSeries.coeff r.val (branchValueHom x U (f i))) :
    ∀ x, ∀ y ∈ simpleFibre F x, ∀ U : PowerSeries k,
      PowerSeries.constantCoeff U = y → branchValueHom x U F = 0 →
      ∀ r < J, PowerSeries.coeff r (branchValueHom x U (frobeniusAux f h)) = 0 := by
  classical
  intro x y hy U hyU hroot r hr
  let η := branchValueHom x U
  let φ := (PowerSeries.constantCoeff : PowerSeries k →+* k).comp η
  have hev (G : Polynomial (Polynomial k)) : φ G = planeEval G x y := by
    dsimp only [φ, η, RingHom.comp_apply]
    rw [constantBranchValue, hyU]
  have hdelta : planeEval F.derivative x y ≠ 0 := (Finset.mem_filter.mp hy).2
  let j : Fin J := ⟨r,hr⟩
  obtain ⟨L,hL⟩ := hw j
  have hz := congrArg φ hL
  have hzero : φ F = 0 := by
    change PowerSeries.constantCoeff (branchValueHom x U F) = 0
    rw [hroot, map_zero]
  simp only [map_sum, map_mul, hzero, zero_mul] at hz
  have hW (i : ι) : φ (W j i) = (planeEval F.derivative x y)^(2*r) * PowerSeries.coeff r (η (f i)) :=
    (hev _).trans (hspec x y hy U hyU hroot j i)
  simp_rw [hW, mul_assoc] at hz
  rw [← Finset.mul_sum] at hz
  have hs := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hdelta)
  have hconst (i : ι) : φ (h i) = PowerSeries.coeff 0 (η (h i)) :=
    (congrFun PowerSeries.coeff_zero_eq_constantCoeff (η (h i))).symm
  simp_rw [hconst] at hs
  unfold frobeniusAux
  rw [map_sum, map_sum]
  simp only [map_mul, map_pow, coeffMulCardPowJet _ _ (hr.trans_le hJ)]
  exact hs

end GoldbachDesk.Hayes

namespace GoldbachDesk.Hayes

open Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k]

def representsBranchCoefficient (F P W : Polynomial (Polynomial k)) (r : ℕ) : Prop :=
  ∀ x, ∀ y ∈ simpleFibre F x, ∀ U : PowerSeries k,
    PowerSeries.constantCoeff U = y → branchValueHom x U F = 0 →
      planeEval W x y = (planeEval F.derivative x y)^(2*r) *
        PowerSeries.coeff r (branchValueHom x U P)

theorem stepanovFromClearedJets (F : Polynomial (Polynomial k)) (hm : F.Monic)
    (hi : Irreducible F) (hd : F.derivative ≠ 0) (hp : 0 < F.natDegree)
    (hF : planeBudget F F.natDegree) (A B J : ℕ) (hJ : J ≤ Fintype.card k)
    (hQ : F.natDegree * (A+F.natDegree) < Fintype.card k)
    (hsize : (∑ r : Fin J, F.natDegree * ((A + F.natDegree + 2*F.natDegree*r.val) +
        (B+F.natDegree) + 1)) < (F.natDegree*A) * (F.natDegree*B))
    (hcoef : ∀ (P : Polynomial (Polynomial k)), planeBudget P (A+F.natDegree) →
      ∀ r : Fin J, ∃ W, planeBudget W (A+F.natDegree+2*F.natDegree*r.val) ∧
        representsBranchCoefficient F P W r.val) :
    J * (∑ z : k, (planeFibre F z).card) ≤
      F.natDegree * ((A+F.natDegree) + Fintype.card k*(B+F.natDegree)) +
        J * (F.natDegree * (F.natDegree-1) * F.natDegree) := by
  classical
  by_cases hbase : ∃ x : k, (simpleFibre F x).Nonempty
  · obtain ⟨x, y, hy⟩ := hbase
    obtain ⟨Y,hY⟩ := allSimpleBranches F hm
    let U := Y x y
    have he : branchValueHom x U F = 0 := (hY x y hy).2
    obtain ⟨I,hI,hcard,gval,hord⟩ := rectangleBranchPivots F hm hi hp hF A x U he
    let f : I → Polynomial (Polynomial k) := fun i => rectPolynomial (gval i.val)
    let t (r : Fin J) := A + F.natDegree + 2*F.natDegree*r.val
    have hw (r : Fin J) (i : I) : ∃ W, planeBudget W (t r) ∧
        representsBranchCoefficient F (f i) W r.val :=
      hcoef (f i) (rectPolynomialTotal _) r
    choose W hW hWspec using hw
    have hcap : (∑ r, F.natDegree * (t r + (B + F.natDegree) + 1)) <
        Fintype.card I * (F.natDegree * B) := by
      rw [Fintype.card_coe]
      exact hsize.trans_le (Nat.mul_le_mul_right _ hcard)
    obtain ⟨c,hc,hdiv⟩ := nonzeroRectangleConstraints F hm hp hF B W t hW hcap
    let h : I → Polynomial (Polynomial k) := fun i => rectPolynomial (c i)
    have hnontriv : ∃ i, branchValueHom x U (h i) ≠ 0 := by
      obtain ⟨i, hci⟩ := hc
      refine ⟨i,fun ez => ?_⟩
      have deg := rowPolynomialDegree (fun j : Fin F.natDegree => rowPolynomial (fun l : Fin B => c i (j,l)))
      change (h i).natDegree ≤ F.natDegree-1 at deg
      have hb := singleBranchOrderBound F (h i) hm hi (rectPolynomialNonzero (c i) hci)
        (by omega) (B+F.natDegree) hF (rectPolynomialTotal _) x U he
      change (branchValueHom x U (h i)).order ≤ _ at hb
      rw [ez, PowerSeries.order_zero] at hb
      exact (ENat.natCast_lt_top _).not_ge hb
    have hnd : ¬ F ∣ frobeniusAux f h := auxNotMultiple F f h x U he Subtype.val
      (fun i => hord i.val i.property) (fun i => by
        have hz := Finset.mem_range.mp (hI i.property)
        omega) Subtype.val_injective hnontriv
    have ht := auxDegreeBudget f h (fun i => rectPolynomialTotal (gval i.val))
      (fun i => rectPolynomialTotal (c i))
    apply planeCountFromAuxiliary F (frobeniusAux f h) hm hi hd hnd _ J hF ht
    exact actualAuxiliaryJets F f h J hJ W hdiv
      (fun z b hzb V hv hz r i => hWspec r i z b hzb V hv hz)
  · have hsplit (z : k) : planeFibre F z = singularFibre F z := by
      apply Finset.Subset.antisymm _ (Finset.filter_subset _ _)
      intro b hb
      apply Finset.mem_filter.mpr
      refine ⟨hb, ?_⟩
      by_contra h
      exact hbase ⟨z,b,Finset.mem_filter.mpr ⟨hb,h⟩⟩
    simp_rw [hsplit]
    exact (Nat.mul_le_mul_left J (singularFibreCount F hm hi hd hF)).trans (Nat.le_add_left _ _)

end GoldbachDesk.Hayes
