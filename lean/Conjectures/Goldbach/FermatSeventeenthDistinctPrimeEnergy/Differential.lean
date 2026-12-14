import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Derivation

-- EDef
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K]

structure Normal (x g : Fin 6 → K) : Prop where
  hg0 : g 0 = 0
  hg1 : g 1 = 1
  hginj : Function.Injective g
  hxsum : ∑ i, x i = 0
  hgsum : ∑ i, g i * x i = 0
  hdg : ∀ D : Derivation ℚ K K, ∑ i, g i * D (x i) = 0
  hquad : ∀ i j k l : Fin 6, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∀ a b c d : K, ∃ D : Derivation ℚ K K,
      D (x i) = a ∧ D (x j) = b ∧ D (x k) = c ∧ D (x l) = d
  hproj : ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
    ∀ D : Derivation ℚ K K, D (x i) = 0 → D (x j) = 0 → D (x k) = 0 →
      D ((g i-g k)/(g j-g k)) = 0
  heuler : ∃ D : Derivation ℚ K K, (∀ i, D (x i) = x i) ∧ ∀ i, D (g i) = 0

structure Data (p x : Fin 6 → K) (σ : Fin 6 → ℚ) : Prop where
  hp : ∀ i, p i ≠ 0
  hσ : ∀ i, σ i ≠ 0
  hx : ∀ i, x i = (σ i:K) * (p i)^17
  hconst : ∀ z : K, IsAlgebraic ℚ z → ∃ q : ℚ, z = q
  hmul : ∀ n : Fin 6 → ℤ, ∀ q : ℚ, (∏ i, p i ^ n i) = (q:K) → ∀ i, n i = 0
  hroot : ∀ i j : Fin 6, i ≠ j → ∀ (u : K) (m : ℕ) (n : ℤ) (q : ℚ),
    0 < m → q ≠ 0 → u^m = (q:K) * (p i / p j)^n → (m:ℤ) ∣ n

def Weighted (p : Fin 6 → K) (σ : Fin 6 → ℚ) : Prop :=
  ∃ (r : ℤ) (c : Fin 6 → ℚ), r ≠ 0 ∧
    (∀ i j, i ≠ j → c i ≠ 0 ∨ c j ≠ 0) ∧
    (r = 17 → ∀ i j, i ≠ j → c i * σ j ≠ c j * σ i) ∧
    ∑ i, (c i:K) * p i ^ r = 0

end Energy44

end
end

-- DerivExtend
section
open MvPolynomial Algebra KaehlerDifferential
open scoped nonZeroDivisors
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K]

theorem derivBasis {ι : Type} (x : ι → K) (h : IsTranscendenceBasis ℚ x)
    (a : ι → K) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) = a i := by
  let S := IntermediateField.adjoin ℚ (Set.range x)
  let y : ι → S := fun i => ⟨x i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)⟩
  let R := MvPolynomial ι ℚ
  let : Algebra R S := (aeval y : MvPolynomial ι ℚ →ₐ[ℚ] S).toRingHom.toAlgebra
  let : Algebra R K := (aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom.toAlgebra
  have eq (P : R) : ((algebraMap R S P : S) : K) = aeval x P :=
    comp_aeval_apply y S.val P
  have : FaithfulSMul R S :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q he => h.1
      ((eq P).symm.trans ((congrArg Subtype.val he).trans (eq Q)))
  have : IsFractionRing R S := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨u,v,hu⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x (z:K)).mp z.property
    exact ⟨u,v,Subtype.ext (by rw [hu, ← eq, ← eq]; rfl)⟩
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun P => (eq P).symm
  have : IsScalarTower ℚ R K := IsScalarTower.of_algebraMap_eq fun q =>
    ((aeval x : MvPolynomial ι ℚ →ₐ[ℚ] K).commutes q).symm
  have : Algebra.IsAlgebraic S K := h.isAlgebraic_field
  have : FormallyEtale R S := FormallyEtale.of_isLocalization R⁰
  have : FormallyEtale S K := FormallyEtale.of_isSeparable _ _
  have : FormallyEtale R K := FormallyEtale.comp _ S _
  let l := (MvPolynomial.mkDerivation ℚ a).liftKaehlerDifferential
  let e := tensorKaehlerEquivOfFormallyEtale ℚ R K
  refine ⟨((l.liftBaseChange K).comp e.symm.toLinearMap).compDer (D ℚ K), ?_⟩
  intro i
  change l.liftBaseChange K (e.symm (D ℚ K (x i))) = a i
  have hit : x i = algebraMap R K (X i) := (aeval_X x i).symm
  rw [hit]
  dsimp only [e]
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul]
  simp [l,R]

theorem derivExtend {n : ℕ} (x : Fin n → K) (h : AlgebraicIndependent ℚ x)
    (a : Fin n → K) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) = a i := by
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ (fun z => z) (Set.range x) from h.to_subtype_range)
  let b := Function.extend x a (fun _ => 0)
  obtain ⟨d,hd⟩ := derivBasis _ hb (fun j => b (j : K))
  exact ⟨d, fun i => (hd ⟨x i,ht (Set.mem_range_self _)⟩).trans
    (h.injective.extend_apply a _ i)⟩

end Energy44

end
end

-- ETangent
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

lemma Data.xnz (h : Data p x σ) (i : Fin 6) : x i ≠ 0 := by
  rw [h.hx]
  exact mul_ne_zero (Rat.cast_ne_zero.mpr (h.hσ i)) (pow_ne_zero _ (h.hp i))

def Tail (i : Fin 6) : Prop := i ≠ 0 ∧ i ≠ 1

lemma tail_one (i : Fin 6) : ∃ j, Tail j ∧ i ≠ j := by
  by_cases e : i = 2
  · exact ⟨3, by unfold Tail; decide, by rw [e]; decide⟩
  exact ⟨2,by unfold Tail; decide,e⟩

lemma Normal.basis4 (h : Normal x g) {i j : Fin 6} (hi : Tail i) (hj : Tail j)
    (hne : i ≠ j) (a b c d : K) :
    ∃ D : Derivation ℚ K K, D (x 0) = a ∧ D (x 1) = b ∧ D (x i) = c ∧ D (x j) = d :=
  h.hquad 0 1 i j (by decide) hi.1.symm hj.1.symm hi.2.symm hj.2.symm hne a b c d

lemma Normal.basis3 (h : Normal x g) {i : Fin 6} (hi : Tail i) (a b c : K) :
    ∃ D : Derivation ℚ K K, D (x 0) = a ∧ D (x 1) = b ∧ D (x i) = c := by
  obtain ⟨j,hj,hne⟩ := tail_one i
  obtain ⟨D,h0,h1,hi',_⟩ := h.basis4 hi hj hne a b c 0
  exact ⟨D,h0,h1,hi'⟩

lemma Normal.nz (h : Normal x g) {i : Fin 6} (hi : Tail i) : g i ≠ 0 := by
  rw [← h.hg0]; exact h.hginj.ne hi.1

lemma Normal.ne1 (h : Normal x g) {i : Fin 6} (hi : Tail i) : g i - 1 ≠ 0 := by
  rw [← h.hg1]; exact sub_ne_zero.mpr (h.hginj.ne hi.2)

lemma Normal.fixes (h : Normal x g) {i : Fin 6} (hi : Tail i)
    (D : Derivation ℚ K K) (h0 : D (x 0) = 0) (h1 : D (x 1) = 0) (hi' : D (x i) = 0) :
    D (g i) = 0 := by
  simpa only [h.hg0,h.hg1,sub_zero,div_one] using
    h.hproj i 1 0 hi.2 hi.1 (by decide) D hi' h1 h0

def AffineRate (x g : Fin 6 → K) (i : Fin 6) (a b c : K) : Prop :=
  ∀ D : Derivation ℚ K K, D (g i) =
    (g i - 1) * a * D (x 0) + g i * b * D (x 1) + c * D (x i)

lemma Normal.has_rate (h : Normal x g) {i : Fin 6} (hi : Tail i) :
    ∃ a b c, AffineRate x g i a b c := by
  obtain ⟨P,p0,p1,pi⟩ := h.basis3 hi 1 0 0
  obtain ⟨Q,q0,q1,qi⟩ := h.basis3 hi 0 1 0
  obtain ⟨R,r0,r1,ri⟩ := h.basis3 hi 0 0 1
  refine ⟨P (g i) / (g i-1),Q (g i) / g i,R (g i),?_⟩
  intro D
  let U := D - D (x 0) • P - D (x 1) • Q - D (x i) • R
  have hU := h.fixes hi U (by simp [U,p0,q0,r0]) (by simp [U,p1,q1,r1])
    (by simp [U,pi,qi,ri])
  simp only [U,sub_apply,smul_apply,smul_eq_mul] at hU
  rw [mul_div_cancel₀ _ (h.ne1 hi),mul_div_cancel₀ _ (h.nz hi)]
  linear_combination hU

lemma rate_eq_of_ratio {a b u v : K} (D : Derivation ℚ K K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : D a = a*u) (hv : D b = b*v)
    (h : D (a/b) = 0) : u = v := by
  rw [D.leibniz_div,hu,hv,smul_eq_mul,smul_eq_mul,smul_eq_mul] at h
  have he := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (inv_ne_zero hb))
  exact mul_left_cancel₀ (mul_ne_zero ha hb) (by linear_combination he)

lemma Normal.agree (h : Normal x g) {i j : Fin 6} (hi : Tail i) (hj : Tail j)
    {a b c u v w : K} (hi' : AffineRate x g i a b c) (hj' : AffineRate x g j u v w)
    (e : i ≠ j) : a = u ∧ b = v := by
  obtain ⟨P,p0,p1,pi,pj⟩ := h.basis4 hi hj e 1 0 0 0
  obtain ⟨Q,q0,q1,qi,qj⟩ := h.basis4 hi hj e 0 1 0 0
  constructor
  · apply rate_eq_of_ratio P (h.ne1 hi) (h.ne1 hj)
    · simp [hi' P,p0,p1,pi]
    · simp [hj' P,p0,p1,pj]
    simpa only [h.hg1] using h.hproj i j 1 e hi.2 hj.2 P pi pj p1
  · apply rate_eq_of_ratio Q (h.nz hi) (h.nz hj)
    · simp [hi' Q,q0,q1,qi]
    · simp [hj' Q,q0,q1,qj]
    simpa only [h.hg0,sub_zero] using h.hproj i j 0 e hi.1 hj.1 Q qi qj q0

def CommonRate (x g : Fin 6 → K) (a b : K) : Prop :=
  ∀ i : Fin 6, Tail i → ∃ c, AffineRate x g i a b c

lemma Normal.common (h : Normal x g) : ∃ a b, CommonRate x g a b := by
  have ht : Tail 2 := by unfold Tail; decide
  obtain ⟨a,b,c,hc⟩ := h.has_rate ht
  refine ⟨a,b,?_⟩
  intro i hi
  by_cases he : i = 2
  · exact he.symm ▸ ⟨c,hc⟩
  obtain ⟨u,v,w,hw⟩ := h.has_rate hi
  obtain ⟨rfl,rfl⟩ := h.agree hi ht hw hc he
  exact ⟨w,hw⟩

end Energy44

end
end

-- EClosed
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

variable {a b c : K}

lemma bracket3 {z u v w A B C : K}
    (h : ∀ D : Derivation ℚ K K, D z = A * D u + B * D v + C * D w)
    (D E : Derivation ℚ K K) :
    D A * E u + D B * E v + D C * E w = E A * D u + E B * D v + E C * D w := by
  have he := h ⁅D,E⁆
  simp only [Derivation.commutator_apply,h D,h E,map_add,Derivation.leibniz,smul_eq_mul] at he
  linear_combination he

lemma Normal.zero_rate {i : Fin 6} (h : Normal x g) (hi : Tail i)
    (hc : AffineRate x g i a b c) (D : Derivation ℚ K K)
    (h0 : D (x 0) = 0) (h1 : D (x 1) = 0) (hi' : D (x i) = 0) :
    D a = 0 ∧ D b = 0 := by
  obtain ⟨P,p0,p1,pi⟩ := h.basis3 hi 1 0 0
  obtain ⟨Q,q0,q1,qi⟩ := h.basis3 hi 0 1 0
  have hP := bracket3 hc D P
  have hQ := bracket3 hc D Q
  have hg := h.fixes hi D h0 h1 hi'
  simp only [p0,p1,pi,q0,q1,qi,h0,h1,hi',mul_zero,mul_one,add_zero,zero_add] at hP hQ
  rw [D.leibniz,map_sub,hg,D.map_one_eq_zero,sub_zero,smul_zero,add_zero,smul_eq_mul] at hP
  rw [D.leibniz,hg,smul_zero,add_zero,smul_eq_mul] at hQ
  exact ⟨(mul_eq_zero.mp hP).resolve_left (h.ne1 hi),(mul_eq_zero.mp hQ).resolve_left (h.nz hi)⟩

lemma CommonRate.vertical (hc : CommonRate x g a b) (h : Normal x g)
    (D : Derivation ℚ K K) (h0 : D (x 0) = 0) (h1 : D (x 1) = 0) :
    D a = 0 ∧ D b = 0 := by
  have h2 : Tail 2 := by unfold Tail; decide
  have h3 : Tail 3 := by unfold Tail; decide
  obtain ⟨c2,hc2⟩ := hc 2 h2
  obtain ⟨c3,hc3⟩ := hc 3 h3
  obtain ⟨E,e0,e1,e2,e3⟩ := h.basis4 h2 h3 (by decide) 0 0 (D (x 2)) 0
  obtain ⟨ha,hb⟩ := h.zero_rate h3 hc3 E e0 e1 e3
  have he := h.zero_rate h2 hc2 (D-E) (by simp [h0,e0]) (by simp [h1,e1]) (by simp [e2])
  simpa [ha,hb] using he


def alpha (x : Fin 6 → K) (a : K) : K := x 0 * a
def beta (x : Fin 6 → K) (a b : K) : K := x 0 * a + x 1 * b
def theta (x : Fin 6 → K) (a b : K) (D : Derivation ℚ K K) : K :=
  a * D (x 0) + b * D (x 1)

lemma AffineRate.euler (h : Normal x g) {i : Fin 6} (hr : AffineRate x g i a b c) :
    alpha x a - beta x a b * g i = c * x i := by
  obtain ⟨D,hx,hg⟩ := h.heuler
  have he := hr D
  rw [hg,hx,hx,hx] at he
  unfold alpha beta
  linear_combination he

lemma CommonRate.closure (hc : CommonRate x g a b) (h : Normal x g)
    {i : Fin 6} (hi : Tail i) (D : Derivation ℚ K K) :
    D (alpha x a) - D (beta x a b) * g i =
      alpha x a * theta x a b D - beta x a b * a * D (x 0) := by
  obtain ⟨c,hr⟩ := hc i hi
  obtain ⟨E,e0,e1,ei⟩ := h.basis3 hi 0 0 1
  obtain ⟨ea,eb⟩ := hc.vertical h E e0 e1
  have eg : E (g i) = c := by simp [hr E,e0,e1,ei]
  have eA : E (alpha x a) = 0 := by simp [alpha,E.leibniz,e0,ea]
  have eB : E (beta x a b) = 0 := by simp [beta,E.leibniz,e0,e1,ea,eb]
  have eq := hr.euler h
  have he := congrArg E eq
  have hc' : E c * x i + c = - beta x a b * c := by
    rw [map_sub,E.leibniz,E.leibniz,eg,ei,eA,eB] at he
    simp only [smul_eq_mul] at he
    linear_combination -he
  have hd := congrArg D eq
  rw [map_sub,D.leibniz,D.leibniz,hr D] at hd
  simp only [smul_eq_mul] at hd
  have he' := bracket3 hr D E
  rw [e0,e1,ei,E.leibniz,E.leibniz,map_sub,eg,E.map_one_eq_zero,ea,eb] at he'
  simp only [smul_eq_mul] at he'
  unfold theta
  linear_combination hd + (x i) * he' + (D (x i)) * hc' -
    (a * D (x 0) + b * D (x 1)) * eq

lemma CommonRate.dbeta (hc : CommonRate x g a b) (h : Normal x g)
    (D : Derivation ℚ K K) : D (beta x a b) = 0 := by
  have h2 := hc.closure h (i := 2) (by unfold Tail; decide) D
  have h3 := hc.closure h (i := 3) (by unfold Tail; decide) D
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.hginj.ne (show (2 : Fin 6) ≠ 3 by decide)))
  linear_combination h3 - h2

lemma CommonRate.dalpha (hc : CommonRate x g a b) (h : Normal x g)
    (D : Derivation ℚ K K) :
    D (alpha x a) = alpha x a * theta x a b D - beta x a b * a * D (x 0) := by
  simpa only [hc.dbeta h D, zero_mul,sub_zero] using
    hc.closure h (i := 2) (by unfold Tail; decide) D

end Energy44

end
end

-- ELog
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

open Polynomial
open scoped Polynomial

lemma derivAny {ι : Type} (x : ι → K) (h : AlgebraicIndependent ℚ x)
    (a : ι → K) : ∃ D : Derivation ℚ K K, ∀ i, D (x i) = a i := by
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn ℚ (fun z => z) (Set.range x) from h.to_subtype_range)
  let b := Function.extend x a (fun _ => 0)
  obtain ⟨d,hd⟩ := derivBasis _ hb (fun j => b (j : K))
  exact ⟨d, fun i => (hd ⟨x i,ht (Set.mem_range_self _)⟩).trans
    (h.injective.extend_apply a _ i)⟩

lemma Data.rational (h : Data p x σ) {z : K} (hd : ∀ D : Derivation ℚ K K, D z = 0) :
    ∃ q : ℚ, z = q := by
  apply h.hconst
  by_contra ht
  obtain ⟨D,hD⟩ := derivExtend ![z] (algebraicIndependent_iff_transcendental.mpr ht)
    (fun _ => 1)
  exact zero_ne_one ((hd D).symm.trans (hD 0))

lemma rational_derivative (D : Derivation ℚ K K) (q : ℚ) : D (q:K) = 0 :=
  D.map_algebraMap q

lemma eval_deriv (D : Derivation ℚ K K) (z : K) (hz : D z = 1) (p : ℚ[X]) :
    D (aeval z p) = aeval z p.derivative := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    simp [aeval_monomial,derivative_monomial,Derivation.leibniz,Derivation.leibniz_pow,
      smul_eq_mul,hz,rational_derivative]
    ring

private lemma diff_elim (i j : ℕ) (hne : j ≠ i) (p q : ℚ[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    p*q.derivative - p.derivative*q + C ((j:ℚ)-i)*(p*q) ≠ 0 := by
  have hi : (j:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hd : (p*q.derivative - p.derivative*q).degree < (C ((j:ℚ)-i)*(p*q)).degree := by
    rw [degree_C_mul hi,degree_mul]
    apply lt_of_le_of_lt (degree_sub_le _ _)
    rw [degree_mul,degree_mul]
    exact max_lt (WithBot.add_lt_add_left (degree_ne_bot.mpr hp) (degree_derivative_lt hq))
      (WithBot.add_lt_add_right (degree_ne_bot.mpr hq) (degree_derivative_lt hp))
  rw [← degree_ne_bot,degree_add_eq_right_of_degree_lt hd,degree_C_mul hi]
  exact degree_ne_bot.mpr (mul_ne_zero hp hq)

lemma exp_deriv (D : Derivation ℚ K K) (u : K) (hu : D u = u) (n : ℕ) :
    D (u^n) = (n:K) * u^n := by
  cases n with
  | zero => simp
  | succ n => rw [D.leibniz_pow,smul_eq_mul,nsmul_eq_mul,hu,Nat.succ_sub_one,← pow_succ]

lemma exp_poly_independent {u z : K} (D : Derivation ℚ K K) (hz : D z = 1)
    (hu : D u = u) (hn : u ≠ 0) (ht : Transcendental ℚ z)
    (s : Finset ℕ) (Q : ℕ → ℚ[X]) (hs : ∑ j ∈ s, aeval z (Q j) * u ^ j = 0) :
    ∀ i ∈ s, Q i = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing Q with
  | _ s ih =>
    intro i hi
    by_contra hqi
    let R := fun j : ℕ => Q i * derivative (Q j) - derivative (Q i) * Q j +
      C ((j:ℚ)-i) * (Q i * Q j)
    have he : ∑ j ∈ s.erase i, aeval z (R j) * u^j = 0 := by
      have hi0 : R i = 0 := by simp [R,mul_comm]
      rw [← add_zero (∑ j ∈ s.erase i, aeval z (R j) * u^j)]
      have ee := Finset.sum_erase_add s (fun j => aeval z (R j) * u^j) hi
      simp only [hi0,map_zero,zero_mul] at ee
      rw [ee]
      have hd := congrArg D hs
      rw [map_sum,map_zero] at hd
      calc
        _ = aeval z (Q i) * (∑ j ∈ s, D (aeval z (Q j)*u^j)) -
            (aeval z (derivative (Q i)) + (i:K)*aeval z (Q i)) *
              (∑ j ∈ s, aeval z (Q j)*u^j) := by
                rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                simp only [R,map_add,map_sub,map_mul,map_natCast,D.leibniz,smul_eq_mul,exp_deriv D u hu,eval_deriv D z hz]
                ring
        _ = 0 := by rw [hs,hd,mul_zero,mul_zero,sub_zero]
    have hh := ih _ (Finset.erase_ssubset hi) R he
    have hall : ∑ j ∈ s.erase i, aeval z (Q j) * u^j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hqj : Q j = 0 := by
        by_contra hne
        exact diff_elim i j (Finset.mem_erase.mp hj).1 (Q i) (Q j) hqi hne (hh j hj)
      rw [hqj,map_zero,zero_mul]
    rw [← Finset.sum_erase_add s _ hi,hall,zero_add] at hs
    exact hqi ((transcendental_iff_injective.mp ht)
      (((mul_eq_zero.mp hs).resolve_right (pow_ne_zero i hn)).trans (map_zero _).symm))

lemma exp_trans {u z : K} (D : Derivation ℚ K K) (hz : D z = 1)
    (hu : D u = u) (hn : u ≠ 0) (ht : Transcendental ℚ z) :
    Transcendental (Algebra.adjoin ℚ {z}) u := by
  intro ha
  obtain ⟨P,hP,he⟩ := ha
  choose Q hQ using fun j => Algebra.adjoin_eq_exists_aeval ℚ z (P.coeff j)
  rw [Polynomial.aeval_eq_sum_range] at he
  have he' : ∑ j ∈ Finset.range (P.natDegree + 1), aeval z (Q j) * u^j = 0 := by
    simp only [hQ]
    exact he
  have hh := exp_poly_independent D hz hu hn ht _ _ he' P.natDegree (by simp)
  have e := hQ P.natDegree
  rw [hh,map_zero] at e
  exact leadingCoeff_ne_zero.mpr hP (Subtype.ext e.symm)

lemma Data.no_log (h : Data p x σ) {u z : K} (hu : u ≠ 0)
    (hz : ∃ D : Derivation ℚ K K, D z = 1)
    (ho : ∀ D : Derivation ℚ K K, D z = D u / u) : False := by
  obtain ⟨D,hD⟩ := hz
  have htr : Transcendental ℚ z := by
    intro he
    obtain ⟨r,rfl⟩ := h.hconst z he
    exact zero_ne_one ((rational_derivative _ _).symm.trans hD)
  have he : D u = u := by rw [ho] at hD; exact (div_eq_one_iff_eq hu).mp hD
  have hzt : AlgebraicIndependent ℚ ![z] := algebraicIndependent_iff_transcendental.mpr htr
  have hu' : Transcendental (Algebra.adjoin ℚ (Set.range ![z])) u := by
    have hi : ![z] = fun _ : Fin 1 => z := by funext i; rw [Subsingleton.elim i 0];rfl
    rw [hi,Set.range_const]
    exact exp_trans D hD he hu htr
  have hs := (hzt.option_iff_transcendental u).mpr hu'
  obtain ⟨E,hE⟩ := derivAny _ hs (fun j => j.elim 0 (fun _ => 1))
  have h0 : E u = 0 := hE none
  have h1 : E z = 1 := hE (some 0)
  rw [ho,h0,zero_div] at h1
  exact zero_ne_one h1

end Energy44

end
end

-- ELd
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

variable {a b : K}

def ld (D : Derivation ℚ K K) (u : K) : K := D u / u

lemma ld_zero {u : K} (hu : u ≠ 0) (D : Derivation ℚ K K)
    (he : ld D u = 0) : D u = 0 :=
  (div_eq_zero_iff.mp he).resolve_right hu

lemma ld_div {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (D : Derivation ℚ K K) :
    ld D (u/v) = ld D u - ld D v := by
  unfold ld
  rw [D.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

lemma ld_mul {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (D : Derivation ℚ K K) :
    ld D (u*v) = ld D u + ld D v := by
  unfold ld
  rw [D.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

lemma ld_zpow {u : K} (hu : u ≠ 0) (D : Derivation ℚ K K) (r : ℤ) :
    ld D (u^r) = (r:K) * ld D u := by
  unfold ld
  rw [D.leibniz_zpow,smul_eq_mul,zsmul_eq_mul,zpow_sub₀ hu,zpow_one]
  field_simp

lemma ld_pow {u : K} (hu : u ≠ 0) (D : Derivation ℚ K K) (r : ℕ) :
    ld D (u^r) = (r:K) * ld D u := by
  simpa using ld_zpow hu D (r:ℤ)

lemma ld_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ≠ 0)
    (D : Derivation ℚ K K) :
    ld D (∏ i ∈ s, f i) = ∑ i ∈ s, ld D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ld]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,
      ld_mul (hf a) (Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)), ih]

lemma Data.int_rate (h : Data p x σ) {i j : Fin 6} (hij : i ≠ j)
    {u : K} (hu : u ≠ 0) (q : ℚ)
    (hd : ∀ D : Derivation ℚ K K, ld D u = (q:K)*ld D (p i / p j)) :
    ∃ r : ℤ, (q:K) = (r:K) := by
  have hv := div_ne_zero (h.hp i) (h.hp j)
  have he := zpow_ne_zero q.num hv
  have hw := div_ne_zero (pow_ne_zero q.den hu) he
  have hq : (q.den:K) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hm : ∀ D : Derivation ℚ K K, D (u ^ q.den / (p i / p j) ^ q.num) = 0 := by
    intro D
    apply ld_zero hw D
    rw [ld_div (pow_ne_zero _ hu) he, ld_pow hu,ld_zpow hv,hd,Rat.cast_def]
    field_simp
    ring
  obtain ⟨c,hc⟩ := h.rational hm
  have hc0 : c ≠ 0 := by intro h0; rw [h0,Rat.cast_zero] at hc; exact hw hc
  obtain ⟨r,hr⟩ := h.hroot i j hij u q.den q.num c q.den_pos hc0 ((div_eq_iff he).mp hc)
  refine ⟨r,?_⟩
  rw [Rat.cast_def,hr,Int.cast_mul,Int.cast_natCast]
  field_simp

lemma clear_den (c : Fin 6 → ℚ) (K : Type) [Field K] [CharZero K] :
    ∃ (m : ℕ) (n : Fin 6 → ℤ), (m:K) ≠ 0 ∧ ∀ i, (n i:K) = (m:K)*(c i:K) := by
  let m : ℕ := ∏ i, (c i).den
  have hm : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_nz _
  refine ⟨m, fun i => (↑(m / (c i).den) : ℤ) * (c i).num, Nat.cast_ne_zero.mpr hm,?_⟩
  intro i
  have hd : (c i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (c j).den) (Finset.mem_univ i)
  have he : (((m/(c i).den : ℕ) : K)) * ((c i).den:K) = (m:K) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
  have hn : ((c i).den:K) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def,← he]
  field_simp

lemma Data.ld_independent (h : Data p x σ) (c : Fin 6 → ℚ)
    (hd : ∀ D : Derivation ℚ K K, ∑ i, (c i:K) * ld D (p i) = 0) :
    ∀ i, c i = 0 := by
  obtain ⟨m,n,hm,hn⟩ := clear_den c K
  have hnz : ∀ i, (p i) ^ (n i) ≠ 0 := fun i => zpow_ne_zero _ (h.hp i)
  have he : ∀ D : Derivation ℚ K K, D (∏ i, p i ^ n i) = 0 := by
    intro D
    apply ld_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hnz i) D
    rw [ld_prod _ _ hnz]
    simp only [ld_zpow (h.hp _),hn,mul_assoc,← Finset.mul_sum,hd,mul_zero]
  obtain ⟨q,hq⟩ := h.rational he
  intro i
  have hi := hn i
  rw [h.hmul n q hq i,Int.cast_zero] at hi
  exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hm)

end Energy44

end
end

-- EFactor
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

variable {a b : K}

def gap (x g : Fin 6 → K) (a b : K) (i : Fin 6) := alpha x a - beta x a b * g i

def W (x g : Fin 6 → K) (a b : K) (i : Fin 6) := gap x g a b i * x i

lemma CommonRate.full (hc : CommonRate x g a b) (n : Normal x g)
    (D : Derivation ℚ K K) (i : Fin 6) :
    D (g i) * x i = (g i * theta x a b D - a*D (x 0)) * x i +
      gap x g a b i * D (x i) := by
  by_cases hi : i = 0
  · subst i
    simp [n.hg0,gap,alpha]
    ring
  by_cases hi' : i = 1
  · subst i
    simp [n.hg1,gap,alpha,beta,theta]
    ring
  obtain ⟨c,hr⟩ := hc i ⟨hi,hi'⟩
  rw [gap,hr.euler n,hr D]
  unfold theta
  ring

lemma CommonRate.dW (hc : CommonRate x g a b) (n : Normal x g)
    (D : Derivation ℚ K K) (i : Fin 6) :
    D (W x g a b i) = W x g a b i * theta x a b D +
      (1-beta x a b) * gap x g a b i * D (x i) := by
  have he := hc.full n D i
  unfold W gap
  unfold gap at he
  rw [D.leibniz,map_sub,D.leibniz,hc.dbeta n,hc.dalpha n]
  simp only [smul_eq_mul]
  linear_combination -(beta x a b) * he

lemma Data.xdif (h : Data p x σ) (D : Derivation ℚ K K) (i : Fin 6) :
    D (x i) = 17 * x i * ld D (p i) := by
  have he := ld_mul (Rat.cast_ne_zero.mpr (h.hσ i)) (pow_ne_zero 17 (h.hp i)) D
  have hq : ld D (σ i:K) = 0 := by rw [ld,rational_derivative,zero_div]
  rw [← h.hx,hq,zero_add,ld_pow (h.hp i)] at he
  rw [ld] at he
  rw [(div_eq_iff (h.xnz i)).mp he]
  norm_num
  ring

def rho (x : Fin 6 → K) (a b : K) := 17 * (1 - beta x a b)

lemma CommonRate.ldW (hc : CommonRate x g a b) (h : Data p x σ) (n : Normal x g)
    {i : Fin 6} (hi : W x g a b i ≠ 0) (D : Derivation ℚ K K) :
    ld D (W x g a b i) = theta x a b D + rho x a b * ld D (p i) := by
  rw [ld,div_eq_iff hi,hc.dW n,h.xdif]
  unfold W rho
  ring

lemma Normal.sumW (n : Normal x g) (a b : K) : ∑ i, W x g a b i = 0 := by
  simp only [W,gap,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
    n.hxsum,n.hgsum,mul_zero,sub_zero]

lemma Normal.sumWd (n : Normal x g) (h : Data p x σ) (a b : K)
    (D : Derivation ℚ K K) : ∑ i, W x g a b i * ld D (p i) = 0 := by
  have h0 : ∑ i, D (x i) = 0 := by rw [← map_sum,n.hxsum,map_zero]
  have h1 : ∑ i, gap x g a b i * D (x i) = 0 := by
    simp only [gap,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
      h0,n.hdg D,mul_zero,sub_zero]
  apply mul_left_cancel₀ (show (17:K) ≠ 0 by norm_num)
  rw [Finset.mul_sum,mul_zero,← h1]
  apply Finset.sum_congr rfl
  intro i _
  rw [W,h.xdif]
  ring

lemma Normal.nzW (n : Normal x g) (h : Data p x σ) (hb : beta x a b ≠ 0)
    (i j : Fin 6) (hij : i ≠ j) : W x g a b i ≠ 0 ∨ W x g a b j ≠ 0 := by
  by_cases hi : W x g a b i = 0
  · right
    intro hj
    have ei := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (h.xnz i))
    have ej := sub_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (h.xnz j))
    exact hij (n.hginj (mul_left_cancel₀ hb (ei.symm.trans ej)))
  exact Or.inl hi

end Energy44

end
end

-- EDeg
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

variable {a b : K}

lemma CommonRate.flat (hc : CommonRate x g a b) (h : Data p x σ)
    (n : Normal x g) (hb : beta x a b = 0) : a = 0 ∧ b = 0 := by
  have ha : alpha x a = 0 := by
    by_contra h0
    have he : ∀ D : Derivation ℚ K K, D (g 2 / alpha x a) =
        ld D (x 2) - ld D (x 0) := by
      intro D
      have hh := hc.full n D 2
      rw [gap,hb,zero_mul,sub_zero] at hh
      have hd : D (g 2) - g 2 * theta x a b D =
          alpha x a * (ld D (x 2) - ld D (x 0)) := by
        have hx := h.xnz 0
        have hy := h.xnz 2
        unfold ld alpha
        unfold alpha at hh
        field_simp
        linear_combination hh
      rw [D.leibniz_div,hc.dalpha n,hb,zero_mul,zero_mul,sub_zero]
      simp only [smul_eq_mul]
      field_simp
      linear_combination hd
    apply h.no_log (div_ne_zero (h.xnz 2) (h.xnz 0)) (z := g 2 / alpha x a)
    · obtain ⟨D,d0,_,d2⟩ := n.basis3 (i := 2) (by unfold Tail; decide) 0 0 (x 2)
      refine ⟨D,?_⟩
      rw [he,ld,ld,d0,d2,zero_div,sub_zero,div_self (h.xnz 2)]
    · intro D
      rw [he,← ld_div (h.xnz 2) (h.xnz 0)]
      rfl
  have ha' := (mul_eq_zero.mp ha).resolve_left (h.xnz 0)
  rw [beta,ha',mul_zero,zero_add] at hb
  exact ⟨ha',(mul_eq_zero.mp hb).resolve_left (h.xnz 1)⟩

lemma CommonRate.weighted_flat (hc : CommonRate x g a b) (h : Data p x σ)
    (n : Normal x g) (hb : beta x a b = 0) : Weighted p σ := by
  obtain ⟨rfl,rfl⟩ := hc.flat h n hb
  have he : ∀ i, ∃ q : ℚ, g i = q := by
    intro i
    apply h.rational
    intro D
    apply mul_right_cancel₀ (h.xnz i)
    rw [hc.full n]
    simp [theta, gap,alpha,beta]
  choose q hq using he
  have hi : Function.Injective q := by
    intro i j e
    apply n.hginj
    rw [hq,hq,e]
  refine ⟨17,fun i => q i * σ i,by decide,?_,?_,?_⟩
  · intro i j hij
    by_cases h0 : q i = 0
    · exact Or.inr (mul_ne_zero ((hi.ne hij).symm.trans_eq h0) (h.hσ j))
    exact Or.inl (mul_ne_zero h0 (h.hσ i))
  · intro _ i j hij eq
    apply hi.ne hij
    apply mul_right_cancel₀ (mul_ne_zero (h.hσ i) (h.hσ j))
    linear_combination eq
  · rw [← n.hgsum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Rat.cast_mul,hq,h.hx,mul_assoc,show (17:ℤ) = ↑(17:ℕ) by rfl, zpow_natCast]

end Energy44

end
end

-- EWeighted
section
noncomputable section
namespace Energy44

variable {K : Type} [Field K] [CharZero K] {x g p : Fin 6 → K} {σ : Fin 6 → ℚ}

variable {a b : K}

omit [CharZero K] in
lemma nz_pair {w : Fin 6 → K} (hw : ∀ i j, i ≠ j → w i ≠ 0 ∨ w j ≠ 0) :
    ∃ i j, i ≠ j ∧ w i ≠ 0 ∧ w j ≠ 0 := by
  by_cases h0 : w 0 = 0
  · exact ⟨1,2,by decide,(hw 0 1 (by decide)).resolve_left (not_not.mpr h0),
      (hw 0 2 (by decide)).resolve_left (not_not.mpr h0)⟩
  rcases hw 1 2 (by decide) with h1|h2
  · exact ⟨0,1,by decide,h0,h1⟩
  exact ⟨0,2,by decide,h0,h2⟩

lemma CommonRate.power (hc : CommonRate x g a b) (h : Data p x σ)
    (n : Normal x g) (hb : beta x a b ≠ 0) :
    ∃ (r : ℤ), rho x a b = (r:K) := by
  obtain ⟨i,j,hij,hi,hj⟩ := nz_pair (n.nzW h hb)
  obtain ⟨q,hq⟩ := h.rational (hc.dbeta n)
  have he : rho x a b = (↑(17 * (1-q) : ℚ):K) := by
    rw [rho,hq]
    norm_cast
  rw [he]
  apply h.int_rate hij (div_ne_zero hi hj)
  intro D
  rw [ld_div hi hj,ld_div (h.hp _) (h.hp _),hc.ldW h n hi,hc.ldW h n hj,←he]
  ring

lemma CommonRate.coefficients (hc : CommonRate x g a b) (h : Data p x σ)
    (n : Normal x g) (hb : beta x a b ≠ 0) (r : ℤ) (hr : rho x a b = (r:K)) :
    ∃ (L : K) (c : Fin 6 → ℚ), L ≠ 0 ∧ ∀ i, W x g a b i = L * ((c i:K)*p i^r) := by
  obtain ⟨_,j,_,_,hj⟩ := nz_pair (n.nzW h hb)
  have hv : ∀ i, p i ^ r ≠ 0 := fun i => zpow_ne_zero r (h.hp i)
  let L := W x g a b j / p j ^ r
  have hL : L ≠ 0 := div_ne_zero hj (hv j)
  have hd (D : Derivation ℚ K K) (i : Fin 6) (hi : W x g a b i ≠ 0) :
      ld D (W x g a b i / p i ^ r) = theta x a b D := by
    rw [ld_div hi (hv i),hc.ldW h n hi,ld_zpow (h.hp _),hr,add_sub_cancel_right]
  have he (i : Fin 6) : ∃ q : ℚ, W x g a b i = L * ((q:K)*p i^r) := by
    by_cases hi : W x g a b i = 0
    · exact ⟨0,by simp [hi]⟩
    have hh : ∀ D : Derivation ℚ K K, D ((W x g a b i / p i ^ r) / L) = 0 := by
      intro D
      apply ld_zero (div_ne_zero (div_ne_zero hi (hv i)) hL) D
      rw [ld_div (div_ne_zero hi (hv i)) hL,hd D i hi,show ld D L = _ from hd D j hj,sub_self]
    obtain ⟨q,hq⟩ := h.rational hh
    refine ⟨q,?_⟩
    rw [(div_eq_iff (hv i)).mp ((div_eq_iff hL).mp hq)]
    ring
  choose c hC using he
  exact ⟨L,c,hL,hC⟩

theorem weighted (h : Data p x σ) (n : Normal x g) : Weighted p σ := by
  obtain ⟨a,b,hc⟩ := n.common
  by_cases hb : beta x a b = 0
  · exact hc.weighted_flat h n hb
  obtain ⟨r,hr⟩ := hc.power h n hb
  obtain ⟨L,c,hL,hW⟩ := hc.coefficients h n hb r hr
  have hne : ∀ i j, i ≠ j → c i ≠ 0 ∨ c j ≠ 0 := by
    intro i j hij
    apply (n.nzW h hb i j hij).imp
    · intro hi e; exact hi (by simp [hW,e])
    · intro hj e; exact hj (by simp [hW,e])
  refine ⟨r,c,?_,hne,?_,?_⟩
  · rintro rfl
    have h0 : ∀ D : Derivation ℚ K K, ∑ i, (c i:K) * ld D (p i) = 0 := by
      intro D
      apply mul_left_cancel₀ hL
      rw [Finset.mul_sum,mul_zero,← n.sumWd h a b D]
      simp only [hW,zpow_zero,mul_one,mul_assoc]
    have hall := h.ld_independent c h0
    exact (hne 0 1 (by decide)).elim (fun t => t (hall 0)) (fun t => t (hall 1))
  · intro hr'
    rw [hr',rho] at hr
    norm_num at hr
    exact (hb hr).elim
  · apply mul_left_cancel₀ hL
    rw [Finset.mul_sum,mul_zero,← n.sumW a b]
    simp only [hW]

end Energy44

end
end
