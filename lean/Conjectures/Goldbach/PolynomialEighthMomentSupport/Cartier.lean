import Mathlib
import Conjectures.Goldbach.PolynomialEighthMomentSupport.Congruences
import Conjectures.Goldbach.PolynomialTripleCollisions

-- CartierBasic
section
/-! Ordered Cartier projections, with no characteristic hypothesis in
the definition so that the same expression can be reduced modulo p. -/
namespace Cartier

def one (p : ℕ) {A : Type} [Sub A] (D : A → A) (f : A) : A :=
  f - D^[p-1] f

def project (p : ℕ) {I A : Type} [Sub A] (D : I → A → A) (L : List I) (f : A) : A :=
  L.foldr (fun i => one p (D i)) f

@[simp] theorem project_nil (p : ℕ) {I A : Type} [Sub A] (D : I → A → A) (f : A) :
    project p D [] f = f := rfl

@[simp] theorem project_cons (p : ℕ) {I A : Type} [Sub A] (D : I → A → A)
    (i : I) (L : List I) (f : A) :
    project p D (i :: L) f = one p (D i) (project p D L f) := rfl

end Cartier

end

-- CartierCoord
section
namespace Cartier
noncomputable section
variable {F H I : Type} [Field F] [Field H] [CharZero F] [CharZero H] [Algebra F H]
    {t u : I → H}

def euler (ht : IsTranscendenceBasis F t) (i : I) : Derivation F H H :=
  (t i) • BLRowDeriv.partialD ht i

def proj (ht : IsTranscendenceBasis F t) (L : List I) (P : ℕ → ℕ) (f : ℕ → H) : ℕ → H :=
  fun n => project (P n) (fun i => ⇑(euler ht i)) L (f n)

def J (ht : IsTranscendenceBasis F t) (_hu : IsTranscendenceBasis F u) : Matrix I I H :=
  Matrix.of fun i j => euler ht i (u j) / u j

end
end Cartier

end

-- CartierEuler
section
/-! The one-dimensional Cartier calculation over arbitrary commutative
rings of prime characteristic. The Euler derivation need not have a
coordinate in the ring. -/
namespace Cartier
open Finset Polynomial
noncomputable section

section Spectrum
variable (p : ℕ) [Fact p.Prime]

private def weight (a : ZMod p) : Polynomial (ZMod p) :=
  1 - (X - C a)^(p-1)

private theorem partition : (∑ a : ZMod p, weight p a) = 1 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (Function.injective_id (α := ZMod p))
  · intro i
    rw [eval_finsetSum, sum_eq_single i]
    · simp [weight,show p-1 ≠ 0 by omega]
    · intro j _ h
      simp [weight,ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h.symm)]
    · simp
  · rw [ZMod.card, natDegree_one]
    refine max_lt ((natDegree_sum_le_of_forall_le _ (weight p) (n := p-1) ?_).trans_lt
      (by omega)) (by omega)
    intro a _
    unfold weight
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_one,natDegree_pow,natDegree_X_sub_C,mul_one]
    omega

private theorem shift (a : ZMod p) :
    (X - C a) * weight p a = (X - X ^ p : Polynomial (ZMod p)) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [weight,mul_sub,mul_one,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p),
    sub_pow_char,← map_pow,ZMod.pow_card]
  ring

private theorem spectral {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (T : Module.End (ZMod p) V) (ht : T^p = T) (x : V) :
    ∃ v : ZMod p → V, (∑ i, v i) = x ∧ ∀ i, T (v i) = i • v i := by
  refine ⟨fun i => (aeval T (weight p i)) x, ?_, ?_⟩
  · have h := congrArg (fun b : Module.End (ZMod p) V => b x)
      (congrArg (aeval T) (partition p))
    simpa only [map_sum, map_one, LinearMap.sum_apply, one_apply_eq_self] using h
  · intro i
    have h := congrArg (aeval T) (shift p i)
    rw [map_mul, map_sub, aeval_X, aeval_C, map_sub, aeval_X, map_pow, aeval_X, ht, sub_self] at h
    have h' := DFunLike.congr_fun h x
    apply sub_eq_zero.mp
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply,
      LinearMap.zero_apply] using h'

end Spectrum

variable {A : Type} [CommRing A] (p : ℕ) (D : Derivation ℤ A A)

def oneHom : A →+ A :=
  { toFun := one p D
    map_zero' := by
      have h : Function.Semiconj (fun _ : A => (0 : A)) D D :=
        fun _ => (map_zero D).symm
      have e := (h.iterate_right (p-1)) 0
      unfold one
      exact sub_eq_zero.mpr e
    map_add' := by
      intro x y
      have h (n : ℕ) : D^[n] (x+y) = D^[n] x + D^[n] y := by
        induction n with
        | zero => rfl
        | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
      unfold one
      rw [h]
      abel }

theorem one_eq (x : A) : oneHom p D x = one p D x := rfl

theorem one_mul_const {a : A} (ha : D a = 0) (x : A) :
    one p D (a*x) = a * one p D x := by
  have h (n : ℕ) : D^[n] (a*x) = a * D^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,D.leibniz,ha,
        smul_eq_mul,mul_zero,add_zero]
  unfold one
  rw [h,mul_sub]

theorem pow_const [CharP A p] (x : A) : D (x ^ p) = 0 := by
  rw [D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero A p, zero_mul]

variable [Fact p.Prime]

theorem one_const (x : A) (hx : D x = 0) : one p D x = x := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h (n : ℕ) : D^[n] 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  unfold one
  rw [show p-1 = (p-2)+1 by omega,Function.iterate_succ_apply,hx,h,sub_zero]

theorem one_deriv (hd : ∀ x, D^[p] x = D x) (x : A) : one p D (D x) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [one,← Function.iterate_succ_apply,show (p-1).succ=p by omega,hd,sub_self]

theorem deriv_one (hd : ∀ x, D^[p] x = D x) (x : A) : D (one p D x) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [one,map_sub,← Function.iterate_succ_apply' (⇑D) (p-1) x,show (p-1).succ=p by omega,hd,sub_self]

variable [CharP A p]

private theorem pair_zero (hd : ∀ x, D^[p] x = D x) (x y : A)
    (n k : ℕ) (hn : n = p-1) (hk : k < n) :
    oneHom p D (x^k * y^(n-k) * n.choose k * D x) +
      oneHom p D (x^(k+1) * y^(n-(k+1)) * n.choose (k+1) * D y) = 0 := by
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  have hu : IsUnit (((k+1 : ℕ) : A)) := by
    have hne : ((k+1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    simpa only [map_natCast] using hne.isUnit.map (algebraMap (ZMod p) A)
  have hc : (n.choose (k+1) : A) * ((k+1 : ℕ) : A) =
      (n.choose k : A) * ((n-k : ℕ) : A) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
  have he :
      ((k+1 : ℕ) : A) *
        (x^k * y^(n-k) * n.choose k * D x +
         x^(k+1) * y^(n-(k+1)) * n.choose (k+1) * D y) =
      D ((n.choose k : A) * (x^(k+1)*y^(n-k))) := by
    simp only [D.leibniz, D.leibniz_pow, D.map_natCast, smul_eq_mul, nsmul_eq_mul,
      mul_zero,add_zero,Nat.add_sub_cancel,show n-k-1 = n-(k+1) by omega]
    linear_combination (x^(k+1) * y^(n-(k+1)) * D y) * hc
  rw [← map_add]
  apply hu.mul_left_cancel
  rw [mul_zero,one_eq,← one_mul_const _ _ (D.map_natCast _),he,one_deriv p D hd]

private theorem add_log (hd : ∀ x, D^[p] x = D x) (x y : A) :
    oneHom p D ((x+y)^(p-1) * D (x+y)) =
      oneHom p D (x^(p-1) * D x) + oneHom p D (y^(p-1) * D y) := by
  let n := p-1
  let t (k : ℕ) := x^k * y^(n-k) * n.choose k
  have e : (x+y)^(p-1) = ∑ k ∈ range (n+1), t k := add_pow ..
  rw [e,map_add D,mul_add,map_add,sum_mul,sum_mul,map_sum,map_sum]
  rw [sum_range_succ, sum_range_succ' (fun k => oneHom p D (t k * D y))]
  have h : ∑ k ∈ range n, oneHom p D (t k * D x) +
      ∑ k ∈ range n, oneHom p D (t (k+1) * D y) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun k hk => pair_zero p D hd x y n k rfl (mem_range.mp hk)
  have h0 : t 0 = y^n := by simp [t]
  have hn : t n = x^n := by simp [t]
  rw [h0,hn]
  change _ = oneHom p D (x^n * D x) + oneHom p D (y^n * D y)
  rw [add_add_add_comm,h,zero_add]

theorem power_log (hd : ∀ x, D^[p] x = D x) (x : A) :
    one p D (x^(p-1) * D x) = (D x)^p := by
  let _ : Algebra (ZMod p) A := ZMod.algebra A p
  let T : Module.End (ZMod p) A := D.toLinearMap.toAddMonoidHom.toZModLinearMap p
  have ht : T^p = T := by
    apply LinearMap.ext
    intro y
    rw [pow_apply_eq_iterate]
    exact hd y
  let L : A →+ A :=
    { toFun := fun a => oneHom p D (a^(p-1) * D a)
      map_zero' := by rw [map_zero D,mul_zero,map_zero]
      map_add' := add_log p D hd }
  obtain ⟨v,hv,he⟩ := spectral p T ht x
  change L x = (D x)^p
  rw [← hv,map_sum,map_sum,sum_pow_char]
  apply sum_congr rfl
  intro i _
  let a := algebraMap (ZMod p) A i
  have ha : a^p = a := by unfold a; rw [← map_pow,ZMod.pow_card]
  have he' : D (v i) = a * v i := (he i).trans (Algebra.smul_def i (v i))
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  change one p D ((v i)^(p-1)*D (v i)) = (D (v i))^p
  have eq : (v i)^(p-1)*D (v i) = (D (v i))^p := by
    rw [he', mul_pow,ha,mul_left_comm,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [eq,one_const _ _ _ (pow_const ..)]

theorem log (hd : ∀ x, D^[p] x = D x) (u : Aˣ) :
    one p D (D (u : A) * (↑(u⁻¹) : A)) = (D (u : A) * (↑(u⁻¹) : A))^p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h : (↑(u⁻¹) : A)^p * ((u : A)^(p-1) * D (u : A)) =
      D (u : A) * (↑(u⁻¹) : A) := by
    conv_lhs => lhs; rw [show p = (p-1)+1 by omega,pow_succ]
    rw [mul_assoc, mul_left_comm (↑(u⁻¹) : A), ← mul_assoc, ← mul_pow,
      Units.inv_mul, one_pow, one_mul, mul_comm]
  conv_lhs => rw [← h,one_mul_const p D (pow_const ..),power_log p D hd]
  rw [mul_pow,mul_comm]

end
end Cartier

end

-- CartierProject
section
/-! Elementary properties of projections for commuting Euler derivations.
No ordering assumption or non-repetition assumption on the list is used. -/
namespace Cartier
noncomputable section

variable {A I : Type} [CommRing A] (p : ℕ) (D : I → Derivation ℤ A A)

abbrev run (L : List I) := project p (fun i => ⇑(D i)) L

def hom : List I → A →+ A
  | [] => AddMonoidHom.id A
  | i :: L => (oneHom p (D i)).comp (hom L)

theorem hom_apply (L : List I) (x : A) : hom p D L x = run p D L x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change one p (D i) (hom p D L x) = one p (D i) (run p D L x)
    rw [ih]

theorem run_nil (x : A) : run p D [] x = x := rfl
theorem run_cons (j : I) (L : List I) (x : A) :
    run p D (j :: L) x = one p (D j) (run p D L x) := rfl

theorem run_zero (L : List I) : run p D L 0 = 0 := by
  rw [← hom_apply,map_zero]

theorem run_mul (L : List I) {a : A} (ha : ∀ i, D i a = 0) (x : A) :
    run p D L (a*x) = a * run p D L x := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [run_cons,run_cons,ih,one_mul_const p (D i) (ha i)]

variable (cd : ∀ i j x, D i (D j x) = D j (D i x))
include cd

theorem run_commute (L : List I) (i : I) (x : A) :
    D i (run p D L x) = run p D L (D i x) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    have h : Function.Commute (D i) (D j) := cd i j
    rw [run_cons, run_cons, one, one, map_sub, h.iterate_right (p-1) _,ih]

variable [Fact p.Prime]

omit cd in
theorem run_const (L : List I) (x : A) (hx : ∀ i, D i x = 0) : run p D L x = x := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [run_cons,ih,one_const p (D i) x (hx i)]

theorem run_deriv (hd : ∀ i x, (D i)^[p] x = D i x) (L : List I)
    (i : I) (hi : i ∈ L) (x : A) : run p D L (D i x) = 0 := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [run_cons]
    rcases List.mem_cons.mp hi with h|h
    · subst j
      rw [← run_commute p D cd L i,one_deriv p (D i) (hd i)]
    · rw [ih h,one_const p (D j) 0 (map_zero _)]

theorem deriv_run (hd : ∀ i x, (D i)^[p] x = D i x) (L : List I)
    (i : I) (hi : i ∈ L) (x : A) : D i (run p D L x) = 0 := by
  rw [run_commute p D cd,run_deriv p D cd hd L i hi]

theorem exact_difference (L : List I) (a : I → A)
    (ha : ∀ i j, D i (a j) = D j (a i)) :
    ∃ x : A, ∀ i, a i = run p D L (a i) + D i x := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  induction L with
  | nil => exact ⟨0,fun i => by rw [run_nil,map_zero,add_zero]⟩
  | cons j L ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨(D j)^[p-2] (run p D L (a j)) + x,?_⟩
    intro i
    have h : Function.Commute (D i) (D j) := cd i j
    rw [run_cons,one,map_add,h.iterate_right (p-2) _,run_commute p D cd L i,ha i j,
      ← run_commute p D cd L j, ← Function.iterate_succ_apply,
      show (p-2).succ=p-1 by omega,← add_assoc,sub_add_cancel]
    exact hx i

variable [CharP A p]
theorem run_log (hd : ∀ i x, (D i)^[p] x = D i x) (L : List I)
    (i : I) (hi : i ∈ L) (u : Aˣ) :
    run p D L (D i (u : A) * (↑(u⁻¹) : A)) = (D i (u : A) * (↑(u⁻¹) : A))^p := by
  let z := D i (u : A) * (↑(u⁻¹) : A)
  have he : z = z^p + D i ((D i)^[p-2] z) := by
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    have h : z - (D i)^[p-1] z = z^p := log p (D i) (hd i) u
    rw [← Function.iterate_succ_apply' (⇑(D i)) (p-2) z,show (p-2).succ=p-1 by omega,
      ← h,sub_add_cancel]
  change run p D L z = z^p
  conv_lhs => rw [he, ← hom_apply, map_add, hom_apply, hom_apply]
  rw [run_deriv p D cd hd L i hi,add_zero,run_const p D L _ (fun j => pow_const p (D j) z)]

end
end Cartier

end

-- CartierDet
section
/-! The determinant with one exact column and the others closed is
a sum of derivatives. The proof pairs opposite permutations before
summing, including in characteristic two. -/
namespace Cartier
open Finset Matrix Equiv
noncomputable section

variable {A I : Type} [CommRing A] [DecidableEq I]

private theorem leibniz_prod (d : Derivation ℤ A A) (s : Finset I) (u : I → A) :
    d (∏ i ∈ s, u i) = ∑ i ∈ s, d (u i) * ∏ k ∈ s.erase i, u k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, d.leibniz, smul_eq_mul, smul_eq_mul,ih, mul_sum,
      sum_insert ha, erase_insert ha,add_comm, mul_comm _ (d (u a))]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [erase_insert_of_ne h.symm,prod_insert (fun e => ha (mem_of_mem_erase e))]
    ring

variable [Fintype I]
variable (D : I → Derivation ℤ A A)

/-- Each column represents a closed one-form. -/
def Closed (J : Matrix I I A) : Prop :=
  ∀ i k j, D i (J k j) = D k (J i j)

private def signA (σ : Perm I) : A := ((Perm.sign σ : ℤ) : A)

private theorem cancel_pair (J : Matrix I I A) (hJ : Closed D J)
    (j k : I) (hk : k ≠ j) :
    ∑ σ : Perm I, (signA σ : A) *
       (D (σ j) (J (σ k) k) *
         ∏ m ∈ (univ.erase j).erase k, J (σ m) m) = 0 := by
  apply sum_ninvolution (fun σ : Perm I => σ * swap j k)
  · intro σ
    have he : (∏ m ∈ (univ.erase j).erase k, J ((σ * swap j k) m) m) =
        ∏ m ∈ (univ.erase j).erase k, J (σ m) m := by
      apply prod_congr rfl
      intro m hm
      have h₁ := (mem_erase.mp hm).1
      have h₂ := (mem_erase.mp (mem_erase.mp hm).2).1
      rw [Perm.mul_apply,swap_apply_of_ne_of_ne h₂ h₁]
    rw [he,Perm.mul_apply,swap_apply_left,Perm.mul_apply,swap_apply_right,hJ (σ k) (σ j) k]
    simp [signA, Perm.sign_swap hk.symm]
  · intro σ _ he
    have e := DFunLike.congr_fun he j
    rw [Perm.mul_apply,swap_apply_left] at e
    exact hk (σ.injective e)
  · intro σ; exact mem_univ _
  · intro σ; simp [mul_assoc]

private theorem closed_cofactor (J : Matrix I I A) (hJ : Closed D J) (j : I) :
    ∑ σ : Perm I, (signA σ : A) *
      D (σ j) (∏ i ∈ univ.erase j, J (σ i) i) = 0 := by
  simp_rw [leibniz_prod, mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun k hk => cancel_pair D J hJ j k (mem_erase.mp hk).1

/-- Any additive functional vanishing on exact derivatives annihilates
the determinant when one column is exact and every other column closed. -/
theorem exact_column (J : Matrix I I A) (hJ : Closed D J) (j : I) (x : A)
    (P : A →+ A) (hp : ∀ i y, P (D i y) = 0) :
    P (J.updateCol j (fun i => D i x)).det = 0 := by
  let T (σ : Perm I) := ∏ i ∈ univ.erase j, J (σ i) i
  have h (σ : Perm I) :
      (∏ i, (J.updateCol j (fun k => D k x)) (σ i) i) = D (σ j) x * T σ := by
    rw [← mul_prod_erase _ _ (mem_univ j),updateCol_self]
    unfold T
    congr 1
    exact prod_congr rfl fun i hi => updateCol_ne (mem_erase.mp hi).1
  have e : (J.updateCol j (fun i => D i x)).det =
      ∑ σ : Perm I, D (σ j) ((signA σ : A) * (x * T σ)) := by
    rw [Matrix.det_apply']
    simp_rw [h]
    have h' (σ : Perm I) :
        D (σ j) ((signA σ : A) * (x * T σ)) =
        (signA σ : A) * (D (σ j) x * T σ) + x * ((signA σ : A) * D (σ j) (T σ)) := by
      have hs : D (σ j) (signA σ : A) = 0 := by
        unfold signA
        rw [← zsmul_one, Derivation.map_smul, Derivation.map_one_eq_zero, smul_zero]
      rw [Derivation.leibniz, Derivation.leibniz, hs]
      simp only [smul_eq_mul]
      ring
    simp_rw [h']
    rw [sum_add_distrib, ← mul_sum, show (∑ σ : Perm I, (signA σ : A) * D (σ j) (T σ)) = 0 from
      closed_cofactor D J hJ j, mul_zero,add_zero]
    rfl
  rw [e,map_sum]
  exact sum_eq_zero fun σ _ => hp _ _

theorem replace_det (J : Matrix I I A) (v : I → A) (j : I) :
    (J.updateCol j (fun i => ∑ k, J i k * v k)).det = J.det * v j := by
  have h : (fun i => ∑ k, J i k * v k) = J.mulVec v := rfl
  rw [h,← Matrix.cramer_apply,Matrix.cramer_eq_adjugate_mulVec,
    Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul]

end
end Cartier

end

-- CartierChange
section
/-! Cartier projection under a change of logarithmic coordinates.
The proof only uses closed columns, their Cartier classes, and the
Jacobian relation between the two systems of derivations. -/
namespace Cartier
open Finset Matrix
noncomputable section
variable {I A : Type} [Fintype I] [DecidableEq I] [CommRing A]

private theorem inv_unit (d : Derivation ℤ A A) (u : Aˣ) :
    d (↑(u⁻¹) : A) = -((↑(u⁻¹) : A) * ((↑(u⁻¹) : A) * d (u : A))) := by
  have h := congrArg d (Units.mul_inv u)
  rw [d.leibniz,d.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at h
  apply u.isUnit.mul_left_cancel
  rw [mul_neg,← mul_assoc, Units.mul_inv, one_mul]
  exact eq_neg_of_add_eq_zero_left h

omit [Fintype I] [DecidableEq I] in
private theorem closed_log (D : I → Derivation ℤ A A) (u : I → Aˣ)
    (J : Matrix I I A)
    (hJ : ∀ i j, J i j = D i (u j : A) * (↑((u j)⁻¹) : A))
    (cd : ∀ i j x, D i (D j x) = D j (D i x)) : Closed D J := by
  intro i k j
  rw [hJ,hJ,Derivation.leibniz,Derivation.leibniz,inv_unit,inv_unit,cd i k]
  simp only [smul_eq_mul]
  ring

private theorem replace_columns (D : I → Derivation ℤ A A)
    (P : A →+ A) (hp : ∀ i y, P (D i y) = 0)
    (J K : Matrix I I A) (hj : Closed D J) (hk : Closed D K)
    (h : ∀ j, ∃ x : A, ∀ i, J i j = K i j + D i x) :
    P J.det = P K.det := by
  let R (s : Finset I) : Matrix I I A := Matrix.of fun i j => if j ∈ s then K i j else J i j
  have hc (s : Finset I) : Closed D (R s) := by
    intro i k j
    by_cases e : j ∈ s
    · simpa only [R,of_apply,ite_eq_left e] using hk i k j
    · simpa only [R,of_apply,ite_eq_right e] using hj i k j
  have step (s : Finset I) : P J.det = P (R s).det := by
    induction s using Finset.induction_on with
    | empty =>
      have e : R ∅ = J := by ext; simp [R]
      rw [e]
    | @insert j s hj' ih =>
      obtain ⟨x,hx⟩ := h j
      let b := fun i => K i j
      let a := fun i => D i x
      have e : (R s).updateCol j (b+a) = R s := by
        have e' : b+a = (fun i => R s i j) := by
          funext i
          simp only [R, of_apply, ite_eq_right hj', hx, b, a, Pi.add_apply]
        rw [e', updateCol_eq_self]
      have e' : (R s).updateCol j b = R (insert j s) := by
        ext i k
        by_cases t : k = j
        · subst k
          rw [updateCol_self]; simp [R,b]
        · rw [updateCol_ne t]
          simp [R,t]
      calc
        _ = P (R s).det := ih
        _ = P ((R s).updateCol j (b+a)).det := congrArg (fun M : Matrix I I A => P M.det) e.symm
        _ = P (R (insert j s)).det := by
          rw [det_updateCol_add,e',map_add,show P ((R s).updateCol j a).det = 0 from
            exact_column D _ (hc s) j x P hp,add_zero]
  have e : R univ = K := by ext; simp [R]
  exact (step univ).trans (by rw [e])

private theorem change_weight (p : ℕ) [Fact p.Prime]
    (D E : I → Derivation ℤ A A) (J : Matrix I I A) (hc : Closed D J)
    (hr : ∀ i x, D i x = ∑ j, J i j * E j x)
    (P : A →+ A) (hp : ∀ i y, P (D i y) = 0) (L : List I) (f : A) :
    P (J.det * f) = P (J.det * run p E L f) := by
  have hp' : 1 < p := (Fact.out : p.Prime).one_lt
  have hz (i : I) (x : A) : P (J.det * E i x) = 0 := by
    have e : (fun j => D j x) = (fun j => ∑ k, J j k * E k x) := funext fun j => hr j x
    have h := exact_column D J hc i x P hp
    rw [e] at h
    rw [← replace_det J (fun j => E j x) i]
    exact h
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [ih,run_cons,one,show p-1=(p-2).succ by omega,Function.iterate_succ_apply',
        mul_sub,map_sub,hz,sub_zero]

theorem change_basis (p : ℕ) [Fact p.Prime] {I A : Type} [Fintype I] [DecidableEq I]
    [CommRing A] [CharP A p]
    (D E : I → Derivation ℤ A A) (u : I → Aˣ) (J : Matrix I I A)
    (hJ : ∀ i j, J i j = D i (u j : A) * (↑((u j)⁻¹) : A))
    (hd : ∀ i x, (D i)^[p] x = D i x) (he : ∀ i x, (E i)^[p] x = E i x)
    (cd : ∀ i j x, D i (D j x) = D j (D i x))
    (ce : ∀ i j x, E i (E j x) = E j (E i x))
    (hr : ∀ i x, D i x = ∑ j, J i j * E j x)
    (L : List I) (hL : ∀ i, i ∈ L) (f : A) :
    project p (fun i => D i) L (J.det * f) =
      J.det ^ p * project p (fun i => E i) L f := by
  have hc := closed_log D u J hJ cd
  have hz (i : I) (x : A) : hom p D L (D i x) = 0 :=
    (hom_apply p D L _).trans (run_deriv p D cd hd L i (hL i) x)
  let K := J.map (frobenius A p)
  have hk (i j : I) : K i j = J i j ^ p := rfl
  have hk' : Closed D K := by
    intro i k j
    rw [hk,hk,pow_const,pow_const]
  have hcol (j : I) : ∃ x : A, ∀ i, J i j = K i j + D i x := by
    obtain ⟨x,hx⟩ := exact_difference p D cd L (fun i => J i j) (fun i k => hc i k j)
    refine ⟨x,?_⟩
    intro i
    exact (hx i).trans (by rw [hk,hJ,run_log p D cd hd L i (hL i)])
  have hdet : run p D L J.det = J.det^p := by
    have e := replace_columns D (hom p D L) hz J K hc hk' hcol
    have h : K.det = J.det ^ p := ((frobenius A p).map_det J).symm
    rw [hom_apply,hom_apply,h,run_const p D L _ (fun i => pow_const p (D i) J.det)] at e
    exact e
  have hf (i : I) : D i (run p E L f) = 0 := by
    rw [hr]
    apply sum_eq_zero
    intro j _
    rw [deriv_run p E ce he L j (hL j),mul_zero]
  have h := change_weight p D E J hc hr (hom p D L) hz L f
  rw [hom_apply,hom_apply,mul_comm J.det (run p E L f),run_mul p D L hf J.det,hdet,
    mul_comm (run p E L f) (J.det^p)] at h
  exact h

end
end Cartier

end

-- CartierIterate
section
/-! Leibniz rule for the p-th iterate in prime characteristic. -/
namespace Cartier
open Finset

theorem leibniz_binomial {A : Type} [CommRing A] (D : Derivation ℤ A A) (n : ℕ) (x y : A) :
    D^[n] (x*y) =
    ∑ i ∈ range (n+1), D^[i] x * D^[n-i] y * (n.choose i : A) := by
  have add (m : ℕ) (a b : A) : D^[m] (a+b) = D^[m] a + D^[m] b := by
    induction m with
    | zero => rfl
    | succ m h => simp only [Function.iterate_succ_apply',h,map_add]
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    have e : D (x*y) = D x * y + x * D y := by rw [D.leibniz,smul_eq_mul,smul_eq_mul]; ring
    rw [Function.iterate_succ_apply,e,add,ih,ih, sum_range_succ' _ (n+1)]
    have hy :
        ∑ i ∈ range (n+1), D^[i] x * D^[n-i] (D y) * (n.choose i : A) =
        (∑ i ∈ range (n+1), D^[i+1] x * D^[n-(i+1)] (D y) * (n.choose (i+1) : A)) +
        x * D^[n] (D y) := by
      rw [sum_range_succ' _ n,sum_range_succ _ n]
      simp
    rw [hy,← add_assoc,←sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro i hi
      obtain h|h := (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt
      · subst i
        simp [Function.iterate_succ_apply]
      rw [Nat.choose_succ_succ,Nat.cast_add,mul_add,
        Nat.succ_sub_succ,show n-i=n-(i+1)+1 by omega,
        Function.iterate_succ_apply (⇑D) i x,
        Function.iterate_succ_apply (⇑D) (n-(i+1)) y]
    · simp [Function.iterate_succ_apply]

theorem leibniz_iterate (p : ℕ) [Fact p.Prime]
    {A : Type} [CommRing A] [CharP A p] (D : Derivation ℤ A A) (x y : A) :
    D^[p] (x*y) = D^[p] x * y + x * D^[p] y := by
  have hp : p.Prime := Fact.out
  rw [leibniz_binomial,sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp [add_comm]
  · intro i hi hi0
    rw [(CharP.cast_eq_zero_iff A p _).mpr (hp.dvd_choose_self hi0 (mem_range.mp hi)),mul_zero]

end Cartier

end

-- CartierBound
section
namespace Cartier
open Polynomial
open scoped Classical
noncomputable section

variable {I F H : Type} [Field F] [Field H] [CharZero H] [Algebra F H]

def base (t : I → H) (C : Set F) : Subalgebra ℤ H :=
  Algebra.adjoin ℤ (Set.range t ∪ (algebraMap F H) '' C)

omit [CharZero H] in
theorem base_le (t : I → H) (C : Set F) (S : Subalgebra ℤ H)
    (ht : ∀ i, t i ∈ S) (hc : ∀ c ∈ C, algebraMap F H c ∈ S) : base t C ≤ S := by
  apply Algebra.adjoin_le_iff.mpr
  rintro _ (⟨i,rfl⟩|⟨c,h,rfl⟩)
  · exact ht i
  · exact hc c h

omit [CharZero H] in
private theorem base_mono (t : I → H) {C E : Set F} (h : C ⊆ E) : base t C ≤ base t E :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono h))

omit [CharZero H] in
private theorem finite_base (t : I → H) (x : H) (hx : x ∈ Algebra.adjoin F (Set.range t)) :
    ∃ C : Set F, C.Finite ∧ x ∈ base t C := by
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact ⟨∅,Set.finite_empty,Algebra.subset_adjoin (Or.inl h)⟩
  | algebraMap r => exact ⟨{r},Set.finite_singleton r,Algebra.subset_adjoin
      (Or.inr ⟨r,Set.mem_singleton r,rfl⟩)⟩
  | add x y _ _ hx hy =>
    obtain ⟨C,hC,hx⟩ := hx
    obtain ⟨E,hE,hy⟩ := hy
    exact ⟨C ∪ E,hC.union hE,(base t (C ∪ E)).add_mem
      (base_mono t Set.subset_union_left hx) (base_mono t Set.subset_union_right hy)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C,hC,hx⟩ := hx
    obtain ⟨E,hE,hy⟩ := hy
    exact ⟨C ∪ E,hC.union hE,(base t (C ∪ E)).mul_mem
      (base_mono t Set.subset_union_left hx) (base_mono t Set.subset_union_right hy)⟩

private theorem simple {U : Subalgebra F H} (x : H) (hx : IsAlgebraic U x) :
    ∃ q : Polynomial U, aeval x q = 0 ∧ aeval x (derivative q) ≠ 0 := by
  obtain ⟨p,hp,he⟩ := hx
  have e : ∃ n : ℕ, ∃ q : Polynomial U, q ≠ 0 ∧ aeval x q = 0 ∧ q.natDegree = n :=
    ⟨_,p,hp,he,rfl⟩
  obtain ⟨q,hq,hqx,hqn⟩ := Nat.find_spec e
  have hdeg : q.natDegree ≠ 0 := by
    intro h
    have h' := eq_C_of_natDegree_eq_zero h
    rw [h',aeval_C] at hqx
    have h0 : q.coeff 0 = 0 := Subtype.ext hqx
    exact hq (h'.trans (by rw [h0,map_zero]))
  refine ⟨q,hqx,?_⟩
  intro h
  exact (not_lt_of_ge (Nat.find_min' e
    ⟨_,derivative_ne_zero.mpr hdeg,h,rfl⟩)) ((natDegree_derivative_lt hdeg).trans_eq hqn)

structure Seed (F : Type) [Field F] [Algebra F H] (t : I → H) (x : H) where
  constants : Set F
  finite : constants.Finite
  poly : Polynomial (base t constants)
  root : aeval x poly = 0
  simple : aeval x (derivative poly) ≠ 0

variable {t : I → H}

theorem seed_exists (ht : IsTranscendenceBasis F t) (x : H) : Nonempty (Seed F t x) := by
  let U := Algebra.adjoin F (Set.range t)
  obtain ⟨q,hq,hq'⟩ := simple (U:=U) x (ht.isAlgebraic.isAlgebraic x)
  choose C hC hc using fun i => finite_base (F:=F) t (q.coeff i).val (q.coeff i).property
  let E := ⋃ i ∈ (q.support : Set ℕ), C i
  have he : E.Finite := q.support.finite_toSet.biUnion fun i _ => hC i
  let V := base t E
  have hcoeff (i : ℕ) : (q.coeff i).val ∈ V := by
    by_cases hi : i ∈ q.support
    · exact base_mono t (Set.subset_biUnion_of_mem hi) (hc i)
    · rw [notMem_support_iff.mp hi]
      exact V.zero_mem
  let p := q.map (algebraMap U H)
  have hl : p ∈ lifts (algebraMap V H) := by
    apply (lifts_iff_coeff_lifts p).mpr
    intro i
    exact ⟨⟨_,hcoeff i⟩,(coeff_map (algebraMap U H) i).symm⟩
  obtain ⟨r,hr⟩ := hl
  change r.map (algebraMap V H) = q.map (algebraMap U H) at hr
  refine ⟨⟨E,he,r,?_,?_⟩⟩
  · rw [← aeval_map_algebraMap H,hr,aeval_map_algebraMap]
    exact hq
  · rw [← aeval_map_algebraMap H,← derivative_map,hr,derivative_map,aeval_map_algebraMap]
    exact hq'

section Model
variable {u : I → H} {x : H}

def Seed.den (w : Seed F t x) : H := aeval x (derivative w.poly)

def Seed.extra (w : Seed F t x) : Set H :=
  insert w.den⁻¹ ((algebraMap F H) '' w.constants)

omit [CharZero H] in
theorem Seed.den_mem (w : Seed F t x) {U : Subalgebra ℤ H}
    (hx : x ∈ U) (ht : ∀ i, t i ∈ U)
    (hc : ∀ c ∈ w.constants, algebraMap F H c ∈ U) : w.den ∈ U := by
  have l := base_le t w.constants U ht hc
  suffices ∀ q : Polynomial (base t w.constants), aeval x q ∈ U from this _
  intro q
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
  | monomial i a =>
    rw [aeval_monomial]
    exact U.mul_mem (l a.property) (U.pow_mem hx _)

structure Model (F : Type) [Field F] [Algebra F H] (t u : I → H)
    (X : Set H) (S : Subalgebra ℤ H) : Prop where
  le : X ⊆ S
  left : ∀ i, t i ∈ X
  right : ∀ i, u i ∈ X
  coverT : ∀ x ∈ X, ∃ w : Seed F t x, w.extra ⊆ S
  coverU : ∀ x ∈ X, ∃ w : Seed F u x, w.extra ⊆ S
  gen : ∀ U : Subalgebra ℤ H, X ⊆ U →
    (∀ c : F, algebraMap F H c ∈ S → algebraMap F H c ∈ U) →
    (∀ x ∈ U, x⁻¹ ∈ S → x⁻¹ ∈ U) → S ≤ U

omit [CharZero H] in
theorem Model.flip {X : Set H} {S : Subalgebra ℤ H} (m : Model F t u X S) :
    Model F u t X S :=
  ⟨m.le,m.right,m.left,m.coverU,m.coverT,m.gen⟩

theorem model_exists [Finite I] (ht : IsTranscendenceBasis F t)
    (hu : IsTranscendenceBasis F u) (S₀ : Subalgebra ℤ H) (hs : S₀.FG) :
    ∃ (X : Set H) (S : Subalgebra ℤ H), S.FG ∧ S₀ ≤ S ∧ Model F t u X S := by
  obtain ⟨B,hB,h₀⟩ := Subalgebra.fg_def.mp hs
  let X := B ∪ (Set.range t ∪ Set.range u)
  have hX : X.Finite := hB.union ((Set.finite_range t).union (Set.finite_range u))
  have hT (i) : t i ∈ X := Or.inr (Or.inl ⟨i,rfl⟩)
  have hU (i) : u i ∈ X := Or.inr (Or.inr ⟨i,rfl⟩)
  let w (x : H) := Classical.choice (seed_exists ht x)
  let z (x : H) := Classical.choice (seed_exists hu x)
  let Y := X ∪ (⋃ x ∈ X, (w x).extra ∪ (z x).extra)
  let S := Algebra.adjoin ℤ Y
  have hY : Y.Finite := hX.union (hX.biUnion fun x _ =>
    (((w x).finite.image _).insert _).union (((z x).finite.image _).insert _))
  have hxS : X ⊆ S := fun _ h => Algebra.subset_adjoin (Or.inl h)
  have he (x) (hx : x ∈ X) : (w x).extra ∪ (z x).extra ⊆ S :=
    fun _ h => Algebra.subset_adjoin (Or.inr (Set.mem_biUnion hx h))
  refine ⟨X,S,Subalgebra.fg_def.mpr ⟨Y,hY,rfl⟩,?_,hxS,hT,hU,
    fun x h => ⟨w x,fun _ a => he x h (Or.inl a)⟩,
    fun x h => ⟨z x,fun _ a => he x h (Or.inr a)⟩,?_⟩
  · rw [← h₀]
    exact Algebra.adjoin_le_iff.mpr (fun _ h => hxS (Or.inl h))
  intro U hXU hc hi
  have keep (v : I → H) (hv : ∀ i, v i ∈ X)
      (x : H) (hx : x ∈ X) (r : Seed F v x) (hr : r.extra ⊆ S) : r.extra ⊆ U := by
    rintro _ (h|⟨a,ha,rfl⟩)
    · rw [h]
      refine hi _ (r.den_mem (hXU hx) (fun i => hXU (hv i)) ?_) (hr (Or.inl rfl))
      exact fun c h => hc c (hr (Or.inr ⟨c,h,rfl⟩))
    · exact hc a (hr (Or.inr ⟨a,ha,rfl⟩))
  apply Algebra.adjoin_le_iff.mpr
  intro a ha
  rcases ha with ha|ha
  · exact hXU ha
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp ha
  rcases h with h|h
  · exact keep t hT x hx (w x) (fun _ b => he x hx (Or.inl b)) h
  · exact keep u hU x hx (z x) (fun _ b => he x hx (Or.inr b)) h

end Model

end
end Cartier

namespace Cartier
open Polynomial
open scoped Classical
noncomputable section

variable {I F H : Type} [Field F] [Field H] [Algebra F H]
  {t u : I → H} {X : Set H} {S : Subalgebra ℤ H}

def diff (S : Subalgebra ℤ H) (d : Derivation F H H) : Subalgebra ℤ H := {
  carrier := {x | x ∈ S ∧ d x ∈ S}, add_mem' := fun {a b} ha hb => ⟨S.add_mem ha.1 hb.1,by
    rw [map_add]; exact S.add_mem ha.2 hb.2⟩
  one_mem' := ⟨S.one_mem,by rw [d.map_one_eq_zero]; exact S.zero_mem⟩
  zero_mem' := ⟨S.zero_mem,by rw [map_zero]; exact S.zero_mem⟩
  mul_mem' := fun {a b} ha hb => ⟨S.mul_mem ha.1 hb.1,by
    rw [d.leibniz,smul_eq_mul,smul_eq_mul]
    exact S.add_mem (S.mul_mem ha.1 hb.2) (S.mul_mem hb.1 ha.2)⟩
  algebraMap_mem' := fun n => ⟨S.algebraMap_mem n,by
    change d (n : H) ∈ S
    rw [← zsmul_one,Derivation.map_smul_of_tower, d.map_one_eq_zero,smul_zero]
    exact S.zero_mem⟩ }

def Stable (S : Subalgebra ℤ H) (d : Derivation F H H) : Prop :=
  ∀ x ∈ S, d x ∈ S

private theorem dpoly (d : Derivation F H H) (B : Subalgebra ℤ H)
    (hb : B ≤ diff S d) {x : H} (hx : x ∈ S) (q : Polynomial B) :
    d (aeval x q) - aeval x (derivative q) * d x ∈ S := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add,map_add,map_add,map_add]
    convert S.add_mem ha hb using 1
    ring
  | monomial n a =>
    have ha : d (algebraMap B H a) ∈ S := (hb a.property).2
    rw [aeval_monomial,derivative_monomial,aeval_monomial,d.leibniz,d.leibniz_pow,
      map_mul,map_natCast,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul]
    convert S.mul_mem (S.pow_mem hx n) ha using 1
    ring

theorem Model.stable (m : Model F t u X S) (d : Derivation F H H)
    (h : ∀ i, d (t i) ∈ S) : Stable S d := by
  have hc (c : F) (h : algebraMap F H c ∈ S) : algebraMap F H c ∈ diff S d :=
    ⟨h,by rw [d.map_algebraMap]; exact S.zero_mem⟩
  have hi (x : H) (h : x ∈ diff S d) (hx : x⁻¹ ∈ S) : x⁻¹ ∈ diff S d := by
    refine ⟨hx,?_⟩
    rw [d.leibniz_inv,smul_eq_mul]
    exact S.mul_mem (S.neg_mem (S.pow_mem hx _)) h.2
  suffices h' : X ⊆ diff S d from fun _ hx => (m.gen _ h' hc hi hx).2
  intro x hx
  obtain ⟨r,hr⟩ := m.coverT x hx
  have hb : base t r.constants ≤ diff S d :=
    base_le _ _ _ (fun i => ⟨m.le (m.left i),h i⟩)
      (fun c h => hc c (hr (Or.inr ⟨c,h,rfl⟩)))
  have he := dpoly d _ hb (m.le hx) r.poly
  rw [r.root,map_zero,zero_sub] at he
  have hi' := S.mul_mem (show r.den⁻¹ ∈ S from hr (Or.inl rfl)) (S.neg_mem he)
  rw [Seed.den,neg_neg,← mul_assoc,inv_mul_cancel₀ r.simple,one_mul] at hi'
  exact ⟨m.le hx,hi'⟩

variable [CharZero H] [DecidableEq I]

theorem euler_apply (ht : IsTranscendenceBasis F t) (i j : I) :
    euler ht i (t j) = if i = j then t j else 0 := by
  change t i * BLRowDeriv.partialD ht i (t j) = _
  rw [BLRowDeriv.partial_apply]
  split <;> simp_all

theorem Model.euler_stable (m : Model F t u X S) (ht : IsTranscendenceBasis F t)
    (i : I) : Stable S (euler ht i) := by
  apply m.stable
  intro j
  rw [euler_apply]
  split
  · exact m.le (m.left _)
  · exact S.zero_mem

end
end Cartier

namespace Cartier
open Filter
noncomputable section
variable {F H I : Type} [Field F] [Field H] [Algebra F H] [CharZero H] {t : I → H}

abbrev sys (ht : IsTranscendenceBasis F t) (i : I) : Derivation ℤ H H :=
  (euler ht i).restrictScalars ℤ

def small (S : Subalgebra ℤ H) (p : ℕ) (x : H) : Prop := ∃ y ∈ S, x = (p : H) * y

section Single
variable {S : Subalgebra ℤ H} {p : ℕ} {x y : H}

omit [CharZero H] in
theorem small.zero (S : Subalgebra ℤ H) (p : ℕ) : small S p 0 :=
  ⟨0,S.zero_mem,by rw [mul_zero]⟩

omit [CharZero H] in
theorem small.sub (h : small S p x) (h' : small S p y) : small S p (x-y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  exact ⟨u-v,S.sub_mem hu hv,(mul_sub ..).symm⟩

omit [CharZero H] in
theorem small.add (h : small S p x) (h' : small S p y) : small S p (x+y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := h'
  exact ⟨u+v,S.add_mem hu hv,(mul_add ..).symm⟩

omit [CharZero H] in
theorem small.mul (h : small S p x) (hy : y ∈ S) : small S p (x*y) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u*y,S.mul_mem hu hy,mul_assoc ..⟩

omit [CharZero H] in
theorem small.deriv (h : small S p x) (d : Derivation F H H) (hd : Stable S d) :
    small S p (d x) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨d u,hd u hu,by rw [d.leibniz,d.map_natCast,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]⟩

omit [CharZero H] in
theorem stable_iter (d : Derivation F H H) (hd : Stable S d) (m : ℕ)
    (h : x ∈ S) : d^[m] x ∈ S := by
  induction m with
  | zero => exact h
  | succ m ih => rw [Function.iterate_succ_apply']; exact hd _ ih

omit [CharZero H] in
theorem iter_error (d : Derivation F H H) (hd : Stable S d)
    (g : H) (hg : small S p (d g)) (m : ℕ) (hy : y ∈ S) (h : small S p (x - g*y)) :
    small S p (d^[m] x - g*d^[m] y) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have e := (ih.deriv d hd).add (hg.mul (stable_iter d hd m hy))
    rw [map_sub,d.leibniz,smul_eq_mul,smul_eq_mul] at e
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    convert e using 1
    ring

variable {ht : IsTranscendenceBasis F t} (hs : ∀ i, Stable S (euler ht i))
include hs

theorem run_mem (L : List I) (p : ℕ) (h : x ∈ S) : run p (sys ht) L x ∈ S := by
  induction L with
  | nil => exact h
  | cons i L ih => exact S.sub_mem ih (stable_iter (euler ht i) (hs i) (p-1) ih)

theorem run_error (g : H) (hg : ∀ i, small S p (euler ht i g)) (L : List I)
    (hx : x ∈ S) : small S p (run p (sys ht) L (g*x) - g*run p (sys ht) L x) := by
  induction L with
  | nil => rw [run_nil,run_nil,sub_self]; exact small.zero ..
  | cons i L ih =>
    rw [run_cons,run_cons,one,one]
    have e := ih.sub (iter_error (euler ht i) (hs i) g (hg i) (p-1)
      (run_mem hs L p hx) ih)
    change small S p
      ((run p (sys ht) L (g*x) - (euler ht i)^[p-1] (run p (sys ht) L (g*x))) -
       g * (run p (sys ht) L x - (euler ht i)^[p-1] (run p (sys ht) L x)))
    convert e using 1
    ring

end Single

variable [Fintype I] (ht : IsTranscendenceBasis F t)
    (L : List I) (P : ℕ → ℕ) (f g : ℕ → H)

omit [Fintype I] in
theorem add_proj :
    proj ht L P (fun n => f n + g n) = fun n => proj ht L P f n + proj ht L P g n := by
  funext n
  have h := map_add (hom (P n) (sys ht) L) (f n) (g n)
  simp only [hom_apply] at h
  exact h

theorem bounded_proj (hf : CE.Bounded f) : CE.Bounded (proj ht L P f) := by
  classical
  obtain ⟨U,hu,hf⟩ := hf
  obtain ⟨X,S,hs,hl,h⟩ := model_exists ht ht U hu
  exact ⟨S,hs,hf.mono fun n hn => run_mem (h.euler_stable ht) L (P n) (hl hn)⟩

theorem proj_cong (h : CE.Cong P f g) : CE.Cong P (proj ht L P f) (proj ht L P g) := by
  classical
  obtain ⟨U,hu,hf⟩ := h
  obtain ⟨X,S,hs,hl,hm⟩ := model_exists ht ht U hu
  refine ⟨S,hs,?_⟩
  filter_upwards [hf] with n hn
  obtain ⟨y,hy,e⟩ := hn
  change f n - g n = (P n : H) * y at e
  refine ⟨_,run_mem (hm.euler_stable ht) L (P n) (hl hy),?_⟩
  change run (P n) (sys ht) L (f n) - run (P n) (sys ht) L (g n) = _
  rw [← hom_apply,← hom_apply,← map_sub,e,hom_apply]
  exact run_mul _ _ _ (fun i => (sys ht i).map_natCast _) _

theorem mul_pow_ce (hf : CE.Bounded f) (hg : CE.Bounded g) :
    CE.Cong P (proj ht L P (fun n => g n ^ P n * f n))
      (fun n => g n ^ P n * proj ht L P f n) := by
  classical
  obtain ⟨U,hu,hf⟩ := hf
  obtain ⟨V,hv,hg⟩ := hg
  obtain ⟨X,S,hs,hl,hm⟩ := model_exists ht ht (U ⊔ V) (hu.sup hv)
  refine ⟨S,hs,?_⟩
  filter_upwards [hf,hg] with n hn hn'
  have hy : g n ∈ S := (le_sup_right.trans hl) hn'
  have hx : f n ∈ S := (le_sup_left.trans hl) hn
  refine run_error (hm.euler_stable ht) (g n ^ P n) ?_ L hx
  intro i
  refine ⟨_,S.mul_mem (S.pow_mem hy (P n - 1)) (hm.euler_stable ht i _ hy),?_⟩
  rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]

omit [Fintype I] in
theorem mul_ground (a : ℕ → F) :
    proj ht L P (fun n => algebraMap F H (a n) * f n) =
      fun n => algebraMap F H (a n) * proj ht L P f n := by
  funext n
  exact run_mul (P n) (sys ht) L (fun i => (euler ht i).map_algebraMap _) (f n)

theorem mul_proj_ce (hf : CE.Bounded f)
    (hg : ∀ i, CE.Vanish P (fun n => euler ht i (g n))) :
    CE.Cong P (proj ht L P (fun n => g n * f n))
      (fun n => g n * proj ht L P f n) := by
  classical
  obtain ⟨U,hu,hf⟩ := hf
  choose V hv hx using hg
  choose B hB h' using fun i => Subalgebra.fg_def.mp (hv i)
  let W := Algebra.adjoin ℤ (⋃ i, B i)
  have hw : W.FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_iUnion hB,rfl⟩
  obtain ⟨X,S,hs,hl,hm⟩ := model_exists ht ht (U ⊔ W) (hu.sup hw)
  have hvs (i : I) : V i ≤ S := by
    rw [← h' i]
    exact (Algebra.adjoin_mono (Set.subset_iUnion B i)).trans (le_sup_right.trans hl)
  refine ⟨S,hs,?_⟩
  filter_upwards [hf,eventually_all.mpr hx] with n h hn
  have hx : f n ∈ S := (le_sup_left.trans hl) h
  refine run_error (hm.euler_stable ht) (g n) ?_ L hx
  intro i
  obtain ⟨y,hy,e⟩ := hn i
  exact ⟨y,hvs i hy,e⟩

end
end Cartier

end

-- CartierCE
section
/-!
Euler derivations on a common finitely generated model, reduction modulo a
prime, and descent of the Cartier change-of-coordinates identity. In the
possibly zero quotient we separate the subsingleton case. In a nonzero
quotient the reductions need not be domains, so the simple-root argument
uses actual units throughout.
-/

namespace Cartier
open Polynomial
open scoped Classical
noncomputable section

variable {A B I F H : Type}
section Quotient
variable [CommRing A] [CommRing B] (p : ℕ)
abbrev modRing (A : Type) [CommRing A] (p : ℕ) := A ⧸ Ideal.span {(p : A)}
abbrev red (A : Type) [CommRing A] (p : ℕ) : A →+* modRing A p := Ideal.Quotient.mk _

theorem red_eq (x y : A) : red A p x = red A p y ↔ ∃ z : A, x - y = (p : A) * z :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem red_char [Fact p.Prime] [Nontrivial (modRing A p)] : CharP (modRing A p) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast (red A p),← map_zero (red A p),red_eq,sub_zero]
  exact ⟨1,(mul_one _).symm⟩

theorem red_onto : Function.Surjective (red A p) := Ideal.Quotient.mk_surjective

private def fromAdd (f : A → A) (ha : ∀ x y, f (x+y) = f x + f y)
    (hm : ∀ x y, f (x*y) = f x*y+x*f y) : Derivation ℤ A A :=
  let g : A →+ A := AddMonoidHom.mk' f ha
  Derivation.mk' g.toIntLinearMap (by
    intro x y
    change f (x*y) = x * f y + y * f x
    rw [hm]
    ring)

theorem descend (d : Derivation ℤ A A) :
    ∃ e : Derivation ℤ (modRing A p) (modRing A p),
      ∀ x, e (red A p x) = red A p (d x) := by
  let lift := Function.surjInv (red_onto (A:=A) p)
  let e (x) := red A p (d (lift x))
  have he (x) : e (red A p x) = red A p (d x) := by
    have h : red A p (lift (red A p x)) = red A p x :=
      Function.surjInv_eq (red_onto (A:=A) p) _
    obtain ⟨z,hz⟩ := (red_eq p _ _).mp h
    apply (red_eq p _ _).mpr
    exact ⟨d z, by rw [← map_sub,hz,d.leibniz,d.map_natCast,smul_eq_mul,
      smul_eq_mul,mul_zero,add_zero]⟩
  refine ⟨fromAdd e ?_ ?_,he⟩
  · intro x y
    obtain ⟨x,rfl⟩ := red_onto p x
    obtain ⟨y,rfl⟩ := red_onto p y
    rw [← map_add,he,he,he,map_add,map_add]
  · intro x y
    obtain ⟨x,rfl⟩ := red_onto p x
    obtain ⟨y,rfl⟩ := red_onto p y
    rw [← map_mul,he,he,he,d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    ring

def pDiff [Fact p.Prime] [CharP A p] (d : Derivation ℤ A A) : Derivation ℤ A A :=
  fromAdd (fun x => d^[p] x - d x) (by
    intro x y
    have h (n : ℕ) : d^[n] (x+y) = d^[n] x + d^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    rw [h,map_add]
    abel) (by
    intro x y
    rw [leibniz_iterate,d.leibniz,smul_eq_mul,smul_eq_mul]
    ring)

theorem pDiff_eigen [Fact p.Prime] [CharP A p] (d : Derivation ℤ A A)
    (x : A) (h : d x = 0 ∨ d x = x) : pDiff p d x = 0 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).pos
  have h' : d (d x) = d x := by
    rcases h with h|h
    · rw [h, map_zero]
    · rw [h,h]
  change d^[p] x - d x = 0
  apply sub_eq_zero.mpr
  have e : d^[p-1] (d x) = d x := Function.IsFixedPt.iterate h' _
  rwa [← Function.iterate_succ_apply,show (p-1).succ = p by omega] at e

end Quotient

variable [Field H] [Field F] [Algebra F H] {t u : I → H} {S : Subalgebra ℤ H}
variable {X : Set H}

private theorem chain [CommRing A] [CommRing B] (d : Derivation ℤ B B)
    (σ : A →+* B) (h : ∀ a, d (σ a) = 0) (x : B) (r : Polynomial A) :
    d (eval₂ σ x r) = eval₂ σ x (derivative r) * d x := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb => rw [eval₂_add,map_add,ha,hb,map_add,eval₂_add,add_mul]
  | monomial n a =>
    rw [eval₂_monomial,derivative_monomial,eval₂_monomial,d.leibniz,h,
      d.leibniz_pow,map_mul,map_natCast]
    simp only [smul_eq_mul,nsmul_eq_mul]
    ring

section Kernel
variable [CommRing A] (σ : S →+* A) (d : Derivation ℤ A A)

def killed : Subalgebra ℤ H := {
  carrier := {x | ∃ h : x ∈ S, d (σ ⟨x,h⟩) = 0}, add_mem' := by
    intro x y hx hy
    obtain ⟨hx,e⟩ := hx
    obtain ⟨hy,e'⟩ := hy
    refine ⟨S.add_mem hx hy,?_⟩
    change d (σ (⟨x,hx⟩+⟨y,hy⟩)) = 0
    rw [map_add,map_add,e,e',add_zero]
  one_mem' := ⟨S.one_mem,by change d (σ 1) = 0; rw [map_one,d.map_one_eq_zero]⟩
  zero_mem' := ⟨S.zero_mem,by change d (σ 0) = 0; rw [map_zero,map_zero]⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨hx,e⟩ := hx
    obtain ⟨hy,e'⟩ := hy
    refine ⟨S.mul_mem hx hy,?_⟩
    change d (σ (⟨x,hx⟩*⟨y,hy⟩)) = 0
    rw [map_mul,d.leibniz,e,e',smul_zero,smul_zero,add_zero]
  algebraMap_mem' := by
    intro n
    refine ⟨S.algebraMap_mem n,?_⟩
    change d (σ (n : S)) = 0
    rw [map_intCast,← zsmul_one,d.map_smul,d.map_one_eq_zero,smul_zero] }

theorem killed_of_mem {x : H} (h : x ∈ killed σ d) (hx : x ∈ S) :
    d (σ ⟨x,hx⟩) = 0 := by
  obtain ⟨_,e⟩ := h
  exact e

private theorem unit_red {x : H} (hx : x ∈ S) (h : x ≠ 0) (hi : x⁻¹ ∈ S) :
    IsUnit (σ ⟨x,hx⟩) := by
  have he : (⟨x,hx⟩ : S) * ⟨x⁻¹,hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h)
  exact (IsUnit.of_mul_eq_one _ he).map σ

private theorem killed_inv (x : H) (h : x ∈ killed σ d) (hi : x⁻¹ ∈ S) :
    x⁻¹ ∈ killed σ d := by
  by_cases hn : x = 0
  · rw [hn, inv_zero]; exact (killed σ d).zero_mem
  obtain ⟨hx,hx'⟩ := h
  have he : (⟨x,hx⟩ : S) * ⟨x⁻¹,hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  refine ⟨hi,?_⟩
  have h := congrArg d (congrArg σ he)
  rw [map_mul,map_one,d.leibniz,hx',smul_zero,add_zero,d.map_one_eq_zero,smul_eq_mul] at h
  exact (unit_red σ hx hn hi).mul_left_cancel (h.trans (mul_zero _).symm)

private theorem kill_seed {x : H} (w : Seed F t x) (hx : x ∈ S)
    (hw : w.extra ⊆ S) (hb : base t w.constants ≤ killed σ d) :
    x ∈ killed σ d := by
  let B := base t w.constants
  have hl : B ≤ S := by
    intro b h
    obtain ⟨h,_⟩ := hb h
    exact h
  let j := (Subalgebra.inclusion hl).toRingHom
  let v : S := ⟨x,hx⟩
  let e (q : Polynomial B) := eval₂ j v q
  have he (q : Polynomial B) : (e q : H) = aeval x q := by
    change S.val.toRingHom (eval₂ j v q) = _
    rw [hom_eval₂]
    rfl
  have e₀ : e w.poly = 0 := Subtype.ext ((he w.poly).trans w.root)
  have eu : IsUnit (σ (e (derivative w.poly))) := by
    apply unit_red σ (e (derivative w.poly)).property
    · rw [he]; exact w.simple
    · rw [he]; exact hw (Or.inl rfl)
  have hσ (a : B) : d ((σ.comp j) a) = 0 :=
    killed_of_mem σ d (hb a.property) (hl a.property)
  have h := chain d (σ.comp j) hσ (σ v) w.poly
  rw [← hom_eval₂,← hom_eval₂] at h
  change d (σ (e w.poly)) = σ (e (derivative w.poly)) * d (σ v) at h
  rw [e₀,map_zero,map_zero] at h
  exact ⟨hx,eu.mul_left_cancel (h.symm.trans (mul_zero _).symm)⟩

theorem Model.kill (m : Model F t u X S)
    (ht : ∀ i, d (σ ⟨t i,m.le (m.left i)⟩) = 0)
    (hc : ∀ (c : F) (h : algebraMap F H c ∈ S), d (σ ⟨_,h⟩) = 0)
    (x : S) : d (σ x) = 0 := by
  have h : S ≤ killed σ d := by
    apply m.gen (killed σ d) _ (fun c h => ⟨h,hc c h⟩) (killed_inv σ d)
    intro x hx
    obtain ⟨w,hw⟩ := m.coverT x hx
    apply kill_seed σ d w (m.le hx) hw
    apply base_le
    · exact fun i => ⟨m.le (m.left i),ht i⟩
    · intro c h
      have h' : algebraMap F H c ∈ S := hw (Or.inr ⟨c,h,rfl⟩)
      exact ⟨h',hc c h'⟩
  exact killed_of_mem σ d (h x.property) x.property

end Kernel

variable [CharZero H] [Fintype I]

private theorem zero_deriv (ht : IsTranscendenceBasis F t) (d : Derivation ℤ H H)
    (h : ∀ i, d (t i) = 0) (hc : ∀ c : F, d (algebraMap F H c) = 0)
    (x : H) : d x = 0 := by
  let U := Algebra.adjoin ℤ ({x} : Set H)
  have hu : U.FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton x,rfl⟩
  obtain ⟨X,S,_,hl,m⟩ := model_exists ht ht U hu
  exact m.kill S.val.toRingHom d h (fun c _ => hc c) ⟨x,hl (Algebra.subset_adjoin rfl)⟩

theorem euler_commute (ht : IsTranscendenceBasis F t) (i j : I) (x : H) :
    euler ht i (euler ht j x) = euler ht j (euler ht i x) := by
  let d := fromAdd (fun a => euler ht i (euler ht j a) - euler ht j (euler ht i a))
    (by intros; simp only [map_add]; abel)
    (by intros; simp only [Derivation.leibniz,smul_eq_mul,map_add]; ring)
  apply sub_eq_zero.mp
  apply zero_deriv ht d _ _ x
  · intro k
    change euler ht i (euler ht j (t k)) - euler ht j (euler ht i (t k)) = 0
    rw [euler_apply,euler_apply ht i k]
    split_ifs <;> simp_all [euler_apply]
  · intro c
    change euler ht i (euler ht j (algebraMap F H c)) -
      euler ht j (euler ht i (algebraMap F H c)) = 0
    simp only [Derivation.map_algebraMap,map_zero,sub_self]

theorem euler_expand (ht : IsTranscendenceBasis F t) (hu : IsTranscendenceBasis F u)
    (i : I) (x : H) : euler ht i x = ∑ j, J ht hu i j * euler hu j x := by
  let d := fromAdd (fun a => euler ht i a - ∑ j, J ht hu i j * euler hu j a)
    (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib]; abel)
    (by
      intro a b
      simp only [Derivation.leibniz,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum]
      simp only [mul_left_comm,mul_comm]
      ring)
  apply sub_eq_zero.mp
  apply zero_deriv hu d _ _ x
  · intro k
    change euler ht i (u k) - ∑ j, J ht hu i j * euler hu j (u k) = 0
    rw [Finset.sum_eq_single k]
    · simp [euler_apply,J,hu.1.ne_zero k]
    · intro j _ h
      simp [euler_apply,h]
    · simp
  · intro c
    change euler ht i (algebraMap F H c) -
      ∑ j, J ht hu i j * euler hu j (algebraMap F H c) = 0
    simp only [Derivation.map_algebraMap,mul_zero,Finset.sum_const_zero,sub_zero]

theorem proj_perm (ht : IsTranscendenceBasis F t) (L K : List I)
    (h : L.Perm K) (P : ℕ → ℕ) (f : ℕ → H) : proj ht L P f = proj ht K P f := by
  funext n
  let p := P n
  let D := sys ht
  change run p D L (f n) = run p D K (f n)
  induction h with
  | nil => rfl
  | cons i _ ih => rw [run_cons,run_cons,ih]
  | swap i j L =>
    let a := run p D L (f n)
    have h : Function.Commute (D j) (run p D [i]) :=
      run_commute p D (euler_commute ht) [i] j
    change one p (D j) (run p D [i] a) = run p D [i] (one p (D j) a)
    rw [one,one,h.iterate_left (p-1) _,← hom_apply,← hom_apply,← map_sub,hom_apply]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

omit [Fintype I] [CharZero H] in
theorem small_of_red (p : ℕ) (x y : S) (he : red S p x = red S p y) :
    small S p ((x : H) - y) := by
  obtain ⟨z,h⟩ := (red_eq p x y).mp he
  refine ⟨z,z.property,?_⟩
  have h' := congrArg S.val h
  rw [map_sub,map_mul,map_natCast] at h'
  exact h'

omit [Fintype I] in
theorem run_semiconj [CommRing A] [CommRing B] (p : ℕ)
    (d : I → Derivation ℤ A A) (e : I → Derivation ℤ B B) (σ : A →+* B)
    (h : ∀ i, Function.Semiconj σ (d i) (e i)) (L : List I) (x : A) :
    σ (run p d L x) = run p e L (σ x) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [run_cons,run_cons,one,one,map_sub,(h i).iterate_right _ _,ih]

variable [DecidableEq I] (m : Model F t u X S) (ht : IsTranscendenceBasis F t)

def inS (i : I) : Derivation ℤ S S :=
  fromAdd (fun x : S => ⟨_,m.euler_stable ht i _ x.property⟩)
    (fun x y => Subtype.ext (map_add (euler ht i) (x : H) (y : H)))
    (by
      intro x y
      apply Subtype.ext
      change euler ht i ((x : H)*y) = euler ht i x * y + (x : H) * euler ht i y
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      ring)

def onRed (p : ℕ) (i : I) : Derivation ℤ (modRing S p) (modRing S p) :=
  Classical.choose (descend p (inS m ht i))

variable (p : ℕ)

omit [Fintype I] in
theorem onRed_apply (i : I) (x : S) :
    onRed m ht p i (red S p x) = red S p (inS m ht i x) :=
  Classical.choose_spec (descend p (inS m ht i)) x

omit [Fintype I] in
theorem inS_run (L : List I) (x : S) :
    (↑(run p (inS m ht) L x) : H) = run p (sys ht) L (x : H) :=
  run_semiconj p _ _ S.val.toRingHom (fun _ _ => rfl) L x

omit [Fintype I] in
theorem onRed_run (L : List I) (x : S) :
    red S p (run p (inS m ht) L x) = run p (onRed m ht p) L (red S p x) :=
  run_semiconj p _ _ _ (fun i a => (onRed_apply m ht p i a).symm) L x

theorem onRed_commute (i j : I) (x : modRing S p) :
    onRed m ht p i (onRed m ht p j x) = onRed m ht p j (onRed m ht p i x) := by
  obtain ⟨x,rfl⟩ := red_onto p x
  simp only [onRed_apply]
  exact congrArg (red S p) (Subtype.ext (euler_commute ht i j x))

omit [Fintype I] in
theorem onRed_pow [Fact p.Prime] [CharP (modRing S p) p] (i : I) (x : modRing S p) :
    (onRed m ht p i)^[p] x = onRed m ht p i x := by
  obtain ⟨x,rfl⟩ := red_onto p x
  apply sub_eq_zero.mp
  apply m.kill (red S p) (pDiff p (onRed m ht p i)) _ _ x
  · intro j
    apply pDiff_eigen
    erw [onRed_apply m ht p i]
    by_cases h : i = j
    · exact Or.inr (congrArg (red S p) (Subtype.ext ((euler_apply ht i j).trans (ite_eq_left h))))
    · left
      rw [← map_zero (red S p)]
      exact congrArg (red S p) (Subtype.ext ((euler_apply ht i j).trans (ite_eq_right h)))
  · intro c h
    apply pDiff_eigen
    left
    erw [onRed_apply m ht p i,← map_zero (red S p)]
    exact congrArg (red S p) (Subtype.ext ((euler ht i).map_algebraMap c))

include m in
private theorem deriv_once [Fact p.Prime] (L : List I) (hL : ∀ i, i ∈ L)
    (i : I) (x : S) : small S p (euler ht i (run p (sys ht) L x)) := by
  let y := inS m ht i (run p (inS m ht) L x)
  have h : red S p y = red S p 0 := by
    rcases subsingleton_or_nontrivial (modRing S p) with h|h
    · exact Subsingleton.elim _ _
    have := red_char (A:=S) p
    unfold y
    rw [map_zero,← onRed_apply,onRed_run]
    exact deriv_run p _ (onRed_commute m ht p) (onRed_pow m ht p) L i (hL i) _
  have h' := small_of_red p y 0 h
  rw [Subalgebra.coe_zero,sub_zero] at h'
  rw [← inS_run m ht p L x]
  exact h'

theorem deriv_proj_ce (L : List I) (hL : ∀ i, i ∈ L)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime)
    (f : ℕ → H) (hf : CE.Bounded f) (i : I) :
    CE.Vanish P (fun n => euler ht i (proj ht L P f n)) := by
  obtain ⟨U,hU,hf⟩ := hf
  obtain ⟨Y,V,hV,hl,m'⟩ := model_exists ht ht U hU
  refine ⟨V,hV,?_⟩
  filter_upwards [hf] with n hn
  have : Fact (P n).Prime := ⟨hp n⟩
  exact deriv_once m' ht (P n) L hL i ⟨f n,hl hn⟩

variable (hu : IsTranscendenceBasis F u)

def unitS (hi : ∀ j, (u j)⁻¹ ∈ S) (j : I) : Sˣ where
  val := ⟨u j,m.le (m.right j)⟩
  inv := ⟨(u j)⁻¹,hi j⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (hu.1.ne_zero j))
  inv_val := Subtype.ext (inv_mul_cancel₀ (hu.1.ne_zero j))

def matS (hi : ∀ j, (u j)⁻¹ ∈ S) : Matrix I I S :=
  Matrix.of fun i j => inS m ht i (unitS m hu hi j) * (↑(unitS m hu hi j)⁻¹ : S)

omit [Fintype I] in
theorem matS_apply (hi : ∀ j, (u j)⁻¹ ∈ S) (i j : I) :
    (↑(matS m ht hu hi i j) : H) = J ht hu i j :=
  (div_eq_mul_inv _ _).symm

theorem matS_det (hi : ∀ j, (u j)⁻¹ ∈ S) :
    (↑(matS m ht hu hi).det : H) = (J ht hu).det := by
  change S.val.toRingHom (matS m ht hu hi).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact matS_apply m ht hu hi i j

theorem inS_expand (hi : ∀ j, (u j)⁻¹ ∈ S) (i : I) (x : S) :
    inS m ht i x = ∑ j, matS m ht hu hi i j * inS m.flip hu j x := by
  apply Subtype.ext
  change euler ht i x = S.val (∑ j, matS m ht hu hi i j * inS m.flip hu j x)
  rw [euler_expand ht hu, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Subalgebra.val_apply,matS_apply]
  rfl

theorem onRed_expand (hi : ∀ j, (u j)⁻¹ ∈ S) (i : I) (x : modRing S p) :
    onRed m ht p i x =
      ∑ j, (red S p).mapMatrix (matS m ht hu hi) i j * onRed m.flip hu p j x := by
  obtain ⟨x,rfl⟩ := red_onto p x
  rw [onRed_apply,inS_expand m ht hu hi,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,onRed_apply]
  rfl

theorem onRed_mat (hi : ∀ j, (u j)⁻¹ ∈ S) (i j : I) :
    (red S p).mapMatrix (matS m ht hu hi) i j =
      onRed m ht p i (↑(Units.map (red S p).toMonoidHom (unitS m hu hi j))) *
        (↑(Units.map (red S p).toMonoidHom (unitS m hu hi j))⁻¹ : modRing S p) := by
  change red S p (inS m ht i (unitS m hu hi j) * (↑(unitS m hu hi j)⁻¹ : S)) =
    onRed m ht p i (red S p (unitS m hu hi j)) * red S p (↑(unitS m hu hi j)⁻¹ : S)
  rw [map_mul,onRed_apply]

include m in
private theorem change_once [Fact p.Prime] (hi : ∀ j, (u j)⁻¹ ∈ S)
    (L : List I) (hL : ∀ i, i ∈ L) (x : S) :
    small S p (run p (sys ht) L ((J ht hu).det * (x : H)) -
      (J ht hu).det ^ p * run p (sys hu) L x) := by
  let M := matS m ht hu hi
  have h : red S p (run p (inS m ht) L (M.det * x)) =
      red S p (M.det ^ p * run p (inS m.flip hu) L x) := by
    rcases subsingleton_or_nontrivial (modRing S p) with h|h
    · exact Subsingleton.elim _ _
    have := red_char (A:=S) p
    rw [onRed_run,map_mul,map_mul,map_pow,RingHom.map_det,onRed_run]
    exact change_basis p (onRed m ht p) (onRed m.flip hu p)
      (fun j => Units.map (red S p).toMonoidHom (unitS m hu hi j))
      ((red S p).mapMatrix M) (onRed_mat m ht p hu hi)
      (onRed_pow m ht p) (onRed_pow m.flip hu p)
      (onRed_commute m ht p) (onRed_commute m.flip hu p)
      (onRed_expand m ht p hu hi) L hL (red S p x)
  have h' := small_of_red p _ _ h
  rw [inS_run,Subalgebra.coe_mul,Subalgebra.coe_mul,Subalgebra.coe_pow,inS_run,
    show (↑M.det : H) = (J ht hu).det from matS_det m ht hu hi] at h'
  exact h'

theorem change_ce (L : List I) (hL : ∀ i, i ∈ L)
    (P : ℕ → ℕ) (hp : ∀ n, (P n).Prime) (f : ℕ → H) (hf : CE.Bounded f) :
    CE.Cong P (proj ht L P (fun n => (J ht hu).det * f n))
      (fun n => (J ht hu).det ^ (P n) * proj hu L P f n) := by
  obtain ⟨U,hU,hf⟩ := hf
  let V := Algebra.adjoin ℤ (Set.range fun j => (u j)⁻¹)
  have hV : V.FG := Subalgebra.fg_def.mpr ⟨_,Set.finite_range _,rfl⟩
  obtain ⟨Y,W,hW,hl,m'⟩ := model_exists ht hu (U ⊔ V) (hU.sup hV)
  have hi (j) : (u j)⁻¹ ∈ W := (le_sup_right.trans hl) (Algebra.subset_adjoin ⟨j,rfl⟩)
  refine ⟨W,hW,?_⟩
  filter_upwards [hf] with n hn
  have : Fact (P n).Prime := ⟨hp n⟩
  exact change_once m' ht (P n) hu hi L hL ⟨f n,(le_sup_left.trans hl) hn⟩

end
end Cartier

end

-- CartierAdapt
section
/-! Selection of logarithmic coordinates at a nonarchimedean absolute value. -/
namespace Cartier
open BLRowCert BLRowDeriv KaehlerDifferential OAI.NumberTheory.Transcendence.Fields
noncomputable section
variable {I F H : Type} [Field H] [Field F] [Algebra F H]

section Units
variable (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)

include hv in
theorem add_one_unit {x : H} (hx : v x < 1) : v (1+x) = 1 :=
  (hv.add_eq_left_of_lt v.map_neg (hx.trans_eq (map_one v).symm)).trans (map_one v)

include hv in
private theorem unit_term (F : Type) [Field F] [Algebra F H] (x : H) :
    ∃ z c : H, v z = 1 ∧ c ≠ 0 ∧ ∀ d : Derivation F H H, d z = c * d x := by
  have h (y : H) (hy : v y ≤ 1) :
      ∃ z : H, v z = 1 ∧ ∀ d : Derivation F H H, d z = d y := by
    rcases hy.eq_or_lt with h|h
    · exact ⟨y,h,fun _ => rfl⟩
    · exact ⟨1+y,add_one_unit v hv h,fun d => by rw [map_add,d.map_one_eq_zero,zero_add]⟩
  rcases le_or_gt (v x) 1 with hx|hx
  · obtain ⟨z,hz,hd⟩ := h x hx
    exact ⟨z,1,hz,one_ne_zero,fun d => by rw [hd,one_mul]⟩
  · have h0 : x ≠ 0 := by intro e; rw [e,map_zero] at hx; exact not_lt_of_ge zero_le_one hx
    obtain ⟨z,hz,hd⟩ := h x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx.le)
    exact ⟨z,-(x⁻¹ ^ 2),hz,neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h0)),fun d => by
      rw [hd,d.leibniz_inv,smul_eq_mul]⟩

private theorem invert_term (F : Type) [Field F] [Algebra F H] (x : H) :
    ∃ z c : H, 1 ≤ v z ∧ (v x = 1 → v z = 1) ∧ v c = 1 ∧
      ∀ d : Derivation F H H, d z / z = c * (d x / x) := by
  rcases le_or_gt 1 (v x) with hx|hx
  · exact ⟨x,1,hx,id,map_one _,fun _ => (one_mul _).symm⟩
  by_cases h0 : x = 0
  · subst x
    exact ⟨1,1,(map_one v).ge,fun _ => map_one _,map_one _,fun d => by
      rw [d.map_one_eq_zero,zero_div,div_zero,mul_zero]⟩
  refine ⟨x⁻¹,-1,?_,fun h => (hx.ne h).elim,?_,?_⟩
  · rw [map_inv₀]
    exact (one_le_inv₀ (v.pos h0)).mpr hx.le
  · rw [v.map_neg,map_one]
  · intro d
    rw [d.leibniz_inv,smul_eq_mul]
    field_simp
end Units

variable [Fintype I] [DecidableEq I] [CharZero H] {t : I → H} (ht : IsTranscendenceBasis F t)
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)

def logMat (l : I → H) : Matrix I I H :=
  Matrix.of (fun i j => partialD ht i (l j) / l j)

theorem logMat_det (l : I → H) :
    (logMat ht l).det = (∏ j, (l j)⁻¹) * (kaehlerBasis ht).det (D F H ∘ l) := by
  rw [Module.Basis.det_apply,← Matrix.det_mul_row]
  congr 1
  ext i j
  change partialD ht i (l j) / l j = (l j)⁻¹ * partialD ht i (l j)
  rw [div_eq_mul_inv,mul_comm]

theorem basis_of_det (l : I → H) (hn : (logMat ht l).det ≠ 0) :
    IsTranscendenceBasis F l := by
  rw [tb_iff_li_span,(kaehlerBasis ht).is_basis_iff_det]
  apply isUnit_iff_ne_zero.mpr
  intro he
  rw [logMat_det,he,mul_zero] at hn
  exact hn rfl

include hv in
theorem initial_det :
    ∃ l : I → H, (∀ j, v (l j) = 1) ∧ 0 < v (logMat ht l).det := by
  choose z c hz hc h using fun j => unit_term v hv F (t j)
  refine ⟨z,hz,v.pos ?_⟩
  have he : logMat ht z = Matrix.of (fun i j => (c j / z j) * (1 : Matrix I I H) i j) := by
    ext i j
    change partialD ht i (z j) / z j = _
    rw [h j,partial_apply,Matrix.of_apply,Matrix.one_apply]
    split <;> simp
  rw [he,Matrix.det_mul_row,Matrix.det_one,mul_one]
  exact Finset.prod_ne_zero_iff.mpr fun j _ =>
    div_ne_zero (hc j) (fun e => one_ne_zero ((hz j).symm.trans ((v.eq_zero).mpr e)))

theorem invert_det (l : I → H) :
    ∃ y : I → H, (∀ j, 1 ≤ v (y j)) ∧ (∀ j, v (l j) = 1 → v (y j) = 1) ∧
      v (logMat ht y).det = v (logMat ht l).det := by
  choose z c hz h hc he using fun j => invert_term v F (l j)
  refine ⟨z,hz,h,?_⟩
  have eq : logMat ht z = Matrix.of (fun i j => c j * logMat ht l i j) := by
    ext i j
    exact he j (partialD ht i)
  rw [eq,Matrix.det_mul_row,map_mul,map_prod]
  simp [hc]
include hv in
private theorem select_det (u : Prop) (R : ℝ) (hr : test v (partialD ht) u R)
    (c : ℝ) (hc : 1 ≤ c)
    (hg : c = 1 → ∃ τ : ℝ, 0 < τ ∧ ∀ a : H, Real.log (v a) ≤ 0 ∨ τ ≤ Real.log (v a)) :
    ∃ l : I → H, (u → ∀ j, v (l j) = 1) ∧ 0 < v (logMat ht l).det ∧
      test v (partialD ht) u (c * v (logMat ht l).det) := by
  let Z := {b : ℝ | ∃ l : I → H, (u → ∀ j, v (l j) = 1) ∧ v (logMat ht l).det = b}
  have hB : BddAbove Z := by
    refine ⟨R,?_⟩
    rintro b ⟨l,hl,rfl⟩
    exact hr l hl
  obtain ⟨z,hz,h0⟩ := initial_det ht v hv
  have hmem : v (logMat ht z).det ∈ Z := ⟨z,fun _ => hz,rfl⟩
  have hs : 0 < sSup Z := lt_csSup_of_lt hB hmem h0
  have pick (a : ℝ) (ha : 1 < a) :
      ∃ l : I → H, (u → ∀ j, v (l j) = 1) ∧ 0 < v (logMat ht l).det ∧
        ∀ y : I → H, (u → ∀ j, v (y j) = 1) → v (logMat ht y).det < a * v (logMat ht l).det := by
    obtain ⟨_,⟨l,hl,rfl⟩,he⟩ := exists_lt_of_lt_csSup ⟨_,hmem⟩ (div_lt_self hs ha)
    have ha' : 0 < a := zero_lt_one.trans ha
    exact ⟨l,hl,(div_pos hs ha').trans he,fun y hy =>
      (le_csSup hB (show v (logMat ht y).det ∈ Z from ⟨y,hy,rfl⟩)).trans_lt
        ((div_lt_iff₀' ha').mp he)⟩
  rcases hc.eq_or_lt with he|he
  · obtain ⟨τ,hτ,hg⟩ := hg he.symm
    obtain ⟨l,hl,h0,hm⟩ := pick (Real.exp τ) (Real.one_lt_exp_iff.mpr hτ)
    refine ⟨l,hl,h0,?_⟩
    rw [← he,one_mul]
    intro y hy
    change v (logMat ht y).det ≤ v (logMat ht l).det
    by_contra! hlt
    have h := (lt_div_iff₀ h0).mpr (show 1 * v (logMat ht l).det < v (logMat ht y).det by
      rwa [one_mul])
    have hg' := hg ((logMat ht y).det / (logMat ht l).det)
    rw [map_div₀] at hg'
    exact (hg'.resolve_left (not_le.mpr (Real.log_pos h))).not_gt
      ((Real.log_lt_iff_lt_exp (zero_lt_one.trans h)).mpr ((div_lt_iff₀ h0).mpr (hm y hy)))
  · obtain ⟨l,hl,h0,hm⟩ := pick c he
    exact ⟨l,hl,h0,fun y hy => (hm y hy).le⟩

omit [DecidableEq I] in
theorem partial_expand {l : I → H} (hl : IsTranscendenceBasis F l)
    (i : I) (x : H) :
    partialD ht i x = ∑ k, logMat ht l i k * euler hl k x := by
  apply mul_left_cancel₀ (ht.1.ne_zero i)
  rw [Finset.mul_sum]
  change euler ht i x = _
  rw [euler_expand ht hl]
  apply Finset.sum_congr rfl
  intro k _
  change (t i * partialD ht i (l k) / l k) * _ =
    t i * ((partialD ht i (l k) / l k) * _)
  rw [mul_div_assoc,mul_assoc]

theorem replace_logMat {l : I → H} (hl : IsTranscendenceBasis F l)
    (j : I) (x : H) :
    (logMat ht (Function.update l j x)).det =
      (logMat ht l).det * (euler hl j x / x) := by
  rw [← replace_det (logMat ht l) (fun k => euler hl k x / x) j]
  congr 1
  ext i k
  rw [Matrix.updateCol_apply]
  by_cases e : k = j
  · subst k
    rw [ite_eq_left rfl]
    change partialD ht i (Function.update l j x j) / Function.update l j x j = _
    rw [Function.update_self,partial_expand ht hl]
    simp only [Finset.sum_div,mul_div_assoc]
  · rw [ite_eq_right e]
    simp only [logMat,Matrix.of_apply,Function.update_of_ne e]

include hv in
theorem adapt (u : Prop) (R : ℝ) (hr : test v (partialD ht) u R)
    (c : ℝ) (hc : 1 ≤ c)
    (hg : c = 1 → ∃ τ : ℝ, 0 < τ ∧ ∀ a : H, Real.log (v a) ≤ 0 ∨ τ ≤ Real.log (v a))
    (hu : u → c = 1) :
    ∃ (l : I → H) (hl : IsTranscendenceBasis F l),
      (u → ∀ i, v (l i) = 1) ∧ (¬u → ∀ i, 1 ≤ v (l i)) ∧
      test v (partialD ht) u
        (c * v (Matrix.of (fun i j => partialD ht i (l j) / l j)).det) ∧
      (u → ∀ i x, v x ≤ 1 → v (euler hl i x) ≤ 1) ∧
      (¬u → ∀ i x, v (euler hl i x) ≤ c * v x) := by
  obtain ⟨z,hz,h0,hm⟩ := select_det ht v hv u R hr c hc hg
  obtain ⟨l,hle,he,hd⟩ := invert_det ht v z
  rw [← hd] at h0 hm
  have hl := basis_of_det ht l (fun e => h0.ne' ((v.eq_zero).mpr e))
  have hl' (h : u) (j) : v (l j) = 1 := he j (hz h j)
  have hD (i : I) (x : H) (hx : u → v x = 1) : v (euler hl i x) ≤ c * v x := by
    by_cases h : x = 0
    · rw [h,map_zero,map_zero,mul_zero]
    have hy (a : u) (j : I) : v (Function.update l i x j) = 1 := by
      by_cases e : j = i
      · rw [e,Function.update_self,hx a]
      · rw [Function.update_of_ne e,hl' a]
    have h' := hm (Function.update l i x) hy
    change v (logMat ht (Function.update l i x)).det ≤ c * v (logMat ht l).det at h'
    rw [replace_logMat ht hl,map_mul,map_div₀,mul_comm c] at h'
    exact (div_le_iff₀ (v.pos h)).mp ((mul_le_mul_iff_right₀ h0).mp h')
  refine ⟨l,hl,hl',fun _ => hle,hm,?_,fun a i x => hD i x (fun h => (a h).elim)⟩
  intro a i x hx
  rcases hx.eq_or_lt with e|e
  · simpa only [hu a,e,mul_one] using hD i x (fun _ => e)
  · have h := add_one_unit v hv e
    have hs := hD i (1+x) (fun _ => h)
    rwa [map_add,Derivation.map_one_eq_zero,zero_add,hu a,h,mul_one] at hs

theorem J_det_eq {l : I → H} (hl : IsTranscendenceBasis F l) :
    (J ht hl).det =
      (∏ i, t i) * (Matrix.of (fun i j => partialD ht i (l j) / l j)).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  change (t i * partialD ht i (l j)) / l j = t i * (partialD ht i (l j) / l j)
  rw [mul_div_assoc]

section Bounds
include hv
omit [Fintype I] [DecidableEq I]

theorem proj_unit (hd : ∀ i x, v x ≤ 1 → v (euler ht i x) ≤ 1)
    (L : List I) (P : ℕ → ℕ) (f : ℕ → H) (n : ℕ) (hf : v (f n) ≤ 1) :
    v (proj ht L P f n) ≤ 1 := by
  have h (i) (y) (hy : v y ≤ 1) (k : ℕ) : v ((euler ht i)^[k] y) ≤ 1 := by
    induction k with
    | zero => exact hy
    | succ k ih => rw [Function.iterate_succ_apply']; exact hd i _ ih
  induction L with
  | nil => exact hf
  | cons i L ih =>
    change v (proj ht L P f n - (euler ht i)^[P n-1] (proj ht L P f n)) ≤ 1
    rw [sub_eq_add_neg]
    exact (hv _ _).trans (max_le ih (by rw [v.map_neg]; exact h i _ ih _))

theorem proj_full (c : ℝ) (hc : 1 ≤ c) (hd : ∀ i x, v (euler ht i x) ≤ c * v x)
    (L : List I) (P : ℕ → ℕ) (f : ℕ → H) (n : ℕ) :
    v (proj ht L P f n) ≤ c ^ (L.length * (P n - 1)) * v (f n) := by
  have h (i) (y) (k : ℕ) : v ((euler ht i)^[k] y) ≤ c ^ k * v y := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
      exact (hd i _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc))
  induction L with
  | nil => simp [proj]
  | cons i L ih =>
    let y := proj ht L P f n
    change v (y - (euler ht i)^[P n-1] y) ≤ _
    rw [sub_eq_add_neg,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length * (P n - 1)),pow_add,mul_assoc]
    refine (hv _ _).trans ((max_le ?_ ?_).trans
      (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (one_le_pow₀ hc))))
    · exact le_mul_of_one_le_left (v.nonneg y) (one_le_pow₀ hc)
    · rw [v.map_neg]; exact h i y _

end Bounds

end
end Cartier

end

-- CCompose
section
namespace CE
noncomputable section
variable {F H I J U : Type} [Field F] [Field H] [CharZero F] [CharZero H]
    [Algebra ℚ H] [Algebra F H] {z : J → H} {b : U → H}

/-- Relative extraction followed by absolute extraction in logarithmic coordinates. -/
def twice (hz : IsTranscendenceBasis F z) (ha : IsTranscendenceBasis ℚ b)
    (L : List J) (N : List U) (P : ℕ → ℕ) (T : ℕ → H) (q : ℕ) (r s : H) : ℕ → H :=
  Cartier.proj ha N P (fun n => T n * ((Cartier.proj hz L P (fun _ => r) n)^q * s))

def shift [Fintype I] (t : I → H) (i : ℕ → I → ℕ) : ℕ → H :=
  fun n => ∏ j, t j ^ i n j

omit [CharZero H] [Algebra ℚ H] in
theorem bounded_shift [Fintype I] (t : I → H) (i : ℕ → I → ℕ) : Bounded (shift t i) :=
  Bounded.prod _ (fun j n => t j ^ i n j) (fun j _ => (Bounded.const (t j)).pow _)

end
end CE

end
