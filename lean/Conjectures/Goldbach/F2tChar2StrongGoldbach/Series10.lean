import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series01
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series04
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series08
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series09
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Nilpotent.Basic

-- Adapted for this bundle from SuperPolyChar2.Part53HayesClasses. See entry for licenses and changes.
section Part53HayesClasses
namespace SuperPolyChar2.Part53HayesClasses
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance degFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) : Fintype (degreeLT F n) := fintypeDegreeLTK F n

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem reversal_multiplicative (P Q : K[X]) (m : K[X]) :
    AdjoinRoot.mk m (P*Q).reverse =
      AdjoinRoot.mk m P.reverse * AdjoinRoot.mk m Q.reverse := by
  rw [reverse_mul_of_domain,map_mul]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem monic_reversal_one {P : K[X]} (hp : P.Monic) :
    P.reverse.coeff 0=1 := by
  rw [coeff_zero_reverse,hp.leadingCoeff]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem coefficient_shift (x : K[X]) (c : K) (k j : ℕ) :
    (x*(1+X^k*C c)).coeff j =
      x.coeff j + if k≤ j then x.coeff (j-k)*c else 0 := by
  rw [mul_add,mul_one,←mul_assoc,coeff_add,coeff_mul_C,coeff_mul_X_pow']
  split_ifs <;> simp

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem last_digit (x : K[X]) (c : K) (k : ℕ) (ones : x.coeff 0=1) :
    (x*(1+X^k*C c)).coeff k=x.coeff k+c := by
  rw [coefficient_shift,ite_eq_left le_rfl,Nat.sub_self,ones,one_mul]

omit [Fintype K] in
set_option maxHeartbeats 4000000 in
theorem earlier_digit (x : K[X]) (c : K) {k j : ℕ} (h : j< k) :
    (x*(1+X^k*C c)).coeff j=x.coeff j := by
  rw [coefficient_shift,ite_eq_right (not_le.mpr h),add_zero]

set_option maxHeartbeats 4000000 in
theorem affine_fibre {N : ℕ} {M : K[X]} (hm : M.Monic) (hN : M.natDegree≤ N)
    (front a : K[X]) :
    ((univ : Finset (degreeLT K N)).filter
      (fun t => (t.val+front)%ₘ M=a %ₘ M)).card=qK K^(N-M.natDegree) := by
  let a₀ : degreeLT K M.natDegree :=
    ⟨(a-front)%ₘ M,mem_degreeLT.mpr
      (by simpa only [Polynomial.degree_eq_natDegree hm.ne_zero] using degree_modByMonic_lt (a-front) hm)⟩
  have E (t : degreeLT K N) : (t.val+front)%ₘ M=a %ₘ M ↔ t.val %ₘ M=a₀.val := by
    simp only [add_modByMonic,a₀,sub_modByMonic]
    exact eq_sub_iff_add_eq.symm
  simp_rw [E]
  exact Part32a.card_degreeLTK_modByMonic_eq hm hN a₀

end SuperPolyChar2.Part53HayesClasses

end Part53HayesClasses

-- Adapted for this bundle from SuperPolyChar2.Part53HayesUnits. See entry for licenses and changes.
section Part53HayesUnits
namespace SuperPolyChar2.Part53HayesUnits
open Polynomial
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
abbrev powerMod (k : ℕ) : K[X] := X^(k+1)
set_option maxHeartbeats 4000000 in
abbrev Trunc (K : Type*) [Field K] (k : ℕ) := AdjoinRoot (powerMod (K:=K) k)

set_option maxHeartbeats 4000000 in
def constant (k : ℕ) : Trunc K k →+* K :=
  AdjoinRoot.lift (RingHom.id K) 0 (by simp [powerMod])

set_option maxHeartbeats 4000000 in
@[simp] theorem constant_mk (k : ℕ) (G : K[X]) :
    constant k (AdjoinRoot.mk (powerMod (K:=K) k) G)=G.coeff 0 := by
  unfold constant
  rw [AdjoinRoot.lift_mk]
  exact (coeff_zero_eq_eval_zero G).symm

set_option maxHeartbeats 4000000 in
def oneUnits (k : ℕ) : Subgroup (Trunc K k)ˣ :=
  (Units.map (constant (K:=K) k).toMonoidHom).ker

set_option maxHeartbeats 4000000 in
private theorem mulX_nil (k : ℕ) (G : K[X]) :
    IsNilpotent (AdjoinRoot.mk (powerMod (K:=K) k) (X*G)) := by
  refine ⟨k+1,?_⟩
  rw [←map_pow,mul_pow]
  change AdjoinRoot.mk (powerMod (K:=K) k) (powerMod (K:=K) k*G^(k+1))=0
  rw [map_mul,AdjoinRoot.mk_self,zero_mul]

set_option maxHeartbeats 4000000 in
theorem mk_isUnit {G : K[X]} (k : ℕ) (hG : G.coeff 0=1) :
    IsUnit (AdjoinRoot.mk (powerMod (K:=K) k) G) := by
  have hd : (X:K[X])∣G-1 := by rw [X_dvd_iff,coeff_sub,hG]; simp
  obtain ⟨D,e⟩ := hd
  have E : G=1+X*D := by
    rw [add_comm,←e,sub_add_cancel]
  rw [E,map_add,map_one]
  exact (mulX_nil k D).isUnit_one_add

set_option maxHeartbeats 4000000 in
noncomputable def reverseUnit {P : K[X]} (k : ℕ) (hp : P.Monic) : (oneUnits (K:=K) k) := by
  let g := mk_isUnit k (Part53HayesClasses.monic_reversal_one hp)
  refine ⟨g.unit,?_⟩
  change Units.map (constant (K:=K) k).toMonoidHom g.unit = 1
  apply Units.ext
  change constant k (g.unit : Trunc K k)=1
  rw [g.unit_spec,constant_mk,Part53HayesClasses.monic_reversal_one hp]

set_option maxHeartbeats 4000000 in
@[simp] theorem reverseUnit_coe {P : K[X]} (k : ℕ) (hp : P.Monic) :
    (((reverseUnit k hp).val : (Trunc K k)ˣ):Trunc K k)=
      AdjoinRoot.mk (powerMod (K:=K) k) P.reverse :=
  (mk_isUnit k (Part53HayesClasses.monic_reversal_one hp)).unit_spec

set_option maxHeartbeats 4000000 in
theorem reverseUnit_mul {P Q : K[X]} (k : ℕ) (hp : P.Monic) (hq : Q.Monic) :
    reverseUnit k (hp.mul hq)=reverseUnit k hp*reverseUnit k hq := by
  apply Subtype.ext
  apply Units.ext
  change (((reverseUnit k (hp.mul hq)).val : (Trunc K k)ˣ):Trunc K k)=
    (((reverseUnit k hp).val : (Trunc K k)ˣ):Trunc K k)*
    (((reverseUnit k hq).val : (Trunc K k)ˣ):Trunc K k)
  simp only [reverseUnit_coe,Part53HayesClasses.reversal_multiplicative]

end
end SuperPolyChar2.Part53HayesUnits

end Part53HayesUnits

-- Adapted for this bundle from SuperPolyChar2.Part53HayesPhase. See entry for licenses and changes.
section Part53HayesPhase
namespace SuperPolyChar2.Part53HayesPhase
open Polynomial Finset Part53HayesUnits
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem coeff_eq_of_trunc {P Q : K[X]} {k : ℕ}
    (e : AdjoinRoot.mk (powerMod (K:=K) k) P=
        AdjoinRoot.mk (powerMod (K:=K) k) Q) {j : ℕ} (jk : j≤ k) :
    P.coeff j=Q.coeff j := by
  have D : (X:K[X])^(k+1)∣P-Q := AdjoinRoot.mk_eq_mk.mp e
  have V := X_pow_dvd_iff.mp D j (by omega)
  rwa [coeff_sub,sub_eq_zero] at V

set_option maxHeartbeats 4000000 in
def linearDigits (k : ℕ) (b : ℕ→K) (P : K[X]) : K :=
  ∑ i∈ range (k+1),b i*P.coeff i

set_option maxHeartbeats 4000000 in
theorem linearDigits_congr {P Q : K[X]} {k : ℕ} (b : ℕ→K)
    (e : AdjoinRoot.mk (powerMod (K:=K) k) P=
        AdjoinRoot.mk (powerMod (K:=K) k) Q) :
    linearDigits k b P=linearDigits k b Q := by
  apply sum_congr rfl
  intro i hi
  rw [coeff_eq_of_trunc e (Nat.le_of_lt_succ (mem_range.mp hi))]

set_option maxHeartbeats 4000000 in
theorem linearDigits_translate (k : ℕ) (b : ℕ→K) (P : K[X]) (c : K)
    (ones : P.coeff 0=1) :
    linearDigits k b (P*(1+X^k*C c)) =
      linearDigits k b P+b k*c := by
  unfold linearDigits
  simp only [sum_range_succ]
  rw [Part53HayesClasses.last_digit P c k ones]
  have E : (∑ i∈ range k,b i*(P*(1+X^k*C c)).coeff i) =
      ∑ i∈ range k,b i*P.coeff i := by
    apply sum_congr rfl
    intro i hi
    rw [Part53HayesClasses.earlier_digit P c (mem_range.mp hi)]
  rw [E,mul_add,add_assoc]

end
end SuperPolyChar2.Part53HayesPhase

end Part53HayesPhase

-- Adapted for this bundle from SuperPolyChar2.Part53HayesTriangular. See entry for licenses and changes.
section Part53HayesTriangular
namespace SuperPolyChar2.Part53HayesTriangular
open Polynomial Finset Part53HayesPhase
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem pure_high_digit (P : K[X]) (beta : ℕ → K) {k i : ℕ} (ik : i≤ k) :
    linearDigits k beta (P*X^(k-i)) =
      ∑ a∈ range (i+1),beta (k-i+a)*P.coeff a := by
  unfold linearDigits
  simp only [Polynomial.coeff_mul_X_pow']
  simp_rw [mul_ite,mul_zero]
  rw [←sum_filter]
  refine sum_bij' (fun j _ => j-(k-i)) (fun a _ => k-i+a) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨l,r⟩ := mem_filter.mp hj
    rw [mem_range] at l ⊢
    omega
  · intro a ha
    rw [mem_range] at ha
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  · intro j hj
    have h := (mem_filter.mp hj).2
    omega
  · intro a _
    omega
  · intro j hj
    have h := (mem_filter.mp hj).2
    rw [show k-i+(j-(k-i))=j by omega]

set_option maxHeartbeats 4000000 in
theorem matched_prefix (P Q : K[X]) (beta : ℕ → K) {k m : ℕ} (mle : m≤ k)
    (top : beta k≠0)
    (matched : ∀ i≤ m, linearDigits k beta (P*X^(k-i)) =
      linearDigits k beta (Q*X^(k-i))) :
    ∀ i≤ m, P.coeff i=Q.coeff i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro im
    have ik := im.trans mle
    have E := matched i im
    rw [pure_high_digit P beta ik,pure_high_digit Q beta ik,sum_range_succ,sum_range_succ] at E
    have hsum : ∑ a∈ range i,beta (k-i+a)*P.coeff a =
        ∑ a∈ range i,beta (k-i+a)*Q.coeff a := by
      apply sum_congr rfl
      intro a ha
      have ai := mem_range.mp ha
      rw [ih a ai (ai.le.trans im)]
    rw [hsum,show k-i+i=k by omega] at E
    exact mul_left_cancel₀ top (add_left_cancel E)

set_option maxHeartbeats 4000000 in
theorem scalar_separation (psi : K → ℂ) (add : ∀ x y, psi (x+y)=psi x*psi y)
    (nontrivial : ∃ z, psi z≠psi 0) {u v : K} (e : ∀ c,psi (u*c)=psi (v*c)) : u=v := by
  by_contra ne
  obtain ⟨z,hz⟩ := nontrivial
  let c := z/(u-v)
  have test : psi ((u-v)*c)=psi 0 := by
    rw [sub_mul,sub_eq_add_neg,add,e c,←add,add_neg_cancel]
  have eq : (u-v)*c=z := by dsimp [c]; rw [mul_comm,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)]
  exact hz (eq ▸ test)

set_option maxHeartbeats 4000000 in
theorem linearDigits_mul_C (k : ℕ) (beta : ℕ→K) (P : K[X]) (c : K) :
    linearDigits k beta (P*C c)=linearDigits k beta P*c := by
  unfold linearDigits
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by rw [coeff_mul_C,mul_assoc]

set_option maxHeartbeats 4000000 in
theorem matched_prefix_character (P Q : K[X]) (beta : ℕ→K) {k m : ℕ} (mle : m≤ k)
    (top : beta k≠0) (psi : K→ℂ) (add : ∀ x y, psi (x+y)=psi x*psi y)
    (nontrivial : ∃ z, psi z≠psi 0)
    (matched : ∀ i≤ m, ∀ c : K,
      psi (linearDigits k beta (P*X^(k-i)*C c)) =
      psi (linearDigits k beta (Q*X^(k-i)*C c))) :
    ∀ i≤ m, P.coeff i=Q.coeff i := by
  apply matched_prefix P Q beta mle top
  intro i hi
  apply scalar_separation psi add nontrivial
  intro c
  simpa only [linearDigits_mul_C] using matched i hi c

end SuperPolyChar2.Part53HayesTriangular

end Part53HayesTriangular

-- Adapted for this bundle from SuperPolyChar2.Part53HayesMass. See entry for licenses and changes.
section Part53HayesMass
namespace SuperPolyChar2.Part53HayesMass
open Polynomial Finset Part53HayesUnits Part53HayesPhase
open scoped Classical
noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem high_squarezero (k b : ℕ) (hk : k+1≤ b+b) (U V : K[X]) :
    AdjoinRoot.mk (powerMod (K:=K) k) ((1+X^b*U)*(1+X^b*V)) =
    AdjoinRoot.mk (powerMod (K:=K) k) (1+X^b*(U+V)) := by
  apply AdjoinRoot.mk_eq_mk.mpr
  have dd : (X:K[X])^(k+1) ∣ X^b*U*(X^b*V) := by
    have E : X^b*U*(X^b*V) = (X:K[X])^(b+b)*(U*V) := by rw [pow_add]; ring
    rw [E]
    exact (pow_dvd_pow X hk).trans (dvd_mul_right ..)
  rw [show (1+X^b*U)*(1+X^b*V)-(1+X^b*(U+V))=X^b*U*(X^b*V) by ring]
  exact dd

omit [Field K] in

set_option maxHeartbeats 4000000 in
theorem prefix_card [Fintype K] {b m : ℕ} (mb : m≤ b)
    (S : Finset (Fin b → K))
    (same : ∀ x∈ S, ∀ y∈ S, ∀ i : Fin b, i.val< m → x i=y i) :
    S.card≤ Fintype.card K^(b-m) := by
  classical
  let pick (x : S) (j : Fin (b-m)) : K := x.val ⟨j.val+m,by have := j.isLt; omega⟩
  have inj : Function.Injective pick := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases hi : i.val< m
    · exact same x x.property y y.property i hi
    · let j : Fin (b-m) := ⟨i.val-m,by have := i.isLt; omega⟩
      have jj : (⟨j.val+m,by have := j.isLt; omega⟩ : Fin b) = i :=
        Fin.ext (by dsimp [j]; omega)
      simpa only [pick,jj] using congrFun he j
  have H := Fintype.card_le_of_injective pick inj
  simpa using H

set_option maxHeartbeats 4000000 in
theorem cosine_bound {G : Type*} [Fintype G] [Nonempty G] (S : Finset G)
    (a : G → ℂ) (vanish : ∀ x∉ S,a x=0) (unit : ∀ x∈ S,‖a x‖≤1) :
    ‖(∑ x,a x)/(Fintype.card G:ℂ)‖ ≤ (S.card:ℝ)/(Fintype.card G:ℝ) := by
  classical
  rw [norm_div,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [←sum_subset (s₁:=S) (s₂:=univ) (by simp) (fun x _ hx => vanish x hx)]
  exact (norm_sum_le _ _).trans (by simpa using sum_le_sum unit)

set_option maxHeartbeats 4000000 in
theorem high_match_card [Fintype K] {b k m : ℕ} (mb : m≤ b) (mk : m≤ k)
    (rep : (Fin b → K) → K[X]) (digits : ∀ x (i : Fin b), (rep x).coeff (i.val+1)=x i)
    (S : Finset (Fin b → K)) (beta : ℕ → K) (top : beta k≠0)
    (matched : ∀ x∈ S, ∀ y∈ S, ∀ i≤ m, linearDigits k beta (rep x*X^(k-i)) =
        linearDigits k beta (rep y*X^(k-i))) :
    S.card≤ Fintype.card K^(b-m) := by
  apply prefix_card mb S
  intro x hx y hy i hi
  have eq := Part53HayesTriangular.matched_prefix (rep x) (rep y) beta mk top
    (matched x hx y hy) (i.val+1) (by omega)
  simpa only [digits] using eq

set_option maxHeartbeats 4000000 in
theorem high_match_amplitude [Fintype K] {b k m : ℕ} (mb : m≤ b) (mk : m≤ k)
    (rep : (Fin b → K) → K[X]) (digits : ∀ x (i : Fin b), (rep x).coeff (i.val+1)=x i)
    (S : Finset (Fin b → K)) (beta : ℕ → K) (top : beta k≠0)
    (matched : ∀ x∈ S, ∀ y∈ S, ∀ i≤ m, linearDigits k beta (rep x*X^(k-i)) =
        linearDigits k beta (rep y*X^(k-i)))
    (a : (Fin b → K) → ℂ) (vanish : ∀ x∉ S,a x=0) (unit : ∀ x∈ S,‖a x‖≤1) :
    ‖(∑ x,a x)/(Fintype.card (Fin b → K):ℂ)‖ ≤
      ((Fintype.card K:ℝ)⁻¹)^m := by
  have amp := cosine_bound S a vanish unit
  have card := high_match_card mb mk rep digits S beta top matched
  let q : ℝ := Fintype.card K
  have qp : 0< q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=K)
  have tot : (Fintype.card (Fin b → K):ℝ)=q^b := by simp [q]
  have cardR : (S.card:ℝ)≤ q^(b-m) := by dsimp [q]; exact_mod_cast card
  calc
    _ ≤ (S.card:ℝ)/(Fintype.card (Fin b → K):ℝ) := amp
    _ ≤ q^(b-m)/q^b := by rw [tot]; exact div_le_div_of_nonneg_right cardR (by positivity)
    _ = _ := by
      change q^(b-m)/q^b=(q⁻¹)^m
      have Qb : q^b=q^(b-m)*q^m := by rw [←pow_add,Nat.sub_add_cancel mb]
      rw [inv_pow,Qb]
      field_simp [qp.ne']

end
end SuperPolyChar2.Part53HayesMass

end Part53HayesMass

-- Adapted for this bundle from SuperPolyChar2.Part53HayesParseval. See entry for licenses and changes.
section Part53HayesParseval
namespace SuperPolyChar2.Part53HayesParseval
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem real_parseval {X I : Type*} [Fintype X] [Fintype I]
    (w : I→X→ℝ) (f : X→ℝ) (C : ℝ)
    (orth : ∀ x y, (∑ i,w i x*w i y)=if x=y then C else 0) :
    (∑ i,(∑ x,f x*w i x)^2)=C*∑ x,(f x)^2 := by
  classical
  have one (i : I) :
      (∑ x,f x*w i x)^2 = ∑ x,∑ y,(f x*f y)*(w i x*w i y) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  simp_rw [one]
  rw [sum_comm]
  calc
    _ = ∑ x, ∑ y, (f x*f y)*(∑ i,w i x*w i y) := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp_rw [mul_sum]
    _ = _ := by
      simp_rw [orth,mul_ite,mul_zero]
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single x]
      · simp only [ite_true]
        ring
      · intro y _ hn
        simp [Ne.symm hn]
      · simp

set_option maxHeartbeats 4000000 in
theorem complex_parseval_norm_one {X I : Type*} [Fintype X] [Nonempty X] [Fintype I]
    (w : I→X→ℝ) (f : X→ℂ) (unit : ∀ x,‖f x‖=1)
    (orth : ∀ x y, (∑ i,w i x*w i y)=if x=y then (Fintype.card X:ℝ) else 0) :
    (∑ i,‖(∑ x,f x*(w i x:ℂ))/(Fintype.card X:ℂ)‖^2)=1 := by
  let q : ℝ := Fintype.card X
  have qp : 0< q := by dsimp [q]; exact_mod_cast Fintype.card_pos (α:=X)
  have re (i : I) : (∑ x,f x*(w i x:ℂ)).re=∑ x,(f x).re*w i x := by
    simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have im (i : I) : (∑ x,f x*(w i x:ℂ)).im=∑ x,(f x).im*w i x := by
    simp only [Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have H : (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)=q^2 := by
    simp_rw [Complex.sq_norm,Complex.normSq_apply,re,im,←pow_two]
    rw [sum_add_distrib,real_parseval w (fun x => (f x).re) q orth,
      real_parseval w (fun x => (f x).im) q orth,←mul_add,←sum_add_distrib]
    have ht (x : X) : (f x).re^2+(f x).im^2=1 := by
      have E := Complex.sq_norm (f x)
      rw [unit x,one_pow,Complex.normSq_apply] at E
      rw [pow_two,pow_two,←E]
    simp_rw [ht]
    simp [q,pow_two]
  simp only [norm_div,Complex.norm_natCast,div_pow,←sum_div]
  change (∑ i,‖∑ x,f x*(w i x:ℂ)‖^2)/q^2=1
  rw [H,div_self (pow_ne_zero 2 qp.ne')]

end
end SuperPolyChar2.Part53HayesParseval

end Part53HayesParseval

-- Adapted for this bundle from SuperPolyChar2.Part53TopParam. See entry for licenses and changes.
section Part53TopParam
namespace SuperPolyChar2.Part53TopParam
open Polynomial Part53HayesUnits

noncomputable section
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem top_equiv {n k : ℕ} (kn : k≤ n) (U : K[X])
    (Uk : U.natDegree≤ k) (Uone : U.coeff 0=1) (P : K[X]) :
    P.Monic ∧ P.natDegree=n ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.reverse =
        AdjoinRoot.mk (powerMod (K:=K) k) U ↔
      ∃ H : K[X], (∀ j, n-k≤ j → H.coeff j=0) ∧ P=U.reflect n+H := by
  have frontdeg : (U.reflect n).natDegree≤ n :=
    natDegree_reflect_le.trans (max_le le_rfl (Uk.trans kn))
  have frontc : (U.reflect n).coeff n=1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,Uone]
  constructor
  · rintro ⟨_,pn,eq⟩
    refine ⟨P-U.reflect n,?_,by ring⟩
    intro j hj
    rw [coeff_sub]
    by_cases jn : j≤ n
    · let i := n-j
      have ik : i< k+1 := by dsimp [i]; omega
      have d : powerMod (K:=K) k∣P.reverse-U := by
        apply AdjoinRoot.mk_eq_zero.mp
        rw [map_sub,eq,sub_self]
      have c := X_pow_dvd_iff.mp d i ik
      rw [coeff_sub,coeff_reverse,pn,revAt_le (by dsimp [i]; omega : i≤ n),
        show n-i=j by dsimp [i]; omega] at c
      rwa [coeff_reflect,revAt_le jn]
    · have lt : n< j := not_le.mp jn
      rw [coeff_eq_zero_of_natDegree_lt (pn.symm ▸ lt),
        coeff_eq_zero_of_natDegree_lt (frontdeg.trans_lt lt),sub_zero]
  · rintro ⟨H,hl,rfl⟩
    let Q := U.reflect n+H
    have Hn : H.natDegree≤ n := natDegree_le_iff_coeff_eq_zero.mpr
      (fun i hi => hl _ (by omega))
    have Qn : Q.natDegree≤ n := (natDegree_add_le _ _).trans (max_le frontdeg Hn)
    have Qc : Q.coeff n=1 := by
      change (U.reflect n+H).coeff n=1
      rw [coeff_add,frontc,hl _ (Nat.sub_le _ _),add_zero]
    have Qm : Q.Monic := monic_of_natDegree_le_of_coeff_eq_one n Qn Qc
    have Qnd : Q.natDegree=n := Qn.antisymm (le_natDegree_of_ne_zero (by rw [Qc]; exact one_ne_zero))
    refine ⟨Qm,Qnd,?_⟩
    have hd : X^(k+1)∣H.reflect n := by
      apply X_pow_dvd_iff.mpr
      intro j hj
      rw [coeff_reflect,revAt_le (by omega : j≤ n)]
      exact hl _ (by omega)
    have hz : AdjoinRoot.mk (powerMod (K:=K) k) (H.reflect n)=0 :=
      AdjoinRoot.mk_eq_zero.mpr hd
    change AdjoinRoot.mk (powerMod (K:=K) k) Q.reverse=_
    rw [reverse,Qnd]
    change AdjoinRoot.mk (powerMod (K:=K) k) ((U.reflect n+H).reflect n)=_
    rw [reflect_add,reflect_reflect,map_add,hz,add_zero]

end
end SuperPolyChar2.Part53TopParam

end Part53TopParam

-- Adapted for this bundle from SuperPolyChar2.Part53RayCount. See entry for licenses and changes.
section Part53RayCount
namespace SuperPolyChar2.Part53RayCount
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part53HayesUnits Part53TopParam
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Fintype K]

local instance monicFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (MonicDegK F n) := fintypeMonicDegK F n
local instance boxFintype (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (degreeLT F n) := fintypeDegreeLTK F n

set_option maxHeartbeats 4000000 in
theorem class_count {M : K[X]} (hm : M.Monic) {n k : ℕ}
    (size : M.natDegree+k≤ n) (U : K[X]) (Uk : U.natDegree≤ k)
    (Uone : U.coeff 0=1) (a : K[X]) :
    ((univ : Finset (MonicDegK K n)).filter (fun P =>
      P.val %ₘ M=a %ₘ M ∧
      AdjoinRoot.mk (powerMod (K:=K) k) P.val.reverse =
        AdjoinRoot.mk (powerMod (K:=K) k) U)).card =
      qK K^(n-k-M.natDegree) := by
  let V := (univ : Finset (degreeLT K (n-k))).filter
    (fun H => (H.val+U.reflect n)%ₘ M=a %ₘ M)
  have count : V.card=qK K^(n-k-M.natDegree) :=
    Part53HayesClasses.affine_fibre hm (by omega) _ _
  rw [←count]
  symm
  have kn : k≤ n := by omega
  let F (H : degreeLT K (n-k)) := U.reflect n+H.val
  have G (H : degreeLT K (n-k)) :=
    (top_equiv kn U Uk Uone (F H)).mpr
      ⟨H.val,(degree_lt_iff_coeff_zero H.val (n-k)).mp (mem_degreeLT.mp H.property),rfl⟩
  let P (H : degreeLT K (n-k)) : MonicDegK K n := ⟨F H,(G H).1,(G H).2.1⟩
  refine Finset.card_bij (fun H _ => P H) ?_ ?_ ?_
  · intro H hh
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,(G H).2.2⟩
    change (U.reflect n+H.val)%ₘ M=a %ₘ M
    rw [add_comm]
    exact (mem_filter.mp hh).2
  · intro x _ y _ E
    apply Subtype.ext
    exact add_left_cancel (congrArg Subtype.val E)
  · intro Q hQ
    obtain ⟨H,Hc,HE⟩ := (top_equiv kn U Uk Uone Q.val).mp
      ⟨Q.property.1,Q.property.2,(mem_filter.mp hQ).2.2⟩
    let h : degreeLT K (n-k) :=
      ⟨H,mem_degreeLT.mpr ((degree_lt_iff_coeff_zero _ _).mpr Hc)⟩
    refine ⟨h,mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext HE.symm⟩
    change (H+U.reflect n)%ₘ M=a %ₘ M
    rw [add_comm,←HE]
    exact (mem_filter.mp hQ).2.1

end
end SuperPolyChar2.Part53RayCount

end Part53RayCount

-- Adapted for this bundle from SuperPolyChar2.Part63RayResidual. See entry for licenses and changes.
section Part63RayResidual
namespace SuperPolyChar2.Part63
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 Part53HayesUnits
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
abbrev ResidualRay (R : K[X]) (δ : ℕ) :=
  (AdjoinRoot R)ˣ × oneUnits (K := K) δ

set_option maxHeartbeats 4000000 in
abbrev ResidualMonic (R : K[X]) (w : ℕ) :=
  {P : MonicDegK K w // IsUnit (AdjoinRoot.mk R P.val)}

set_option maxHeartbeats 4000000 in
def residualPoint {R : K[X]} {w : ℕ} (δ : ℕ) (P : ResidualMonic R w) :
    ResidualRay R δ :=
  (P.property.unit, reverseUnit δ P.val.property.1)

set_option maxHeartbeats 4000000 in
theorem residual_point_injective {R : K[X]} {w δ : ℕ} (hs : w ≤ R.natDegree + δ) :
    Function.Injective (residualPoint (R := R) (w := w) δ) := by
  intro P Q h
  apply Subtype.ext
  apply Subtype.ext
  have hf : AdjoinRoot.mk R P.val.val = AdjoinRoot.mk R Q.val.val :=
    congrArg (fun u : ResidualRay R δ => (u.1 : AdjoinRoot R)) h
  have ht : AdjoinRoot.mk (powerMod (K := K) δ) P.val.val.reverse =
      AdjoinRoot.mk (powerMod (K := K) δ) Q.val.val.reverse := by
    rw [← reverseUnit_coe δ P.val.property.1, ← reverseUnit_coe δ Q.val.property.1]
    exact congrArg (fun u : ResidualRay R δ => (u.2.val : Trunc K δ)) h
  by_contra he
  have hn : P.val.val - Q.val.val ≠ 0 := sub_ne_zero.mpr he
  let j := (P.val.val - Q.val.val).natDegree
  have hj : R.natDegree ≤ j := natDegree_le_of_dvd (AdjoinRoot.mk_eq_mk.mp hf) hn
  have hw : j ≤ w := (natDegree_sub_le _ _).trans
    (max_le P.val.property.2.le Q.val.property.2.le)
  have hc := Part53HayesPhase.coeff_eq_of_trunc ht (show w-j ≤ δ by omega)
  rw [coeff_reverse, coeff_reverse, P.val.property.2, Q.val.property.2,
    revAt_le (Nat.sub_le w j), Nat.sub_sub_self hw] at hc
  exact (leadingCoeff_ne_zero.mpr hn)
    (coeff_natDegree.symm.trans (by rw [coeff_sub, hc, sub_self]))

variable [Fintype K]
noncomputable local instance (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


set_option maxHeartbeats 4000000 in
abbrev residualRayFintype {R : K[X]} (hR : R.Monic) (δ : ℕ) :
    Fintype (ResidualRay R δ) := by
  letI := Fintype.ofEquiv (Fin R.natDegree → K)
    (AdjoinRoot.powerBasisAux' hR).equivFun.toEquiv.symm
  have hk : (powerMod (K := K) δ).Monic := monic_X.pow _
  letI := Fintype.ofEquiv (Fin (powerMod (K := K) δ).natDegree → K)
    (AdjoinRoot.powerBasisAux' hk).equivFun.toEquiv.symm
  exact Fintype.ofFinite _

set_option maxHeartbeats 4000000 in
theorem residual_complete_fibre {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) (g : ResidualRay R δ) :
    ((univ : Finset (ResidualMonic R w)).filter fun P => residualPoint δ P = g).card =
      qK K ^ (w - δ - R.natDegree) := by
  obtain ⟨a,ha⟩ := AdjoinRoot.mk_surjective (g.1 : AdjoinRoot R)
  obtain ⟨v,hv⟩ := AdjoinRoot.mk_surjective (g.2.val : Trunc K δ)
  let U := v %ₘ powerMod (K := K) δ
  have hk : (powerMod (K := K) δ).Monic := monic_X.pow _
  have hd : (powerMod (K := K) δ).natDegree = δ+1 := natDegree_X_pow _
  have hU : U.natDegree ≤ δ := by
    by_cases hz : U = 0
    · simp [hz]
    apply Nat.le_of_lt_succ
    change U.natDegree < δ + 1
    rw [← hd, natDegree_lt_iff_degree_lt hz, ← degree_eq_natDegree hk.ne_zero]
    exact degree_modByMonic_lt _ hk
  have hmk : AdjoinRoot.mk (powerMod (K := K) δ) U = (g.2.val : Trunc K δ) :=
    (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub v _)).trans hv
  have h1 : U.coeff 0 = 1 := by
    rw [← constant_mk δ U, hmk]
    have hh := g.2.property
    change Units.map (constant (K := K) δ).toMonoidHom g.2.val = 1 at hh
    exact congrArg Units.val hh
  have lift (P : K[X]) : AdjoinRoot.mk R (P %ₘ R) = AdjoinRoot.mk R P :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub P _)
  rw [← Part53RayCount.class_count hR hs U hU h1 a]
  refine Finset.card_bij (fun P _ => P.val) ?_ ?_ ?_
  · intro P hp
    have h := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · apply modByMonic_eq_of_dvd_sub hR
      apply AdjoinRoot.mk_eq_mk.mp
      rw [ha]
      exact congrArg (fun u : ResidualRay R δ => (u.1 : AdjoinRoot R)) h
    · rw [hmk, ← reverseUnit_coe δ P.val.property.1]
      exact congrArg (fun u : ResidualRay R δ => (u.2.val : Trunc K δ)) h
  · intro P _ Q _ he
    exact Subtype.ext he
  · intro P hp
    obtain ⟨hf,ht⟩ := (mem_filter.mp hp).2
    have hfin : AdjoinRoot.mk R P.val = (g.1 : AdjoinRoot R) := by
      rw [← lift P.val, hf, lift a, ha]
    have hu : IsUnit (AdjoinRoot.mk R P.val) := hfin.symm ▸ g.1.isUnit
    refine ⟨⟨P,hu⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    apply Prod.ext
    · exact Units.ext hfin
    · apply Subtype.ext
      apply Units.ext
      change ((reverseUnit δ P.property.1).val : Trunc K δ) = (g.2.val : Trunc K δ)
      rw [reverseUnit_coe, ht, hmk]

set_option maxHeartbeats 4000000 in
def residualSum {R : K[X]} {δ : ℕ} (w : ℕ) (χ : RayChar (ResidualRay R δ)) : ℂ :=
  ∑ P : ResidualMonic R w, charVal χ (residualPoint δ P)

set_option maxHeartbeats 4000000 in
theorem residual_complete_formula {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) [Fintype (ResidualRay R δ)]
    (χ : RayChar (ResidualRay R δ)) :
    residualSum w χ = (qK K ^ (w - δ - R.natDegree) : ℕ) *
      (if χ = 1 then (Fintype.card (ResidualRay R δ) : ℂ) else 0) := by
  unfold residualSum
  rw [← sum_fiberwise (univ : Finset (ResidualMonic R w)) (residualPoint δ)]
  have hf (g : ResidualRay R δ) :
      (∑ P ∈ (univ : Finset (ResidualMonic R w)).filter (fun P => residualPoint δ P = g),
        charVal χ (residualPoint δ P)) =
      (qK K ^ (w - δ - R.natDegree) : ℕ) * charVal χ g := by
    rw [sum_congr rfl (fun P h => congrArg (charVal χ) (mem_filter.mp h).2),
      sum_const, nsmul_eq_mul, residual_complete_fibre hR hs]
  simp_rw [hf]
  rw [← mul_sum, sum_charVal]

set_option maxHeartbeats 4000000 in
theorem residual_complete_nonprincipal {R : K[X]} {w δ : ℕ} (hR : R.Monic)
    (hs : R.natDegree + δ ≤ w) {χ : RayChar (ResidualRay R δ)} (hn : χ ≠ 1) :
    residualSum w χ = 0 := by
  let := residualRayFintype hR δ
  rw [residual_complete_formula hR hs, ite_eq_right hn, mul_zero]

set_option maxHeartbeats 4000000 in
theorem ray_short_bessel {X G : Type*} [Fintype X] [CommGroup G] [Fintype G]
    (f : X → G) (hf : Function.Injective f) (I : Finset (RayChar G)) :
    (∑ χ ∈ I, ‖∑ x : X, charVal χ (f x)‖^2) ≤
      (Fintype.card X : ℝ) * (Fintype.card G : ℝ) := by
  let B (χ : RayChar G) := ∑ x : X, charVal χ (f x)
  let P (g : G) := ∑ χ ∈ I, star (B χ) * charVal χ g
  let S := ∑ χ ∈ I, ‖B χ‖^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hP : (∑ g : G, ‖P g‖^2) = (Fintype.card G : ℝ) * S := by
    simpa only [P, S, norm_star] using ray_plancherel I (fun χ => star (B χ))
  have hentry : (∑ x : X, P (f x)) = (S : ℂ) := by
    unfold P S
    rw [sum_comm, Complex.ofReal_sum]
    apply sum_congr rfl
    intro χ _
    rw [← mul_sum]
    change star (B χ) * B χ = ((‖B χ‖^2 : ℝ) : ℂ)
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hT : S ≤ ∑ x : X, ‖P (f x)‖ := by
    have ht := norm_sum_le univ (fun x => P (f x))
    rwa [hentry, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS] at ht
  have hsub : (∑ x : X, ‖P (f x)‖^2) ≤ (Fintype.card G : ℝ) * S := by
    rw [← hP]
    refine sum_le_sum_of_injOn f hf.injOn (image_subset_iff.mpr (fun x _ => mem_univ _))
      (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)
  have hc : (∑ x : X, ‖P (f x)‖)^2 ≤
      (Fintype.card X : ℝ) * ∑ x : X, ‖P (f x)‖^2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : X => (1 : ℝ)) (fun x => ‖P (f x)‖)
  change S ≤ _
  rcases hS.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc, ← sq]
    exact (pow_le_pow_left₀ hS hT 2).trans
      (hc.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)))

set_option maxHeartbeats 4000000 in
theorem residual_monic_count_le (R : K[X]) (w : ℕ) :
    Fintype.card (ResidualMonic R w) ≤ qK K ^ w := by
  rw [← card_monicDegK]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

set_option maxHeartbeats 4000000 in
theorem residual_energy_le {R : K[X]} (hR : R.Monic) {δ : ℕ} (w : ℕ)
    [Fintype (ResidualRay R δ)] (I : Finset (RayChar (ResidualRay R δ)))
    (hn : ∀ χ ∈ I, χ ≠ 1) :
    (∑ χ ∈ I, ‖residualSum w χ‖^2) ≤
      ((qK K : ℝ)^w) * Fintype.card (ResidualRay R δ) := by
  rcases le_total w (R.natDegree+δ) with hs | hs
  · refine (ray_short_bessel (residualPoint (R := R) (w := w) δ)
      (residual_point_injective hs) I).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast residual_monic_count_le R w)
      (Nat.cast_nonneg _)
  · rw [sum_eq_zero (fun χ hχ => by
        rw [residual_complete_nonprincipal hR hs (hn χ hχ), norm_zero, zero_pow (by decide : 2 ≠ 0)])]
    exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

set_option maxHeartbeats 4000000 in
theorem residual_bucket_bessel {R : K[X]} (hR : R.Monic) {δ : ℕ} (w : ℕ)
    [Fintype (ResidualRay R δ)] {X : Type*} (s : Finset X) (label : X → ResidualRay R δ)
    (I : Finset (RayChar (ResidualRay R δ))) (hn : ∀ χ ∈ I, χ ≠ 1)
    (A : RayChar (ResidualRay R δ) → ℂ) (M : ℕ) (U : ℝ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ M)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ x ∈ s, ‖∑ χ ∈ I, (A χ * residualSum w χ) * charVal χ (label x)‖^2) ≤
      (M : ℝ) * Fintype.card (ResidualRay R δ)^2 * U^2 * (qK K : ℝ)^w := by
  refine (ray_bucket_bessel s label I A (residualSum w) M U ?_ hA).trans ?_
  · intro y
    refine le_trans ?_ (hsize y)
    apply card_le_card
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact hz
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (residual_energy_le hR w I hn) (sq_nonneg U))
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_
  ring

set_option maxHeartbeats 4000000 in
theorem residual_bucket_normalized {R : K[X]} (hR : R.Monic) {δ : ℕ} (w m : ℕ)
    [Fintype (ResidualRay R δ)] {X : Type*} (s : Finset X) (label : X → ResidualRay R δ)
    (I : Finset (RayChar (ResidualRay R δ))) (hn : ∀ χ ∈ I, χ ≠ 1)
    (A : RayChar (ResidualRay R δ) → ℂ) (M : ℕ) (U : ℝ)
    (hsize : ∀ y, (s.filter fun x => label x = y).card ≤ M)
    (hA : ∀ χ ∈ I, ‖A χ‖ ≤ U) :
    (∑ x ∈ s, ‖(∑ χ ∈ I, (A χ * residualSum w χ) * star (charVal χ (label x))) /
      ((qK K : ℂ)^m * Fintype.card (ResidualRay R δ))‖^2) ≤
      (M : ℝ) * U^2 * (qK K : ℝ)^w / ((qK K : ℝ)^m)^2 := by
  have hs (g : ResidualRay R δ) : (s.filter fun x => (label x)⁻¹ = g).card ≤ M := by
    refine le_trans ?_ (hsize g⁻¹)
    apply card_le_card
    intro x hx
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, inv_eq_iff_eq_inv.mp he⟩
  have h := residual_bucket_bessel hR w s (fun x => (label x)⁻¹) I hn A M U hs hA
  have hc (χ : RayChar (ResidualRay R δ)) (g : ResidualRay R δ) :
      star (charVal χ g) = charVal χ g⁻¹ := by
    rw [conj_charVal_eq]
    simp only [charVal, MonoidHom.inv_apply, map_inv]
  have hq : 0 < (qK K : ℝ) := by
    exact_mod_cast (show 0 < qK K from Fintype.card_pos)
  have hH : 0 < (Fintype.card (ResidualRay R δ) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  simp only [hc, norm_div, norm_mul, norm_pow, Complex.norm_natCast, div_pow, ← sum_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (by ring)

end
end SuperPolyChar2.Part63

end Part63RayResidual

-- Adapted for this bundle from SuperPolyChar2.Part63NormFiber. See entry for licenses and changes.
section Part63NormFiber
namespace SuperPolyChar2.Part63

open Finset Polynomial Part53HayesUnits

noncomputable section

section Cyclic

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 4000000 in
def normFiberPrefix (σ : R ≃+* R) (u : Rˣ) (i : ℕ) : Rˣ :=
  ∏ j ∈ range i, (Units.map σ.toMonoidHom)^[j] u

set_option maxHeartbeats 4000000 in
def normFiberSum (σ : R ≃+* R) (u : Rˣ) (r : ℕ) (c : R) : R :=
  ∑ i ∈ range r, ((normFiberPrefix σ u i)⁻¹ : Rˣ).val * σ^[i] c

set_option maxHeartbeats 4000000 in
theorem normFiberPrefix_succ (σ : R ≃+* R) (u : Rˣ) (i : ℕ) :
    normFiberPrefix σ u (i+1) = Units.map σ.toMonoidHom (normFiberPrefix σ u i) * u := by
  unfold normFiberPrefix
  rw [prod_range_succ', map_prod]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]

set_option maxHeartbeats 4000000 in
theorem normFiberSum_eigen_of_fixed (σ : R ≃+* R) (u : Rˣ) (r : ℕ) (c : R)
    (hN : normFiberPrefix σ u r = 1) (hc : σ^[r] c = c) :
    σ (normFiberSum σ u r c) = u.val * normFiberSum σ u r c := by
  let a (i : ℕ) := ((normFiberPrefix σ u i)⁻¹ : Rˣ).val * σ^[i] c
  have hs (i : ℕ) : σ (a i) = u.val * a (i+1) := by
    have h : Units.map σ.toMonoidHom (normFiberPrefix σ u i)⁻¹ =
        u * (normFiberPrefix σ u (i+1))⁻¹ := by
      rw [normFiberPrefix_succ, mul_inv_rev, mul_inv_cancel_left, map_inv]
    have he := congrArg Units.val h
    change σ ((normFiberPrefix σ u i)⁻¹ : Rˣ).val =
      u.val * ((normFiberPrefix σ u (i+1))⁻¹ : Rˣ).val at he
    unfold a
    rw [map_mul, he, mul_assoc, Function.iterate_succ_apply']
  have ht : a r = a 0 := by simp [a, hN, hc, show normFiberPrefix σ u 0 = 1 by
    simp [normFiberPrefix]]
  have hsum : (∑ i ∈ range r, a (i+1)) = ∑ i ∈ range r, a i := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib, sum_range_sub, ht, sub_self]
  change σ (∑ i ∈ range r, a i) = u.val * ∑ i ∈ range r, a i
  rw [map_sum]
  simp_rw [hs]
  rw [← mul_sum, hsum]

set_option maxHeartbeats 4000000 in
theorem normFiberSum_eigen (σ : R ≃+* R) (u : Rˣ) (r : ℕ)
    (hσ : σ^[r] = id) (hN : normFiberPrefix σ u r = 1) (c : R) :
    σ (normFiberSum σ u r c) = u.val * normFiberSum σ u r c :=
  normFiberSum_eigen_of_fixed σ u r c hN (congrFun hσ c)

set_option maxHeartbeats 4000000 in
def normFiberPrefixHom (σ : R ≃+* R) (r : ℕ) : Rˣ →* Rˣ where
  toFun u := normFiberPrefix σ u r
  map_one' := by
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih => rw [normFiberPrefix_succ, ih, map_one, mul_one]
  map_mul' := by
    intro u v
    induction r with
    | zero => simp [normFiberPrefix]
    | succ r ih =>
      rw [normFiberPrefix_succ, normFiberPrefix_succ σ u, normFiberPrefix_succ σ v,
        ih, map_mul, mul_mul_mul_comm]

set_option maxHeartbeats 4000000 in
theorem normFiberPrefix_quotient (σ : R ≃+* R) {u v : Rˣ} {r : ℕ}
    (h : normFiberPrefix σ u r = normFiberPrefix σ v r) :
    normFiberPrefix σ (u * v⁻¹) r = 1 := by
  change normFiberPrefixHom σ r (u * v⁻¹) = 1
  change normFiberPrefixHom σ r u = normFiberPrefixHom σ r v at h
  rw [map_mul, map_inv, h, mul_inv_cancel]

end Cyclic

section Local

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E]

set_option maxHeartbeats 4000000 in
def truncFiberFrob (E : Type*) [Field E] [Finite E] [Algebra F E] (k : ℕ) :
    Trunc E k ≃+* Trunc E k :=
  AdjoinRoot.mapRingEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingEquiv
    (powerMod (K := E) k) (powerMod (K := E) k) (by simp [powerMod])

set_option maxHeartbeats 4000000 in
theorem truncFiberFrob_of (k : ℕ) (x : E) :
    truncFiberFrob F E k (AdjoinRoot.of (powerMod k) x) =
      AdjoinRoot.of (powerMod k) (FiniteField.frobeniusAlgEquivOfAlgebraic F E x) := by
  unfold truncFiberFrob
  rw [AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

set_option maxHeartbeats 4000000 in
theorem truncFiberFrob_iterate_of (k i : ℕ) (x : E) :
    (truncFiberFrob F E k)^[i] (AdjoinRoot.of (powerMod k) x) =
      AdjoinRoot.of (powerMod k) ((FiniteField.frobeniusAlgEquivOfAlgebraic F E ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, truncFiberFrob_of, pow_succ']
    rfl

set_option maxHeartbeats 4000000 in
theorem truncFiberFrob_constant (k : ℕ) (x : Trunc E k) :
    constant k (truncFiberFrob F E k x) =
      FiniteField.frobeniusAlgEquivOfAlgebraic F E (constant k x) := by
  have h : (constant k).comp (truncFiberFrob F E k).toRingHom =
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E).toRingHom.comp (constant k) := by
    apply AdjoinRoot.ringHom_ext
    · ext t
      simp [constant, truncFiberFrob, AdjoinRoot.lift_of]
    · simp [constant, truncFiberFrob, AdjoinRoot.lift_root]
  exact DFunLike.congr_fun h x

set_option maxHeartbeats 4000000 in
private theorem truncFiber_unit {K : Type*} [Field K] (k : ℕ)
    (x : Trunc K k) (hx : constant k x ≠ 0) : IsUnit x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [constant_mk] at hx
  have h : (C (P.coeff 0)⁻¹ * P).coeff 0 = 1 := by
    rw [coeff_C_mul, inv_mul_cancel₀ hx]
  have hm := mk_isUnit k h
  rw [map_mul, IsUnit.mul_iff] at hm
  exact hm.2

set_option maxHeartbeats 4000000 in
theorem normFiberSum_residue_nonzero (k : ℕ) (u : (Trunc E k)ˣ) :
    ∃ t : E, constant k (normFiberSum (truncFiberFrob F E k) u
      (Module.finrank F E) (AdjoinRoot.of (powerMod k) t)) ≠ 0 := by
  let r := Module.finrank F E
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let χ (i : Fin r) : E →* E := (φ ^ i.val).toRingEquiv.toMonoidHom
  have hχ : Function.Injective χ := by
    intro i j hij
    apply (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).injective
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun hij x)
  have hli : LinearIndependent E (fun i : Fin r => (χ i : E → E)) :=
    (linearIndependent_monoidHom E E).comp χ hχ
  let b (i : Fin r) := constant k ((normFiberPrefix (truncFiberFrob F E k) u i.val)⁻¹ :
    (Trunc E k)ˣ).val
  by_contra! h
  have heq : (∑ i : Fin r, b i • (χ i : E → E)) = 0 := by
    funext t
    have ht := h t
    rw [normFiberSum, sum_range, map_sum] at ht
    simp_rw [map_mul, truncFiberFrob_iterate_of, constant, AdjoinRoot.lift_of] at ht
    rw [Finset.sum_apply t univ (fun i : Fin r => b i • (χ i : E → E))]
    exact ht
  let i₀ : Fin r := ⟨0, Module.finrank_pos⟩
  have hz := linearIndependent_iff'.mp hli univ b heq i₀ (mem_univ i₀)
  have ho : b i₀ = 1 := by simp [b, i₀, normFiberPrefix]
  exact one_ne_zero (ho.symm.trans hz)

set_option maxHeartbeats 4000000 in
theorem truncFiber_exists (k : ℕ) (u : (Trunc E k)ˣ)
    (hN : normFiberPrefix (truncFiberFrob F E k) u (Module.finrank F E) = 1) :
    ∃ y : (Trunc E k)ˣ, Units.map (truncFiberFrob F E k).toMonoidHom y = u * y := by
  obtain ⟨t, ht⟩ := normFiberSum_residue_nonzero F k u
  let c := AdjoinRoot.of (powerMod k) t
  have hc : (truncFiberFrob F E k)^[Module.finrank F E] c = c := by
    unfold c
    rw [truncFiberFrob_iterate_of, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E,
      pow_orderOf_eq_one]
    rfl
  have hy := truncFiber_unit k _ ht
  refine ⟨hy.unit, Units.ext ?_⟩
  change truncFiberFrob F E k hy.unit.val = u.val * hy.unit.val
  rw [hy.unit_spec]
  exact normFiberSum_eigen_of_fixed _ u _ c hN hc

set_option maxHeartbeats 4000000 in
theorem topFiber_exists (k : ℕ) (u : oneUnits (K := E) k)
    (hN : normFiberPrefix (truncFiberFrob F E k) u.val (Module.finrank F E) = 1) :
    ∃ y : oneUnits (K := E) k,
      Units.map (truncFiberFrob F E k).toMonoidHom y.val = u.val * y.val := by
  obtain ⟨y, hy⟩ := truncFiber_exists F k u.val hN
  let a : Eˣ := Units.map (constant k).toMonoidHom y
  have hu : constant k u.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom u.val = 1 from u.property)
  have ha : FiniteField.frobeniusAlgEquivOfAlgebraic F E a.val = a.val := by
    change FiniteField.frobeniusAlgEquivOfAlgebraic F E (constant k y.val) = constant k y.val
    rw [← truncFiberFrob_constant, show truncFiberFrob F E k y.val = u.val.val * y.val from
      congrArg Units.val hy, map_mul, hu, one_mul]
  let z : (Trunc E k)ˣ := Units.map (AdjoinRoot.of (powerMod k)).toMonoidHom a
  have hz : Units.map (truncFiberFrob F E k).toMonoidHom z = z := by
    apply Units.ext
    change truncFiberFrob F E k (AdjoinRoot.of (powerMod k) a.val) =
      AdjoinRoot.of (powerMod k) a.val
    rw [truncFiberFrob_of, ha]
  have hz0 : Units.map (constant k).toMonoidHom z = a := by
    apply Units.ext
    change constant k (AdjoinRoot.of (powerMod k) a.val) = a.val
    unfold constant
    rw [AdjoinRoot.lift_of]
    rfl
  have hw : y * z⁻¹ ∈ oneUnits (K := E) k := by
    change Units.map (constant k).toMonoidHom (y * z⁻¹) = 1
    rw [map_mul, map_inv, hz0]
    exact mul_inv_cancel a
  refine ⟨⟨y * z⁻¹, hw⟩, ?_⟩
  change Units.map (truncFiberFrob F E k).toMonoidHom (y * z⁻¹) = u.val * (y * z⁻¹)
  rw [map_mul, map_inv, hy, hz, mul_assoc]

set_option maxHeartbeats 4000000 in
def truncFiberIncl (E : Type*) [Field E] [Algebra F E] (k : ℕ) :
    Trunc F k →+* Trunc E k :=
  AdjoinRoot.map (algebraMap F E) (powerMod k) (powerMod k) (by simp [powerMod])

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_mk (k : ℕ) (P : F[X]) :
    truncFiberIncl F E k (AdjoinRoot.mk (powerMod k) P) =
      AdjoinRoot.mk (powerMod k) (P.map (algebraMap F E)) := by
  unfold truncFiberIncl AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_injective (k : ℕ) :
    Function.Injective (truncFiberIncl F E k) := by
  intro x y h
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [truncFiberIncl_mk, truncFiberIncl_mk, AdjoinRoot.mk_eq_mk, ← Polynomial.map_sub] at h
  rw [AdjoinRoot.mk_eq_mk, ← Polynomial.map_dvd_map' (algebraMap F E)]
  simpa only [powerMod, Polynomial.map_pow, Polynomial.map_X] using h

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_constant (k : ℕ) (x : Trunc F k) :
    constant k (truncFiberIncl F E k x) = algebraMap F E (constant k x) := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [truncFiberIncl_mk, constant_mk, constant_mk, coeff_map]

set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_fixed (k : ℕ) (x : Trunc F k) :
    truncFiberFrob F E k (truncFiberIncl F E k x) = truncFiberIncl F E k x := by
  have h : (truncFiberFrob F E k).toRingHom.comp (truncFiberIncl F E k) =
      truncFiberIncl F E k := by
    apply AdjoinRoot.ringHom_ext
    · ext t
      simp only [RingHom.comp_apply, truncFiberIncl, AdjoinRoot.map_of]
      change truncFiberFrob F E k (AdjoinRoot.of (powerMod k) (algebraMap F E t)) = _
      rw [truncFiberFrob_of, AlgEquiv.commutes]
    · simp [truncFiberIncl, truncFiberFrob]
  exact DFunLike.congr_fun h x

omit [Fintype F] [Finite E] in
set_option maxHeartbeats 4000000 in
theorem truncFiberIncl_oneUnits (k : ℕ) (x : oneUnits (K := F) k) :
    Units.map (truncFiberIncl F E k).toMonoidHom x.val ∈ oneUnits (K := E) k := by
  have hx : constant k x.val.val = 1 := congrArg Units.val
    (show Units.map (constant k).toMonoidHom x.val = 1 from x.property)
  change Units.map (constant k).toMonoidHom
    (Units.map (truncFiberIncl F E k).toMonoidHom x.val) = 1
  apply Units.ext
  change constant k (truncFiberIncl F E k x.val.val) = 1
  rw [truncFiberIncl_constant, hx, map_one]

set_option maxHeartbeats 4000000 in
theorem truncFiber_translate (k : ℕ) {u y : (Trunc E k)ˣ}
    (hy : Units.map (truncFiberFrob F E k).toMonoidHom y = u * y)
    (z : (Trunc F k)ˣ) :
    Units.map (truncFiberFrob F E k).toMonoidHom
      (y * Units.map (truncFiberIncl F E k).toMonoidHom z) =
      u * (y * Units.map (truncFiberIncl F E k).toMonoidHom z) := by
  have hz : Units.map (truncFiberFrob F E k).toMonoidHom
      (Units.map (truncFiberIncl F E k).toMonoidHom z) =
      Units.map (truncFiberIncl F E k).toMonoidHom z :=
    Units.ext (truncFiberIncl_fixed F k z.val)
  rw [map_mul, hy, hz, mul_assoc]

end Local

section Split

open scoped Classical

variable {ι : Type*}

set_option maxHeartbeats 4000000 in
abbrev SplitFiberBox (K : Type*) [Field K] (m : ι → ℕ) (k : ℕ) :=
  ((i : ι) → (Trunc K (m i))ˣ) × oneUnits (K := K) k

variable (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E] [Finite E]
  [Algebra F E] {m : ι → ℕ} {k : ℕ}

set_option maxHeartbeats 4000000 in
def splitFiberNorm (a : SplitFiberBox E m k) :
    ((i : ι) → (Trunc E (m i))ˣ) × (Trunc E k)ˣ :=
  (fun i => normFiberPrefix (truncFiberFrob F E (m i)) (a.1 i) (Module.finrank F E),
    normFiberPrefix (truncFiberFrob F E k) a.2.val (Module.finrank F E))

set_option maxHeartbeats 4000000 in
def splitFiberSolution (a c y : SplitFiberBox E m k) : Prop :=
  (∀ i, Units.map (truncFiberFrob F E (m i)).toMonoidHom (y.1 i) =
    (a.1 i * (c.1 i)⁻¹) * y.1 i) ∧
    Units.map (truncFiberFrob F E k).toMonoidHom y.2.val =
      (a.2.val * c.2.val⁻¹) * y.2.val

set_option maxHeartbeats 4000000 in
theorem splitFiber_embedding {a c : SplitFiberBox E m k}
    (h : splitFiberNorm F a = splitFiberNorm F c) :
    Nonempty (SplitFiberBox F m k ↪ {y // splitFiberSolution F a c y}) := by
  have hf (i : ι) : normFiberPrefix (truncFiberFrob F E (m i))
      (a.1 i * (c.1 i)⁻¹) (Module.finrank F E) = 1 :=
    normFiberPrefix_quotient _ (congrArg (fun p => p.1 i) h)
  have ht : normFiberPrefix (truncFiberFrob F E k) (a.2.val * c.2.val⁻¹)
      (Module.finrank F E) = 1 :=
    normFiberPrefix_quotient _ (congrArg Prod.snd h)
  choose yf hyf using fun i => truncFiber_exists F (m i) _ (hf i)
  obtain ⟨yt, hyt⟩ := topFiber_exists F k (a.2 * c.2⁻¹) ht
  let L (z : SplitFiberBox F m k) : SplitFiberBox E m k :=
    (fun i => yf i * Units.map (truncFiberIncl F E (m i)).toMonoidHom (z.1 i),
      yt * ⟨_, truncFiberIncl_oneUnits F k z.2⟩)
  have hl (z : SplitFiberBox F m k) : splitFiberSolution F a c (L z) :=
    ⟨fun i => truncFiber_translate F (m i) (hyf i) (z.1 i),
      truncFiber_translate F k hyt z.2.val⟩
  refine ⟨⟨fun z => ⟨L z, hl z⟩, ?_⟩⟩
  intro z w he
  have hh : L z = L w := congrArg Subtype.val he
  apply Prod.ext
  · funext i
    apply Units.map_injective (f := (truncFiberIncl F E (m i)).toMonoidHom)
      (truncFiberIncl_injective F (m i))
    exact mul_left_cancel (a := yf i) (congrArg (fun p => p.1 i) hh)
  · apply Subtype.ext
    apply Units.map_injective (f := (truncFiberIncl F E k).toMonoidHom)
      (truncFiberIncl_injective F k)
    exact mul_left_cancel (a := yt.val) (congrArg (fun p => p.2.val) hh)

variable {X : Type*} [Fintype (SplitFiberBox F m k)] [Fintype (SplitFiberBox E m k)]

set_option maxHeartbeats 4000000 in
theorem splitFiber_twist_bound (U : Finset X) (A : X → SplitFiberBox E m k)
    (c : SplitFiberBox E m k) :
    Fintype.card (SplitFiberBox F m k) *
      (U.filter fun x => splitFiberNorm F (A x) = splitFiberNorm F c).card ≤
    ∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (A x) c y).card := by
  let J := Fintype.card (SplitFiberBox F m k)
  calc
    _ = ∑ x ∈ U, if splitFiberNorm F (A x) = splitFiberNorm F c then J else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · obtain ⟨f⟩ := splitFiber_embedding F h
        rw [← Fintype.card_subtype]
        exact Fintype.card_le_of_injective f f.injective
      · exact Nat.zero_le _

set_option maxHeartbeats 4000000 in
theorem splitFiber_class_bound {H : Type*} (U : Finset X) (A : X → SplitFiberBox E m k)
    (label : X → H) (hlabel : ∀ x ∈ U, ∀ y ∈ U, label x = label y →
      splitFiberNorm F (A x) = splitFiberNorm F (A y))
    {B : ℕ} (hcount : ∀ z ∈ U,
      (∑ x ∈ U, (univ.filter fun y => splitFiberSolution F (A x) (A z) y).card) ≤ B)
    (h : H) :
    Fintype.card (SplitFiberBox F m k) * (U.filter fun x => label x = h).card ≤ B := by
  by_cases hex : (U.filter fun x => label x = h).Nonempty
  · obtain ⟨z, hz⟩ := hex
    obtain ⟨hzU, hzh⟩ := mem_filter.mp hz
    refine le_trans ?_ ((splitFiber_twist_bound F U A (A z)).trans (hcount z hzU))
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro x hx
    obtain ⟨hxU, hxh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxU, hlabel x hxU z hzU (hxh.trans hzh.symm)⟩
  · rw [not_nonempty_iff_eq_empty.mp hex, card_empty, mul_zero]
    exact Nat.zero_le _

end Split

end
end SuperPolyChar2.Part63

end Part63NormFiber

-- Adapted for this bundle from SuperPolyChar2.Part42aFiniteLargeSieve. See entry for licenses and changes.
section Part42aFiniteLargeSieve
namespace SuperPolyChar2.Part42a

open Finset Polynomial
open SuperPolyChar2.Part39a SuperPolyChar2.Part32a
open GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical

set_option maxHeartbeats 4000000 in
private theorem av_sum {X I : Type*} [Fintype X] (s : Finset I) (f : I → X → ℝ) :
    wAvg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wAvg (f i) := by
  unfold wAvg
  rw [Finset.sum_comm,Finset.sum_div]

set_option maxHeartbeats 4000000 in
private theorem av_mul {X : Type*} [Fintype X] (r : ℝ) (f : X → ℝ) :
    wAvg (fun x => r*f x)=r*wAvg f := by simp only [wAvg,←Finset.mul_sum,mul_div_assoc]

set_option maxHeartbeats 4000000 in
theorem large_sieve {X I Y : Type*} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]
    (χ : Y→X→ℝ) (orth : ∀ y z, wAvg (fun x => χ y x*χ z x) = if y=z then 1 else 0)
    (key : I→Y) (M : ℕ) (hm : ∀ y, (univ.filter (fun i => key i=y)).card≤ M)
    (a : I→ℝ) : wAvg (fun x => (∑ i, a i*χ (key i) x)^2) ≤ (M:ℝ)*∑ i, (a i)^2 := by
  classical
  let s (y:Y) := univ.filter (fun i => key i=y)
  let c (y:Y) := ∑ i ∈ s y, a i
  have hex (x:X) : (∑ i, a i*χ (key i) x) = ∑ y, c y*χ y x := by
    rw [← Finset.sum_fiberwise_of_maps_to (t:=univ) (g:=key) (fun _ _ => mem_univ _) (fun i => a i*χ (key i) x)]
    apply sum_congr rfl
    intro y _
    change _ = (∑ i ∈ s y, a i)*χ y x
    rw [Finset.sum_mul]
    exact sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]
  have hparseval : wAvg (fun x => (∑ i, a i*χ (key i) x)^2) = ∑ y, (c y)^2 := by
    simp_rw [hex]
    have he (x:X) : (∑ y, c y*χ y x)^2 = ∑ y, ∑ z, (c y*c z)*(χ y x*χ z x) := by
      simp only [sq,Finset.sum_mul,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [he,av_sum,av_mul,orth]
    simp [sq]
  rw [hparseval,Finset.mul_sum,←Finset.sum_fiberwise_of_maps_to (t:=univ) (g:=key)
    (fun _ _ => mem_univ _) (fun i => (M:ℝ)*(a i)^2)]
  apply sum_le_sum
  intro y _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s y) (fun _ => (1:ℝ)) a
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  change (∑ i ∈ s y,a i)^2 ≤ ∑ i ∈ s y, (M:ℝ)*(a i)^2
  rw [←Finset.mul_sum]
  exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm y) (sum_nonneg fun _ _ => sq_nonneg _))

set_option maxHeartbeats 4000000 in
theorem restrict_second_moment {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X→Y) (hinj : Function.Injective f) (W : Y→ℝ) :
    wAvg (fun x => (W (f x))^2) ≤ (Fintype.card Y:ℝ)/(Fintype.card X:ℝ)*wAvg (fun y => (W y)^2) := by
  classical
  have hY : (0:ℝ)< Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have hs : (∑ x : X,(W (f x))^2) ≤ ∑ y : Y,(W y)^2 := by
    have hh : (∑ y ∈ univ.image f, (W y)^2) = ∑ x : X,(W (f x))^2 := Finset.sum_image (fun _ _ _ _ h => hinj h)
    rw [←hh]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  unfold wAvg
  refine (div_le_div_of_nonneg_right hs (Nat.cast_nonneg _)).trans_eq ?_
  field_simp [hY.ne']

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
theorem axis_pair_injective {π τ : K[X]} (hm : π.Monic) (hn : τ.Monic)
    (hi : Irreducible π) (hj : Irreducible τ) (hne : π≠τ) :
    Function.Injective (fun a => (axisD π a,axisD τ a)) := by
  intro x y he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [axisD_eq] at h₁ h₂
  have hd := axisDet_ne_zero_of_monic_irred_ne hm hi hn hj hne
  have e₀ : axisDet π τ * split0K x = axisDet π τ * split0K y := by
    unfold axisDet
    linear_combination split0K τ*h₁ + split0K π*h₂ -
      (split0K τ*split0K π*(split1K x-split1K y))*two_eq_zero_polyK (K:=K)
  have e₁ : axisDet π τ * split1K x = axisDet π τ * split1K y := by
    unfold axisDet
    linear_combination split1K τ*h₁ + split1K π*h₂ -
      (split1K τ*split1K π*(split0K x-split0K y))*two_eq_zero_polyK (K:=K)
  calc x = (split0K x)^2 + X*(split1K x)^2 := frobenius_split_exists_K x
       _ = (split0K y)^2 + X*(split1K y)^2 := by rw [mul_left_cancel₀ hd e₀,mul_left_cancel₀ hd e₁]
       _ = y := (frobenius_split_exists_K y).symm

end SuperPolyChar2.Part42a
namespace SuperPolyChar2.Part42a

open Finset SuperPolyChar2.Part39a
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem tensor_large_sieve {X Y I J U V : Type*} [Fintype X] [Fintype Y] [Fintype I]
    [Fintype J] [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (χ : U→X→ℝ) (ψ : V→Y→ℝ)
    (hx : ∀ u v, wAvg (fun x => χ u x*χ v x) = if u=v then 1 else 0)
    (hy : ∀ u v, wAvg (fun y => ψ u y*ψ v y) = if u=v then 1 else 0)
    (p : I→U) (s : J→V) (M N : ℕ)
    (hM : ∀ y, (univ.filter (fun i => p i=y)).card≤ M)
    (hN : ∀ y, (univ.filter (fun j => s j=y)).card≤ N) (a : I→J→ℝ) :
    wAvg (fun y => wAvg (fun x => (∑ i, (∑ j, a i j*ψ (s j) y)*χ (p i) x)^2)) ≤
      ((M:ℝ)*N)*∑ i, ∑ j, (a i j)^2 := by
  have h₁ (y:Y) := large_sieve χ hx p M hM (fun i => ∑ j, a i j*ψ (s j) y)
  have h₂ (i:I) := large_sieve ψ hy s N hN (a i)
  have hav : ∀ {f g:Y→ℝ}, (∀ y, f y ≤ g y) → wAvg f ≤ wAvg g :=
    fun hh => div_le_div_of_nonneg_right (sum_le_sum fun i _ => hh i) (Nat.cast_nonneg _)
  refine (hav h₁).trans ?_
  rw [av_mul,av_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => h₂ i

end SuperPolyChar2.Part42a

end Part42aFiniteLargeSieve

-- Adapted for this bundle from SuperPolyChar2.Part42bPrimeFrequencies. See entry for licenses and changes.
section Part42bPrimeFrequencies
namespace SuperPolyChar2.Part42b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
noncomputable def frequencyWord (d : ℕ) (p u : K[X]) := (X^d*u)/ₘp

set_option maxHeartbeats 4000000 in
private noncomputable def tailDigits (d k : ℕ) (p u : K[X]) :=
  (X^k*((X^d*u)%ₘp))/ₘp

set_option maxHeartbeats 4000000 in
private theorem prefix_add {p : K[X]} (hp : p.Monic) (u : K[X]) (d k : ℕ) :
    frequencyWord (d+k) p u = X^k*frequencyWord d p u + tailDigits d k p u := by
  have he : X^(d+k)*u = p*(X^k*frequencyWord d p u) + X^k*((X^d*u)%ₘp) := by
    rw [pow_add]
    unfold frequencyWord
    linear_combination -X^k*(Polynomial.modByMonic_add_div (X^d*u) p)
  change (X^(d+k)*u)/ₘ p = _
  rw [he,Polynomial.add_divByMonic,Polynomial.mul_divByMonic_cancel_left _ hp]
  rfl

set_option maxHeartbeats 4000000 in
private theorem tailDigits_lt {p : K[X]} (hp : p.Monic) (u : K[X]) (d k : ℕ) :
    (tailDigits d k p u).degree < (↑k:WithBot ℕ) := by
  let R := (X^d*u)%ₘp
  have hR : R.degree< p.degree := Polynomial.degree_modByMonic_lt _ hp
  change ((X^k*R)/ₘp).degree < _
  by_cases hk : k=0
  · subst k
    simp only [pow_zero,one_mul,(Polynomial.divByMonic_eq_zero_iff hp).mpr hR,degree_zero]
    exact WithBot.bot_lt_coe _
  by_cases hq : (X^k*R)/ₘp = 0
  · simp [hq]
  have hr : R ≠ 0 := fun hz => hq (by simp [hz])
  rw [degree_eq_natDegree hr,degree_eq_natDegree hp.ne_zero] at hR
  have hd : R.natDegree < p.natDegree := by exact_mod_cast hR
  rw [degree_eq_natDegree hq,natDegree_divByMonic _ hp,natDegree_mul (pow_ne_zero _ X_ne_zero) hr,natDegree_X_pow]
  exact_mod_cast (by omega : k+R.natDegree-p.natDegree < k)

set_option maxHeartbeats 4000000 in
theorem prime_prefix_injective {p q u v : K[X]} {t D : ℕ}
    (hp : p.Monic) (hq : q.Monic) (hip : Irreducible p) (hiq : Irreducible q)
    (htp : p.natDegree=t) (htq : q.natDegree=t)
    (hu : u≠0) (hdu : u.natDegree< t) (hD : 2*t≤ D)
    (h : frequencyWord D p u = frequencyWord D q v) : p=q ∧ u=v := by
  let U := (X^D*u)%ₘp
  let V := (X^D*v)%ₘq
  have hU : U.degree < (↑t:WithBot ℕ) := by
    change ((X^D*u)%ₘp).degree < _
    rw [←htp,←degree_eq_natDegree hp.ne_zero]
    exact degree_modByMonic_lt _ hp
  have hV : V.degree < (↑t:WithBot ℕ) := by
    change ((X^D*v)%ₘq).degree < _
    rw [←htq,←degree_eq_natDegree hq.ne_zero]
    exact degree_modByMonic_lt _ hq
  have hmul {R b : K[X]} (he : R.degree < (↑t:WithBot ℕ)) (hb : b≠0) (hd : b.natDegree=t) :
      (R*b).degree < (↑(2*t):WithBot ℕ) := by
    by_cases h0 : R=0
    · rw [h0,zero_mul,degree_zero]; exact WithBot.bot_lt_coe _
    rw [degree_eq_natDegree h0] at he
    rw [degree_eq_natDegree (mul_ne_zero h0 hb),natDegree_mul h0 hb,hd]
    have he' : R.natDegree< t := by exact_mod_cast he
    exact_mod_cast (by omega : R.natDegree+t < 2*t)
  have heU : U+p*frequencyWord D p u=X^D*u := modByMonic_add_div _ _
  have heV : V+q*frequencyWord D q v=X^D*v := modByMonic_add_div _ _
  rw [h] at heU
  have he : X^D*(u*q-v*p) = U*q-V*p := by linear_combination -q*heU+p*heV
  have hl := (degree_sub_le (U*q) (V*p)).trans_lt (max_lt (hmul hU hq.ne_zero htq) (hmul hV hp.ne_zero htp))
  have hc : u*q-v*p=0 := by
    by_contra hne
    rw [←he,degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hne),
      natDegree_mul (pow_ne_zero _ X_ne_zero) hne,natDegree_X_pow] at hl
    have hfalse : D+(u*q-v*p).natDegree < 2*t := by exact_mod_cast hl
    omega
  have hcross := sub_eq_zero.mp hc
  have hdvq : p ∣ q := by
    have hpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hip
    have hd : p ∣ u*q := hcross ▸ dvd_mul_left ..
    exact (hpr.dvd_or_dvd hd).resolve_left
      (fun hdv => Nat.not_le_of_lt hdu (htp ▸ Polynomial.natDegree_le_of_dvd hdv hu))
  have hpq : p=q := by
    exact monic_prime_dvd_prime_eq hp hq (UniqueFactorizationMonoid.irreducible_iff_prime.mp hip)
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hiq) hdvq
  refine ⟨hpq,?_⟩
  exact mul_right_cancel₀ hq.ne_zero (hpq ▸ hcross)

end SuperPolyChar2.Part42b
namespace SuperPolyChar2.Part42b

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]
noncomputable local instance (n : ℕ) : Fintype (degreeLT K n) := fintypeDegreeLTK K n

set_option maxHeartbeats 4000000 in
theorem word_fiber_bound (S : Finset (K[X] × K[X])) (d t : ℕ)
    (hm : ∀ z∈ S, z.1.Monic) (hi : ∀ z∈ S, Irreducible z.1)
    (hd : ∀ z∈ S, z.1.natDegree=t) (hn : ∀ z∈ S, z.2≠0)
    (hpr : ∀ z∈ S, z.2.natDegree< t) (word : K[X]) :
    (S.filter (fun z => frequencyWord d z.1 z.2=word)).card ≤ (qK K)^(2*t-d) := by
  classical
  let k := 2*t-d
  let U := S.filter (fun z => frequencyWord d z.1 z.2=word)
  have hmem (x : ↥U) : x.1∈ S := (mem_filter.mp x.2).1
  have he (x : ↥U) : frequencyWord d x.1.1 x.1.2 = word := (mem_filter.mp x.2).2
  let f (x : ↥U) : degreeLT K k := ⟨tailDigits d k x.1.1 x.1.2,
    mem_degreeLT.mpr (tailDigits_lt (hm x.1 (hmem x)) _ _ _)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hz := congrArg Subtype.val hxy
    change tailDigits d k x.1.1 x.1.2 = tailDigits d k y.1.1 y.1.2 at hz
    have hg : frequencyWord (d+k) x.1.1 x.1.2 = frequencyWord (d+k) y.1.1 y.1.2 := by
      rw [prefix_add (hm x.1 (hmem x)),prefix_add (hm y.1 (hmem y)),he x,he y,hz]
    obtain ⟨h₁,h₂⟩ := prime_prefix_injective (hm _ (hmem x)) (hm _ (hmem y))
      (hi _ (hmem x)) (hi _ (hmem y)) (hd _ (hmem x)) (hd _ (hmem y))
      (hn _ (hmem x)) (hpr _ (hmem x)) (show 2*t≤ d+k by dsimp [k]; omega) hg
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hc := Fintype.card_le_of_injective f hf
  rw [card_degreeLTK] at hc
  rw [Fintype.card_coe] at hc
  exact hc

end SuperPolyChar2.Part42b
namespace SuperPolyChar2.Part42b
open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1
open scoped Classical
variable {K : Type*} [Field K]

set_option maxHeartbeats 4000000 in
theorem word_pairing {p : K[X]} (hp : p.Monic) (u x : K[X]) {d : ℕ}
    (hd : 0< d) (hx : x.degree<(↑d:WithBot ℕ)) :
    ((frequencyWord d p u)*x).coeff (d-1) = (frequencyWord 1 p (u*x)).coeff 0 := by
  let R := (X^d*u)%ₘp
  have hR : R.degree< p.degree := degree_modByMonic_lt _ hp
  have he : X^d*(u*x) = p*(frequencyWord d p u*x)+R*x := by
    dsimp [frequencyWord,R]
    linear_combination -x*(modByMonic_add_div (X^d*u) p)
  have hex : frequencyWord d p (u*x) = frequencyWord d p u*x+(R*x)/ₘp := by
    change (X^d*(u*x))/ₘp=_
    rw [he,add_divByMonic,mul_divByMonic_cancel_left _ hp]
  have small : ((R*x)/ₘp).coeff (d-1) = 0 := by
    by_cases hz : (R*x)/ₘp = 0
    · simp [hz]
    have hr : R≠0 := fun h => hz (by simp [h])
    have hx' : x≠0 := fun h => hz (by simp [h])
    have hle : p.degree ≤ (R*x).degree := le_of_not_gt (fun h => hz ((divByMonic_eq_zero_iff hp).mpr h))
    rw [degree_eq_natDegree hr,degree_eq_natDegree hp.ne_zero] at hR
    rw [degree_eq_natDegree hx'] at hx
    rw [degree_eq_natDegree hp.ne_zero,degree_eq_natDegree (mul_ne_zero hr hx'),natDegree_mul hr hx'] at hle
    have h₁ : R.natDegree< p.natDegree := by exact_mod_cast hR
    have h₂ : x.natDegree< d := by exact_mod_cast hx
    have h₃ : p.natDegree≤ R.natDegree+x.natDegree := by exact_mod_cast hle
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ hp,natDegree_mul hr hx']; omega
  have hb := prefix_add hp (u*x) 1 (d-1)
  rw [show 1+(d-1)=d by omega] at hb
  have htop := congrArg (fun F:K[X] => F.coeff (d-1)) hb
  rw [hex,coeff_add,small,add_zero,coeff_add,
    coeff_eq_zero_of_degree_lt (tailDigits_lt hp (u*x) 1 (d-1)),add_zero] at htop
  simpa only [Polynomial.coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self] using htop

end SuperPolyChar2.Part42b

end Part42bPrimeFrequencies

-- Adapted for this bundle from SuperPolyChar2.Part52JointBernoulliMoments. See entry for licenses and changes.
section Part52JointBernoulliMoments
namespace SuperPolyChar2.Part52JointBernoulliMoments
open Finset Part52BinMoments
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def conditionalProb {ι : Type*}
    (A : Finset ι) (p q : ι→ℝ) (i : ι) : ℝ :=
  if i∈ A then 0 else q i/(1-p i)

set_option maxHeartbeats 4000000 in
private theorem mass_avoid_factor {ι : Type*} {S C A : Finset ι}
    (cs : C⊆ S) (as : A⊆ S\C) (p : ι→ℝ) :
    bernoulliMass S A p=(∏ i∈ C,(1-p i))*bernoulliMass (S\C) A p := by
  have e : S\A = C∪((S\C)\A) := by
    ext x
    simp only [mem_sdiff,mem_union]
    constructor
    · rintro ⟨hs,ha⟩
      by_cases hc : x∈ C
      · exact Or.inl hc
      · exact Or.inr ⟨⟨hs,hc⟩,ha⟩
    · rintro (hc | ⟨⟨hs,_⟩,ha⟩)
      · exact ⟨cs hc,fun hx => (mem_sdiff.mp (as hx)).2 hc⟩
      · exact ⟨hs,ha⟩
  have disj : Disjoint C ((S\C)\A) := by
    apply disjoint_left.mpr
    intro i hi h
    exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hi
  unfold bernoulliMass
  rw [e,prod_union disj]
  ring

set_option maxHeartbeats 4000000 in
theorem hit_and_avoid {ι : Type*} {S C D : Finset ι}
    (cs : C⊆ S) (ds : D⊆ S) (disj : Disjoint D C) (p : ι→ℝ) :
    (∑ A∈ S.powerset.filter (fun A => D⊆ A ∧ Disjoint A C),bernoulliMass S A p) =
      (∏ i∈ D,p i)*(∏ i∈ C,(1-p i)) := by
  have eq : S.powerset.filter (fun A => D⊆ A ∧ Disjoint A C) =
      (S\C).powerset.filter (fun A => D⊆ A) := by
    ext A
    simp only [mem_filter,mem_powerset]
    constructor
    · rintro ⟨as,da,ad⟩
      exact ⟨fun i hi => mem_sdiff.mpr ⟨as hi,fun hc => (disjoint_left.mp ad) hi hc⟩,da⟩
    · rintro ⟨as,da⟩
      exact ⟨as.trans sdiff_subset,da,
        disjoint_left.mpr fun i hi hc => (mem_sdiff.mp (as hi)).2 hc⟩
  rw [eq]
  calc
    _ = ∑ A∈(S\C).powerset.filter (fun A => D⊆ A),
        (∏ i∈ C,(1-p i))*bernoulliMass (S\C) A p := by
      apply sum_congr rfl
      intro A hA
      exact mass_avoid_factor cs (mem_powerset.mp (mem_filter.mp hA).1) p
    _ = _ := by
      rw [←mul_sum,containment_moment (s:=S\C)
        (fun i hi => mem_sdiff.mpr ⟨ds hi,fun hc => (disjoint_left.mp disj) hi hc⟩)]
      ring

set_option maxHeartbeats 4000000 in
theorem joint_containment {ι : Type*} {S C D : Finset ι}
    (cs : C⊆ S) (ds : D⊆ S) (p q : ι→ℝ) (p1 : ∀ i∈ C,p i≠1) :
    (∑ A∈ S.powerset.filter (fun A => D⊆ A),
      bernoulliMass S A p*(∏ i∈ C,conditionalProb A p q i)) =
        if Disjoint D C then (∏ i∈ D,p i)*(∏ i∈ C,q i) else 0 := by
  classical
  have e (A : Finset ι) :
      (∏ i∈ C,conditionalProb A p q i) =
      if Disjoint A C then ∏ i∈ C,q i/(1-p i) else 0 := by
    by_cases h : Disjoint A C
    · rw [ite_eq_left h]
      exact prod_congr rfl (fun i hi => by
        unfold conditionalProb
        rw [ite_eq_right (fun a => (disjoint_left.mp h) a hi)])
    · rw [ite_eq_right h]
      obtain ⟨j,ja,jc⟩ := not_disjoint_iff.mp h
      exact prod_eq_zero jc (by simp [conditionalProb,ja])
  have s :
      (∑ A∈ S.powerset.filter (fun A => D⊆ A),
        bernoulliMass S A p*(∏ i∈ C,conditionalProb A p q i)) =
      (∑ A∈ S.powerset.filter (fun A => D⊆ A ∧ Disjoint A C),bernoulliMass S A p)*
        (∏ i∈ C,q i/(1-p i)) := by
    simp_rw [e,mul_ite,mul_zero]
    rw [←sum_filter,filter_filter,←sum_mul]
  rw [s]
  by_cases h : Disjoint D C
  · rw [ite_eq_left h,hit_and_avoid cs ds h]
    rw [mul_assoc,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl
    intro i hi
    field_simp [sub_ne_zero.mpr (Ne.symm (p1 i hi))]
  · rw [ite_eq_right h]
    have empty : S.powerset.filter (fun A => D⊆ A ∧ Disjoint A C)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro A _ H
      exact h (H.2.mono_left H.1)
    rw [empty,sum_empty,zero_mul]

end SuperPolyChar2.Part52JointBernoulliMoments

end Part52JointBernoulliMoments

-- Adapted for this bundle from SuperPolyChar2.Part52JointEventPolynomial. See entry for licenses and changes.
section Part52JointEventPolynomial
namespace SuperPolyChar2.Part52JointEventPolynomial
open Finset Part52BinMoments Part52JointBernoulliMoments
open scoped Classical

set_option maxHeartbeats 4000000 in
noncomputable def evalPoly {ι : Type*} (S : Finset ι) (u : Finset ι→ℝ)
    (A : Finset ι) : ℝ :=
  ∑ D∈ S.powerset,if D⊆ A then u D else 0

set_option maxHeartbeats 4000000 in
noncomputable def modelPoly {ι : Type*} (S : Finset ι) (u : Finset ι→ℝ)
    (p : ι→ℝ) : ℝ :=
  ∑ D∈ S.powerset,u D*(∏ i∈ D,p i)

set_option maxHeartbeats 4000000 in
theorem joint_event_polynomial {ι : Type*} (S T : Finset ι)
    (ts : T⊆ S) (u v : Finset ι→ℝ) (p q : ι→ℝ) (p1 : ∀ i∈ T,p i≠1) :
    (∑ A∈ S.powerset,bernoulliMass S A p*evalPoly S u A*
        modelPoly T v (conditionalProb A p q)) =
      ∑ D∈ S.powerset,∑ C∈ T.powerset,if Disjoint D C then
          (u D*v C)*((∏ i∈ D,p i)*(∏ i∈ C,q i)) else 0 := by
  have pt (A : Finset ι) :
      bernoulliMass S A p*evalPoly S u A*modelPoly T v (conditionalProb A p q) =
        ∑ D∈ S.powerset,∑ C∈ T.powerset,
          if D⊆ A then (u D*v C)*(bernoulliMass S A p*(∏ i∈ C,conditionalProb A p q i)) else 0 := by
    unfold evalPoly modelPoly
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro D _
    apply sum_congr rfl
    intro C _
    by_cases h : D⊆ A
    · simp [h]
      ring
    · simp [h]
  simp_rw [pt]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hd
  rw [sum_comm]
  apply sum_congr rfl
  intro C hc
  have hh : (∑ A∈ S.powerset,
          if D⊆ A then (u D*v C)*(bernoulliMass S A p*(∏ i∈ C,conditionalProb A p q i)) else 0) =
      (u D*v C)*∑ A∈ S.powerset.filter (fun A => D⊆ A),
        bernoulliMass S A p*(∏ i∈ C,conditionalProb A p q i) := by
    rw [←sum_filter,mul_sum]
  rw [hh,joint_containment ((mem_powerset.mp hc).trans ts) (mem_powerset.mp hd) p q
    (fun i hi => p1 i (mem_powerset.mp hc hi))]
  split_ifs <;> simp

end SuperPolyChar2.Part52JointEventPolynomial

end Part52JointEventPolynomial

