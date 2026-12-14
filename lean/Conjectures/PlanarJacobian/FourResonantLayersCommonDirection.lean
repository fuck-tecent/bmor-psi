import Conjectures.PlanarJacobian.HomogeneousCommonPower
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

namespace FourResonantLayers

/- The Newton weight calculation is from NewtonLatticeHomothety by irosphis,
commit 7655896a. Only the argument up to proportionality of weighted degrees
is needed here. -/
namespace NewtonLeading

open MvPolynomial

variable {k : Type*} [Field k]
abbrev Index := Fin 2 →₀ ℕ
abbrev Plane (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k

theorem euler_coeff (i : Fin 2) (P : Plane k) (d : Index) :
    (X i * pderiv i P).coeff d = (d i : k)*P.coeff d := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ]
  | monomial e c =>
    rw [X_mul_pderiv_monomial, smul_monomial, coeff_monomial, coeff_monomial]
    by_cases h : e = d
    · subst e; simp [nsmul_eq_mul]
    · simp [h]

theorem euler_product_coeff {w : Fin 2 → ℝ} {P Q : Plane k} {a b : Index}
    (hpa : ∀ d ∈ P.support, d ≠ a → Finsupp.weight w d < Finsupp.weight w a)
    (hqb : ∀ d ∈ Q.support, d ≠ b → Finsupp.weight w d < Finsupp.weight w b)
    (i j : Fin 2) :
    ((X i * pderiv i P)*(X j * pderiv j Q)).coeff (a+b) =
    ((a i : k)*P.coeff a)*((b j : k)*Q.coeff b) := by
  classical
  rw [coeff_mul]
  simp only [euler_coeff]
  apply Finset.sum_eq_single (a,b)
  · rintro ⟨x,y⟩ hxy hne
    have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
    change x+y = a+b at heq
    by_cases hx : x ∈ P.support
    · by_cases hy : y ∈ Q.support
      · have hxa : x ≠ a := by
          rintro rfl
          exact hne (Prod.ext rfl (add_left_cancel heq))
        have hyb : y ≠ b := by
          rintro rfl
          exact hxa (add_right_cancel heq)
        have hsum := congrArg (Finsupp.weight w) heq
        simp only [map_add] at hsum
        exact False.elim ((add_lt_add (hpa x hx hxa) (hqb y hy hyb)).ne hsum)
      · simp [notMem_support_iff.mp hy]
    · simp [notMem_support_iff.mp hx]
  · intro hno
    exact False.elim (hno (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))

theorem axis_sum_of_det_ne [CharZero k] {P Q : Plane k} {w : Fin 2 → ℝ} {a b : Index}
    (ha : a ∈ P.support) (hb : b ∈ Q.support)
    (hpa : ∀ d ∈ P.support, d ≠ a → Finsupp.weight w d < Finsupp.weight w a)
    (hqb : ∀ d ∈ Q.support, d ≠ b → Finsupp.weight w d < Finsupp.weight w b)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (hdet : a 0 * b 1 ≠ a 1 * b 0) :
    a+b = Finsupp.single 0 1 + Finsupp.single 1 1 := by
  classical
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hJ
  have hscale : (X 0 * pderiv 0 P) * (X 1 * pderiv 1 Q) -
      (X 1 * pderiv 1 P) * (X 0 * pderiv 0 Q) = C c * (X 0 * X 1) := by
    rw [← hc]
    ring
  have he := congrArg (fun p : Plane k => p.coeff (a+b)) hscale
  rw [coeff_sub, euler_product_coeff hpa hqb, euler_product_coeff hpa hqb] at he
  have hd : (a 0:k)*(b 1:k) ≠ (a 1:k)*(b 0:k) := by exact_mod_cast hdet
  have hz : ((a 0:k)*(b 1:k) - (a 1:k)*(b 0:k))*P.coeff a*Q.coeff b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hd) (mem_support_iff.mp ha)) (mem_support_iff.mp hb)
  by_contra hne
  have hm : C c*(X 0*X 1 : Plane k) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) c := by
    rw [X, X, monomial_mul_monomial, C_mul_monomial]
    simp
  simp only [hm, coeff_monomial, Ne.symm hne, ↓reduceIte] at he
  apply hz
  linear_combination he

end NewtonLeading


namespace NewtonAxis

open Finsupp MvPolynomial

abbrev Exp2 := Fin 2 →₀ ℕ

noncomputable def dot (w : Fin 2 → ℝ) (x : Exp2) : ℝ :=
  w 0 * x 0 + w 1 * x 1

theorem dot_eq_weight (w : Fin 2 → ℝ) (x : Exp2) : dot w x = weight w x := by
  simp only [dot, weight_eq_sum, Fin.sum_univ_two, nsmul_eq_mul]
  ring

private theorem cap_by_min {k : Type*} [CommSemiring k] {P : MvPolynomial (Fin 2) k}
    {w : Fin 2 → ℝ} {c : ℝ} (hc : 0 < c) (c₀ : c ≤ w 0) (c₁ : c ≤ w 1)
    (bound : ∀ x ∈ P.support, dot w x ≤ c) : P.totalDegree ≤ 1 := by
  apply Finset.sup_le
  intro x hx
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  have bs := bound x hx
  change w 0 * x 0 + w 1 * x 1 ≤ c at bs
  have h : ((x 0 : ℝ) + x 1)*c ≤ 1*c := by
    nlinarith only [bs,mul_le_mul_of_nonneg_right c₀ (Nat.cast_nonneg (x 0) : (0:ℝ) ≤ x 0),
      mul_le_mul_of_nonneg_right c₁ (Nat.cast_nonneg (x 1) : (0:ℝ) ≤ x 1)]
  exact_mod_cast (le_of_mul_le_mul_right h hc)

theorem exclude_unit_sum_dot {k : Type*} [CommSemiring k] {P Q : MvPolynomial (Fin 2) k}
    {w : Fin 2 → ℝ} {a b : Exp2} (dP : 1 < P.totalDegree) (dQ : 1 < Q.totalDegree)
    (a_pos : 0 < dot w a) (b_pos : 0 < dot w b)
    (Pmax : ∀ x ∈ P.support, dot w x ≤ dot w a)
    (Qmax : ∀ x ∈ Q.support, dot w x ≤ dot w b) :
    a+b ≠ single 0 1 + single 1 1 := by
  intro sum
  have s₀ := DFunLike.congr_fun sum (0:Fin 2)
  have s₁ := DFunLike.congr_fun sum (1:Fin 2)
  simp at s₀ s₁
  have na : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra! z
    simp [dot,z.1,z.2] at a_pos
  have nb : b 0 ≠ 0 ∨ b 1 ≠ 0 := by
    by_contra! z
    simp [dot,z.1,z.2] at b_pos
  have axes : (a 0=1 ∧ a 1=0 ∧ b 0=0 ∧ b 1=1) ∨
      (a 0=0 ∧ a 1=1 ∧ b 0=1 ∧ b 1=0) := by omega
  rcases axes with ⟨a₀,a₁,b₀,b₁⟩ | ⟨a₀,a₁,b₀,b₁⟩
  · have av : dot w a = w 0 := by simp [dot,a₀,a₁]
    have bv : dot w b = w 1 := by simp [dot,b₀,b₁]
    simp only [av,bv] at a_pos b_pos Pmax Qmax
    rcases le_total (w 0) (w 1) with h|h
    · exact dP.not_ge (cap_by_min a_pos le_rfl h Pmax)
    · exact dQ.not_ge (cap_by_min b_pos h le_rfl Qmax)
  · have av : dot w a = w 1 := by simp [dot,a₀,a₁]
    have bv : dot w b = w 0 := by simp [dot,b₀,b₁]
    simp only [av,bv] at a_pos b_pos Pmax Qmax
    rcases le_total (w 0) (w 1) with h|h
    · exact dQ.not_ge (cap_by_min b_pos le_rfl h Qmax)
    · exact dP.not_ge (cap_by_min a_pos h le_rfl Pmax)

theorem exclude_unit_sum {k : Type*} [CommSemiring k] {P Q : MvPolynomial (Fin 2) k}
    {w : Fin 2 → ℝ} {a b : Exp2} (dP : 1 < P.totalDegree) (dQ : 1 < Q.totalDegree)
    (a_pos : 0 < weight w a) (b_pos : 0 < weight w b)
    (Pmax : ∀ x ∈ P.support, weight w x ≤ weight w a)
    (Qmax : ∀ x ∈ Q.support, weight w x ≤ weight w b) :
    a+b ≠ single 0 1 + single 1 1 := by
  apply exclude_unit_sum_dot (w:=w) dP dQ <;> simpa only [dot_eq_weight]

end NewtonAxis


namespace NewtonEnvelope
open Finset Filter Topology
abbrev Index := Fin 2 →₀ ℕ

noncomputable section

def value (i j : Fin 2) (a : Index) (t : ℝ) := (a i : ℝ) + t * (a j : ℝ)
def pts (S : Finset Index) := insert (0:Index) S
def env (i j : Fin 2) (S : Finset Index) (t : ℝ) : ℝ :=
  (pts S).sup' (Finset.insert_nonempty ..) (fun a => value i j a t)

theorem value_left (a : Index) (t : ℝ) :
    value 0 1 a t = Finsupp.weight (![1,t] : Fin 2 → ℝ) a := by
  simp [value,Finsupp.weight_eq_sum,Fin.sum_univ_two,nsmul_eq_mul,mul_comm]

theorem value_right (a : Index) (t : ℝ) :
    value 1 0 a t = Finsupp.weight (![t,1] : Fin 2 → ℝ) a := by
  simp [value,Finsupp.weight_eq_sum,Fin.sum_univ_two,nsmul_eq_mul,mul_comm,add_comm]

theorem value_le_env (i j : Fin 2) (S : Finset Index) {a : Index} (ha : a∈pts S) (t : ℝ) :
    value i j a t ≤ env i j S t := Finset.le_sup' (fun a => value i j a t) ha

theorem env_nonneg (i j : Fin 2) (S : Finset Index) (t : ℝ) : 0 ≤ env i j S t := by
  simpa only [value,Finsupp.coe_zero,Pi.zero_apply,Nat.cast_zero,mul_zero,add_zero]
    using value_le_env i j S (Finset.mem_insert_self (0:Index) S) t

theorem monotone_env (i j : Fin 2) (S : Finset Index) : Monotone (env i j S) := by
  intro t u h
  apply Finset.sup'_le
  intro a ha
  exact (add_le_add (le_refl (a i : ℝ)) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (a j)))).trans
    (value_le_env i j S ha u)

theorem continuous_env (i j : Fin 2) (S : Finset Index) : Continuous (env i j S) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Filter.Tendsto.finset_sup'_nhds_apply
  intro a _
  exact (continuous_const.add (continuous_id.mul continuous_const)).continuousAt

def exceptional (i j : Fin 2) (S : Finset Index) : Finset ℝ := by
  classical
  exact ((pts S) ×ˢ (pts S)).image fun p =>
    ((p.2 i : ℝ) - p.1 i)/((p.1 j : ℝ) - p.2 j)

theorem tie_mem (i j : Fin 2) (hij : i≠j) (S : Finset Index) {a b : Index}
    (ha : a ∈ pts S) (hb : b ∈ pts S) (hab : a≠b) {t : ℝ}
    (tie : value i j a t = value i j b t) : t∈exceptional i j S := by
  classical
  unfold value at tie
  have hsl : (a j:ℝ) ≠ (b j:ℝ) := by
    intro hs
    have eqj : a j = b j := by exact_mod_cast hs
    rw [hs] at tie
    have eqi : a i = b i := by exact_mod_cast (add_right_cancel tie)
    apply hab
    ext q
    have hq : q=i ∨ q=j := by
      fin_cases i <;> fin_cases j <;> fin_cases q <;> simp_all
    rcases hq with rfl|rfl
    · exact eqi
    · exact eqj
  apply Finset.mem_image.mpr
  refine ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr hsl)).mpr
  linarith only [tie]

theorem strict_max (i j : Fin 2) (hij : i≠j) (S : Finset Index) {t : ℝ}
    (ht : t∉exceptional i j S) : ∃ a∈pts S, env i j S t=value i j a t ∧
    ∀ b∈pts S, b≠a → value i j b t < value i j a t := by
  obtain ⟨a,ha,ea⟩ := (pts S).exists_mem_eq_sup' (Finset.insert_nonempty ..) (fun x => value i j x t)
  refine ⟨a,ha,ea,fun b hb hba => ?_⟩
  exact lt_of_le_of_ne ((value_le_env i j S hb t).trans_eq ea) (fun e => ht (tie_mem i j hij S hb ha hba e))

private theorem sum_eq (i j : Fin 2) (hij : i≠j) (a : Index) :
    a.sum (fun _ e => e) = a i + a j := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

theorem env_at_one {k : Type*} [CommSemiring k] (i j : Fin 2) (hij : i≠j)
    (P : MvPolynomial (Fin 2) k) : env i j P.support 1 = (P.totalDegree:ℝ) := by
  classical
  have spec (a : Index) : value i j a 1 = ((a.sum (fun _ e => e) : ℕ) : ℝ) := by
    simp [sum_eq i j hij, value]
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|hs
    · simp [value]
    · rw [spec]
      exact_mod_cast MvPolynomial.le_totalDegree hs
  · by_cases hP : P.support.Nonempty
    · obtain ⟨a,ha,hmax⟩ := Finset.exists_mem_eq_sup P.support hP (fun a => a.sum fun _ e => e)
      rw [MvPolynomial.totalDegree,hmax,←spec]
      exact value_le_env _ _ _ (Finset.mem_insert_of_mem ha) _
    · have he := Finset.not_nonempty_iff_eq_empty.mp hP
      simpa only [MvPolynomial.totalDegree,he,Finset.sup_empty,Nat.bot_eq_zero,Nat.cast_zero]
        using env_nonneg i j P.support 1

end
end NewtonEnvelope


namespace NewtonRatio
open Set

theorem ratio_eq (f g : ℝ → ℝ) (S E : Finset ℝ)
    (hf : Continuous f) (hg : Continuous g) (hmf : Monotone f) (hmg : Monotone g)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hf1 : 0 < f 1) (hg1 : 0 < g 1)
    (hr : ∀ t, t ∉ E → 0 < f t → 0 < g t → g t / f t ∈ S) (t : ℝ) :
    g t * f 1 = f t * g 1 := by
  classical
  let N := fun x => g x / (f x + g x)
  let V : Finset ℝ := insert 0 (insert 1 (E.image N ∪ S.image (fun r => r / (1+r))))
  have hV (x : ℝ) : N x ∈ V := by
    by_cases hE : x ∈ E
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem N hE)))
    by_cases hG : g x = 0
    · simp [V,N,hG]
    by_cases hF : f x = 0
    · simp [V,N,hF,hG]
    have hf' := lt_of_le_of_ne (hf0 x) (Ne.symm hF)
    have hg' := lt_of_le_of_ne (hg0 x) (Ne.symm hG)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨_, hr x hE hf' hg', ?_⟩
    dsimp [N]
    field_simp
  by_cases hzero : f t + g t = 0
  · have hft : f t = 0 := by linarith [hf0 t,hg0 t]
    have hgt : g t = 0 := by linarith [hf0 t,hg0 t]
    simp [hft,hgt]
  have hpos : 0 < f t + g t := lt_of_le_of_ne (add_nonneg (hf0 t) (hg0 t)) (Ne.symm hzero)
  have hvalid (x : ℝ) (hx : x ∈ uIcc t 1) : f x + g x ≠ 0 := by
    change min t 1 ≤ x ∧ x ≤ max t 1 at hx
    rcases le_total t 1 with h | h
    · have htx : t ≤ x := by simpa [min_eq_left h] using hx.1
      linarith [hmf htx, hmg htx]
    · have h1x : 1 ≤ x := by simpa [min_eq_right h] using hx.1
      linarith [hmf h1x, hmg h1x]
  have hNc : ContinuousOn N (uIcc t 1) :=
    hg.continuousOn.div (hf.add hg).continuousOn hvalid
  have hcon : IsPreconnected (N '' uIcc t 1) := isPreconnected_uIcc.image N hNc
  have hfinite : (N '' uIcc t 1).Finite :=
    V.finite_toSet.subset (by rintro _ ⟨x, _, rfl⟩; exact hV x)
  have eq : N t = N 1 := hcon.isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
    (mem_image_of_mem N left_mem_uIcc) (mem_image_of_mem N right_mem_uIcc)
  have hsum1 : f 1 + g 1 ≠ 0 := (add_pos hf1 hg1).ne'
  have := (div_eq_div_iff hzero hsum1).mp eq
  linarith

end NewtonRatio


namespace NewtonChart

abbrev IX := Fin 2 →₀ ℕ

noncomputable def ratios (S T : Finset IX) : Finset ℝ := by
  classical
  exact ((S ×ˢ T) ×ˢ (Finset.univ : Finset (Fin 2))).image
    (fun v => ((v.1.2 v.2 : ℕ) : ℝ) / (v.1.1 v.2 : ℕ))

theorem mem_ratios {S T : Finset IX} {a b : IX} (ha : a ∈ S) (hb : b ∈ T)
    (i j : Fin 2) (t : ℝ) (hpos : 0 < (a i : ℝ) + (a j : ℝ) * t)
    (hdet : a 0*b 1 = a 1*b 0) :
    ((b i : ℝ) + (b j : ℝ) * t) / ((a i : ℝ) + (a j : ℝ) * t) ∈ ratios S T := by
  classical
  have hd (v u : Fin 2) : (a v : ℝ) * (b u : ℝ) = (a u : ℝ) * (b v : ℝ) := by
    fin_cases v <;> fin_cases u <;> first | rfl | exact_mod_cast hdet | exact_mod_cast hdet.symm
  have hx (v : Fin 2) (h : (a v : ℝ) ≠ 0) :
      ((b i : ℝ) + (b j : ℝ)*t) / ((a i : ℝ) + (a j : ℝ)*t) ∈ ratios S T := by
    apply Finset.mem_image.mpr
    refine ⟨((a,b),v), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, Finset.mem_univ _⟩, ?_⟩
    apply (div_eq_div_iff h hpos.ne').mpr
    linear_combination - hd v i - t * hd v j
  by_cases hi : (a i : ℝ) = 0
  · apply hx j
    intro hj
    simp [hi,hj] at hpos
  · exact hx i hi


open NewtonEnvelope

theorem proportional (i j : Fin 2) (hij : i ≠ j) (S T : Finset IX)
    (hS1 : 0 < env i j S 1) (hT1 : 0 < env i j T 1)
    (hdet : ∀ (t : ℝ) (a b : IX), a ∈ pts S → b ∈ pts T →
      0 < value i j a t → 0 < value i j b t →
      (∀ d ∈ pts S, d ≠ a → value i j d t < value i j a t) →
      (∀ d ∈ pts T, d ≠ b → value i j d t < value i j b t) →
      a 0*b 1 = a 1*b 0) (t : ℝ) :
    env i j T t * env i j S 1 = env i j S t * env i j T 1 := by
  classical
  refine NewtonRatio.ratio_eq _ _ (ratios (pts S) (pts T))
    (exceptional i j S ∪ exceptional i j T) (continuous_env ..) (continuous_env ..)
    (monotone_env ..) (monotone_env ..) (env_nonneg i j S) (env_nonneg i j T) hS1 hT1 ?_ t
  intro x hx hS hT
  obtain ⟨a, ha, ea, hma⟩ := strict_max i j hij S (fun h => hx (Finset.mem_union_left _ h))
  obtain ⟨b, hb, eb, hmb⟩ := strict_max i j hij T (fun h => hx (Finset.mem_union_right _ h))
  rw [ea] at hS ⊢
  rw [eb] at hT ⊢
  have det := hdet x a b ha hb hS hT hma hmb
  simpa only [value, mul_comm x] using
    mem_ratios ha hb i j x (by simpa only [value, mul_comm x] using hS) det

end NewtonChart


namespace NewtonAxis

open MvPolynomial NewtonEnvelope

theorem chart_det {k : Type*} [Field k] [CharZero k]
    {P Q : MvPolynomial (Fin 2) k} (hp : 1<P.totalDegree) (hq : 1<Q.totalDegree)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (i j : Fin 2) (hij : i ≠ j) (t : ℝ) (a b : Exp2)
    (ha : a ∈ pts P.support) (hb : b ∈ pts Q.support)
    (ap : 0 < value i j a t) (bp : 0 < value i j b t)
    (pa : ∀ x ∈ pts P.support, x ≠ a → value i j x t < value i j a t)
    (qb : ∀ x ∈ pts Q.support, x ≠ b → value i j x t < value i j b t) :
    a 0*b 1 = a 1*b 0 := by
  have wexists : ∃ w : Fin 2 → ℝ, ∀ x, value i j x t = Finsupp.weight w x := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact ⟨_,fun x => value_left x t⟩
    · exact ⟨_,fun x => value_right x t⟩
    · exact (hij rfl).elim
  obtain ⟨w, hw⟩ := wexists
  simp only [hw] at ap bp pa qb
  have supp {S : Finset Exp2} {e : Exp2} (h : e ∈ pts S) (hpos : 0 < Finsupp.weight w e) :
      e ∈ S := by
    rcases Finset.mem_insert.mp h with rfl | he
    · simp at hpos
    · exact he
  have bs {S : Finset Exp2} {e : Exp2} (h : ∀ x ∈ pts S, x ≠ e →
      Finsupp.weight w x < Finsupp.weight w e) :
      ∀ x ∈ S, Finsupp.weight w x ≤ Finsupp.weight w e := by
    intro x hx
    by_cases he : x=e
    · simp [he]
    · exact (h x (Finset.mem_insert_of_mem hx) he).le
  by_contra ne
  apply exclude_unit_sum hp hq ap bp (bs pa) (bs qb)
  exact NewtonLeading.axis_sum_of_det_ne (supp ha ap) (supp hb bp)
    (fun x hx => pa x (Finset.mem_insert_of_mem hx))
    (fun x hx => qb x (Finset.mem_insert_of_mem hx)) hJ ne

theorem chart_identity {k : Type*} [Field k] [CharZero k]
    {P Q : MvPolynomial (Fin 2) k} (hp : 1 < P.totalDegree) (hq : 1 < Q.totalDegree)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (i j : Fin 2) (hij : i ≠ j) (t : ℝ) :
    env i j Q.support t * (P.totalDegree : ℝ) =
      env i j P.support t * (Q.totalDegree : ℝ) := by
  have hP : 0 < env i j P.support 1 := by
    rw [env_at_one i j hij P]
    exact_mod_cast (show 0 < P.totalDegree by omega)
  have hQ : 0 < env i j Q.support 1 := by
    rw [env_at_one i j hij Q]
    exact_mod_cast (show 0 < Q.totalDegree by omega)
  simpa only [env_at_one i j hij] using
    NewtonChart.proportional i j hij P.support Q.support hP hQ (chart_det hp hq hJ i j hij) t

end NewtonAxis

/- The leading bracket and degree bounds are from DegreeLoweringShear by
irosphis, commit fb0972b4, building on WeightedLeadingBracket by zhupengshao-star. -/
namespace ShearTop

open MvPolynomial Finsupp

variable {k : Type*} [Field k]

private theorem top_partial_product_coeff (P Q : MvPolynomial (Fin 2) k)
    (i j : Fin 2) (d : Fin 2 →₀ ℕ) :
    (pderiv i (homogeneousComponent P.totalDegree P) *
      pderiv j (homogeneousComponent Q.totalDegree Q)).coeff d =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P * pderiv j Q).coeff d else 0 := by
  classical
  simp only [coeff_mul]
  have summand (x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal d) :
      (pderiv i (homogeneousComponent P.totalDegree P)).coeff x.1 *
        (pderiv j (homogeneousComponent Q.totalDegree Q)).coeff x.2 =
      if d.degree + 2 = P.totalDegree + Q.totalDegree then
        (pderiv i P).coeff x.1 * (pderiv j Q).coeff x.2 else 0 := by
    have he := congrArg Finsupp.degree (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
    rw [map_add] at he
    simp only [coeff_pderiv, coeff_homogeneousComponent, map_add, degree_single]
    by_cases hp : P.coeff (x.1 + single i 1) = 0
    · simp [hp, apply_ite]
    by_cases hq : Q.coeff (x.2 + single j 1) = 0
    · simp [hq]
    have hp' : (x.1 + single i 1).degree ≤ P.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hp)
    have hq' : (x.2 + single j 1).degree ≤ Q.totalDegree :=
      le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    simp only [map_add, degree_single] at hp' hq'
    split_ifs <;> first | rfl | omega | simp_all
  rw [Finset.sum_congr rfl summand]
  split <;> simp_all

theorem leading_bracket_zero (P Q : MvPolynomial (Fin 2) k)
    (hJ : IsUnit (pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (hdeg : 2 < P.totalDegree + Q.totalDegree) :
    let U := homogeneousComponent P.totalDegree P
    let V := homogeneousComponent Q.totalDegree Q
    pderiv 0 U * pderiv 1 V - pderiv 1 U * pderiv 0 V = 0 := by
  classical
  obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hJ
  dsimp only
  ext d
  rw [coeff_sub, top_partial_product_coeff, top_partial_product_coeff]
  change _ - _ = (0 : k)
  split_ifs with hd
  · have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [map_zero, zero_add] at hd
      omega
    simpa only [coeff_sub, coeff_C_of_ne_zero hd0] using
      congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff d) hc
  · simp

end ShearTop
namespace ShearDegree
open MvPolynomial
variable {k : Type*} [Field k]
abbrev Pol (k : Type*) [Field k] := MvPolynomial (Fin 2) k

theorem low (P : Pol k) (h : 0 < P.totalDegree) :
    (P - homogeneousComponent P.totalDegree P).totalDegree < P.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_lt_iff h]
  intro d hd
  have hc := mem_support_iff.mp hd
  rw [coeff_sub, coeff_homogeneousComponent] at hc
  by_cases he : d.degree = P.totalDegree
  · simp [he] at hc
  · simp [he] at hc
    exact lt_of_le_of_ne (le_totalDegree (mem_support_iff.mpr hc)) he

theorem top_nonzero (P : Pol k) (h : 0 < P.totalDegree) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  intro hz
  simpa [hz] using low P h
end ShearDegree

/- The substitution chain rule is from CoordinateComponent by irosphis,
commit 9b9e84be. -/
namespace PlaneCoordinate

abbrev A (k : Type*) [CommSemiring k] := MvPolynomial (Fin 2) k
variable {k : Type*} [Field k]

noncomputable def comp (F G : Fin 2 → A k) : Fin 2 → A k :=
  fun i => MvPolynomial.bind₁ F (G i)

noncomputable def detJ (F : Fin 2 → A k) : A k :=
  MvPolynomial.pderiv 0 (F 0) * MvPolynomial.pderiv 1 (F 1) -
  MvPolynomial.pderiv 1 (F 0) * MvPolynomial.pderiv 0 (F 1)

open MvPolynomial

private theorem derivative_bind (F : Fin 2 → A k) (P : A k) (i : Fin 2) :
    pderiv i (bind₁ F P) =
      pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;>
      simp [hp] <;> ring

theorem det_comp (F G : Fin 2 → A k) :
    detJ (comp F G) = detJ F * MvPolynomial.bind₁ F (detJ G) := by
  unfold detJ comp
  simp only [derivative_bind, map_sub, map_mul]
  ring
end PlaneCoordinate

open MvPolynomial

private abbrev A (k : Type*) [Field k] := MvPolynomial (Fin 2) k

variable {k : Type*} [Field k]

private noncomputable abbrev jac (P Q : A k) :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

private theorem envelope_axis (P : A k) :
    NewtonEnvelope.env 1 0 P.support 0 = (P.degreeOf 1 : ℝ) := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h
    · simp [NewtonEnvelope.value]
    · simp only [NewtonEnvelope.value, zero_mul, add_zero]
      exact_mod_cast (degreeOf_le_iff.mp (le_refl (P.degreeOf 1)) a h)
  · rw [degreeOf_eq_sup]
    by_cases hn : P.support.Nonempty
    · obtain ⟨a, ha, hm⟩ := Finset.exists_mem_eq_sup P.support hn (fun e => e 1)
      rw [hm]
      simpa [NewtonEnvelope.value] using
        NewtonEnvelope.value_le_env 1 0 P.support (Finset.mem_insert_of_mem ha) 0
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using
        NewtonEnvelope.env_nonneg 1 0 P.support 0

private theorem linear_chart (H : A k) (hh : H.IsHomogeneous 1) (hn : H ≠ 0) :
    ∃ (S : Fin 2 → A k) (c : k), (∀ i, (S i).IsHomogeneous 1) ∧
      IsUnit (PlaneCoordinate.detJ S) ∧ c ≠ 0 ∧ bind₁ S H = C c * X 0 := by
  let s := constantCoeff (pderiv 0 H)
  let t := constantCoeff (pderiv 1 H)
  have deriv (i : Fin 2) : pderiv i H = C (constantCoeff (pderiv i H)) := by
    apply totalDegree_eq_zero_iff_eq_C.mp
    apply (totalDegree_zero_iff_isHomogeneous _).mpr
    simpa using hh.pderiv (i := i)
  have eh : H = C s * X 0 + C t * X 1 := by
    have e := hh.sum_X_mul_pderiv
    simp only [Fin.sum_univ_two, one_smul] at e
    rw [deriv 0, deriv 1] at e
    simpa only [s, t, mul_comm] using e.symm
  by_cases hs : s = 0
  · have ht : t ≠ 0 := by
      intro ht
      exact hn (by rw [eh, hs, ht]; simp)
    refine ⟨![X 1, X 0], t, ?_, ?_, ht, ?_⟩
    · intro i
      fin_cases i <;> apply isHomogeneous_X
    · simp [PlaneCoordinate.detJ]
    · rw [eh, hs]
      simp
  · refine ⟨![X 0 - C t * X 1, C s * X 1], s, ?_, ?_, hs, ?_⟩
    · intro i
      fin_cases i
      · exact (isHomogeneous_X k 0).sub ((isHomogeneous_X k 1).C_mul t)
      · exact (isHomogeneous_X k 1).C_mul s
    · simpa [PlaneCoordinate.detJ] using (isUnit_iff_ne_zero.mpr hs).map (C : k →+* A k)
    · rw [eh]
      simp
      ring

private theorem bind_degree (S : Fin 2 → A k) (hS : ∀ i, (S i).IsHomogeneous 1)
    (P : A k) : (bind₁ S P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  have h := ((homogeneousComponent_isHomogeneous i P).aeval S hS).totalDegree_le
  simp only [one_mul, aeval_eq_bind₁] at h
  exact h.trans (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hi)

private theorem transformed_degrees (P H : A k) (a c : k) (ha : a ≠ 0) (hc : c ≠ 0)
    (S : Fin 2 → A k) (hS : ∀ i, (S i).IsHomogeneous 1)
    (eH : bind₁ S H = C c * X 0) (hp : 0 < P.totalDegree)
    (ht : homogeneousComponent P.totalDegree P = C a * H ^ P.totalDegree) :
    (bind₁ S P).totalDegree = P.totalDegree ∧ (bind₁ S P).degreeOf 1 < P.totalDegree := by
  let d := P.totalDegree
  let R := P - homogeneousComponent d P
  let b := a * c ^ d
  have hb : b ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hc)
  have low : (bind₁ S R).totalDegree < d :=
    (bind_degree S hS R).trans_lt (ShearDegree.low P hp)
  have eq : bind₁ S P = bind₁ S R + C b * (X 0) ^ d := by
    have splitP : P = R + homogeneousComponent d P := by simp [R]
    calc bind₁ S P = bind₁ S R + bind₁ S (homogeneousComponent d P) := by
            nth_rw 1 [splitP]
            rw [map_add]
         _ = _ := by
            rw [show homogeneousComponent d P = _ from ht]
            simp [eH, b, d, mul_pow, mul_assoc]
  have top : (C b * (X 0 : A k) ^ d).totalDegree = d := by
    have hh := ((isHomogeneous_X k (0 : Fin 2)).pow d).C_mul b
    simpa using hh.totalDegree (mul_ne_zero (C_ne_zero.mpr hb) (pow_ne_zero _ (X_ne_zero _)))
  have axis : (C b * (X 0 : A k) ^ d).degreeOf 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_X_pow_of_ne d (by decide : (1 : Fin 2) ≠ 0)).le
  rw [eq]
  exact ⟨(totalDegree_add_eq_right_of_totalDegree_lt (low.trans_eq top.symm)).trans top,
    (degreeOf_add_le 1 _ _).trans_lt (max_lt ((degreeOf_le_totalDegree _ _).trans_lt low)
      (axis.trans_lt hp))⟩

/-- Coprime total degrees force a common linear leading form. In coordinates
adapted to it, Newton proportionality forces both transverse degrees to vanish. -/
private theorem coprime_impossible [CharZero k] (P Q : A k) (hp : 1 < P.totalDegree)
    (hq : 1 < Q.totalDegree) (hj : IsUnit (jac P Q))
    (hcop : P.totalDegree.Coprime Q.totalDegree) : False := by
  have hP := ShearDegree.top_nonzero P (by omega)
  have hQ := ShearDegree.top_nonzero Q (by omega)
  obtain ⟨H,a,b,hn,hh,ha,hb,ep,eq⟩ :=
    Conjectures.PlanarJacobian.HomogeneousCommonPower k _ _ _ _ (by omega) (by omega)
      hP hQ (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_isHomogeneous _ _)
      (ShearTop.leading_bracket_zero P Q hj (by omega))
  simp only [hcop.gcd_eq_one, Nat.div_one] at hh ep eq
  obtain ⟨S,c,hs,hu,hc,ec⟩ := linear_chart H hh hn
  obtain ⟨pd,py⟩ := transformed_degrees P H a c ha hc S hs ec (by omega) ep
  obtain ⟨qd,qy⟩ := transformed_degrees Q H b c hb hc S hs ec (by omega) eq
  have hju : IsUnit (jac (bind₁ S P) (bind₁ S Q)) := by
    change IsUnit (PlaneCoordinate.detJ (PlaneCoordinate.comp S ![P,Q]))
    rw [PlaneCoordinate.det_comp]
    exact hu.mul (hj.map (bind₁ S))
  have e := NewtonAxis.chart_identity (hp.trans_eq pd.symm) (hq.trans_eq qd.symm) hju
    1 0 (by decide) 0
  rw [envelope_axis, envelope_axis, pd, qd] at e
  have en : (bind₁ S Q).degreeOf 1 * P.totalDegree =
      (bind₁ S P).degreeOf 1 * Q.totalDegree := by exact_mod_cast e
  have dzP : (bind₁ S P).degreeOf 1 = 0 := by
    have hd : P.totalDegree ∣ (bind₁ S P).degreeOf 1 :=
      hcop.dvd_of_dvd_mul_right (en ▸ dvd_mul_left _ _)
    by_contra h
    exact py.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  have dzQ : (bind₁ S Q).degreeOf 1 = 0 := by
    rw [dzP, zero_mul, Nat.mul_eq_zero] at en
    exact en.resolve_right (by omega)
  have der (T : A k) (hz : T.degreeOf 1 = 0) : pderiv 1 T = 0 :=
    pderiv_eq_zero_of_notMem_vars (fun h => (mem_vars_iff_degreeOf_ne_zero.mp h) hz)
  simp [jac, der _ dzP, der _ dzQ] at hju

private theorem lower_equal [CharZero k] (P Q : A k) (hp : 1 < P.totalDegree)
    (eq : P.totalDegree = Q.totalDegree) (hj : IsUnit (jac P Q)) :
    ∃ c : k, (Q - C c * P).totalDegree < Q.totalDegree := by
  let d := P.totalDegree
  let T := homogeneousComponent d P
  let S := homogeneousComponent d Q
  have pos : 0 < d := by dsimp [d]; omega
  have p : T ≠ 0 := ShearDegree.top_nonzero P pos
  have q : S ≠ 0 := by
    simpa only [S,d,eq] using ShearDegree.top_nonzero Q (by omega)
  have j : jac T S = 0 := by
    simpa only [T,S,d,← eq] using ShearTop.leading_bracket_zero P Q hj (by omega)
  obtain ⟨H,a,b,_,_,ha,_,eT,eS⟩ :=
    Conjectures.PlanarJacobian.HomogeneousCommonPower k T S d d pos pos p q
      (homogeneousComponent_isHomogeneous _ _) (homogeneousComponent_isHomogeneous _ _) j
  simp only [Nat.gcd_self, Nat.div_self pos, pow_one] at eT eS
  let c := b / a
  have ec : C c * C a = (C b : A k) := by
    rw [← map_mul, div_mul_cancel₀ b ha]
  have e : S = C c * T := by rw [eT,eS,← mul_assoc,ec]
  have lowP := ShearDegree.low P pos
  have lowQ : (Q-S).totalDegree < d := by
    simpa only [S,d,eq] using ShearDegree.low Q (by omega)
  have lowMul : (C c * (P-T)).totalDegree < d := by
    apply (totalDegree_mul _ _).trans_lt
    simpa only [totalDegree_C,zero_add] using lowP
  refine ⟨c, ?_⟩
  rw [show Q - C c * P = (Q-S) - C c * (P-T) by rw [e]; ring, ← eq]
  exact (totalDegree_sub _ _).trans_lt (max_lt lowQ lowMul)

private def High (h d : ℕ) : Prop := d = 1+2*h ∨ d = 1+3*h ∨ d = 1+4*h

private theorem high_gt {h d : ℕ} (hp : 0 < h) (hd : High h d) : 1 < d := by
  rcases hd with h | h | h <;> omega

private theorem high_coprime {h m n : ℕ} (hm : High h m) (hn : High h n) (he : m ≠ n) :
    m.Coprime n := by
  have adj (u v : ℕ) (e : v = u + h) (hu : u.Coprime h) : u.Coprime v := by
    rwa [e, Nat.coprime_self_add_right]
  have c23 : (1+2*h).Coprime (1+3*h) := adj _ _ (by omega)
    ((Nat.coprime_add_mul_right_left 1 h 2).mpr (Nat.coprime_one_left _))
  have c34 : (1+3*h).Coprime (1+4*h) := adj _ _ (by omega)
    ((Nat.coprime_add_mul_right_left 1 h 3).mpr (Nat.coprime_one_left _))
  have c24 : (1+2*h).Coprime (1+4*h) := by
    rw [show 1+4*h = (1+2*h) + 2*h by omega, Nat.coprime_self_add_right,
      Nat.coprime_add_self_left]
    exact Nat.coprime_one_left _
  rcases hm with rfl | rfl | rfl <;> rcases hn with rfl | rfl | rfl <;>
    first | exact (he rfl).elim | exact c23 | exact c23.symm | exact c24 | exact c24.symm |
            exact c34 | exact c34.symm

private theorem high_equal [CharZero k] {h : ℕ} (hp : 0 < h) {P Q : A k}
    (p : High h P.totalDegree) (q : High h Q.totalDegree) (hj : IsUnit (jac P Q)) :
    P.totalDegree = Q.totalDegree := by
  by_contra he
  exact coprime_impossible P Q (high_gt hp p) (high_gt hp q) hj (high_coprime p q he)

private theorem layer_profile {h : ℕ} (hp : 0 < h) (L U V W Z : A k)
    (dL : L.totalDegree ≤ 1) (u : U.IsHomogeneous (1+h))
    (v : V.IsHomogeneous (1+2*h)) (w : W.IsHomogeneous (1+3*h))
    (z : Z.IsHomogeneous (1+4*h)) :
    (V = 0 ∧ W = 0 ∧ Z = 0) ∨ High h (L+U+V+W+Z).totalDegree := by
  have du : (L+U).totalDegree ≤ 1+h :=
    (totalDegree_add _ _).trans (max_le (by omega) u.totalDegree_le)
  have dv : (L+U+V).totalDegree ≤ 1+2*h :=
    (totalDegree_add _ _).trans (max_le (by omega) v.totalDegree_le)
  have dw : (L+U+V+W).totalDegree ≤ 1+3*h :=
    (totalDegree_add _ _).trans (max_le (by omega) w.totalDegree_le)
  by_cases hz : Z = 0
  · rw [hz, add_zero]
    by_cases hw : W = 0
    · rw [hw, add_zero]
      by_cases hv : V = 0
      · exact Or.inl ⟨hv,rfl,rfl⟩
      · have e := v.totalDegree hv
        exact Or.inr (Or.inl ((totalDegree_add_eq_right_of_totalDegree_lt (by omega)).trans e))
    · have e := w.totalDegree hw
      exact Or.inr (Or.inr (Or.inl ((totalDegree_add_eq_right_of_totalDegree_lt (by omega)).trans e)))
  · have e := z.totalDegree hz
    exact Or.inr (Or.inr (Or.inr ((totalDegree_add_eq_right_of_totalDegree_lt (by omega)).trans e)))

private noncomputable abbrev lin (a b : k) (T : Fin 2 → A k) :=
  C a * T 0 + C b * T 1

private theorem lin_hom (a b : k) (T : Fin 2 → A k) (d : ℕ)
    (h : ∀ i, (T i).IsHomogeneous d) : (lin a b T).IsHomogeneous d :=
  ((h 0).C_mul a).add ((h 1).C_mul b)

end FourResonantLayers

open FourResonantLayers MvPolynomial in
theorem Conjectures.PlanarJacobian.FourResonantLayersCommonDirection : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ (h : ℕ) (U V W Z : Fin 2 → A), 0 < h →
    (∀ i, (U i).IsHomogeneous (1+h) ∧ (V i).IsHomogeneous (1+2*h) ∧
      (W i).IsHomogeneous (1+3*h) ∧ (Z i).IsHomogeneous (1+4*h)) →
    let F : Fin 2 → A := fun i => X i + U i + V i + W i + Z i
    J (F 0) (F 1) = 1 →
    ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧
      MvPolynomial.C a * V 0 + MvPolynomial.C b * V 1 = 0 ∧
      MvPolynomial.C a * W 0 + MvPolynomial.C b * W 1 = 0 ∧
      MvPolynomial.C a * Z 0 + MvPolynomial.C b * Z 1 = 0) := by
  classical
  intro k _ _ A X J h U V W Z hp hl F hf
  change jac (F 0) (F 1) = 1 at hf
  have hj : IsUnit (jac (F 0) (F 1)) := hf ▸ isUnit_one
  by_contra no
  have high (a b : k) (nz : a ≠ 0 ∨ b ≠ 0) : High h (lin a b F).totalDegree := by
    have ep : lin a b F = lin a b X + lin a b U + lin a b V + lin a b W + lin a b Z := by
      dsimp only [F,lin]
      ring
    rw [ep]
    apply (layer_profile hp _ _ _ _ _ (lin_hom a b X 1 (isHomogeneous_X k)).totalDegree_le
      (lin_hom a b U _ (fun i => (hl i).1))
      (lin_hom a b V _ (fun i => (hl i).2.1))
      (lin_hom a b W _ (fun i => (hl i).2.2.1))
      (lin_hom a b Z _ (fun i => (hl i).2.2.2))).resolve_left
    exact fun e => no ⟨a,b,nz,e⟩
  have p : High h (F 0).totalDegree := by simpa [lin] using high 1 0 (Or.inl one_ne_zero)
  have q : High h (F 1).totalDegree := by simpa [lin] using high 0 1 (Or.inr one_ne_zero)
  have de := high_equal hp p q hj
  have dp := high_gt hp p
  obtain ⟨c,drop⟩ := lower_equal (F 0) (F 1) dp de hj
  have eh : lin (-c) 1 F = F 1 - C c * F 0 := by simp [lin]; ring
  have q' := high (-c) 1 (Or.inr one_ne_zero)
  rw [eh] at q'
  have keep : jac (F 0) (F 1 - C c * F 0) = jac (F 0) (F 1) := by
    simp [jac]
    ring
  have hj' : IsUnit (jac (F 0) (F 1 - C c * F 0)) := keep.symm ▸ hj
  have de' := high_equal hp p q' hj'
  omega
