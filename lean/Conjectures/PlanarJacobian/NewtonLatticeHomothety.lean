import Mathlib

namespace PlanarNewtonHomothetyProof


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
  have hsum1 : f 1 + g 1 ≠ 0 := by positivity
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


namespace NewtonCoordinate
open NewtonEnvelope

private theorem products_commute (a b : Index) (hd : a 0*b 1=a 1*b 0) (i j : Fin 2) :
    (a i : ℝ) * (b j : ℝ) = (a j : ℝ) * (b i : ℝ) := by
  have d : (a 0 : ℝ) * (b 1 : ℝ) = (a 1 : ℝ) * (b 0 : ℝ) := by exact_mod_cast hd
  fin_cases i <;> fin_cases j <;> first | rfl | exact d | exact d.symm

theorem match_coordinates (i j : Fin 2) (a b : Index) (t : ℝ) (Adeg Bdeg : ℕ)
    (ha : 0 < value i j a t) (hd : a 0*b 1=a 1*b 0)
    (h : (Bdeg:ℝ)*value i j a t=(Adeg:ℝ)*value i j b t) (q : Fin 2) :
    Bdeg*a q=Adeg*b q := by
  have cross : value i j a t * (b q : ℝ) = value i j b t * (a q : ℝ) := by
    unfold value
    linear_combination products_commute a b hd i q + t * products_commute a b hd j q
  have sc : (value i j a t) * ((Bdeg:ℝ)*(a q:ℝ)) =
      value i j a t * ((Adeg:ℝ)*(b q:ℝ)) := by
    linear_combination (a q : ℝ)*h - (Adeg:ℝ)*cross
  exact_mod_cast (mul_left_cancel₀ ha.ne' sc)

theorem reduced_match (i j : Fin 2) (a b : Index) (t : ℝ) (Adeg Bdeg : ℕ)
    (ha : 0 < value i j a t) (hd : a 0*b 1=a 1*b 0)
    (h : (Bdeg:ℝ)*value i j a t=(Adeg:ℝ)*value i j b t) (q : Fin 2) :
    (Bdeg/Adeg.gcd Bdeg)*a q=(Adeg/Adeg.gcd Bdeg)*b q := by
  let g := Adeg.gcd Bdeg
  by_cases hg : 0 < g
  · have h1 := match_coordinates i j a b t Adeg Bdeg ha hd h q
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←Nat.mul_assoc,←Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right Adeg Bdeg),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left Adeg Bdeg)]
    exact h1
  · have gz : Adeg.gcd Bdeg = 0 := by dsimp only [g] at hg; omega
    simp [gz]

end NewtonCoordinate


namespace NewtonExpose

abbrev Plane := ℚ × ℚ

/-- A convex subset avoiding a point can meet the vertical line through it on only one side. -/
private theorem vertical_sign (C : Set Plane) (hc : Convex ℚ C) (p : Plane) (hp : p ∉ C) :
    ∃ b : ℚ, ∀ y : ℚ, (p.1, y) ∈ C → 0 < b * (y-p.2) := by
  by_cases h : ∃ s : ℚ, (p.1,s) ∈ C ∧ s < p.2
  · obtain ⟨s, hs, hsp⟩ := h
    refine ⟨-1, fun t ht => ?_⟩
    suffices t < p.2 by linarith
    by_contra! hpt
    have hst : 0 < t-s := by linarith
    let u := (t-p.2)/(t-s)
    let v := (p.2-s)/(t-s)
    have hu : 0 ≤ u := div_nonneg (by linarith) hst.le
    have hv : 0 ≤ v := div_nonneg (by linarith) hst.le
    have huv : u + v = 1 := by dsimp [u,v]; field_simp; ring
    have hc' := hc hs ht hu hv huv
    apply hp
    convert hc' using 1
    apply Prod.ext
    · change p.1 = u*p.1 + v*p.1
      linear_combination -p.1*huv
    · change p.2 = u*s + v*t
      dsimp [u,v]
      field_simp
      ring
  · refine ⟨1, fun t ht => ?_⟩
    have hn : ¬t < p.2 := fun htp => h ⟨t,ht,htp⟩
    have he : t ≠ p.2 := by
      rintro rfl
      exact hp ht
    exact by simpa using sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) he.symm)

private theorem between_finsets (L U : Finset ℚ) (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ a : ℚ, (∀ l ∈ L, l < a) ∧ ∀ u ∈ U, a < u := by
  by_cases hl : L.Nonempty
  · by_cases hu : U.Nonempty
    · obtain ⟨a,ha,hb⟩ := exists_between (h _ (L.max'_mem hl) _ (U.min'_mem hu))
      exact ⟨a, fun x hx => (L.le_max' x hx).trans_lt ha, fun y hy => hb.trans_le (U.min'_le y hy)⟩
    · exact ⟨L.max' hl + 1, fun x hx => by linarith [L.le_max' x hx],
        fun y hy => (hu ⟨y,hy⟩).elim⟩
  · by_cases hu : U.Nonempty
    · exact ⟨U.min' hu - 1, fun x hx => (hl ⟨x,hx⟩).elim,
        fun y hy => by linarith [U.min'_le y hy]⟩
    · exact ⟨0, fun x hx => (hl ⟨x,hx⟩).elim, fun y hy => (hu ⟨y,hy⟩).elim⟩

/-- Strict rational separation of a point from the convex hull of a finite set of rational points. -/
theorem separate (S : Finset Plane) (p : Plane) (hp : p ∉ convexHull ℚ (S : Set Plane)) :
    ∃ a b : ℚ, ∀ x ∈ S, a*x.1+b*x.2 < a*p.1+b*p.2 := by
  classical
  let C := convexHull ℚ (S : Set Plane)
  have hc : Convex ℚ C := convex_convexHull _ _
  obtain ⟨b,hb⟩ := vertical_sign C hc p hp
  let dx (x : Plane) := x.1-p.1
  let dy (x : Plane) := x.2-p.2
  let L := (S.filter fun x => 0 < dx x).image (fun x => (-b*dy x)/dx x)
  let U := (S.filter fun x => dx x < 0).image (fun x => (b*dy x)/(-dx x))
  have bounds : ∀ l ∈ L, ∀ u ∈ U, l < u := by
    intro l hl u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hxs,hxp⟩ := Finset.mem_filter.mp hx
    obtain ⟨hys,hyn⟩ := Finset.mem_filter.mp hy
    have hd : 0 < dx x - dx y := by linarith
    let t := (-dx y)/(dx x-dx y)
    let z := dx x/(dx x-dx y)
    have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
    have hz : 0 ≤ z := div_nonneg hxp.le hd.le
    have htz : t+z=1 := by dsimp [t,z]; field_simp; ring
    have hxy : t • x + z • y ∈ C := hc (subset_convexHull ℚ _ hxs) (subset_convexHull ℚ _ hys) ht hz htz
    have he : t • x + z • y = (p.1,p.2 + ((-dx y)*dy x+dx x*dy y)/(dx x-dx y)) := by
      apply Prod.ext
      · change t*x.1+z*y.1=p.1
        dsimp only [t,z]
        field_simp [hd.ne']
        dsimp only [dx]
        ring
      · change t*x.2+z*y.2=_
        dsimp only [t,z]
        field_simp [hd.ne']
        dsimp only [dx,dy]
        ring
    rw [he] at hxy
    have h := hb _ hxy
    rw [add_sub_cancel_left, ← mul_div_assoc] at h
    apply (div_lt_div_iff₀ hxp (neg_pos.mpr hyn)).mpr
    nlinarith only [(div_pos_iff_of_pos_right hd).mp h]
  obtain ⟨a,ha,ha'⟩ := between_finsets L U bounds
  refine ⟨-a,-b,fun x hx => ?_⟩
  suffices 0 < a*dx x+b*dy x by dsimp [dx,dy] at this; linarith
  rcases lt_trichotomy (dx x) 0 with hn|he|hp
  · have h := ha' _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hn⟩))
    have h' := (lt_div_iff₀ (neg_pos.mpr hn)).mp h
    linarith
  · have he' : x.1 = p.1 := sub_eq_zero.mp he
    have hxC : (p.1,x.2) ∈ C := by rw [← he']; exact subset_convexHull ℚ _ hx
    simpa [he,dy] using hb _ hxC
  · have h := ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hp⟩))
    have h' := (div_lt_iff₀ hp).mp h
    linarith

/-- Every rational extreme point is the unique maximum of a rational linear functional on the
generating point set. -/
theorem expose_vertex (S : Finset Plane) (p : Plane)
    (hp : p ∈ (convexHull ℚ (S : Set Plane)).extremePoints ℚ) :
    p ∈ S ∧ ∃ a b : ℚ, ∀ x ∈ S, x ≠ p → a*x.1+b*x.2 < a*p.1+b*p.2 := by
  classical
  refine ⟨extremePoints_convexHull_subset hp, ?_⟩
  have hout := ((convex_convexHull ℚ (S : Set Plane)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hp).2
  have hsubset : (↑(S.erase p) : Set Plane) ⊆ (convexHull ℚ (S : Set Plane)) \ {p} := by
    intro x hx
    obtain ⟨hne, hS⟩ := Finset.mem_erase.mp hx
    exact ⟨subset_convexHull ℚ _ hS, hne⟩
  obtain ⟨a,b,h⟩ := separate (S.erase p) p (fun h => hout (convexHull_mono hsubset h))
  exact ⟨a,b,fun x hx hne => h x (Finset.mem_erase.mpr ⟨hne,hx⟩)⟩

/-- A strict maximum on the generating points gives a strict maximum on every other point of the hull. -/
theorem unique_max_on_hull (S : Finset Plane) (p : Plane) (f : Plane →ₗ[ℚ] ℚ)
    (h : ∀ x ∈ S, x ≠ p → f x < f p) :
    ∀ x ∈ convexHull ℚ (S : Set Plane), x ≠ p → f x < f p := by
  let T : Set Plane := {x | x = p ∨ f x < f p}
  have hST : (S : Set Plane) ⊆ T := by
    intro x hx
    exact (eq_or_ne x p).imp_right (h x hx)
  have hTc : Convex ℚ T := by
    intro x hx y hy u v hu hv huv
    obtain rfl | hupos := eq_or_lt_of_le hu
    · simpa [show v = 1 by linarith] using hy
    obtain rfl | hvpos := eq_or_lt_of_le hv
    · simpa [show u = 1 by linarith] using hx
    change x = p ∨ f x < f p at hx
    change y = p ∨ f y < f p at hy
    change u • x + v • y = p ∨ f (u • x + v • y) < f p
    have hxle : f x ≤ f p := hx.elim (fun e => le_of_eq (congrArg f e)) le_of_lt
    have hyle : f y ≤ f p := hy.elim (fun e => le_of_eq (congrArg f e)) le_of_lt
    have bound : u * f p + v * f p = f p := by rw [← add_mul, huv, one_mul]
    rcases hx with rfl | hlt
    · rcases hy with rfl | hlt
      · exact Or.inl (by rw [← add_smul, huv, one_smul])
      · right
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact (add_lt_add_of_le_of_lt (show u*f x ≤ u*f x from le_rfl) (mul_lt_mul_of_pos_left hlt hvpos)).trans_eq bound
    · right
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt hupos)
        (mul_le_mul_of_nonneg_left hyle hv)).trans_eq bound
  intro x hx hne
  exact (convexHull_min hST hTc hx).resolve_left hne

/-- The exposing functional has rational coordinates and attains its maximum on the whole polygon
at this vertex alone. -/
theorem expose_hull (S : Finset Plane) (p : Plane)
    (hp : p ∈ (convexHull ℚ (S : Set Plane)).extremePoints ℚ) :
    ∃ a b : ℚ, ∀ x ∈ convexHull ℚ (S : Set Plane), x ≠ p → a*x.1+b*x.2 < a*p.1+b*p.2 := by
  obtain ⟨_,a,b,hab⟩ := expose_vertex S p hp
  exact ⟨a,b,unique_max_on_hull S p (a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ) hab⟩

end NewtonExpose


namespace NewtonStable

open Filter Topology Set

abbrev Index := Fin 2 →₀ ℕ

noncomputable def value (i j : Fin 2) (a : Index) (t : ℝ) := (a i : ℝ) + t * (a j : ℝ)

private theorem perturb (i j : Fin 2) (A : Finset Index) (a : Index) (bad : Finset ℝ)
    (t₀ : ℝ) (hp : 0 < value i j a t₀)
    (hs : ∀ d ∈ A, d ≠ a → value i j d t₀ < value i j a t₀) :
    ∃ t ∉ bad, 0 < value i j a t ∧ ∀ d ∈ A, d ≠ a → value i j d t < value i j a t := by
  classical
  have ct (d : Index) : Continuous (value i j d) := by unfold value; fun_prop
  have hp' : ∀ᶠ t in 𝓝 t₀, 0 < value i j a t :=
    tendsto_const_nhds.eventually_lt (ct a).continuousAt hp
  have hs' : ∀ᶠ t in 𝓝 t₀, ∀ d ∈ A, d ≠ a → value i j d t < value i j a t := by
    apply (eventually_all_finset A).mpr
    intro d hd
    by_cases he : d = a
    · simp [he]
    · exact ((ct d).continuousAt.eventually_lt (ct a).continuousAt (hs d hd he)).mono
        (fun _ h _ => h)
  obtain ⟨l,u,htu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hp'.and hs')
  obtain ⟨t,ht,htb⟩ := (Ioo_infinite (htu.1.trans htu.2)).exists_notMem_finset bad
  exact ⟨t,htb,hsub ht⟩

private theorem normalize_chart (i j : Fin 2) {α β : ℝ} (hα : 0 < α)
    (A : Finset Index) (a : Index) (bad : Finset ℝ)
    (hp : 0 < α * (a i) + β * (a j))
    (hs : ∀ d ∈ A, d ≠ a → α * (d i) + β * (d j) < α * (a i) + β * (a j)) :
    ∃ t ∉ bad, 0 < value i j a t ∧ ∀ d ∈ A, d ≠ a → value i j d t < value i j a t := by
  have he (d : Index) : α * value i j d (β/α) = α * (d i) + β * (d j) := by
    unfold value
    field_simp
  apply perturb i j A a bad (β/α)
  · apply (mul_pos_iff_of_pos_left hα).mp
    rwa [he]
  · intro d hd hda
    apply (mul_lt_mul_iff_right₀ hα).mp
    simpa only [he] using hs d hd hda

theorem expose_in_chart (A : Finset Index) (a : Index) (α β : ℝ)
    (hp : 0 < α * (a 0) + β * (a 1))
    (hs : ∀ d ∈ A, d ≠ a → α * (d 0) + β * (d 1) < α * (a 0) + β * (a 1))
    (bad : Fin 2 → Fin 2 → Finset ℝ) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ t ∉ bad i j, 0 < value i j a t ∧
      ∀ d ∈ A, d ≠ a → value i j d t < value i j a t := by
  by_cases hα : 0 < α
  · exact ⟨0,1,by decide,normalize_chart 0 1 hα A a (bad 0 1) hp hs⟩
  · have hβ : 0 < β := by
      by_contra! hh
      have h1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hα) (Nat.cast_nonneg (α:=ℝ) (a 0))
      have h2 := mul_nonpos_of_nonpos_of_nonneg hh (Nat.cast_nonneg (α:=ℝ) (a 1))
      linarith
    refine ⟨1,0,by decide,normalize_chart 1 0 (β:=α) hβ A a (bad 1 0) ?_ ?_⟩
    · simpa only [add_comm] using hp
    · intro d hd hda
      simpa only [add_comm] using hs d hd hda

theorem rational_expose_in_chart (A : Finset Index) (a : Index) (α β : ℚ)
    (hp : 0 < α * (a 0) + β * (a 1))
    (hs : ∀ d ∈ A, d ≠ a → α * (d 0) + β * (d 1) < α * (a 0) + β * (a 1))
    (bad : Fin 2 → Fin 2 → Finset ℝ) :
    ∃ i j : Fin 2, i ≠ j ∧ ∃ t ∉ bad i j, 0 < value i j a t ∧
      ∀ d ∈ A, d ≠ a → value i j d t < value i j a t := by
  apply expose_in_chart A a (α : ℝ) (β : ℝ) _ _ bad
  · exact_mod_cast hp
  · intro d hd hda
    exact_mod_cast hs d hd hda

end NewtonStable


namespace NewtonHull

abbrev Plane := ℚ × ℚ

noncomputable def vertices (S : Finset Plane) : Finset Plane := by
  classical
  exact S.filter fun x => x ∉ convexHull ℚ (↑(S.erase x) : Set Plane)

private theorem erase_spans {S : Finset Plane} {x : Plane}
    (h : x ∈ convexHull ℚ (↑(S.erase x) : Set Plane)) :
    convexHull ℚ (S : Set Plane) = convexHull ℚ (↑(S.erase x) : Set Plane) := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_convexHull ..)
    intro y hy
    by_cases eq : y = x
    · simpa [eq] using h
    · exact subset_convexHull ℚ _ (Finset.mem_erase.mpr ⟨eq, hy⟩)
  · exact convexHull_mono (fun _ hy => Finset.mem_of_mem_erase hy)

private theorem strict_max_extreme (S : Finset Plane) {x : Plane} (hx : x ∈ S)
    (f : Plane →ₗ[ℚ] ℚ) (hi : ∀ y ∈ S, y ≠ x → f y < f x) :
    x ∈ (convexHull ℚ (S : Set Plane)).extremePoints ℚ := by
  have unique := NewtonExpose.unique_max_on_hull S x f hi
  apply (convex_convexHull ℚ (S : Set Plane)).mem_extremePoints_iff_convex_sdiff.mpr
  refine ⟨subset_convexHull ℚ _ hx,?_⟩
  have cut : convexHull ℚ (S : Set Plane) \ {x} =
      convexHull ℚ (S : Set Plane) ∩ {y | f y < f x} := by
    ext y
    constructor
    · rintro ⟨hy,hn⟩
      exact ⟨hy,unique _ hy hn⟩
    · rintro ⟨hy,lt⟩
      exact ⟨hy,fun eq => (ne_of_lt lt) (congrArg f (Set.mem_singleton_iff.mp eq))⟩
  rw [cut]
  exact (convex_convexHull ℚ _).inter (convex_halfSpace_lt f.isLinear (f x))

theorem mem_vertices_iff_extreme (S : Finset Plane) (x : Plane) :
    x ∈ vertices S ↔ x ∈ (convexHull ℚ (S : Set Plane)).extremePoints ℚ := by
  classical
  simp only [vertices,Finset.mem_filter]
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨a,b,h⟩ := NewtonExpose.separate (S.erase x) x hn
    let f : Plane →ₗ[ℚ] ℚ := a • LinearMap.fst ℚ ℚ ℚ + b • LinearMap.snd ℚ ℚ ℚ
    apply strict_max_extreme S hx f
    intro y hy ne
    exact h y (Finset.mem_erase.mpr ⟨ne,hy⟩)
  · intro hx
    refine ⟨extremePoints_convexHull_subset hx, fun h => ?_⟩
    rw [erase_spans h] at hx
    exact Finset.notMem_erase x S (extremePoints_convexHull_subset hx)

theorem convexHull_extremes (S : Finset Plane) :
    convexHull ℚ (S : Set Plane) = convexHull ℚ ((convexHull ℚ (S : Set Plane)).extremePoints ℚ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, x ∈ convexHull ℚ (↑(S.erase x) : Set Plane)
    · obtain ⟨x,hx,h⟩ := h
      rw [erase_spans h]
      exact ih (S.erase x) (Finset.erase_ssubset hx)
    · apply Set.Subset.antisymm
      · apply convexHull_mono
        intro x hx
        exact (mem_vertices_iff_extreme S x).mp (Finset.mem_filter.mpr ⟨hx,fun hh => h ⟨x,hx,hh⟩⟩)
      · exact convexHull_min extremePoints_subset (convex_convexHull ℚ _)

theorem convexHull_vertices (S : Finset Plane) :
    convexHull ℚ (S : Set Plane) = convexHull ℚ (↑(vertices S) : Set Plane) := by
  have sets : (↑(vertices S) : Set Plane) = (convexHull ℚ (S : Set Plane)).extremePoints ℚ :=
    Set.ext (mem_vertices_iff_extreme S)
  rw [sets]
  exact convexHull_extremes S

theorem expose_vertex (S : Finset Plane) (x : Plane) (hx : x ∈ vertices S) :
    x ∈ S ∧ ∃ a b : ℚ, ∀ y ∈ S, y ≠ x → a*y.1+b*y.2 < a*x.1+b*x.2 :=
  NewtonExpose.expose_vertex S x ((mem_vertices_iff_extreme S x).mp hx)

end NewtonHull


namespace NewtonGrid

abbrev E := Fin 2 →₀ ℕ
abbrev Plane := ℚ × ℚ

def pt (a : E) : Plane := ((a 0 : ℚ), (a 1 : ℚ))

def N (S : Finset E) : Set Plane := convexHull ℚ (pt '' (S : Set E))

def scale (d : ℕ) (e : ℕ × ℕ) : Plane := ((d * e.1 : ℕ), (d * e.2 : ℕ))

def poly (d : ℕ) (G : Finset (ℕ × ℕ)) : Set Plane :=
  convexHull ℚ (scale d '' (G : Set (ℕ × ℕ)))

/-- A pair of lattice points in the ratio m:n comes from one common lattice point. -/
private theorem common_coordinates {m n : ℕ} (hm : 0 < m) (hcop : m.Coprime n)
    {a b : E} (h : ∀ i, n * a i = m * b i) (i : Fin 2) :
    m * (a i / m) = a i ∧ n * (a i / m) = b i := by
  have dvd : m ∣ a i := hcop.dvd_of_dvd_mul_left (h i ▸ dvd_mul_right m (b i))
  have he : m * (a i / m) = a i := Nat.mul_div_cancel' dvd
  refine ⟨he,Nat.eq_of_mul_eq_mul_left hm ?_⟩
  calc m * (n * (a i / m)) = n * (m * (a i / m)) := by ring
       _ = m * b i := by rw [he, h]

theorem reconstruct (S T : Finset E) (m n : ℕ) (hm : 0 < m) (hcop : m.Coprime n)
    (hullS : N S = convexHull ℚ ((N S).extremePoints ℚ))
    (hullT : N T = convexHull ℚ ((N T).extremePoints ℚ))
    (matchS : ∀ p ∈ (N S).extremePoints ℚ,
      ∃ a ∈ S, ∃ b ∈ T, pt a = p ∧ ∀ i, n * a i = m * b i)
    (matchT : ∀ p ∈ (N T).extremePoints ℚ,
      ∃ a ∈ S, ∃ b ∈ T, pt b = p ∧ ∀ i, n * a i = m * b i) :
    ∃ G : Finset (ℕ × ℕ), N S = poly m G ∧ N T = poly n G := by
  classical
  let pairs := (S.product T).filter fun z => ∀ i, n * z.1 i = m * z.2 i
  let root (z : E × E) := (z.1 0 / m, z.1 1 / m)
  let G := pairs.image root
  have specs {z : E × E} (hz : z ∈ pairs) :
      z.1 ∈ S ∧ z.2 ∈ T ∧ scale m (root z) = pt z.1 ∧ scale n (root z) = pt z.2 := by
    obtain ⟨hst,h⟩ := Finset.mem_filter.mp hz
    obtain ⟨hs,ht⟩ := Finset.mem_product.mp hst
    have h0 := common_coordinates hm hcop h 0
    have h1 := common_coordinates hm hcop h 1
    refine ⟨hs,ht,?_,?_⟩ <;> simp only [scale,root,pt,h0.1,h1.1,h0.2,h1.2]
  have mem_pair {a b : E} (ha : a ∈ S) (hb : b ∈ T) (h : ∀ i, n*a i=m*b i) :
      (a,b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,h⟩
  refine ⟨G,Set.Subset.antisymm ?_ ?_,Set.Subset.antisymm ?_ ?_⟩
  · rw [hullS]
    apply convexHull_mono
    intro p hp
    obtain ⟨a,ha,b,hb,rfl,he⟩ := matchS p hp
    have h := mem_pair ha hb he
    exact ⟨root (a,b),Finset.mem_image_of_mem root h,(specs h).2.2.1⟩
  · apply convexHull_mono
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨z.1,(specs hz).1,(specs hz).2.2.1.symm⟩
  · rw [hullT]
    apply convexHull_mono
    intro p hp
    obtain ⟨a,ha,b,hb,rfl,he⟩ := matchT p hp
    have h := mem_pair ha hb he
    exact ⟨root (a,b),Finset.mem_image_of_mem root h,(specs h).2.2.2⟩
  · apply convexHull_mono
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨z.2,(specs hz).2.1,(specs hz).2.2.2.symm⟩

end NewtonGrid

namespace NewtonPair
open NewtonEnvelope MvPolynomial

def pt (a : Index) : ℚ × ℚ := (a 0, a 1)

private theorem pt_inj : Function.Injective pt := by
  intro a b e
  have e0 := congrArg Prod.fst e
  have e1 := congrArg Prod.snd e
  dsimp [pt] at e0 e1
  ext i
  fin_cases i <;> first | exact_mod_cast e0 | exact_mod_cast e1

theorem paired {k : Type*} [Field k] [CharZero k] (P Q : MvPolynomial (Fin 2) k)
    (hp : 1 < P.totalDegree) (hq : 1 < Q.totalDegree)
    (J : IsUnit (pderiv 0 (P : MvPolynomial (Fin 2) k) * pderiv 1 Q - pderiv 1 P * pderiv 0 Q))
    (p : ℚ × ℚ) (he : p ∈ (convexHull ℚ (pt '' (pts P.support : Set Index))).extremePoints ℚ) :
    ∃ a ∈ pts P.support, ∃ b ∈ pts Q.support, pt a = p ∧ ∀ i,
      (Q.totalDegree / P.totalDegree.gcd Q.totalDegree)*a i =
      (P.totalDegree / P.totalDegree.gcd Q.totalDegree)*b i := by
  classical
  let S := (pts P.support).image pt
  have hs : (S : Set (ℚ × ℚ)) = pt '' (pts P.support : Set Index) := Finset.coe_image
  obtain ⟨pm,α,β,hi⟩ := NewtonExpose.expose_vertex S p (by rwa [hs])
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp pm
  by_cases az : a = 0
  · subst a
    exact ⟨0,ha,0,Finset.mem_insert_self ..,rfl,by simp⟩
  have strict (d) (hd : d ∈ pts P.support) (hne : d ≠ a) :=
    hi (pt d) (Finset.mem_image_of_mem _ hd) (fun eq => hne (pt_inj eq))
  have pos := strict 0 (Finset.mem_insert_self ..) (Ne.symm az)
  simp only [pt, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_zero, add_zero] at pos
  obtain ⟨i,j,hij,t,ht,ap,pa⟩ := NewtonStable.rational_expose_in_chart (pts P.support) a α β pos
    strict (fun i j => exceptional i j Q.support)
  obtain ⟨b,hb,eb,qb⟩ := strict_max i j hij Q.support ht
  have pa' : ∀ x ∈ pts P.support, x ≠ a → value i j x t < value i j a t := pa
  have ea : env i j P.support t = value i j a t := by
    apply le_antisymm _ (value_le_env i j _ ha t)
    apply Finset.sup'_le
    intro x hx
    by_cases ex : x=a
    · simp [ex]
    · exact (pa' _ hx ex).le
  have eq := NewtonAxis.chart_identity hp hq J i j hij t
  rw [ea,eb] at eq
  have bp : 0 < value i j b t := by
    have y : 0 < value i j a t := ap
    have posq : (0:ℝ) < Q.totalDegree := by exact_mod_cast (show 0 < Q.totalDegree by omega)
    have hp' : (0:ℝ) < P.totalDegree := by exact_mod_cast (show 0 < P.totalDegree by omega)
    exact (mul_pos_iff_of_pos_right hp').mp (eq.symm ▸ mul_pos y posq)
  have det := NewtonAxis.chart_det hp hq J i j hij t a b ha hb ap bp pa' qb
  exact ⟨a,ha,b,hb,rfl,NewtonCoordinate.reduced_match i j a b t _ _ ap det (by linarith only [eq])⟩
end NewtonPair


end PlanarNewtonHomothetyProof

open PlanarNewtonHomothetyProof

theorem Conjectures.PlanarJacobian.NewtonLatticeHomothety : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [CharZero k],
    let A := MvPolynomial (Fin 2) k
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    ∀ P Q : A, 1 < P.totalDegree → 1 < Q.totalDegree → IsUnit (J P Q) →
    let N₀ : A → Set (ℚ × ℚ) := fun H =>
      convexHull ℚ (insert (0, 0)
        ((fun e : Fin 2 →₀ ℕ => ((e 0 : ℚ), (e 1 : ℚ))) '' (H.support : Set _)))
    let g := Nat.gcd P.totalDegree Q.totalDegree
    ∃ S : Finset (ℕ × ℕ),
      let poly : ℕ → Set (ℚ × ℚ) := fun d =>
        convexHull ℚ ((fun e : ℕ × ℕ =>
          (((d * e.1 : ℕ) : ℚ), ((d * e.2 : ℕ) : ℚ))) '' (S : Set _))
      N₀ P = poly (P.totalDegree / g) ∧ N₀ Q = poly (Q.totalDegree / g)) := by
  classical
  intro k _ _ A J P Q hp hq hJ N g
  let S := NewtonEnvelope.pts P.support
  let T := NewtonEnvelope.pts Q.support
  have hc (s : Finset NewtonGrid.E) : NewtonGrid.N s = convexHull ℚ ((NewtonGrid.N s).extremePoints ℚ) := by
    simpa only [NewtonGrid.N, Finset.coe_image] using NewtonHull.convexHull_extremes (s.image NewtonGrid.pt)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hm : 0 < P.totalDegree / g := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..)) hg
  have hrev : IsUnit (J Q P) := by
    have e : J Q P = -(J P Q) := by dsimp [J]; ring
    rw [e]
    exact hJ.neg
  obtain ⟨G,hS,hT⟩ := NewtonGrid.reconstruct S T (P.totalDegree/g) (Q.totalDegree/g) hm
    (Nat.coprime_div_gcd_div_gcd hg) (hc S) (hc T) (NewtonPair.paired P Q hp hq hJ) (by
      intro p ep
      obtain ⟨b,hb,a,ha,e,h⟩ := NewtonPair.paired Q P hq hp hrev p ep
      exact ⟨a,ha,b,hb,e,fun i => by simpa only [g,Nat.gcd_comm Q.totalDegree P.totalDegree] using (h i).symm⟩)
  have translate (H : A) : NewtonGrid.N (NewtonEnvelope.pts H.support) = N H := by
    simp only [NewtonGrid.N, NewtonEnvelope.pts, Finset.coe_insert, Set.image_insert_eq]
    simp [N, NewtonGrid.pt]
    rfl
  exact ⟨G,(translate P).symm.trans hS,(translate Q).symm.trans hT⟩
