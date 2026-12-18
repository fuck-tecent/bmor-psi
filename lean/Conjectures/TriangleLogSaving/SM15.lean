import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open MeasureTheory Finset
open scoped Real
noncomputable section

private def chi15 (x : ℝ) := Complex.exp (Complex.I * (x:ℂ))
private lemma n15 (x : ℝ) : ‖chi15 x‖ = 1 := by simp [chi15,Complex.norm_exp]
private lemma int15 (m : ℤ) (hm : m ≠ 0) :
    (∫ x in Set.Icc (0:ℝ) 1,chi15 (2*π*(m:ℝ)*x)) = 0 := by
  let c : ℂ := m*(2*π*Complex.I)
  have h : c ≠ 0 := by unfold c; exact mul_ne_zero (by exact_mod_cast hm : (m:ℂ) ≠ 0) (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  have e (x : ℝ) : chi15 (2*π*(m:ℝ)*x) = Complex.exp (c*x) := by
    unfold chi15 c;push_cast;ring_nf
  simp_rw [e]
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex h,Complex.ofReal_one,mul_one,Complex.ofReal_zero,mul_zero,
    show Complex.exp c = 1 from Complex.exp_int_mul_two_pi_mul_I m,Complex.exp_zero,sub_self,zero_div]

private def form15 {n : ℕ} (M : Fin n → Fin n → ℂ) (a : Fin n → ℂ) :=
  ∑ i,∑ k,a i*star (a k)*M i k
private lemma split15 {n : ℕ} (M : Fin n → Fin n → ℂ) (b : Fin n → ℕ) (a : Fin n → ℂ) :
    (∑ u ∈ univ.image b,form15 M (fun i => if b i = u then a i else 0)) =
      form15 (fun i k => if b i = b k then M i k else 0) a := by
  unfold form15
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_eq_single_of_mem (b i) (mem_image_of_mem _ (mem_univ i))]
  · by_cases e : b i = b k
    · simp [e]
    · simp [e,Ne.symm e]
  · intro u _ h
    simp [Ne.symm h]

private lemma zero15 {n : ℕ} (M : Fin n → Fin n → ℂ) (h : ∀ a,form15 M a = 0)
    (i k : Fin n) : M i k = 0 := by
  have diag (i : Fin n) : M i i = 0 := by
    simpa [form15,ite_mul,mul_ite,apply_ite star] using h (fun j => if j = i then 1 else 0)
  have p (x : ℂ) : x*M i k + star x*M k i = 0 := by
    have e := h (fun j => (if j = i then x else 0)+(if j = k then 1 else 0))
    simp only [form15,star_add,apply_ite star,star_zero,star_one,add_mul,mul_add,
      ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,sum_add_distrib] at e
    rw [add_comm]
    simpa [diag,sum_add_distrib] using e
  have u := p 1
  have v := p Complex.I
  rw [star_one,one_mul,one_mul] at u
  rw [Complex.star_def,Complex.conj_I,neg_mul,← sub_eq_add_neg,← mul_sub] at v
  have e := sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left Complex.I_ne_zero)
  rw [← e,← two_mul] at u
  exact (mul_eq_zero.mp u).resolve_left (by norm_num)

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SM15 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (n d : ℕ) (q : Fin n → Fin d → ℤ) (b : Fin n → ℕ) (w : (Fin d → ℝ) → ℝ),
let I := Set.Icc (0:Fin d → ℝ) 1
MeasureTheory.IntegrableOn w I → (∀ x ∈ I, 0 ≤ w x) → (∫ x in I, w x) = 1 →
let P := fun (i : Fin n) (x : Fin d → ℝ) => e (2*Real.pi*(∑ j, (q i j:ℝ)*x j))
let M : Fin n → Fin n → ℂ := fun i k =>
 (∑ j, (q i j:ℂ)*(q k j:ℂ))*(∫ x in I, (w x:ℂ)*P i x*star (P k x))
let G := fun a : Fin n → ℂ =>
 ∫ x in I, w x * ∑ j : Fin d, ‖∑ i, a i*(q i j:ℂ)*P i x‖^2
(∀ a, (G a:ℂ) = ∑ i, ∑ k, a i*star (a k)*M i k) ∧
((∀ a, G a = ∑ u ∈ Finset.univ.image b, G (fun i => if b i = u then a i else 0)) ↔
 (∀ i k, b i ≠ b k → M i k = 0)) ∧
((∀ x ∈ I, w x = 1) → ∀ i k, M i k = if q i = q k then ∑ j, (q i j:ℂ)^2 else 0)) := by
  intro e n d q b w I iw hw w1 P M G
  let D (i k : Fin n) := ∑ j,(q i j:ℂ)*(q k j:ℂ)
  let F (i k : Fin n) (x : Fin d → ℝ) := (w x:ℂ)*P i x*star (P k x)
  have np (i x) : ‖P i x‖ = 1 := n15 _
  have cp (i) : Continuous (P i) := by unfold P e;fun_prop
  have it (i k) : IntegrableOn (F i k) I volume := by
    have iw' : Integrable (fun x => (w x:ℂ)) (volume.restrict I) := iw.ofReal
    exact (iw'.mul_bdd (cp i).aestronglyMeasurable (.of_forall (fun x => (np i x).le))).mul_bdd
      (cp k).star.aestronglyMeasurable (.of_forall (fun x => by rw [norm_star,np]))
  have form (a) : (G a:ℂ) = form15 M a := by
    let T (j : Fin d) (i : Fin n) (x : Fin d → ℝ) := a i*(q i j:ℂ)*P i x
    let W (i k) := a i*star (a k)*D i k
    have pt (x : Fin d → ℝ) :
        ((w x * ∑ j, ‖∑ i,T j i x‖^2:ℝ):ℂ) = ∑ i,∑ k,W i k * F i k x := by
      have ex (j) : ((‖∑ i,T j i x‖^2:ℝ):ℂ) = ∑ i,∑ k,T j i x * star (T j k x) := by
        rw [Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,star_sum,sum_mul]
        simp_rw [mul_sum]
      rw [Complex.ofReal_mul,Complex.ofReal_sum]
      simp_rw [ex]
      rw [sum_comm]
      simp only [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      unfold W D
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      unfold F T
      simp only [star_mul,star_intCast]
      ring
    have ik (i k) : IntegrableOn (fun x => W i k*F i k x) I volume := (it i k).const_mul _
    change ((∫ x in I,w x * ∑ j, ‖∑ i,T j i x‖^2:ℝ):ℂ) = _
    rw [← integral_complex_ofReal]
    simp_rw [pt]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ => ik i k))]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun k _ => ik i k)]
    apply sum_congr rfl
    intro k _
    rw [integral_const_mul]
    exact mul_assoc _ _ _
  refine ⟨form,?_,?_⟩
  · let N := fun i k => if b i = b k then M i k else 0
    have eq (a) :
        ((∑ u ∈ univ.image b, G (fun i => if b i = u then a i else 0) : ℝ):ℂ) = form15 N a := by
      rw [Complex.ofReal_sum]
      simp_rw [form]
      exact split15 M b a
    constructor
    · intro h i k ne
      have z (a) : form15 (fun i k => M i k-N i k) a = 0 := by
        have r := congrArg Complex.ofReal (h a)
        rw [form,eq] at r
        simp only [form15,mul_sub,sum_sub_distrib]
        exact sub_eq_zero.mpr r
      simpa [N,ne] using zero15 _ z i k
    · intro h a
      apply Complex.ofReal_injective
      rw [form,eq]
      have e : M = N := by
        funext i k
        unfold N
        split
        · rfl
        next ne => exact h i k ne
      rw [e]
  · intro one i k
    by_cases h : q i = q k
    · have same : P i = P k := by unfold P;rw [h]
      have eq (x) : P k x*star (P k x) = 1 := by
        rw [Complex.star_def,Complex.mul_conj,← Complex.sq_norm,np];simp
      unfold M
      rw [if_pos h,same,h]
      simp_rw [mul_assoc (w _:ℂ),eq,mul_one,integral_complex_ofReal,w1,Complex.ofReal_one,mul_one,sq]
    · let T (j : Fin d) (t : ℝ) := chi15 (2*π*((q i j-q k j:ℤ):ℝ)*t)
      have id (x) (hx : x ∈ I) : F i k x = ∏ j,T j (x j) := by
        have neg (t) : star (e t) = e (-t) := by simp [e,Complex.star_def,← Complex.exp_conj]
        have add (x y) : e x*e y = e (x+y) := by simp [e,mul_add,Complex.exp_add]
        unfold F P
        rw [one x hx,Complex.ofReal_one,one_mul,neg,add]
        have r : 2*π*(∑ j,(q i j:ℝ)*x j)+ -(2*π*(∑ j,(q k j:ℝ)*x j)) =
            ∑ j,2*π*((q i j-q k j:ℤ):ℝ)*x j := by
          simp only [Int.cast_sub,mul_sub,sub_mul,sum_sub_distrib,mul_sum,← sub_eq_add_neg,mul_assoc]
        rw [r]
        simp only [e,T,chi15,Complex.ofReal_sum,mul_sum,Complex.exp_sum]
      have zero : (∫ x in I,F i k x) = 0 := by
        rw [setIntegral_congr_fun measurableSet_Icc (show Set.EqOn (F i k) (fun x => ∏ j,T j (x j)) I from id)]
        rw [← Set.pi_univ_Icc,volume_pi,Measure.restrict_pi_pi,
          integral_fintype_prod_eq_prod (E:=fun _ : Fin d => ℝ) T]
        obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        exact prod_eq_zero (mem_univ j) (int15 _ (sub_ne_zero.mpr hj))
      rw [if_neg h]
      change D i k * (∫ x in I,F i k x) = 0
      rw [zero,mul_zero]
