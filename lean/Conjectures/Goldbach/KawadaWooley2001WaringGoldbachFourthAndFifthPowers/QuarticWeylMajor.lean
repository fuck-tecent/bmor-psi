import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticCompletion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticWeightSum

section
namespace KawadaWooley.QuarticMonomial
open Finset Polynomial AnalyticNumberTheory.ExponentialSums
open KawadaWooley.QuarticCompletion
noncomputable section

def phase {q : ℕ} [NeZero q] (a : ℕ) (x : ZMod q) : ℂ := ZMod.stdAddChar ((a:ZMod q)*x^4)
def coeff {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) : ℂ := ZMod.dft (phase a) b
def twist {q : ℕ} [NeZero q] (A L : ℕ) (β : ℝ) (b : ZMod q) : ℂ :=
  ∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4+(b.val:ℝ)/q*n)

private theorem phase_integer {q : ℕ} [NeZero q] (a n : ℕ) :
    phase (q := q) a n = e ((a:ℝ)/q*(n:ℝ)^4) := by
  rw [phase,show (a:ZMod q)*(n:ZMod q)^4 = (((a:ℤ)*(n:ℤ)^4 : ℤ):ZMod q) by simp,ZMod.stdAddChar_coe]
  unfold e
  push_cast
  congr 1
  ring

private theorem summand {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) (n : ℕ) :
    ZMod.stdAddChar (-((n:ZMod q)*b)) • phase (q := q) a n = e ((a:ℝ)/q*(n:ℝ)^4+((-b).val:ℝ)/q*n) := by
  rw [show -((n:ZMod q)*b) = (-b)*(n:ZMod q) by ring,
    linearPhase_integer,phase_integer,smul_eq_mul,e_add,mul_comm]

theorem monomial_completion {q : ℕ} [NeZero q] (a A L : ℕ) (β : ℝ) :
    (∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)) =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, coeff a b * twist A L β b := by
  have hinv (n : ℕ) : phase (q := q) a n =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, e ((b.val:ℝ)/q*n) * coeff a b := by
    have h := congrFun ((ZMod.dft (N := q) (E := ℂ)).symm_apply_apply (phase a)) (n:ZMod q)
    simpa only [ZMod.invDFT_apply,smul_eq_mul,linearPhase_integer,coeff] using h.symm
  have hsum (n : ℕ) : e (((a:ℝ)/q+β)*(n:ℝ)^4) =
      (q:ℂ)⁻¹ * ∑ b : ZMod q, coeff a b * e (β*(n:ℝ)^4+(b.val:ℝ)/q*n) := by
    rw [add_mul,e_add,← phase_integer,hinv,mul_assoc,sum_mul]
    apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
    apply sum_congr rfl
    intro b _
    rw [e_add]
    ring
  simp_rw [hsum]
  rw [← mul_sum]
  apply congrArg (fun z : ℂ => (q:ℂ)⁻¹*z)
  rw [sum_comm]
  exact sum_congr rfl fun b _ => (mul_sum ..).symm

private theorem sum_over_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ range q, f n := by
  symm
  apply sum_bij (s := range q) (fun (n : ℕ) _ => (n:ZMod q)) (fun _ _ => mem_univ _)
  · intro n hn m hm he
    simpa only [ZMod.val_natCast_of_lt (mem_range.mp hn),ZMod.val_natCast_of_lt (mem_range.mp hm)] using congrArg ZMod.val he
  · exact fun z _ => ⟨z.val,mem_range.mpr z.val_lt,by simp⟩
  · exact fun _ _ => rfl

private theorem sum_over_interval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ z : ZMod q, f z = ∑ n ∈ Ioc 0 q, f n := by
  rw [sum_over_range]
  have hs := Finset.sum_range_succ (fun n : ℕ => f (n:ZMod q)) q
  rw [Nat.range_succ_eq_Icc_zero,← add_sum_Ioc_eq_sum_Icc (Nat.zero_le q)] at hs
  simp only [Nat.cast_zero, ZMod.natCast_self] at hs
  linear_combination -hs

theorem constant_coefficient {q : ℕ} [NeZero q] (a : ℕ) :
    coeff (q := q) a 0 = AnalyticNumberTheory.ExponentialSums.completeExpSum q a 4 := by
  rw [coeff,ZMod.dft_apply,sum_over_range]
  unfold AnalyticNumberTheory.ExponentialSums.completeExpSum
  refine sum_congr rfl fun n _ => ?_
  simp only [mul_zero,neg_zero,AddChar.map_zero_eq_one,one_smul,phase_integer,e]
  congr 1
  push_cast
  ring

private def poly (θ t : ℝ) : ℝ[X] := monomial 4 θ + monomial 1 t

theorem coefficient_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q), a.Coprime q →
      ‖coeff a b‖ ≤ C*(q:ℝ)^(7/8+ε) := by
  obtain ⟨C,hC,hw⟩ := weyl_inequality (k := 4) (by decide) hε
  refine ⟨C*(3:ℝ)^(1/8:ℝ),by positivity,?_⟩
  intro q _ a b hcop
  let θ := (a:ℝ)/q
  let t := ((-b).val:ℝ)/q
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast (NeZero.pos q)
  have hd : (poly θ t).natDegree ≤ 4 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (natDegree_monomial_le _) ((natDegree_monomial_le _).trans (by decide)))
  have hθ : (poly θ t).coeff 4 = θ := by simp [poly,Polynomial.coeff_monomial]
  have hz : |(poly θ t).coeff 4 - (a:ℝ)/q| ≤ 1/(q:ℝ)^2 := by rw [hθ]; simp [θ]
  have h := hw (poly θ t) hd (a:ℤ) q (NeZero.pos q) (by simpa) (by simpa using hz) 0 q (NeZero.pos q)
  have he : coeff a b = ∑ n ∈ Ioc 0 q, e ((poly θ t).eval n) := by
    rw [coeff,ZMod.dft_apply,sum_over_interval]
    apply sum_congr rfl
    intro n _
    simpa [poly,eval_monomial,θ,t] using summand a b n
  rw [he]
  norm_num only [zero_add,Nat.cast_ofNat,Int.reduceSub,zpow_neg,zpow_ofNat,Nat.reducePow] at h
  have hpow : (q:ℝ)*(q:ℝ)^(-(4:ℝ)) ≤ (q:ℝ)⁻¹ := by
    have h2 : (q:ℝ)^2 ≤ (q:ℝ)^4 := pow_le_pow_right₀ hq1 (by decide)
    rw [Real.rpow_neg hq.le,show (q:ℝ)^(4:ℝ)=(q:ℝ)^4 from Real.rpow_natCast ..]
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (pow_pos hq _) hq]
    nlinarith only [h2]
  have hbase : (q:ℝ)⁻¹+(q:ℝ)⁻¹+(q:ℝ)*(q:ℝ)^(-(4:ℝ)) ≤ 3*(q:ℝ)⁻¹ := by linarith
  apply h.trans
  calc
    _ ≤ C*(q:ℝ)^(1+ε)*(3*(q:ℝ)⁻¹)^(1/8:ℝ) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_neg_one, ← Real.rpow_mul hq.le]
      calc _ = C*(3:ℝ)^(1/8:ℝ)*((q:ℝ)^(1+ε)*(q:ℝ)^(-1*(1/8:ℝ))) := by ring
           _ = _ := by rw [← Real.rpow_add hq]; ring_nf

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums
noncomputable section

private theorem quartic_derivative (β t x : ℝ) :
    deriv (fun y : ℝ => β*y^4+t*y) x = 4*β*x^3+t := by
  have h₁ := ((hasDerivAt_pow 4 x).const_mul β)
  have h₂ := (hasDerivAt_id x).const_mul t
  have h := h₁.add h₂
  change HasDerivAt (fun y : ℝ => β*y^4+t*y) _ x at h
  rw [h.deriv]
  norm_num
  ring

private theorem positive_twist {q m a b : ℕ} (hm : 0 < m) (hmq : m < q) (hab : a ≤ b)
    {P β : ℝ} (hP : 0 < P) (hβ : 0 ≤ β) (hb : (b:ℝ) ≤ 2*P)
    (hsmall : β*P^3*(q:ℝ) ≤ 1/64) :
    ‖∑ n ∈ Icc a b, e (β*(n:ℝ)^4+(m:ℝ)/q*n)‖ ≤ 2*(q:ℝ)/(min m (q-m):ℕ) := by
  let d := min m (q-m)
  let l := (d:ℝ)/(2*q)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hd₁ : (d:ℝ) ≤ m := by exact_mod_cast min_le_left m (q-m)
  have hd₂ : (d:ℝ) ≤ (q:ℝ)-m := by rw [← Nat.cast_sub hmq.le]; exact_mod_cast min_le_right m (q-m)
  have hm₁ : (m:ℝ)+1 ≤ q := by exact_mod_cast hmq
  have hl : 0 < l := div_pos hd (by positivity)
  have hl' : l ≤ 1/2 := by apply (div_le_iff₀ (by positivity : 0 < 2*(q:ℝ))).mpr; linarith
  let g := fun y : ℝ => β*y^4+(m:ℝ)/q*y
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have hmon : MonotoneOn (deriv g) (Set.Icc (a:ℝ) (b:ℝ)) := by
    intro u hu v hv huv
    simp only [g,quartic_derivative]
    gcongr
    exact (Nat.cast_nonneg a).trans hu.1
  have hband x (hxa : (a:ℝ) ≤ x) (hxb : x ≤ b) : l ≤ deriv g x ∧ deriv g x ≤ 1-l := by
    rw [show deriv g x = _ from quartic_derivative ..]
    have hx := (Nat.cast_nonneg a).trans hxa
    have hp := pow_le_pow_left₀ hx (hxb.trans hb) 3
    have hu := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*β*(q:ℝ) by positivity)
    have hz : 0 ≤ 4*β*(q:ℝ)*x^3 := by positivity
    dsimp only [l]
    constructor <;> field_simp <;> nlinarith only [hu,hz,hd₁,hd₂,hm₁,hsmall]
  have he := KusminLandau.continuous_estimate a b hab g hg hmon l hl hl' hband
  change ‖∑ n ∈ Icc a b, Complex.exp (2*Real.pi*Complex.I*(g n:ℂ))‖ ≤ 1/l at he
  have heq (n : ℕ) : e (β*(n:ℝ)^4+(m:ℝ)/q*n) = Complex.exp (2*Real.pi*Complex.I*(g n:ℂ)) := by
    unfold e g
    congr 1
    ring
  simp_rw [heq]
  exact he.trans_eq (by dsimp [l,d]; rw [one_div,inv_div])

set_option maxHeartbeats 800000 in
theorem twist_nonzero {q : ℕ} [NeZero q] (b : ZMod q) (hb : b ≠ 0) {A L : ℕ}
    {P β : ℝ} (hP : 0 < P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *P^3*(q:ℝ) ≤ 1/64) :
    ‖twist A L β b‖ ≤ 2*(q:ℝ)/(min b.val (q-b.val):ℕ) := by
  let m := b.val
  have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hb ((ZMod.val_eq_zero b).mp h))
  have hmq : m < q := b.val_lt
  have hi : Ioc A (A+L) = Icc (A+1) (A+L) := by ext; simp
  unfold twist
  rw [hi]
  by_cases hz : L=0
  · subst L; simpa only [Nat.add_zero,Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self A),Finset.sum_empty,norm_zero] using (show 0 ≤ 2*(q:ℝ)/((min b.val (q-b.val):ℕ):ℝ) by positivity)
  have hab : A+1 ≤ A+L := by omega
  by_cases hβ : 0 ≤ β
  · exact positive_twist hm hmq hab hP hβ hB (by simpa [abs_of_nonneg hβ] using hsmall)
  have hn : 0 ≤ -β := neg_nonneg.mpr (le_of_not_ge hβ)
  have q0 : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have he (n : ℕ) : e (β*(n:ℝ)^4+(m:ℝ)/q*n) =
      star (e ((-β)*(n:ℝ)^4+((q-m:ℕ):ℝ)/q*n)) := by
    rw [star_e]
    have hx : β*(n:ℝ)^4+(m:ℝ)/q*n = (n:ℝ)-((-β)*(n:ℝ)^4+((q-m:ℕ):ℝ)/q*n) := by
      rw [Nat.cast_sub hmq.le]
      field_simp
      ring
    rw [hx,sub_eq_add_neg,e_add,e_natCast,one_mul]
  change ‖∑ n ∈ Icc (A+1) (A+L), e (β*(n:ℝ)^4+(m:ℝ)/q*n)‖ ≤ _
  simp_rw [he]
  rw [← star_sum,norm_star]
  have h := positive_twist (q := q) (m := q-m) (by omega) (by omega) hab hP hn hB
    (by simpa [abs_of_nonpos (le_of_not_ge hβ)] using hsmall)
  simpa only [show q-(q-m)=m by omega,min_comm (q-m) m,m] using h

end
end KawadaWooley.QuarticMonomial
end

section
namespace KawadaWooley.QuarticMonomial
open Finset AnalyticNumberTheory.ExponentialSums KawadaWooley.QuarticCompletion
noncomputable section

theorem local_approximation {q : ℕ} [NeZero q] (a A L : ℕ) {P β M : ℝ}
    (hP : 0 < P) (hB : ((A+L:ℕ):ℝ) ≤ 2*P)
    (hsmall : |β| *P^3*(q:ℝ) ≤ 1/64)
    (hM : ∀ b : ZMod q, b ≠ 0 → ‖coeff a b‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖(∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)) -
      (q:ℂ)⁻¹ * coeff a (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4))‖ ≤
        4*M*(1+Real.log q) := by
  classical
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let S : Finset (ZMod q) := univ.erase 0
  let F := fun b : ZMod q => coeff a b*twist A L β b
  have h0 : twist A L β (0:ZMod q) = (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)) := by simp [twist]
  have he := sum_erase_add (s := (univ : Finset (ZMod q))) F (mem_univ (0:ZMod q))
  change (∑ b ∈ S, F b) + F 0 = ∑ b, F b at he
  have he' : (∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)) - (q:ℂ)⁻¹ * coeff a (0:ZMod q) * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4)) =
      (q:ℂ)⁻¹ * ∑ b ∈ S, F b := by
    rw [monomial_completion (q := q) a A L β]
    change (q:ℂ)⁻¹*(∑ b, F b)-_ = _
    rw [← he]
    dsimp only [F]
    rw [h0]
    ring
  rw [he', norm_mul]
  have hnorm : ‖(q:ℂ)⁻¹‖ = (q:ℝ)⁻¹ := by simp
  rw [hnorm]
  have hcoeff : (∑ b ∈ S, ‖F b‖) ≤ (2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹ := by
    rw [mul_sum]
    apply sum_le_sum
    intro b hb
    rw [show ‖F b‖ = ‖coeff a b‖*‖twist A L β b‖ by simp [F]]
    exact (mul_le_mul (hM b (mem_erase.mp hb).1) (twist_nonzero b (mem_erase.mp hb).1 hP hB hsmall)
      (norm_nonneg _) hM0).trans_eq (by ring)
  calc _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*∑ b ∈ S, ((min b.val (q-b.val):ℕ):ℝ)⁻¹) :=
         mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans hcoeff) (by positivity)
       _ ≤ (q:ℝ)⁻¹*((2*(q:ℝ)*M)*(2*(1+Real.log q))) :=
         mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum_inv_dist (by positivity)) (by positivity)
       _ = _ := by field_simp; ring

/-- Rational major-arc approximation with a power-saving remainder, uniform in the interval endpoints. -/
theorem local_power_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (a A L : ℕ) (P β : ℝ),
      a.Coprime q → 0 < P → ((A+L:ℕ):ℝ) ≤ 2*P → |β| *P^3*q ≤ 1/64 →
      ‖(∑ n ∈ Ioc A (A+L), e (((a:ℝ)/q+β)*(n:ℝ)^4)) -
        (q:ℂ)⁻¹ * completeExpSum q a 4 * (∑ n ∈ Ioc A (A+L), e (β*(n:ℝ)^4))‖ ≤
        C*(q:ℝ)^(7/8+ε) := by
  obtain ⟨C,hC,hcoef⟩ := coefficient_bound (half_pos hε)
  refine ⟨4*C*(1+(ε/2)⁻¹),by positivity,?_⟩
  intro q _ a A L P β hcop hP hB hsmall
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq1 : 1 ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have he := local_approximation a A L hP hB hsmall
    (fun b _ => hcoef a b hcop) (mul_nonneg hC.le (Real.rpow_nonneg hq.le _))
  rw [constant_coefficient] at he
  apply he.trans
  have hl : 1+Real.log q ≤ (1+(ε/2)⁻¹)*(q:ℝ)^(ε/2) := by
    rw [add_mul,one_mul,mul_comm (ε/2)⁻¹,← div_eq_mul_inv]
    exact add_le_add (Real.one_le_rpow hq1 (half_pos hε).le) (Real.log_le_rpow_div hq.le (half_pos hε))
  calc
    _ ≤ 4*(C*(q:ℝ)^(7/8+ε/2))*((1+(ε/2)⁻¹)*(q:ℝ)^(ε/2)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = (4*C*(1+(ε/2)⁻¹))*((q:ℝ)^(7/8+ε/2)*(q:ℝ)^(ε/2)) := by ring
    _ = _ := by rw [← Real.rpow_add hq,show (7/8+ε/2)+ε/2 = 7/8+ε by ring]

end
end KawadaWooley.QuarticMonomial
end
