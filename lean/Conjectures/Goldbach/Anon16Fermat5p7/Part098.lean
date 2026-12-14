import Conjectures.Goldbach.Anon16Fermat5p7.Part097
import Conjectures.Goldbach.Anon16Fermat5p7.Part045

section
noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic
open scoped NumberField
local instance irr9 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩
local instance pid7 : IsPrincipalIdealRing O := c7_pid

theorem Candidate.square {x : K} (hx : Candidate x) (hn : IsSquare (Algebra.norm ℚ x))
    (hp : ∀ v : IsDedekindDomain.HeightOneSpectrum O, ∃ z : K, v.valuation K x = v.valuation K z ^ 2) :
    IsSquare x := by
  obtain ⟨u,hu,y,hy⟩ := Fermat57.PID.norm_one_unit_square hn hp
  exact hx.unit_square hu hy

theorem Candidate.scalar {r : ℚ} (hr : r ≠ 0) : Candidate (r:K) := by
  refine ⟨r⁻¹,1,1,inv_ne_zero hr,one_ne_zero,by simp,by rw [map_one]; exact ⟨1,by simp⟩,?_⟩
  simp [hr]

theorem lambda_theta : lambda^2*theta = -1 := by
  have ht : theta ≠ 0 := by
    intro h
    have he := theta_eq
    rw [h] at he;norm_num at he
  unfold lambda
  field_simp
  linear_combination theta_eq

theorem lambda_ne : lambda ≠ 0 := by
  intro h;have he := lambda_seven;rw [h] at he;norm_num at he

abbrev mk : ℚ[X] →+* K := AdjoinRoot.mk (septic 1)
theorem mk_C (r : ℚ) : mk (C r) = (r:K) := by
  rw [mk,AdjoinRoot.mk_C]
  simpa using (map_ratCast (AdjoinRoot.of (septic 1)) r)

theorem pad_value {A : ℚ[X]} {a b c d : ℤ} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (e2 : (b:ℚ) = (a:ℚ)*(pad A).coeff 2)
    (e1 : (c:ℚ) = (a:ℚ)*(pad A).coeff 1)
    (e0 : (d:ℚ) = (a:ℚ)*(pad A).coeff 0) :
    (a:K)*mk (pad A) = (a:K)*theta^3 + b*theta^2 + c*theta + d := by
  have hdeg := pad_deg hA hd
  have e3 := (pad_monic hA).coeff_natDegree
  rw [hdeg] at e3
  have he := congrArg mk ((pad A).as_sum_range_C_mul_X_pow' (n:=4) (by omega))
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,map_add,map_mul,
    map_pow,mk_C,show mk X = theta by rfl,e3,Rat.cast_one] at he
  rw [he]
  have f2 := congrArg (fun q : ℚ => (q:K)) e2
  have f1 := congrArg (fun q : ℚ => (q:K)) e1
  have f0 := congrArg (fun q : ℚ => (q:K)) e0
  simp only [Rat.cast_intCast,Rat.cast_mul] at f2 f1 f0
  rw [f2,f1,f0];ring

theorem identity (a b c d : ℤ) :
    (a:K)-b*lambda^2+c*lambda^4-d*lambda^6 =
      -(lambda^6)*((a:K)*theta^3+b*theta^2+c*theta+d) := by
  have he := lambda_theta
  linear_combination
    ((a:K)*(lambda^4*theta^2-lambda^2*theta+1) +
      b*lambda^2*(lambda^2*theta-1)+c*lambda^4)*he

theorem pad_exponent (n : ℕ) (hd : n ≤ 3) :
    lambda^6*theta^(3-n) = (-1:K)^(3-n)*(lambda^n)^2 := by
  rw [← lambda_theta,mul_pow,← pow_mul,← pow_mul,mul_right_comm _ (theta^_),← pow_add]
  rw [show 2*(3-n)+n*2 = 6 by omega]

theorem candidate_mumford {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) : Candidate (mk A) := by
  obtain ⟨a,b,c,d,ha,hp,e2,e1,e0⟩ := C7_capped hA hd hm
  obtain ⟨v,j,hv,hs,he⟩ := hp.normalize residue char_two beta_eq
  have hfield := congrArg (algebraMap O K) he
  simp only [map_add,map_sub,map_mul,map_pow,map_intCast,show algebraMap O K beta = lambda by rfl,
    ← RingOfIntegers.coe_eq_algebraMap] at hfield
  change (a:K)-b*lambda^2+c*lambda^4-d*lambda^6 = (v:K)*(lambda^j)^2 at hfield
  rw [identity,← pad_value hA hd e2 e1 e0,pad,map_mul,map_pow,show mk X = theta by rfl] at hfield
  refine ⟨-(a:ℚ)*(-1)^(3-A.natDegree),v,lambda^j/lambda^A.natDegree,
    mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast ha)) (pow_ne_zero _ (by norm_num)),
    div_ne_zero (pow_ne_zero _ lambda_ne) (pow_ne_zero _ lambda_ne),hv,hs,?_⟩
  rw [Rat.cast_mul,Rat.cast_neg,Rat.cast_intCast,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,
    div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ (pow_ne_zero _ lambda_ne)),← hfield]
  linear_combination (a:K)*mk A * pad_exponent A.natDegree hd

theorem candidate_delta : Candidate (5*(1-theta)) := by
  have h5 : Candidate 5 := by simpa using Candidate.scalar (r:=5) (by norm_num)
  apply h5.mul
  have h : IsUnit (residue (1+beta^2)) ∧ IsSquare (residue (1+beta^2)) := by
    simpa using residue_poly residue char_two (β:=beta)
      (by rw [← map_pow,beta_eq,map_ofNat,char_two]) (a:=1) ⟨0,rfl⟩ 1 0 0 0
  refine ⟨1,1+beta^2,lambda⁻¹,one_ne_zero,inv_ne_zero lambda_ne,h.1,h.2,?_⟩
  change ((1:ℚ):K)*(1-theta) = (1+lambda^2)*lambda⁻¹^2
  rw [Rat.cast_one,inv_pow,← div_eq_mul_inv,eq_div_iff (pow_ne_zero _ lambda_ne)]
  linear_combination -lambda_theta

end F57Residue
end
end

section
namespace F57Residue
noncomputable section
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic
open scoped NumberField
local instance irr10 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

def signed (A : ℚ[X]) : K := (-5)^A.natDegree * mk A
def delta : K := 5*(1-theta)
def AtEveryPrime (x : K) : Prop :=
  ∀ v : IsDedekindDomain.HeightOneSpectrum O, ∃ z : K, v.valuation K x = v.valuation K z ^ 2

theorem signed_norm {A Y : ℚ[X]} (hA : A.Monic) (hm : A ∣ Y^2 - (C 20*X^7+5)) :
    Algebra.norm ℚ (signed A) = (((125:ℚ)/2)^A.natDegree * A.resultant Y)^2 := by
  have h0 : C (20:ℚ)*septic 1 = C 20*X^7+5 := by
    unfold septic
    rw [mul_sub,← map_mul,show (20:ℚ)* -(1/4) = -5 by norm_num,map_neg,map_ofNat,sub_neg_eq_add,map_ofNat]
  have hr := resultant_of_mumford hA (B:=Y) (f:=C (20:ℚ)*septic 1) (by rw [h0];exact hm)
  rw [natDegree_C_mul (by norm_num : (20:ℚ) ≠ 0),resultant_C_mul_right] at hr
  have hn : Algebra.norm ℚ (-5:K) = (-5:ℚ)^7 := by
    simpa only [map_neg,map_ofNat,Fermat57.Septic.degree] using
      Algebra.norm_algebraMap (R:=ℚ) (S:=K) (-5:ℚ)
  have he : (septic 1).natDegree = 7 := natDegree_X_pow_sub_C _
  have hnorm : Algebra.norm ℚ (mk A) = (septic 1).resultant A :=
    norm_eval (f:=septic 1) (monic_X_pow_sub_C _ (by decide : 7 ≠ 0)) A
  rw [signed,map_mul,map_pow,hn,hnorm,resultant_comm,he,mul_pow,← hr]
  rw [he,pow_mul (-1:ℚ) 7 A.natDegree,← mul_assoc,← mul_pow,
    ← pow_mul ((125:ℚ)/2) A.natDegree 2,Nat.mul_comm A.natDegree 2,pow_mul,
    ← mul_assoc,← mul_pow (((125:ℚ)/2)^2) 20 A.natDegree,show (-5:ℚ)^7*(-1)^7 = (125/2)^2*20 by norm_num]

theorem delta_norm : IsSquare (Algebra.norm ℚ delta) := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨125*5/2,?_⟩
  have he := c7_norm (x:=1) (y:=5) (by norm_num)
  rw [map_one] at he
  exact he

theorem signed_candidate {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) : Candidate (signed A) := by
  apply Candidate.mul _ (candidate_mumford hA hd hm)
  simpa using Candidate.scalar (r:=(-5:ℚ)^A.natDegree) (pow_ne_zero _ (by norm_num))

theorem square_of_even {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5))
    (hp : AtEveryPrime (signed A)) : IsSquare (signed A) :=
  (signed_candidate hA hd hm).square
    ((isSquare_iff_exists_sq _).mpr ⟨_,signed_norm hA hm⟩) hp

theorem square_twist_of_even {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5))
    (hp : AtEveryPrime (delta*signed A)) : IsSquare (delta*signed A) :=
  (candidate_delta.mul (signed_candidate hA hd hm)).square
    (by rw [map_mul];exact delta_norm.mul ((isSquare_iff_exists_sq _).mpr ⟨_,signed_norm hA hm⟩)) hp


end
end F57Residue
end
