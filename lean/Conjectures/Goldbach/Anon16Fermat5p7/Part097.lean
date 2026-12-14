import Conjectures.Goldbach.Anon16Fermat5p7.Part091
import Conjectures.Goldbach.Anon16Fermat5p7.Part096

noncomputable section
namespace F57Residue
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic
open scoped NumberField
local instance irr8 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩
local instance finB : Finite B := Nat.finite_of_card_ne_zero (by rw [card_B];decide)
local instance nontrB : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp
  (by rw [card_B];decide)

theorem char_two : (2:B) = 0 := by
  have h := congrArg (AdjoinRoot.of p) (show (2:F) = 0 by decide)
  rw [map_ofNat,map_zero] at h; exact h

theorem beta_prime : Prime beta := by
  apply Ideal.prime_of_irreducible_absNorm_span
  have h : Ideal.absNorm (Ideal.span {beta}) = 2 := by
    rw [Ideal.absNorm_span_singleton]
    have h : Algebra.norm ℤ beta = 2 := by simpa using linearNorm beta_eq degree 0
    rw [h];rfl
  rw [h];exact Nat.prime_two

theorem beta_not_dvd {V : O} (h : IsUnit (residue V)) : ¬beta ∣ V := by
  rintro ⟨w,rfl⟩
  have hh : residue (beta*w)^7 = 0 := by
    rw [← map_pow,mul_pow,beta_eq,map_mul,map_ofNat,char_two,zero_mul]
  exact (h.pow 7).ne_zero hh

theorem square_cancel_beta {V : O} (hv : IsUnit (residue V))
    {u : Oˣ} {m : ℕ} {y : O} (he : (u:O)*y^2 = beta^m * V) :
    ∃ w : O, (u:O)*w^2 = V := by
  induction m using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rcases n with _|n
    · exact ⟨y,by simpa using he⟩
    have hdiv : beta ∣ (u:O)*y^2 := by rw [he,pow_succ'];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have h1 := (beta_prime.dvd_or_dvd hdiv).resolve_left
      (fun hu => beta_prime.not_isUnit (isUnit_of_dvd_unit hu u.isUnit))
    obtain ⟨z,rfl⟩ := beta_prime.dvd_of_dvd_pow h1
    have h2 : beta*((u:O)*z^2) = beta^n * V := by
      apply mul_left_cancel₀ beta_prime.ne_zero
      rw [pow_succ'] at he
      linear_combination he
    rcases n with _|n
    · rw [pow_zero,one_mul] at h2
      exact (beta_not_dvd hv ⟨_,h2.symm⟩).elim
    rw [pow_succ' beta n,mul_assoc beta (beta^n) V] at h2
    exact ih n (by omega) (mul_left_cancel₀ beta_prime.ne_zero h2)

theorem split_two (r : ℤ) (hr : r ≠ 0) : ∃ n : ℕ, ∃ s : ℤ, Odd s ∧ r = 2^n * s := by
  induction r using WellFounded.induction (measure Int.natAbs).wf with
  | h r ih =>
    rcases Int.even_or_odd r with ⟨v,rfl⟩ | ho
    · obtain ⟨n,s,hs,he⟩ := ih v (by change v.natAbs < (v+v).natAbs;omega) (by omega)
      exact ⟨n+1,s,hs,by rw [he,pow_succ];ring⟩
    exact ⟨0,r,ho,by simp⟩

theorem residue_cancel {u : Oˣ} {V : O} (hv : IsUnit (residue V)) (hs : IsSquare (residue V))
    {r : ℤ} (hr : r ≠ 0) {x : K} (he : ((u:O):K)*x^2 = (r:K)*(V:K)) :
    IsSquare (residue (u:O)) := by
  have ei : x^2 = (((u⁻¹:Oˣ):O) : K)*((r:K)*(V:K)) := by
    rw [← he,← mul_assoc]
    simp
  have hx : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [ei]
    exact (show IsIntegral ℤ (((u⁻¹:Oˣ):O):K) from ((u⁻¹:Oˣ):O).property).mul ((show IsIntegral ℤ (r:K) from isIntegral_intCast r).mul (show IsIntegral ℤ (V:K) from V.property))
  let y : O := ⟨x,hx⟩
  have ey : (u:O)*y^2 = (r:O)*V := by
    apply IsFractionRing.injective O K
    rw [map_mul,map_pow,map_mul,map_intCast]
    exact he
  obtain ⟨n,s,ho,er⟩ := split_two r hr
  rw [er,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← beta_eq,← pow_mul,mul_assoc] at ey
  have ev : residue ((s:O)*V) = residue V := by
    rw [map_mul,map_intCast,odd_cast_one ho char_two,one_mul]
  obtain ⟨w,hw⟩ := square_cancel_beta (by rw [ev];exact hv) ey
  have hu := congrArg residue hw
  rw [ev,map_mul,map_pow] at hu
  have huu : IsUnit (residue w ^2) := isUnit_of_mul_isUnit_right (hu.symm ▸ hv :
    IsUnit (residue (u:O) * residue w ^2))
  obtain ⟨j,hj⟩ := isUnit_of_mul_isUnit_left (by rw [← sq];exact huu : IsUnit (residue w * residue w))
  obtain ⟨t,ht⟩ := (isSquare_iff_exists_sq _).mp hs
  refine (isSquare_iff_exists_sq _).mpr ⟨t * (↑j⁻¹:B),?_⟩
  rw [mul_pow,← ht,← hu,← hj,mul_assoc,← mul_pow,Units.mul_inv,one_pow,mul_one]

def Candidate (x : K) : Prop :=
  ∃ (q : ℚ) (V : O) (s : K), q ≠ 0 ∧ s ≠ 0 ∧ IsUnit (residue V) ∧
    IsSquare (residue V) ∧ (q:K)*x = (V:K)*s^2

theorem Candidate.mul {x y : K} (hx : Candidate x) (hy : Candidate y) : Candidate (x*y) := by
  obtain ⟨a,v,b,ha,hb,hv,hs,he⟩ := hx
  obtain ⟨c,w,d,hc,hd,hw,ht,hf⟩ := hy
  refine ⟨a*c,v*w,b*d,mul_ne_zero ha hc,mul_ne_zero hb hd,
    by rw [map_mul]; exact hv.mul hw,by rw [map_mul]; exact hs.mul ht,?_⟩
  rw [Rat.cast_mul,show ((v*w:O):K) = (v:K)*(w:K) from map_mul (algebraMap O K) v w,mul_pow]
  linear_combination (c:K)*y*he + (v:K)*b^2*hf

theorem Candidate.unit_square {x : K} (hx : Candidate x) {u : Oˣ}
    (hu : Algebra.norm ℤ (u:O) = 1) {y : K} (he : x = ((u:O):K)*y^2) :
    IsSquare x := by
  obtain ⟨q,v,s,hq,hs,hv,ht,eq⟩ := hx
  have hn : q.num ≠ 0 := by simpa using hq
  have hd : (q.den:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr q.den_ne_zero
  have hf : ((q.den:ℤ):K)*(q:K) = (q.num:K) := by exact_mod_cast Rat.den_mul_eq_num q
  have e : ((u:O):K)*((q.num:K)*y/s)^2 = ((q.num*(q.den:ℤ):ℤ):K)*(v:K) := by
    rw [he] at eq
    rw [Int.cast_mul,← hf]
    field_simp
    linear_combination eq
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp
    (square_unit u (residue_cancel hv ht (mul_ne_zero hn hd) e) (by rw [hu];exact ⟨1,by simp⟩))
  exact (isSquare_iff_exists_sq _).mpr ⟨((w:O):K)*y,by
    rw [he,hw,Units.val_pow_eq_pow_val,show (((w:O)^2:O):K) = ((w:O):K)^2 from map_pow (algebraMap O K) (w:O) 2,mul_pow]⟩

end F57Residue
