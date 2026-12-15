import Mathlib
import Conjectures.Goldbach.Anon16Fermat5p11.Part033

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Degree 53 adaptation of Anon16Fermat5p29 Part1Parity and Part2Class.
   Use the integral basis candidates obtained by dividing powers by powers of five. -/
noncomputable section
namespace Fermat553.C53
open Polynomial NumberField

abbrev f : ℚ[X] := X^53 - C (-(5^53/4))

theorem irreducible_twisted :
    Irreducible (X^53 - C (-(5^53/4)) : ℚ[X]) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 53)
  intro b hb
  have hval := congrArg (padicValRat 2) hb
  have htwo : padicValRat 2 (2:ℚ) = 1 := by simpa using padicValRat.self (p := 2) (by decide)
  have hfour : padicValRat 2 (4:ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 from by norm_num, padicValRat.pow, htwo]
    norm_num
  have hfive : padicValRat 2 (5:ℚ) = 0 := by
    rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
      multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
    rfl
  rw [padicValRat.pow, padicValRat.neg,
    padicValRat.div (by norm_num : (5:ℚ)^53 ≠ 0) (by norm_num : (4:ℚ) ≠ 0),
    padicValRat.pow, hfive, hfour] at hval
  norm_num at hval
  omega


instance fieldFact : Fact (Irreducible f) := ⟨irreducible_twisted⟩
abbrev K := AdjoinRoot f
abbrev θ : K := AdjoinRoot.root f

theorem monic_f : f.Monic := monic_X_pow_sub_C _ (by decide)
theorem deg_f : f.natDegree = 53 := natDegree_X_pow_sub_C _
theorem field_degree : Module.finrank ℚ K = 53 :=
  (AdjoinRoot.powerBasis monic_f.ne_zero).finrank.trans
    ((AdjoinRoot.powerBasis_dim monic_f.ne_zero).trans deg_f)

theorem theta_eq : θ^53 = -(5^53/4) := by
  have h := AdjoinRoot.mk_self (f := f)
  change AdjoinRoot.mk f (X^53 - C (-(5^53/4))) = 0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,map_neg,map_div₀,map_pow,
    map_ofNat,map_ofNat] at h
  exact sub_eq_zero.mp h

def beta : K := 2*5^0*(-θ/5)^26

theorem beta_pow : beta^53 = 2*5^0 := by
  rw [beta,mul_pow,←pow_mul,mul_comm 26 53,pow_mul,div_pow,
    Odd.neg_pow (by decide : Odd 53),theta_eq]
  norm_num

def lambda : 𝓞 K :=
  ⟨beta, by
    apply IsIntegral.of_pow (n:=53) (by decide)
    rw [beta_pow]
    exact (isIntegral_natCast 2).mul ((isIntegral_natCast 5).pow _)⟩

theorem lambda_pow : lambda^53 = 2*5^0 := by
  apply RingOfIntegers.ext
  rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,
    map_pow,map_mul,map_ofNat,map_pow,map_ofNat]
  exact beta_pow

theorem lambda_theta : (lambda:K)^2*θ = -5 := by
  change beta^2*θ = -5
  rw [beta,mul_pow,←pow_mul,div_pow,Even.neg_pow (by decide : Even (26*2))]
  linear_combination ((2*5^0:K)^2/5^(26*2))*theta_eq

theorem beta_generates : Algebra.adjoin ℚ ({beta} : Set K) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic_f.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have ht : beta^2*θ = -5 := lambda_theta
  have h : θ = algebraMap ℚ K (-5/(2*5^0)) * beta^51 := by
    rw [map_div₀,map_neg,map_ofNat,map_mul,map_ofNat,map_pow,map_ofNat,div_mul_eq_mul_div,
      eq_div_iff (by norm_num)]
    linear_combination beta^51 * ht - θ * beta_pow
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton beta)) _)

def scaledTerm (i : ℕ) : 𝓞 K :=
  ⟨beta^i/5^(0*i/53), by
    apply IsIntegral.of_pow (n:=53) (by decide)
    have h : (beta^i/5^(0*i/53))^53 = 2^i*5^(0*i % 53) := by
      rw [div_pow,←pow_mul,Nat.mul_comm i 53,pow_mul,beta_pow,mul_pow,
        ←pow_mul,←pow_mul,div_eq_iff (pow_ne_zero _ (by norm_num : (5:K) ≠ 0)),mul_assoc,←pow_add,
        Nat.mul_comm (0*i/53),Nat.mod_add_div]
    rw [h]
    exact ((isIntegral_natCast 2).pow _).mul ((isIntegral_natCast 5).pow _)⟩

theorem beta_basis_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 53)
    (hg : pb.gen = beta) :
    Algebra.discr ℚ pb.basis = (53^53*(2*5^0)^52) := by
  have hm : minpoly ℚ pb.gen = X^53-C (2*5^0) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub,map_pow,aeval_X,hg,beta_pow,aeval_C,map_mul,map_pow,map_ofNat,map_ofNat,sub_self]
    · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]
  have hn : Algebra.norm ℚ pb.gen = 2*5^0 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hn,pb.finrank,hd]
  norm_num

set_option maxHeartbeats 1000000 in
theorem scaled_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 53) (hg : pb.gen = beta) :
    Algebra.discr ℤ (fun i : Fin pb.dim => scaledTerm i.val) = (53^53*2^52) := by
  let w : Fin pb.dim → K := fun i => (scaledTerm i.val : K)
  let t : Fin pb.dim → ℚ := fun i => 5^(0*i.val/53)
  have hh := Algebra.discr_of_matrix_vecMul w (Matrix.diagonal t)
  have he : Matrix.vecMul w ((Matrix.diagonal t).map (algebraMap ℚ K)) = pb.basis := by
    funext i
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, pb.basis_eq_pow, hg]
    change beta^i.val/5^(0*i.val/53)*algebraMap ℚ K (5^(0*i.val/53)) = _
    rw [map_pow,map_ofNat,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (5:K) ≠ 0))]
  have ht : (Matrix.diagonal t).det = 5^0 := by
    rw [Matrix.det_diagonal]
    unfold t
    rw [Finset.prod_pow_eq_pow_sum,Fin.sum_univ_eq_sum_range (fun i => 0*i/53),hd]
    congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Fermat511.NormCert.discr_of_int]
  change Algebra.discr ℚ w = _
  rw [he,ht,beta_basis_discr pb hd hg] at hh
  apply mul_left_cancel₀ (show ((5:ℚ)^0)^2 ≠ 0 by positivity)
  rw [←hh]
  norm_num

theorem discr_bound : |discr K| ≤ 53^53 * 2^52 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
  have hg : pb.gen = beta := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd := pb.finrank.symm.trans field_degree
  let w : Fin pb.dim → 𝓞 K := fun i => scaledTerm i.val
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = (53^53*2^52) := scaled_discr pb hd hg
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd, h]
  exact dvd_mul_left _ _

end Fermat553.C53

end
/- Degree 53 adaptation of Anon16Fermat5p29 Parts 7CUnits and 8Halving. -/
namespace Fermat553.C53
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

/-- Distance to a square of exact order 2r+1. -/
def Gap (b : R) (r : ℕ) (z : R) : Prop :=
  ∃ x u : R, z = x^2 + b^(2*r+1)*u ∧ ¬ b ∣ u

private theorem cancelProduct [IsDomain R] (hb : Prime b) (n : ℕ) {x y u : R}
    (he : x*y = b^(2*n+1)*u) (hd : b^(n+1) ∣ x-y) : b ∣ u := by
  induction n generalizing x y with
  | zero =>
    simp only [mul_zero,zero_add,pow_one] at he hd
    have h : b ∣ x*y := ⟨u,he⟩
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    refine ⟨a*c,mul_left_cancel₀ hb.ne_zero ?_⟩
    rw [←he];ring
  | succ n ih =>
    have h : b ∣ x*y := by rw [he,pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hd' : b ∣ x-y := dvd_trans (dvd_pow_self b (Nat.succ_ne_zero _)) hd
    have hxy : b ∣ x ∧ b ∣ y := by
      rcases hb.dvd_or_dvd h with hx|hy
      · exact ⟨hx, (sub_sub_cancel x y) ▸ dvd_sub hx hd'⟩
      · exact ⟨(sub_add_cancel x y) ▸ dvd_add hd' hy,hy⟩
    obtain ⟨⟨a,rfl⟩,⟨c,rfl⟩⟩ := hxy
    apply ih (x:=a) (y:=c)
    · apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne_zero)
      rw [show 2*(n+1)+1 = 2+(2*n+1) by omega,pow_add,mul_assoc (b^2)] at he
      rw [←he];ring
    · obtain ⟨d,hd⟩ := hd
      refine ⟨d,mul_left_cancel₀ hb.ne_zero ?_⟩
      rw [pow_succ' b (n+1),mul_assoc] at hd
      rw [←hd];ring

theorem Gap.no_square [IsDomain R] (h : Gap b r z) (hb : Prime b) (he : b^53=2)
    (hr : r < 53) (x : R) : z ≠ x^2 := by
  obtain ⟨y,u,hu,hn⟩ := h
  intro hx
  apply hn
  apply cancelProduct hb r (x:=x+y) (y:=x-y)
  · rw [hx] at hu
    linear_combination hu
  · rw [show x+y-(x-y)=2*y by ring, ←he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow b hr) _

theorem Gap.shift (h : Gap b r z) (hd : b^(2*r+2) ∣ w-z) : Gap b r w := by
  obtain ⟨x,u,hu,hn⟩ := h
  obtain ⟨a,ha⟩ := hd
  refine ⟨x,u+b*a,?_,fun ht => hn ?_⟩
  · rw [pow_succ b (2*r+1)] at ha
    linear_combination ha+hu
  · simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b a)

theorem Gap.unique [IsDomain R] (h : Gap b r z) (h' : Gap b s z) (hb : Prime b) (he : b^53=2)
    (hr : r < 53) (hs : s < 53) : r = s := by
  rcases lt_trichotomy r s with hlt|heq|hgt
  · obtain ⟨x,u,hu,_⟩ := h'
    have hd : b^(2*r+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h.shift hd).no_square hb he hr x rfl).elim
  · exact heq
  · obtain ⟨x,u,hu,_⟩ := h
    have hd : b^(2*s+2) ∣ x^2-z := by
      rw [hu,sub_add_cancel_left]
      exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _)
    exact ((h'.shift hd).no_square hb he hs x rfl).elim

theorem Gap.mul_square (h : Gap b r z) (hb : Prime b) {x : R} (hx : ¬ b ∣ x) :
    Gap b r (z*x^2) := by
  obtain ⟨w,u,hu,hn⟩ := h
  refine ⟨w*x,u*x^2,by rw [hu]; ring,fun ht => ?_⟩
  rcases hb.dvd_or_dvd ht with hd|hd
  · exact hn hd
  · exact hx (hb.dvd_of_dvd_pow hd)

private theorem unit_tail (hb : Prime b) (x : R) : ¬ b ∣ 1+b*x := by
  intro ht
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub ht (dvd_mul_right b x)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

/-- The degree-one prime at 5 gives the known rational point. -/
def delta (b : R) := 5*(1+b^2)

end Fermat553.C53

section
namespace Fermat553.C53
variable {R : Type*} [CommRing R] {b z w : R} {r s : ℕ}

theorem Gap.mul_of_lt (g : Gap b r z) (h : Gap b s w) (hb : Prime b)
    (hw : ¬ b ∣ w) (hr : r < s) : Gap b r (z*w) := by
  obtain ⟨x,u,hu,_⟩ := h
  have hx : ¬ b ∣ x := by
    intro hd
    apply hw
    rw [hu,sq]
    exact dvd_add (dvd_mul_of_dvd_left hd _)
      (dvd_mul_of_dvd_left (dvd_pow_self b (Nat.succ_ne_zero _)) _)
  apply (g.mul_square hb hx).shift
  rw [hu,mul_add,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow b (by omega)) _) _

end Fermat553.C53

end

/- The binary family argument adapts bangbangcow’s Anon16Fermat5p11 Part025.
   All inverse and gap certificates are polynomial identities modulo b^53 - 2. -/
section
namespace Fermat553.UnitCert
open Fermat553.C53

variable {R : Type*} [CommRing R] {b : R} {r : ℕ}
variable {I : Type*} [Fintype I]

theorem unit_not_dvd (hb : Prime b) (u : Rˣ) : ¬ b ∣ (u:R) :=
  fun hd => hb.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)

def Family (b : R) (r m : ℕ) (I : Type*) [Fintype I] : Prop :=
  Fintype.card I = 2 ^ m ∧ ∃ f : I → Rˣ, (∃ i, f i = 1) ∧
    ∀ i j, i ≠ j → ∃ n, r ≤ n ∧ (n ≤ 26) ∧ Gap b n ((f i:R)*(f j:R))

theorem family_empty (b : R) : Family b 27 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,fun i j h => False.elim (h (Subsingleton.elim i j))⟩

theorem family_add {s m : ℕ} (hb : Prime b) (hr : r ≤ 26) (hlt : r < s)
    (h : ∃ u : Rˣ, Gap b r (u:R)) (hf : Family b s m I) : Family b r (m+1) (Bool × I) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨hc,f,⟨i0,h0⟩,hs⟩ := hf
  have hh (i j : I) : Gap b r ((u:R)*((f i:R)*(f j:R))) := by
    by_cases he : i = j
    · rw [he,←sq]
      exact hu.mul_square hb (unit_not_dvd hb (f j))
    obtain ⟨n,hn,_,g⟩ := hs i j he
    exact hu.mul_of_lt g hb (unit_not_dvd hb (f i*f j)) (by omega)
  refine ⟨?_,fun p => if p.1 then u * f p.2 else f p.2,⟨(false,i0),h0⟩,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ']
  rintro ⟨a,i⟩ ⟨c,j⟩ hne
  cases a <;> cases c
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    exact ⟨n,by omega,hn',g⟩
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((f i:R)*((u:R)*(f j:R)))
    rw [mul_left_comm]
    exact hh i j
  · refine ⟨r,le_rfl,hr,?_⟩
    change Gap b r ((u:R)*(f i:R)*(f j:R))
    rw [mul_assoc]
    exact hh i j
  · obtain ⟨n,hn,hn',g⟩ := hs i j (by intro he;exact hne (by rw [he]))
    refine ⟨n,by omega,hn',?_⟩
    change Gap b n ((u:R)*(f i:R)*((u:R)*(f j:R)))
    rw [show (u:R)*(f i:R)*((u:R)*(f j:R))=(f i:R)*(f j:R)*(u:R)^2 by ring]
    exact g.mul_square hb (unit_not_dvd hb u)

end Fermat553.UnitCert

end

section
namespace Fermat553.UnitCert
open Fermat553.C53
variable {R : Type*} [CommRing R] {b : R}

theorem tail_not_dvd (hb : Prime b) (t : R) : ¬ b ∣ 1+b*t := by
  intro h
  have hd : b ∣ 1 := by simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_right b t)
  exact hb.not_isUnit (isUnit_of_dvd_one hd)

end Fermat553.UnitCert
end
