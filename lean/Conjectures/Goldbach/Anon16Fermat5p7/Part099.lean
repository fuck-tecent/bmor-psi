import Conjectures.Goldbach.Anon16Fermat5p7.Part098

section
namespace F57Residue
noncomputable section
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic
open scoped NumberField
local instance irr11 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

section Cubic
variable {E : Type*} [CommRing E] [IsDomain E]

theorem four_roots {a b c d x y z v : E}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxv : x ≠ v)
    (hyz : y ≠ z) (hyv : y ≠ v) (hzv : z ≠ v)
    (hx : a + b*x + c*x^2 + d*x^3 = 0)
    (hy : a + b*y + c*y^2 + d*y^3 = 0)
    (hz : a + b*z + c*z^2 + d*z^3 = 0)
    (hv : a + b*v + c*v^2 + d*v^3 = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have reduce (w : E) (h : x ≠ w) (hw : a + b*w + c*w^2 + d*w^3 = 0) :
      b + c*(x+w) + d*(x^2+x*w+w^2) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination hx - hw
  have red (w : E) (h : x ≠ w) (h' : y ≠ w) (hw : a + b*w + c*w^2 + d*w^3 = 0) :
      c + d*(x+y+w) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h')
    linear_combination reduce y hxy hy - reduce w h hw
  have hd : d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hzv)
    linear_combination red z hxz hyz hz - red v hxv hyv hv
  have hc : c = 0 := by simpa [hd] using red z hxz hyz hz
  have hb : b = 0 := by simpa [hd,hc] using reduce y hxy hy
  exact ⟨by simpa [hd,hc,hb] using hx,hb,hc,hd⟩

theorem orbit [CharP E 5] {a b c d : ℤ} {x : E}
    (h1 : x ≠ 1) (h7 : x^7 = 1)
    (hx : (a:E) + b*x + c*x^2 + d*x^3 = 0) :
    (5:ℤ) ∣ a ∧ (5:ℤ) ∣ b ∧ (5:ℤ) ∣ c ∧ (5:ℤ) ∣ d := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ord := orderOf_eq_prime h7 h1
  have sep (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : x^i ≠ x^j := by
    exact fun eq => hij (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio,ord];exact hi)
      (by rw [Set.mem_Iio,ord];exact hj) eq)
  have fr (t : E) (ht : (a:E) + b*t + c*t^2 + d*t^3 = 0) :
      (a:E) + b*t^5 + c*(t^5)^2 + d*(t^5)^3 = 0 := by
    have he := congrArg (frobenius E 5) ht
    simp only [map_add,map_mul,map_intCast,map_pow,map_zero] at he
    rw [frobenius_def] at he;exact he
  have h5 := fr x hx
  have h4 := fr _ h5
  rw [← pow_mul,show 5*5=7*3+4 by decide,pow_add,pow_mul,h7,one_pow,one_mul] at h4
  have h6 := fr _ h4
  rw [← pow_mul,show 4*5=7*2+6 by decide,pow_add,pow_mul,h7,one_pow,one_mul] at h6
  have h := four_roots (x:=x^1) (y:=x^5) (z:=x^4) (v:=x^6)
    (sep _ _ (by decide) (by decide) (by decide)) (sep _ _ (by decide) (by decide) (by decide))
    (sep _ _ (by decide) (by decide) (by decide)) (sep _ _ (by decide) (by decide) (by decide))
    (sep _ _ (by decide) (by decide) (by decide)) (sep _ _ (by decide) (by decide) (by decide))
    (by rw [pow_one];exact hx) h5 h4 h6
  simpa only [CharP.intCast_eq_zero_iff E 5,Nat.cast_ofNat] using h
end Cubic

def piFive : O := 1+beta^2

theorem piFive_norm : Algebra.norm ℤ piFive = 5 := by
  have hv : (piFive:K) = lambda^2*(1-theta) := by
    change (1:K)+lambda^2 = _
    linear_combination lambda_theta
  have hβ : Algebra.norm ℚ lambda = 2 := by
    change Algebra.norm ℚ (beta:K) = _
    rw [← Algebra.coe_norm_int]
    have hn : Algebra.norm ℤ beta = 2 := by simpa using linearNorm beta_eq degree 0
    rw [hn];norm_num
  have ht : Algebra.norm ℚ (1-theta) = 5/4 := by
    have h := norm_point (a:=1) 1
    rw [map_one] at h
    exact h.trans (by norm_num)
  apply Int.cast_injective (α:=ℚ)
  rw [Algebra.coe_norm_int,hv,map_mul,map_pow,hβ,ht];norm_num

theorem piFive_prime : Prime piFive := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,piFive_norm]
  exact (by decide : Nat.Prime (Int.natAbs 5))

def Supported (W : O) : Prop :=
  ∀ P : Ideal O, P.IsMaximal → (5:O) ∈ P → W ∈ P → piFive ∈ P

def PrimFive (a b c d : ℤ) : Prop :=
  ¬ ((5:ℤ) ∣ a ∧ (5:ℤ) ∣ b ∧ (5:ℤ) ∣ c ∧ (5:ℤ) ∣ d)

theorem support_polynomial {a b c d : ℤ} (hp : PrimFive a b c d) :
    Supported ((a:O)-b*beta^2+c*beta^4-d*beta^6) := by
  intro P hP h5 hmem
  let : P.IsMaximal := hP
  let f := Ideal.Quotient.mk P
  have he : (5:O ⧸ P) = 0 := by
    have hv : f 5 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h5
    rwa [map_ofNat] at hv
  let : CharP (O ⧸ P) 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
      (by simpa using he)
  let t := -(f beta)^2
  have h7 : t^7 = 1 := by
    have hβ : f beta ^ 7 = 2 := by rw [← map_pow,beta_eq,map_ofNat]
    unfold t
    rw [show (-(f beta)^2)^7 = -(f beta^7)^2 by ring,hβ]
    linear_combination -he
  have hpoly : (a:O ⧸ P)+b*t+c*t^2+d*t^3 = 0 := by
    have hw : f ((a:O)-b*beta^2+c*beta^4-d*beta^6) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [map_add,map_sub,map_mul,map_intCast,map_pow] at hw
    unfold t
    linear_combination hw
  have ht : t = 1 := by by_contra h; exact hp (orbit h h7 hpoly)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (1+beta^2) = 0
  rw [map_add,map_one,map_pow]
  unfold t at ht;linear_combination -ht

theorem Supported.mul {a b : O} (ha : Supported a) (hb : Supported b) : Supported (a*b) := by
  intro P hP hp h
  rcases hP.isPrime.mem_or_mem h with h|h
  · exact ha P hP hp h
  · exact hb P hP hp h

theorem support_pi : Supported piFive := fun _ _ _ hm => hm

theorem support_int {a : ℤ} (h : ¬ (5:ℤ) ∣ a) : Supported a := by
  intro P hP hp hm
  let : P.IsMaximal := hP
  have h5 : (5:O ⧸ P) = 0 := by
    have hv : Ideal.Quotient.mk P 5 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
    rwa [map_ofNat] at hv
  let : CharP (O ⧸ P) 5 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 5)).mpr
      (by simpa using h5)
  have hz : Ideal.Quotient.mk P (a:O) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_intCast,CharP.intCast_eq_zero_iff (O ⧸ P) 5,Nat.cast_ofNat] at hz
  exact (h hz).elim

end
end F57Residue
end

section
namespace F57Residue
noncomputable section
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic IsDedekindDomain
open scoped NumberField
local instance irr12 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

theorem Supported.avoid {V b : O} (h : Supported V) (hb : b ∣ V) (hne : ¬piFive ∣ b)
    {P : Ideal O} (hm : P.IsMaximal) (h5 : (5:O) ∈ P) : b ∉ P := by
  intro he
  have ht := h P hm h5 (P.mem_of_dvd hb he)
  have hpr := (Ideal.span_singleton_prime piFive_prime.ne_zero).mpr piFive_prime
  have eq : Ideal.span {piFive} = P :=
    (hpr.isMaximal (by simpa using piFive_prime.ne_zero)).eq_of_le hm.ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  rw [← eq,Ideal.mem_span_singleton] at he
  exact hne he

theorem Supported.avoid_norm {V b : O} (h : Supported V) (hb : b ∣ V) (hne : ¬piFive ∣ b) :
    ¬(5 : ℤ) ∣ Algebra.norm ℤ b := by
  intro hn
  have hd : 5 ∣ Ideal.absNorm (Ideal.span {b}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natCast_dvd.mp hn
  obtain ⟨P, hm, he, hdiv⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 5) _ hd
  have hmem : (5:O) ∈ P := by
    have hi : (5 : ℤ) ∈ P.under ℤ := he ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using (Ideal.mem_under ℤ P).mp hi
  exact h.avoid hb hne hm hmem ((Ideal.span_singleton_le_iff_mem _).mp
    (Ideal.dvd_iff_le.mp hdiv))

def EvenAtFive (x : K) : Prop := ∀ v : HeightOneSpectrum O, (5:O) ∈ v.asIdeal →
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2

theorem Supported.parity {V : O} (h : Supported V) (hs : IsSquare (Algebra.norm ℚ (V:K))) :
    EvenAtFive (V:K) := by
  intro v hv
  by_cases hV : V = 0
  · exact ⟨0,by simp [hV]⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨b,hb,hne⟩ :=
    (FiniteMultiplicity.of_prime_left piFive_prime hV).exists_eq_pow_mul_and_not_dvd
  have hd : b ∣ V := ⟨_,hb.trans (mul_comm _ _)⟩
  have hvb : v.valuation K (b:K) = 1 :=
    (v.valuation_eq_one_iff_notMem (K:=K) (r:=b)).mpr
      (h.avoid hd hne (v.isPrime.isMaximal v.ne_bot) hv)
  have hnb : padicValRat 5 (Algebra.norm ℚ (b:K)) = 0 := by
    rw [← Algebra.coe_norm_int,padicValRat.of_int,
      padicValInt.eq_zero_of_not_dvd (h.avoid_norm hd hne),Nat.cast_zero]
  have hpb : padicValRat 5 (Algebra.norm ℚ (piFive:K)) = 1 := by
    rw [← Algebra.coe_norm_int,piFive_norm,Int.cast_ofNat]
    simpa using padicValRat.self (p:=5) (by decide)
  have hnt : Algebra.norm ℚ (piFive:K) ≠ 0 := by
    rw [← Algebra.coe_norm_int,piFive_norm];norm_num
  have hnb0 : Algebra.norm ℚ (b:K) ≠ 0 := by
    intro hzero
    have hz : b = 0 := Subtype.ext (Algebra.norm_eq_zero_iff.mp hzero)
    exact hne (hz ▸ dvd_zero _)
  have he : (V:K) = (piFive:K)^multiplicity piFive V * (b:K) := by
    simpa using congrArg (algebraMap O K) hb
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  have ep := congrArg (padicValRat 5) hr
  rw [he,map_mul,map_pow,padicValRat.mul (pow_ne_zero _ hnt) hnb0,
    padicValRat.pow,hpb,hnb,mul_one,add_zero,padicValRat.pow] at ep
  refine ⟨(piFive:K)^padicValRat 5 r,?_⟩
  rw [he,Valuation.map_mul,hvb,mul_one,Valuation.map_pow,← zpow_natCast,ep,
    mul_comm,zpow_mul,zpow_natCast,map_zpow₀]

def IntegralClass (x : K) : Prop := ∃ (V : O) (s : K), Supported V ∧ x = (V:K)*s^2

theorem IntegralClass.even {x : K} (h : IntegralClass x) (hs : IsSquare (Algebra.norm ℚ x)) :
    EvenAtFive x := by
  obtain ⟨V,s,hv,rfl⟩ := h
  by_cases hz : s = 0
  · exact fun v _ => ⟨0,by simp [hz]⟩
  have hns := mt (Algebra.norm_eq_zero_iff (R:=ℚ)).mp hz
  obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [map_mul,map_pow] at hq
  have hnv : IsSquare (Algebra.norm ℚ (V:K)) :=
    (isSquare_iff_exists_sq _).mpr ⟨q/Algebra.norm ℚ s,by
      rw [div_pow,eq_div_iff (pow_ne_zero _ hns),hq]⟩
  intro v hv5
  obtain ⟨z,he⟩ := hv.parity hnv v hv5
  exact ⟨z*s,by rw [Valuation.map_mul,Valuation.map_pow,he,Valuation.map_mul,mul_pow]⟩

end
end F57Residue
end

section
namespace F57Residue
noncomputable section
open NumberField Polynomial Fermat57.Septic Fermat57.Descent F57Cubic IsDedekindDomain
open scoped NumberField
local instance irr13 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

theorem reduce_five {u v w : ℚ} {a b c d : ℤ} (ha : a ≠ 0)
    (e2 : (b:ℚ) = (a:ℚ)*u) (e1 : (c:ℚ) = (a:ℚ)*v) (e0 : (d:ℚ) = (a:ℚ)*w) :
    ∃ a b c d : ℤ, a ≠ 0 ∧ PrimFive a b c d ∧
      (b:ℚ) = (a:ℚ)*u ∧ (c:ℚ) = (a:ℚ)*v ∧ (d:ℚ) = (a:ℚ)*w := by
  induction a using WellFounded.induction (measure Int.natAbs).wf generalizing b c d with
  | h a ih =>
    by_cases hp : PrimFive a b c d
    · exact ⟨a,b,c,d,ha,hp,e2,e1,e0⟩
    rw [PrimFive,not_not] at hp
    obtain ⟨⟨r,rfl⟩,⟨s,rfl⟩,⟨t,rfl⟩,⟨z,rfl⟩⟩ := hp
    push_cast at e2 e1 e0
    apply ih r (by change r.natAbs < (5*r).natAbs;omega) (b:=s) (c:=t) (d:=z) (by omega)
    · linear_combination e2/5
    · linear_combination e1/5
    · linear_combination e0/5

theorem split_five (r : ℤ) (hr : r ≠ 0) :
    ∃ n : ℕ, ∃ s : ℤ, ¬(5:ℤ) ∣ s ∧ r = 5^n * s := by
  induction r using WellFounded.induction (measure Int.natAbs).wf with
  | h r ih =>
    by_cases h : (5:ℤ) ∣ r
    · obtain ⟨v,rfl⟩ := h
      obtain ⟨n,s,hs,he⟩ := ih v (by change v.natAbs < (5*v).natAbs;omega) (by omega)
      exact ⟨n+1,s,hs,by rw [he,pow_succ];ring⟩
    exact ⟨0,r,h,by simp⟩

theorem twist_class {r : ℤ} {W : O} {x z : K}
    (hr : r ≠ 0) (hw : Supported W) (he : x = (r:K)*(W:K)*z^2) :
    IntegralClass x ∨ IntegralClass (delta*x) := by
  obtain ⟨n,s,hs,er⟩ := split_five r hr
  rw [er,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at he
  have hcast : (((s:O)*W:O):K) = (s:K)*(W:K) := by
    change algebraMap O K _ = _
    rw [map_mul,map_intCast]
  rcases Nat.even_or_odd n with ⟨t,rfl⟩|⟨t,rfl⟩
  · left
    exact ⟨(s:O)*W,5^t*z,(support_int hs).mul hw,by rw [he,hcast,pow_add];ring⟩
  · right
    refine ⟨piFive*((s:O)*W),5*5^t*z/lambda,support_pi.mul ((support_int hs).mul hw),?_⟩
    have hv : (piFive:K) = lambda^2*(1-theta) := by
      change (1:K)+lambda^2 = _
      linear_combination lambda_theta
    rw [he,delta,show ((piFive*((s:O)*W):O):K) =
      (piFive:K)*(((s:O)*W:O):K) from map_mul (algebraMap O K) _ _,
      hcast,hv,pow_succ,Nat.mul_comm 2 t,pow_mul]
    field_simp [lambda_ne]

theorem class_of_cubic {A : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3) :
    IntegralClass (signed A) ∨ IntegralClass (delta*signed A) := by
  obtain ⟨a,b,c,d,ha,_,e2,e1,e0⟩ :=
    primitive_common ((pad A).coeff 2) ((pad A).coeff 1) ((pad A).coeff 0)
  obtain ⟨a,b,c,d,ha,hp,e2,e1,e0⟩ := reduce_five ha e2 e1 e0
  let W : O := (a:O)-b*beta^2+c*beta^4-d*beta^6
  have hW : (W:K) = (a:K)-b*lambda^2+c*lambda^4-d*lambda^6 := by
    change algebraMap O K ((a:O)-b*beta^2+c*beta^4-d*beta^6) = _
    simp only [map_add,map_sub,map_mul,map_pow,map_intCast,show algebraMap O K beta = lambda by rfl]
  rw [identity,← pad_value hA hd e2 e1 e0,pad,map_mul,map_pow,show mk X = theta by rfl] at hW
  have hsgn : (-1:K)^(3-A.natDegree) = -(-1:K)^A.natDegree := by
    interval_cases A.natDegree <;> norm_num
  have hval : (W:K) = (a:K)*(-1:K)^A.natDegree * mk A * (lambda^A.natDegree)^2 := by
    have hpow := pad_exponent A.natDegree hd
    rw [hsgn] at hpow
    rw [hW]
    linear_combination -(a:K)*mk A * hpow
  apply twist_class (W:=W) (r:=5^A.natDegree*a) (z:=((a:K)*lambda^A.natDegree)⁻¹)
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) ha) (support_polynomial hp)
  have ha' : (a:K) ≠ 0 := by exact_mod_cast ha
  rw [signed,hval,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
    show (-5:K) = -1*5 by ring,mul_pow]
  field_simp [ha',lambda_ne]

theorem c7_five {A Y : ℚ[X]} (hA : A.Monic) (hd : A.natDegree ≤ 3)
    (hm : A ∣ Y^2 - (C 20*X^7+5)) : EvenAtFive (signed A) ∨ EvenAtFive (delta*signed A) := by
  have hn : IsSquare (Algebra.norm ℚ (signed A)) :=
    (isSquare_iff_exists_sq _).mpr ⟨_,signed_norm hA hm⟩
  rcases class_of_cubic hA hd with h|h
  · exact .inl (h.even hn)
  exact .inr (h.even (by rw [map_mul];exact delta_norm.mul hn))

end
end F57Residue
end
