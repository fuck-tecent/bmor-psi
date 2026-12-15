import Conjectures.Goldbach.Anon16Fermat7p5.Part5C3Global

noncomputable section
namespace Fermat75.C3.Dyadic
open Polynomial NumberField IsDedekindDomain Descent
open scoped nonZeroDivisors

local instance baseK : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
abbrev A := 𝓞 K
def τ : A := ⟨t,t_int⟩
theorem cubic_τ : τ^3+τ^2-2*τ-1 = 0 := by
  apply RingOfIntegers.ext
  simp only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,map_zero]
  exact cubic

/- Inertness of two in the cubic base. -/
private theorem span_norm (p : ℕ) : Ideal.absNorm (Ideal.span {(p : A)}) = p ^ 3 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,Fermat75.degree,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal A} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power {P : Ideal A} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:A) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩



private theorem cubic_residue {F : Type} [Field F]
    (x : F) (h : x^3+x^2-2*x-1 = 0) (hq : (2:F) = 0) (hx : x^(2^2) = x) : False := by
  rw [sq,pow_mul] at hx
  have he : x^2 + x + 1 = x := by
    linear_combination -(x-1)*h - (x^2-x-1)*hq + hx
  apply one_ne_zero (α := F)
  linear_combination (x^2+x+1)*he - x*h - (2*x^2+x)*hq
private theorem residue_degree {p k : ℕ} (hp : p = 2)
    (v : HeightOneSpectrum A) (h : (p:A) ∈ v.asIdeal)
    (hk : 1 ≤ k) (he : Ideal.absNorm v.asIdeal = p^k) : 3 ≤ k := by
  by_contra! hx
  let P := v.asIdeal
  have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  let _ : Finite (A ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite (A ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card (A ⧸ P) = p^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  subst p
  apply cubic_residue (r τ)
  · simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r cubic_τ
  · simpa only [map_ofNat] using (show r (2:A) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · have hf := FiniteField.pow_card (r τ)
    rw [hcard] at hf
    rcases show k = 1 ∨ k = 2 by omega with hh|hh
    · rw [hh,pow_one] at hf
      rw [sq,pow_mul,hf,hf]
    · rw [hh] at hf
      exact hf


theorem two_prime : (Ideal.span {(2:A)}).IsPrime := by
  have hn : Ideal.absNorm (Ideal.span {(2:A)}) = 2^3 := by simpa using span_norm 2
  have hne : Ideal.span {(2:A)} ≠ ⊤ := by
    intro h
    rw [h,Ideal.absNorm_top] at hn
    norm_num at hn
  obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ hne
  have hm := (Ideal.span_singleton_le_iff_mem _).mp h
  have hb : P ≠ ⊥ := by
    intro he
    rw [he,Ideal.mem_bot] at hm
    norm_num at hm
  let v : HeightOneSpectrum A := ⟨P,hP.isPrime,hb⟩
  obtain ⟨k,hk,h3,he⟩ := norm_power hP (p := 2) (by decide) (by simpa using hm)
  have hl := residue_degree rfl v (by simpa using hm) hk he
  have he' : Ideal.absNorm P = 2^3 := by rwa [show k = 3 by omega] at he
  have eq := eq_of_absNorm h (he'.trans hn.symm) (by rw [he'];decide)
  rw [← eq]
  exact hP.isPrime

def prime : HeightOneSpectrum A :=
  ⟨Ideal.span {(2:A)},two_prime,mt Ideal.span_singleton_eq_bot.mp (by norm_num)⟩

def w := prime.valuation K
def R := w.valuationSubring

theorem w_two : w 2 = WithZero.exp (-1:ℤ) := by
  have H := prime.intValuation_eq_exp_neg_multiplicity (by norm_num : (2:A) ≠ 0)
  rw [show Ideal.span {(2:A)} = prime.asIdeal from rfl,
    multiplicity_self (FiniteMultiplicity.of_prime_left prime.prime prime.prime.ne_zero)] at H
  unfold w
  rw [← map_ofNat (algebraMap A K) 2,prime.valuation_of_algebraMap,H]
  norm_num

theorem small_two : w 2 < 1 := by rw [w_two,WithZero.exp_lt_one_iff]; decide

theorem half {x : K} (h : w x < 1) : x/2 ∈ R := by
  change w (x/2) ≤ 1
  rw [Valuation.map_div,div_le_one₀ (pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr (by norm_num))),w_two]
  by_cases hx : x = 0
  · rw [hx,map_zero];exact zero_le
  unfold w at *
  rw [DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder _ _ hx,WithZero.exp_lt_one_iff] at h
  rw [DotFaltMumford.valuation_eq_exp_neg_ambientFieldOrder _ _ hx,WithZero.exp_le_exp]
  omega

theorem div_four {x z u : K} (hx : w x < 1) (hu : w u = 1)
    (he : z^2 = x*u) : x/4 ∈ R := by
  have hz : w z < 1 := by
    by_contra! h
    have ht := one_le_pow₀ h (n := 2)
    rw [← map_pow,he,map_mul,hu,mul_one] at ht
    exact hx.not_ge ht
  have h : (z/2)^2 = x/4*u := by rw [div_pow,he]; ring
  have hv := R.pow_mem (half hz) 2
  rw [h] at hv
  change w (x/4*u) ≤ 1 at hv
  rwa [map_mul,hu,mul_one] at hv


theorem u_unit : w uC = 1 := by
  have hu : uC ∈ R := by
    have ht : t ∈ R := prime.valuation_le_one (K := K) τ
    exact add_mem (add_mem (R.pow_mem ht 2) (mul_mem (ofNat_mem R _) ht)) (ofNat_mem R _)
  refine le_antisymm hu ?_
  have hi : w (-2*t^2+t+2) ≤ 1 := by
    have ht : t ∈ R := prime.valuation_le_one (K := K) τ
    exact add_mem (add_mem (mul_mem (neg_mem (ofNat_mem R _)) (R.pow_mem ht 2)) ht)
      (ofNat_mem R _)
  have he := congrArg w invC
  rw [map_mul,map_one] at he
  exact he ▸ mul_le_of_le_one_right zero_le hi

theorem u_mem : uC ∈ R := u_unit.le

theorem two_add {z q : K} (hz : w z = 1) (hq : q ∈ R) : w (z + 2*q) = 1 := by
  have ht : w (2*q) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (show w q ≤ 1 from hq)).trans_lt small_two
  exact (w.map_add_eq_of_lt_left (ht.trans_eq hz.symm)).trans hz

def QN (a b : K) := 1+4*uC*(a^5-5*a^3*b+5*a*b^2)+16*uC^2*b^5

structure PairData (a b : K) : Prop where
  norm : ∃ N : K, N^2 = QN a b
  trace : b ≠ 0 → ∃ N T : K, N^2 = QN a b ∧
    T^2 = 2*b^3*N + a^6-6*a^4*b+9*a^2*b^2-2*b^3+4*uC*a*b^5

set_option maxHeartbeats 1000000 in
theorem pair_quad {a b : K} (hu : Represents c3 (quad a b)) : PairData a b := by
  obtain ⟨z,hz⟩ := hu.2.2.2
  have hd := natDegree_mod_lt z (show (quad a b).natDegree ≠ 0 by rw [quad_deg]; decide)
  rw [quad_deg] at hd
  have h := rem_dvd hz
  rw [lin_form _ (by omega : (z % quad a b).natDegree ≤ 1)] at h
  let m := (z % quad a b).coeff 1
  let n := (z % quad a b).coeff 0
  have H := on_quad (p := c3) (l := 4*uC) rfl a b m n h
  let N := m^2*b + m*n*a + n^2
  have hn : N^2 = QN a b := by
    rw [show N^2 = (n^2-b*m^2)^2 + a*(2*m*n+a*m^2)*(n^2-b*m^2)+b*(2*m*n+a*m^2)^2 by
      unfold N; ring, H.hN,H.hP,H.hM]
    unfold QN
    ring
  refine ⟨⟨N,hn⟩,fun _ => ⟨N,m*(a^2*b-2*b^2)+n*(a^3-3*a*b),hn,?_⟩⟩
  unfold N
  linear_combination ((a^2*b-2*b^2)^2-2*b^4)*H.hM +
    ((a^2*b-2*b^2)*(a^3-3*a*b)-a*b^3)*H.hP + ((a^3-3*a*b)^2-2*b^3)*H.hN

theorem pair_lin {a : K} (hu : Represents c3 (X-C a)) : PairData a 0 := by
  obtain ⟨z,hz⟩ := hu.2.2.2
  have h := dvd_iff_isRoot.mp hz
  rw [IsRoot.def,eval_sub,eval_pow,sub_eq_zero] at h
  refine ⟨⟨z.eval a,?_⟩,fun hn => False.elim (hn rfl)⟩
  rw [← h]
  simp [QN,c3,uC]


theorem half_sq {z x u : K} (hx : w x < 1) (hu : w u = 1)
    (he : z^2 = x*u) : z/2 ∈ R := by
  apply half
  by_contra! h
  have ht := one_le_pow₀ h (n := 2)
  rw [← map_pow,he,map_mul,hu,mul_one] at ht
  exact hx.not_ge ht

theorem first {a b : K} (p : PairData a b) (ha : a ≠ 0)
    (hx : w (1/a) < 1) (hy : b/a ∈ R) : (1/a)/4 ∈ R := by
  let d := (1/a)/2
  let y := b/a
  have hd : d ∈ R := half hx
  have hy' : y ∈ R := hy
  let q := 4*d^5 + uC*(10*y^2*d^2-5*y*d)+2*uC^2*y^5
  have hq : q ∈ R := by
    unfold q
    repeat first | assumption | exact u_mem | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  obtain ⟨N,hN⟩ := p.norm
  refine div_four (z := N*(1/a)^3/2) hx (two_add u_unit hq) ?_
  rw [div_pow,mul_pow,hN]
  unfold QN q d y
  field_simp
  ring

set_option maxHeartbeats 700000 in
theorem second {a b : K} (p : PairData a b) (hb : b ≠ 0)
    (hx : w (1/b) < 1) (hy : w (a/b) < 1) : (1/b)/4 ∈ R ∧ (a/b)/4 ∈ R := by
  let d := (1/b)/2
  let e := (a/b)/2
  have hd : d ∈ R := half hx
  have he : e ∈ R := half hy
  let q := d^5 + uC*(4*e^5-10*e^3*d+5*e*d^2)
  have hq : q ∈ R := by
    unfold q
    repeat first | assumption | exact u_mem | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  obtain ⟨N,T,hN,hT⟩ := p.trace hb
  have hv := two_add (show w (uC^2) = 1 by rw [map_pow,u_unit,one_pow]) hq
  have hN' : (N*(1/b)^3/4)^2 = 1/b*(uC^2+2*q) := by
    rw [div_pow,mul_pow,hN]
    unfold QN q d e
    field_simp
    ring
  let D := (1/b)/4
  have hD : D ∈ R := div_four hx hv hN'
  refine ⟨hD,?_⟩
  let M := (N*(1/b)^3/4)/2
  have hM : M ∈ R := half_sq hx hv hN'
  let r := M + 4*e^6-24*e^4*D+36*e^2*D^2-8*D^3
  have hr : r ∈ R := by
    unfold r
    repeat first | assumption | apply add_mem | apply sub_mem | apply mul_mem
                 | apply pow_mem | exact ofNat_mem R _
  have ht : (T*(1/b)^3/2)^2 = (a/b)*uC+4*r := by
    rw [div_pow,mul_pow,hT]
    unfold r M D e
    field_simp
    ring
  have hsmall : w ((a/b)*uC+4*r) < 1 := by
    have h4 : w (4*r) < 1 := by
      rw [show (4:K) = 2*2 by norm_num,mul_assoc,map_mul]
      exact (mul_le_of_le_one_right zero_le (show w (2*r) ≤ 1 from
        mul_mem (ofNat_mem R 2) hr)).trans_lt small_two
    apply (w.map_add _ _).trans_lt
    rw [map_mul,u_unit,mul_one]
    exact max_lt hy h4
  have ht' : w (T*(1/b)^3/2) < 1 := by
    by_contra! h
    have ht' := one_le_pow₀ h (n := 2)
    rw [← map_pow,ht] at ht'
    exact hsmall.not_ge ht'
  have H := sub_mem (pow_mem (half ht') 2) hr
  rw [div_pow,ht,show ((a/b)*uC+4*r)/2^2 - r = ((a/b)/4)*uC by ring] at H
  change w ((a/b)/4*uC) ≤ 1 at H
  rwa [map_mul,u_unit,mul_one] at H

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3.Dyadic
open Polynomial NumberField IsDedekindDomain Descent

local instance kLocal : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance iLocal : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance lLocal : NumberField L := DotFaltMumford.supportRootNumberField c3

abbrev i := algebraMap K L

/-- Representatives up to scalars and squares, in the order generated by
the reciprocal branch coordinate at two, with constant term one. -/
def Local (x : L) : Prop :=
  (∃ (c : K) (z : L) (d e f : K), d ∈ R ∧ e ∈ R ∧ f ∈ R ∧
    x = i c * z^2 * (1 + i d*s + i e*s^3 + i f*s^4)) ∨
  (∃ (c : K) (z : L) (d e : K), d ∈ R ∧ e ∈ R ∧
    x = i c * z^2 * (1 + i d*s + i e*s^2))

theorem s_fifth : s^5 = -4*i uC := by
  rw [s_pow,c3_leading,map_neg,map_mul,map_ofNat,neg_mul]

theorem u_ne : uC ≠ 0 := w.ne_zero_iff.mp (by rw [u_unit]; exact one_ne_zero)

theorem div_u {x : K} (hx : x ∈ R) : x/uC ∈ R := by
  change w (x/uC) ≤ 1
  rw [Valuation.map_div,u_unit,div_one]
  exact hx

theorem left_case {a b : K} (ha : a ≠ 0) (hx : (1/a)/4 ∈ R) (hy : b/a ∈ R)
    (z : L) : Local ((1-i a*s+i b*s^2)*z^2) := by
  left
  refine ⟨4*a*uC,z/s^2,-(b/a),0,(1/a)/4/uC,neg_mem hy,zero_mem _,div_u hx,?_⟩
  have ha' : i a ≠ 0 := (map_ne_zero_iff i i.injective).mpr ha
  have hu' : i uC ≠ 0 := (map_ne_zero_iff i i.injective).mpr u_ne
  simp only [map_div₀,map_mul,map_neg,map_zero,map_one,map_ofNat]
  have hs := s_ne
  field_simp
  linear_combination (i b*s-i a)*z^2*s_fifth

theorem right_case {a b : K} (hb : b ≠ 0) (hx : (1/b)/4 ∈ R) (hy : (a/b)/4 ∈ R)
    (z : L) : Local ((1-i a*s+i b*s^2)*z^2) := by
  left
  refine ⟨b,s*z,0,-((1/b)/4/uC),(a/b)/4/uC,zero_mem _,neg_mem (div_u hx),div_u hy,?_⟩
  have hb' : i b ≠ 0 := (map_ne_zero_iff i i.injective).mpr hb
  have hu' : i uC ≠ 0 := (map_ne_zero_iff i i.injective).mpr u_ne
  simp only [map_div₀,map_neg,map_zero,map_one,map_ofNat]
  field_simp
  linear_combination (1-i a*s)*z^2*s_fifth

theorem local_of_pair {a b : K} (h : PairData a b) (z : L) :
    Local ((1-i a*s+i b*s^2)*z^2) := by
  by_cases ha : w a ≤ 1 ∧ w b ≤ 1
  · right
    exact ⟨1,z,-a,b,neg_mem (show a ∈ R from ha.1),ha.2,by
      rw [map_one,map_neg,one_mul,neg_mul,← sub_eq_add_neg,mul_comm (z^2)]⟩
  rcases le_or_gt (w b) (w a) with hab|hab
  · have h1 : 1 < w a := lt_of_not_ge (fun he => ha ⟨he,hab.trans he⟩)
    have hp := lt_trans zero_lt_one h1
    have hn := w.ne_zero_iff.mp hp.ne'
    have hx : w (1/a) < 1 := by rw [Valuation.map_div,map_one]; exact (div_lt_one₀ hp).mpr h1
    have hy : b/a ∈ R := by
      change w (b/a) ≤ 1
      rw [Valuation.map_div]
      exact (div_le_one₀ hp).mpr hab
    exact left_case hn (first h hn hx hy) hy z
  · have h1 : 1 < w b := lt_of_not_ge (fun he => ha ⟨hab.le.trans he,he⟩)
    have hp := lt_trans zero_lt_one h1
    have hn := w.ne_zero_iff.mp hp.ne'
    have hx : w (1/b) < 1 := by rw [Valuation.map_div,map_one]; exact (div_lt_one₀ hp).mpr h1
    have hy : w (a/b) < 1 := by rw [Valuation.map_div];exact (div_lt_one₀ hp).mpr hab
    obtain ⟨hu,hv⟩ := second h hn hx hy
    exact right_case hn hu hv z

theorem local_value {u : K[X]} (hu : Represents c3 u) : Local (value c3 u) := by
  have hs : s * AdjoinRoot.root c3 = 1 := inv_mul_cancel₀ (transport_shape (Or.inl rfl)).1
  have hn := hu.2.1
  interval_cases h : u.natDegree
  · rw [hu.1.natDegree_eq_zero.mp h]
    right
    exact ⟨1,1,0,0,zero_mem _,zero_mem _,by simp [value]⟩
  · obtain ⟨a,rfl⟩ : ∃ a, u = X-C a := ⟨_,deg_one_form u hu.1 h⟩
    rw [value_formula,h,pow_one,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C]
    have he : s * (AdjoinRoot.root c3 - AdjoinRoot.of c3 a) = 1-i a*s+i 0*s^2 := by
      rw [mul_sub,hs,map_zero,zero_mul,add_zero,mul_comm s]
      rfl
    rw [he]
    exact local_of_pair (pair_lin hu) _
  · obtain ⟨a,b,rfl⟩ : ∃ a b, u = quad a b := ⟨_,_,deg_two_form u hu.1 h⟩
    rw [value_formula,h,quad,map_add,map_sub,map_pow,map_mul,
      AdjoinRoot.mk_X,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
    have he : s^2 * (AdjoinRoot.root c3 ^ 2 - AdjoinRoot.of c3 a * AdjoinRoot.root c3 +
        AdjoinRoot.of c3 b) = 1-i a*s+i b*s^2 := by
      change s^2 * (AdjoinRoot.root c3 ^ 2 - i a * AdjoinRoot.root c3 + i b) = _
      linear_combination (s*AdjoinRoot.root c3 + 1-i a*s)*hs
    rw [he]
    exact local_of_pair (pair_quad hu) _

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3.Dyadic
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3


theorem exists_above : ∃ P : HeightOneSpectrum O, P.asIdeal.LiesOver prime.asIdeal := by
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain prime.asIdeal
    (S := O) (by simp)
  have hl : Q.LiesOver prime.asIdeal := ⟨he.symm⟩
  exact ⟨⟨Q,hQ,Ideal.ne_bot_of_liesOver_of_ne_bot prime.ne_bot Q⟩,hl⟩

def P := Classical.choose exists_above
local instance lies : P.asIdeal.LiesOver prime.asIdeal := Classical.choose_spec exists_above

def V := P.valuation L
def B := V.valuationSubring
def r : L := s^3/2

theorem base_size : Ideal.absNorm prime.asIdeal = 8 := by
  change Ideal.absNorm (Ideal.span {(2:A)}) = 8
  rw [Ideal.absNorm_span_singleton,show (2:A) = ((2:ℕ):A) from rfl,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,
    Fermat75.degree]
  norm_num

theorem size_lower : 8 ≤ Ideal.absNorm P.asIdeal := by
  rw [← base_size,Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
  exact Nat.card_le_card_of_injective _ (FaithfulSMul.algebraMap_injective
    (A ⧸ prime.asIdeal) (O ⧸ P.asIdeal))

theorem val_base_early (a : K) : V (i a) = w a ^ (P.asIdeal.ramificationIdx A) :=
  (HeightOneSpectrum.valuation_liesOver L prime P a).symm

theorem v_unit : V (i uC) = 1 := by rw [val_base_early,u_unit,one_pow]

theorem two_in : (2:O) ∈ P.asIdeal := by
  have h : (2:A) ∈ prime.asIdeal := Ideal.mem_span_singleton_self _
  simpa only [map_ofNat] using (Ideal.mem_of_liesOver P.asIdeal prime.asIdeal _).mp h

theorem v_two : V 2 = WithZero.exp (-5:ℤ) := by
  let n := multiplicity P.asIdeal (Ideal.span {(2:O)})
  have he : V 2 = WithZero.exp (-(n:ℤ)) := by
    unfold V
    rw [← map_ofNat (algebraMap O L) 2,P.valuation_of_algebraMap,
      P.intValuation_eq_exp_neg_multiplicity (by norm_num)]
  have hn : n ≤ 5 := by
    have hd : P.asIdeal^n ∣ Ideal.span {(2:O)} := pow_multiplicity_dvd _ _
    have h := map_dvd Ideal.absNorm hd
    rw [map_pow,Ideal.absNorm_span_singleton,show (2:O) = ((2:ℕ):O) from rfl,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,
      absolute_degree,Int.natAbs_pow] at h
    norm_num at h
    by_contra! hh
    have hb := (Nat.pow_le_pow_left size_lower 6).trans
      (Nat.pow_le_pow_right (by have := size_lower;omega : 0 < Ideal.absNorm P.asIdeal) hh)
    have h' := Nat.le_of_dvd (by decide) h
    omega
  have hp : V 2 < 1 := by
    simpa only [V,map_ofNat] using (P.valuation_lt_one_iff_mem (K := L) _).mpr two_in
  have hs := congrArg V s_fifth
  rw [map_pow,map_mul,Valuation.map_neg,v_unit,mul_one,show (4:L) = 2^2 by norm_num,
    map_pow,he,show V s = WithZero.exp (-ambientFieldOrder P s) from
      valuation_eq_exp_neg_ambientFieldOrder P s s_ne,
    ← WithZero.exp_nsmul,← WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul,nsmul_eq_mul] at hs
  rw [he,WithZero.exp_lt_one_iff] at hp
  norm_num at hs
  rw [he,show n = 5 by omega]
  norm_num

theorem val_base (a : K) : V (i a) = w a ^ 5 := by
  have h := val_base_early 2
  rw [map_ofNat,w_two,v_two,← WithZero.exp_nsmul,WithZero.exp_inj,nsmul_eq_mul] at h
  rw [val_base_early,show P.asIdeal.ramificationIdx A = 5 by omega]

theorem r_fifth : r^5 = -2*i uC^3 := by
  rw [r,div_pow,pow_right_comm,s_fifth]
  ring

theorem r_val : V r = WithZero.exp (-1:ℤ) := by
  have h := congrArg V r_fifth
  rw [map_pow,map_mul,Valuation.map_neg,v_two,map_pow,v_unit,one_pow,mul_one] at h
  apply (pow_left_inj₀ zero_le zero_le (by decide : (5:ℕ) ≠ 0)).mp
  rw [h,← WithZero.exp_nsmul,nsmul_eq_mul]
  norm_num

theorem s_eq : s = i (-(1/uC))*r^2 := by
  rw [r,div_pow,← pow_mul,show 3*2 = 5+1 from rfl,pow_succ,s_fifth,
    map_neg,map_div₀,map_one]
  have h := (map_ne_zero_iff i i.injective).mpr u_ne
  field_simp
  ring


theorem base_mem {x : K} (h : x ∈ R) : i x ∈ B := by
  change V (i x) ≤ 1
  rw [val_base]
  exact pow_le_one₀ zero_le h

theorem r_mem : r ∈ B := by
  change V r ≤ 1
  rw [r_val,WithZero.exp_le_one_iff]
  decide

abbrev rb : B := ⟨r,r_mem⟩
def J : Ideal B := Ideal.span {rb^4}
abbrev H := B ⧸ J
abbrev red := Ideal.Quotient.mk J
abbrev rr := red rb
abbrev β : R →+* B := (i.comp R.subtype).codRestrict B (fun x => base_mem x.prop)
abbrev ρ : R →+* H := red.comp β

theorem r_zero : rr^4 = 0 := by
  rw [rr,← map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

theorem red_zero_iff (x : B) : red x = 0 ↔ V x.val ≤ WithZero.exp (-4:ℤ) := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem,J,Ideal.mem_span_singleton]
  have he : V r ^ 4 = WithZero.exp (-4:ℤ) := by
    rw [r_val,← WithZero.exp_nsmul,nsmul_eq_mul]; norm_num
  rw [← he]
  constructor
  · rintro ⟨z,rfl⟩
    change V (r^4*z.val) ≤ _
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_right zero_le z.prop
  · intro hx
    have hn : 0 < V r := by rw [r_val]; exact WithZero.exp_pos
    have hr : r ≠ 0 := V.ne_zero_iff.mp hn.ne'
    have hm : x.val/r^4 ∈ B := by
      change V (x.val/r^4) ≤ 1
      rw [Valuation.map_div,map_pow]
      exact (div_le_one₀ (pow_pos hn _)).mpr hx
    exact ⟨⟨_,hm⟩,Subtype.ext (mul_div_cancel₀ x.val (pow_ne_zero _ hr)).symm⟩

theorem two_zero : (2:H) = 0 := by
  rw [← map_ofNat red 2,red_zero_iff]
  change V 2 ≤ _
  rw [v_two,WithZero.exp_le_exp]
  decide

theorem beta_val (x : R) : (β x).val = i (R.subtype x) := rfl

set_option maxHeartbeats 800000 in
theorem base_square (x : R) : IsSquare (ρ x) := by
  have hm : w (x.val^8 - x.val) < 1 := by
    obtain ⟨a,b,he⟩ := prime.exists_primeCompl_mul_eq_of_integer x.val x.prop
    have hb : w (algebraMap A K b.val) = 1 := prime.valuation_eq_one_iff_notMem.mpr b.prop
    let F := A ⧸ prime.asIdeal
    let _ : Field F := Ideal.Quotient.field _
    let _ : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 8 := by
      rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,base_size]
    have hpow (c : A) : w (algebraMap A K c ^ 8 - algebraMap A K c) < 1 := by
      rw [← map_pow,← map_sub]
      apply (prime.valuation_lt_one_iff_mem _).mpr
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [map_sub,map_pow,sub_eq_zero,← hcard]
      exact FiniteField.pow_card _
    have ha := hpow a
    rw [← he,mul_pow] at ha
    have hd : w (x.val*(algebraMap A K b.val ^ 8 - algebraMap A K b.val)) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (show w x.val ≤ 1 from x.prop)).trans_lt (hpow _)
    have ht := (w.map_sub _ _).trans_lt (max_lt ha hd)
    rw [show x.val^8*algebraMap A K b.val^8-x.val*algebraMap A K b.val -
        x.val*(algebraMap A K b.val ^ 8-algebraMap A K b.val) =
        (x.val^8-x.val)*algebraMap A K b.val^8 by ring,map_mul,map_pow,hb,one_pow,mul_one] at ht
    exact ht
  have h : ρ (x^8-x) = 0 := by
    apply (red_zero_iff (β (x^8-x))).mpr
    rw [beta_val,map_sub R.subtype,map_pow R.subtype]
    change V (i (x.val^8-x.val)) ≤ _
    rw [val_base]
    have hd := half hm
    have hb : w (x.val^8-x.val) ≤ w 2 := by
      change w ((x.val^8-x.val)/2) ≤ 1 at hd
      rw [Valuation.map_div,div_le_one₀ (pos_iff_ne_zero.mpr (w.ne_zero_iff.mpr (by norm_num)))] at hd
      exact hd
    apply (pow_le_pow_left₀ zero_le hb 5).trans
    rw [w_two,← WithZero.exp_nsmul,nsmul_eq_mul,WithZero.exp_le_exp]
    norm_num
  rw [map_sub,map_pow,sub_eq_zero] at h
  exact ⟨ρ x ^ 4, by rw [← pow_add];exact h.symm⟩

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3.Dyadic
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3


def Pass (x : L) : Prop :=
  ∃ (a : B) (c : K) (z : L), V a.val = 1 ∧ IsSquare (red a) ∧ x = i c * z^2 * a.val

theorem Pass.mul {x y : L} (hx : Pass x) (hy : Pass y) : Pass (x*y) := by
  obtain ⟨a,c,z,hv,hs,rfl⟩ := hx
  obtain ⟨b,d,t,hw,hr,rfl⟩ := hy
  refine ⟨a*b,c*d,z*t,?_,by rw [map_mul];exact hs.mul hr,?_⟩
  · change V (a.val*b.val) = _
    rw [map_mul,hv,hw,mul_one]
  · change _ = i (c*d)*(z*t)^2*(a.val*b.val)
    rw [map_mul]; ring

theorem Pass.scalar (c : K) : Pass (i c) :=
  ⟨1,c,1,map_one V,by rw [map_one];exact IsSquare.one,by simp⟩

theorem Pass.square (z : L) : Pass (z^2) :=
  ⟨1,1,z,map_one V,by rw [map_one];exact IsSquare.one,by simp⟩

theorem Pass.inv {x : L} (hx : Pass x) : Pass x⁻¹ := by
  by_cases h : x = 0
  · simpa [h] using hx
  simpa [sq,← mul_assoc,h] using hx.mul (Pass.square x⁻¹)

theorem scalar_normal {c : K} {z : L} (h : V (i c * z^2) = 1) :
    ∃ (a : R) (b : B), i c * z^2 = i a.val * b.val^2 := by
  have hn : i c * z^2 ≠ 0 := V.ne_zero_iff.mp (by rw [h];exact one_ne_zero)
  have hc : c ≠ 0 := by intro e; simp [e] at hn
  have hz : z ≠ 0 := by intro e; simp [e] at hn
  have h1 : w c = WithZero.exp (-ambientFieldOrder prime c) :=
    valuation_eq_exp_neg_ambientFieldOrder prime c hc
  have h2 : V z = WithZero.exp (-ambientFieldOrder P z) :=
    valuation_eq_exp_neg_ambientFieldOrder P z hz
  rw [map_mul,val_base,h1,map_pow,h2,← WithZero.exp_nsmul,← WithZero.exp_nsmul,
    ← WithZero.exp_add,← WithZero.exp_zero,WithZero.exp_inj,nsmul_eq_mul,nsmul_eq_mul] at h
  norm_num at h
  let n := ambientFieldOrder prime c / 2
  have hn1 : ambientFieldOrder prime c = 2*n := by unfold n; omega
  have hn2 : ambientFieldOrder P z = -5*n := by omega
  let k := (2:K)^n
  have hk : k ≠ 0 := zpow_ne_zero _ (by norm_num)
  have h3 : w k = WithZero.exp (-n) := by
    rw [show k = (2:K)^n from rfl,map_zpow₀,w_two,← WithZero.exp_zsmul,zsmul_eq_mul,mul_neg_one]
    simp
  have ha : c/k^2 ∈ R := by
    change w (c/k^2) ≤ 1
    rw [Valuation.map_div,h1,hn1,map_pow,h3,← WithZero.exp_nsmul,← WithZero.exp_sub,
      WithZero.exp_le_one_iff,nsmul_eq_mul]
    norm_num
  have hb : i k*z ∈ B := by
    change V (i k*z) ≤ 1
    rw [map_mul,h2,hn2,val_base,h3,← WithZero.exp_nsmul,← WithZero.exp_add,
      WithZero.exp_le_one_iff,nsmul_eq_mul]
    norm_num
  refine ⟨⟨_,ha⟩,⟨_,hb⟩,?_⟩
  change _ = i (c/k^2)*(i k*z)^2
  rw [map_div₀,map_pow,mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _
    ((map_ne_zero_iff i i.injective).mpr hk))]

theorem Pass.reduce {a : B} (ha : Pass a.val) (hv : V a.val = 1) :
    IsSquare (red a) := by
  obtain ⟨b,c,z,hb,hr,h⟩ := ha
  rw [h,map_mul,hb,mul_one] at hv
  obtain ⟨d,t,he⟩ := scalar_normal hv
  rw [he] at h
  have he' : a = β d * t^2 * b := Subtype.ext h
  rw [he',map_mul,map_mul,map_pow]
  exact ((base_square d).mul (IsSquare.sq _)).mul hr

theorem sq_add {x y : H} (hx : IsSquare x) (hy : IsSquare y) :
    IsSquare (x+y) := by
  obtain ⟨a,rfl⟩ := hx.exists_sq
  obtain ⟨b,rfl⟩ := hy.exists_sq
  exact (isSquare_iff_exists_sq _).mpr ⟨a+b,by rw [add_sq,two_zero,zero_mul,zero_mul,add_zero]⟩

def sb : B := β ⟨-(1/uC),neg_mem (div_u (one_mem R))⟩*rb^2

theorem sb_val : sb.val = s := s_eq.symm

theorem sb_square : IsSquare (red sb) := by
  rw [sb,map_mul,map_pow]
  exact (base_square _).mul (IsSquare.sq _)

theorem sb_small : V sb.val < 1 := by
  rw [sb_val,s_eq,map_mul,map_pow,r_val,val_base,Valuation.map_neg,
    Valuation.map_div,map_one,u_unit,div_one,one_pow,one_mul,← WithZero.exp_nsmul,
    WithZero.exp_lt_one_iff,nsmul_eq_mul]
  norm_num

theorem plus_small (a b : B) (ha : V a.val = 1) {n : ℕ} (hn : n ≠ 0) :
    V (a+b*sb^n).val = 1 := by
  change V (a.val+b.val*sb.val^n) = 1
  apply (V.map_add_eq_of_lt_left _).trans ha
  rw [map_mul,map_pow,ha]
  exact (mul_le_of_le_one_left zero_le (show V b.val ≤ 1 from b.prop)).trans_lt
    (pow_lt_one₀ zero_le sb_small hn)

theorem local_pass {x : L} (hx : Local x) : Pass x := by
  rcases hx with ⟨c,z,d,e,f,hd,he,hf,rfl⟩|⟨c,z,d,e,hd,he,rfl⟩
  · let D : R := ⟨d,hd⟩
    let E : R := ⟨e,he⟩
    let F : R := ⟨f,hf⟩
    refine ⟨1+β D*sb^1+β E*sb^3+β F*sb^4,c,z,
      plus_small _ _ (plus_small _ _ (plus_small _ _ (map_one V) (by decide))
        (by decide)) (by decide),?_,?_⟩
    · simp only [map_add,map_mul,map_pow,map_one]
      exact sq_add (sq_add (sq_add IsSquare.one ((base_square D).mul (sb_square.pow _)))
        ((base_square E).mul (sb_square.pow _))) ((base_square F).mul (sb_square.pow _))
    · change _ = i c*z^2*(1+i d*sb.val^1+i e*sb.val^3+i f*sb.val^4)
      rw [sb_val,pow_one]
  · let D : R := ⟨d,hd⟩
    let E : R := ⟨e,he⟩
    refine ⟨1+β D*sb^1+β E*sb^2,c,z,
      plus_small _ _ (plus_small _ _ (map_one V) (by decide)) (by decide),?_,?_⟩
    · simp only [map_add,map_mul,map_pow,map_one]
      exact sq_add (sq_add IsSquare.one ((base_square D).mul (sb_square.pow _)))
        ((base_square E).mul (sb_square.pow _))
    · change _ = i c*z^2*(1+i d*sb.val^1+i e*sb.val^2)
      rw [sb_val,pow_one]

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3.Dyadic
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3


theorem no_odd {x : B} {n : ℤ} (hn : Odd n) (hl : -4 < n)
    (hv : V x.val = WithZero.exp n) : ¬ IsSquare (red x) := by
  intro hs
  obtain ⟨z,hz⟩ := hs.exists_sq
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hh := (red_zero_iff (y^2-x)).mp (by rw [map_sub,map_pow,hz];exact sub_self _)
  have hy : V (y.val^2-x.val) < V x.val :=
    hh.trans_lt (by rw [hv,WithZero.exp_lt_exp];exact hl)
  have he := (V.map_eq_of_sub_lt hy).trans hv
  have h0 : y.val ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),map_zero] at he
    exact WithZero.exp_ne_zero he.symm
  rw [map_pow,show V y.val = WithZero.exp (-ambientFieldOrder P y.val) from
    valuation_eq_exp_neg_ambientFieldOrder P y.val h0,← WithZero.exp_nsmul,
    WithZero.exp_inj,nsmul_eq_mul] at he
  obtain ⟨m,hm⟩ := hn
  norm_num at he
  omega

theorem rho_zero {a : R} (ha : w a.val < 1) : ρ a = 0 := by
  let b : R := ⟨_,half ha⟩
  have he : a = 2*b := Subtype.ext (show a.val = 2*(a.val/2) by ring)
  rw [he,map_mul,map_ofNat,two_zero,zero_mul]

theorem rho_nonzero {a : R} (ha : ρ a ≠ 0) : V (β a).val = 1 := by
  rw [beta_val,val_base,show w (R.subtype a) = 1 from le_antisymm a.prop
    (le_of_not_gt (fun h => ha (rho_zero h))),one_pow]

theorem odd_terms {a c : R} (h : IsSquare (ρ a * rr + ρ c * rr^3)) :
    ρ a = 0 ∧ ρ c = 0 := by
  have h1 : ρ a = 0 := by
    by_contra he
    have hv : V ((β a * rb + β c * rb^3).val) = WithZero.exp (-1:ℤ) := by
      change V ((β a).val*r+(β c).val*r^3) = _
      have ha : V ((β a).val*r) = WithZero.exp (-1:ℤ) := by
        rw [map_mul,rho_nonzero he,one_mul,r_val]
      refine (V.map_add_eq_of_lt_left ?_).trans ha
      rw [ha,map_mul,map_pow,r_val]
      apply (mul_le_of_le_one_left zero_le (show V (β c).val ≤ 1 from (β c).prop)).trans_lt
      rw [← WithZero.exp_nsmul,nsmul_eq_mul,WithZero.exp_lt_exp];norm_num
    apply no_odd (by decide) (by decide) hv
    rw [map_add,map_mul,map_mul,map_pow]
    exact h
  rw [h1,zero_mul,zero_add] at h
  refine ⟨h1,?_⟩
  by_contra he
  have hv : V ((β c * rb^3).val) = WithZero.exp (-3:ℤ) := by
    change V ((β c).val*r^3) = _
    rw [map_mul,rho_nonzero he,one_mul,map_pow,r_val,← WithZero.exp_nsmul,nsmul_eq_mul]
    norm_num
  apply no_odd (by decide) (by decide) hv
  rw [map_mul,map_pow]
  exact h

/-- The two additive coordinates of a normalized unit modulo the
fourth power are the constant and quadratic terms of its logarithmic derivative. -/
def Profile (x : H) (a c : R) : Prop :=
  ∃ b : R, x = 1 + ρ a*rr + ρ b*rr^2 + (ρ c+(ρ a)^3+ρ a*ρ b)*rr^3

theorem Profile.one : Profile 1 0 0 := ⟨0,by simp⟩

theorem Profile.kill {x : H} {a c : R} (h : Profile x a c) (hs : IsSquare x) :
    ρ a = 0 ∧ ρ c = 0 := by
  obtain ⟨b,rfl⟩ := h
  have h' := sq_add hs (sq_add IsSquare.one ((base_square b).mul (IsSquare.sq rr)))
  rw [show 1+ρ a*rr+ρ b*rr^2+(ρ c+ρ a^3+ρ a*ρ b)*rr^3+(1+ρ b*rr^2) =
        ρ a*rr+ρ (c+a^3+a*b)*rr^3 by
    rw [map_add,map_add,map_pow,map_mul]
    linear_combination (1+ρ b*rr^2)*two_zero] at h'
  obtain ⟨ha,hc⟩ := odd_terms h'
  rw [map_add,map_add,map_pow,map_mul,ha] at hc
  exact ⟨ha,by simpa using hc⟩

private theorem prof_mul {E : Type} [CommRing E] (a b c d e f z : E)
    (h2 : (2:E) = 0) (hz : z^4 = 0) :
    (1+a*z+b*z^2+(c+a^3+a*b)*z^3)*(1+d*z+e*z^2+(f+d^3+d*e)*z^3) =
      1+(a+d)*z+(b+e+a*d)*z^2+((c+f)+(a+d)^3+(a+d)*(b+e+a*d))*z^3 := by
  linear_combination
    (a*(f+d^3+d*e)+b*e+(c+a^3+a*b)*d+
      (b*(f+d^3+d*e)+(c+a^3+a*b)*e)*z+(c+a^3+a*b)*(f+d^3+d*e)*z^2)*hz -
      (2*a^2*d+2*a*d^2)*z^3*h2

theorem Profile.mul {x y : H} {a c d f : R} (hx : Profile x a c) (hy : Profile y d f) :
    Profile (x*y) (a+d) (c+f) := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨e,rfl⟩ := hy
  refine ⟨b+e+a*d,?_⟩
  simp only [map_add,map_mul]
  exact prof_mul _ _ _ _ _ _ _ two_zero r_zero

end Fermat75.C3.Dyadic
end

/- The five units and inverses were found with PARI/GP. Each identity
is checked using the cubic and the equation of the uniformizer. -/
noncomputable section
namespace Fermat75.C3.Dyadic
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3


def tR : R := ⟨t,prime.valuation_le_one (K := K) τ⟩
def toB : O →+* B := (algebraMap O L).codRestrict B (fun a => P.valuation_le_one a)

theorem tR_cubic : tR^3+tR^2-2*tR-1 = 0 := by
  apply (show Function.Injective R.subtype from fun _ _ h => Subtype.ext h)
  rw [map_sub,map_sub,map_add,map_pow,map_pow,map_mul,map_ofNat,map_one,map_zero]
  exact cubic

theorem rho_cubic : (ρ tR)^3+(ρ tR)^2-2*ρ tR-1 = 0 := by
  simpa only [map_sub,map_add,map_pow,map_mul,map_ofNat,map_one,map_zero] using
    congrArg ρ tR_cubic

theorem r_int : IsIntegral ℤ r := by
  apply IsIntegral.of_pow (by decide : 0 < 5)
  rw [r_fifth]
  have h : IsIntegral ℤ (i uC) :=
    (((t_int.pow 2).add ((isIntegral_natCast 3).mul t_int)).add
      (isIntegral_natCast 2)).map (IsScalarTower.toAlgHom ℤ K L)
  exact ((isIntegral_natCast 2).neg).mul (h.pow 3)

def rO : O := ⟨r,r_int⟩

theorem rO_pow : rO^5 = -2*(T^2+3*T+2)^3 := by
  apply RingOfIntegers.ext
  simp only [map_pow,map_add,map_mul,map_neg,map_ofNat]
  have h := r_fifth
  simp only [uC,map_add,map_pow,map_mul,map_ofNat] at h
  exact h

theorem t_reduce : red (toB T) = ρ tR := rfl
theorem r_reduce : red (toB rO) = rr := rfl

def Stamp (u : Oˣ) (a c : R) : Prop :=
  ∃ d : R, Profile (ρ d * red (toB u.val)) a c

theorem Stamp.one : Stamp 1 0 0 := by
  refine ⟨1,?_⟩
  rw [Units.val_one,map_one,map_one,map_one,one_mul]
  exact Profile.one

theorem Stamp.mul {u v : Oˣ} {a b c d : R} (hu : Stamp u a c) (hv : Stamp v b d) :
    Stamp (u*v) (a+b) (c+d) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨x*y,?_⟩
  rw [Units.val_mul,map_mul,map_mul,map_mul,mul_mul_mul_comm]
  exact hx.mul hy

theorem profile_unit {x : B} {a c : R} (h : Profile (red x) a c) : V x.val = 1 := by
  obtain ⟨b,hb⟩ := h
  let z := β a + β b*rb + (β c + (β a)^3 + β a * β b)*rb^2
  have he : red (x-1-rb*z) = 0 := by
    simp only [map_sub,map_one,map_add,map_mul,map_pow,z,hb,ρ,RingHom.comp_apply,rr]
    ring
  have hv := (red_zero_iff _).mp he
  have ht : V (x.val-1-r*z.val) < 1 := hv.trans_lt (by rw [WithZero.exp_lt_one_iff]; decide)
  have hu : V (r*z.val) < 1 := by
    rw [map_mul]
    apply (mul_le_of_le_one_right zero_le (show V z.val ≤ 1 from z.prop)).trans_lt
    rw [r_val,WithZero.exp_lt_one_iff]; decide
  apply (V.map_eq_of_sub_lt _).trans (map_one V)
  rw [map_one]
  have hg := (V.map_add _ _).trans_lt (max_lt ht hu)
  rwa [sub_add_cancel] at hg

theorem Stamp.kill {u : Oˣ} {a c : R} (h : Stamp u a c)
    (hp : Pass (algebraMap O L u.val)) : ρ a = 0 ∧ ρ c = 0 := by
  obtain ⟨d,hd⟩ := h
  have he : Profile (red (β d * toB u.val)) a c := by rw [map_mul];exact hd
  exact he.kill (Pass.reduce ((Pass.scalar d.val).mul hp) (profile_unit he))


def e0 {F : Type} [CommRing F] (x z : F) := -x+z*(-x^2+x)
def f0 {F : Type} [CommRing F] (x z : F) := -x^2-x+z^4*(-22*x^2+17*x+13)+z^3*(-8*x^2+6*x+5)+z^2*(-3*x^2+2*x+2)+z*(-x^2+x+1)

set_option maxHeartbeats 2500000 in
theorem check0 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^5 = -2*(x^2+3*x+2)^3) :
    e0 x z * f0 x z = 1 := by
  unfold e0 f0
  linear_combination (22*x^4-39*x^3+4*x^2+13*x)*hz + (-44*x^7-274*x^6-572*x^5-316*x^4+410*x^3+588*x^2+x*(8*z^4+3*z^3+z^2+z+206)+1)*hx

def U0 : Oˣ :=
  Units.mkOfMulEqOne (e0 T rO) (f0 T rO) (check0 T rO cubic_T rO_pow)

theorem mod0 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^4=0) (h2 : (2:F)=0) :
    (x^2+x)*e0 x z = 1+(x+1)*z+(0)*z^2+
      ((x)+(x+1)^3+(x+1)*(0))*z^3 := by
  unfold e0
  linear_combination (0)*hz+(-x*z-z^3+z-1)*hx+(-x^2*z^3-x^2*z-3*x*z^3-x-z^3-1)*h2

theorem stamp0 : Stamp U0 (tR+1) (tR) := by
  refine ⟨(tR^2+tR),(0),?_⟩
  change _ * red (toB (e0 T rO)) = _
  simpa only [e0,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_zero,
    t_reduce,r_reduce] using mod0 (ρ tR) rr rho_cubic r_zero two_zero

def e1 {F : Type} [CommRing F] (x z : F) := -x^2+z^3*(9*x^2-8*x-4)+z^2*(-5*x^2+3*x+4)+z*(x^2-2*x+1)+2
def f1 {F : Type} [CommRing F] (x z : F) := x+z^4*(61*x^2-48*x-35)+z^3*(26*x^2-22*x-13)+z^2*(-x^2+2*x-1)+z*(-5*x^2+3*x+4)-1

set_option maxHeartbeats 2500000 in
theorem check1 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^5 = -2*(x^2+3*x+2)^3) :
    e1 x z * f1 x z = 1 := by
  unfold e1 f1
  linear_combination (-78*x^4+44*x^3+204*x^2-105*x+z^2*(549*x^4-920*x^3-175*x^2+472*x+140)+z*(-71*x^4+17*x^3+230*x^2-105*x-88)-83)*hz + (x^7*(-1098*z^2+142*z+156)+x^6*(-6944*z^2+1102*z+1160)+x^5*(-14576*z^2+3102*z+3100)+x^4*(-6658*z^2+3138*z+2838)+x^3*(16788*z^2-1716*z-2134)+x^2*(25610*z^2-6504*z-6562)+x*(-75*z^4-2*z^3+13148*z^2-5195*z-5008)+103*z^4+7*z^3+2242*z^2-1415*z-1325)*hx

def U1 : Oˣ :=
  Units.mkOfMulEqOne (e1 T rO) (f1 T rO) (check1 T rO cubic_T rO_pow)

theorem mod1 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^4=0) (h2 : (2:F)=0) :
    (x+1)*e1 x z = 1+(x)*z+(x^2+x+1)*z^2+
      ((x^2+x+1)+(x)^3+(x)*(x^2+x+1))*z^3 := by
  unfold e1
  linear_combination (0)*hz+(7*z^3-5*z^2+z-1)*hx+(-4*x^2*z^3+x^2*z^2-x^2*z-2*x*z^2+z^3-z^2+z)*h2

theorem stamp1 : Stamp U1 (tR) (tR^2+tR+1) := by
  refine ⟨(tR+1),(tR^2+tR+1),?_⟩
  change _ * red (toB (e1 T rO)) = _
  simpa only [e1,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_zero,
    t_reduce,r_reduce] using mod1 (ρ tR) rr rho_cubic r_zero two_zero

def e2 {F : Type} [CommRing F] (x z : F) := -x^2+x+z^4*(-9*x^2+8*x+4)+z^3*(8*x^2-6*x-5)+z^2*(3*x^2-3*x-1)+z*(2-x^2)+3
def f2 {F : Type} [CommRing F] (x z : F) := x^2+x*z+z^4*(-17*x^2+14*x+9)+z^3*(8*x^2-6*x-5)+z^2*(1-x)-1

set_option maxHeartbeats 2500000 in
theorem check2 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^5 = -2*(x^2+3*x+2)^3) :
    e2 x z * f2 x z = 1 := by
  unfold e2 f2
  linear_combination (41*x^4-73*x^3-26*x^2+52*x+z^3*(153*x^4-262*x^3-37*x^2+128*x+36)+z^2*(-208*x^4+332*x^3+102*x^2-188*x-65)+z*(13*x^4+6*x^3-59*x^2+23*x+20)+18)*hz + (x^7*(-306*z^3+416*z^2-26*z-82)+x^6*(-1924*z^3+2664*z^2-220*z-510)+x^5*(-3996*z^3+5716*z^2-680*z-994)+x^4*(-1734*z^3+2864*z^2-804*z-92)+x^3*(4700*z^3-6362*z^2+192*z+2124)+x^2*(6970*z^3-10316*z^2+1348*z+2902)+x*(3492*z^3-5603*z^2+1161*z+1545)-12*z^4+584*z^3-1044*z^2+322*z+292)*hx

def U2 : Oˣ :=
  Units.mkOfMulEqOne (e2 T rO) (f2 T rO) (check2 T rO cubic_T rO_pow)

theorem mod2 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^4=0) (h2 : (2:F)=0) :
    (x^2+1)*e2 x z = 1+(x+1)*z+(1)*z^2+
      ((x^2)+(x+1)^3+(x+1)*(1))*z^3 := by
  unfold e2
  linear_combination (-9*x^4+8*x^3-5*x^2+8*x+4)*hz+(x*(8*z^3+3*z^2-z-1)-15*z^3-6*z^2+z+2)*hx+(15*x^2*z^3+7*x^2*z^2-x^2*z-x^2-16*x*z^3-6*x*z^2+2*x-11*z^3-4*z^2+z+2)*h2

theorem stamp2 : Stamp U2 (tR+1) (tR^2) := by
  refine ⟨(tR^2+1),(1),?_⟩
  change _ * red (toB (e2 T rO)) = _
  simpa only [e2,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_zero,
    t_reduce,r_reduce] using mod2 (ρ tR) rr rho_cubic r_zero two_zero

def e3 {F : Type} [CommRing F] (x z : F) := z^4*(9*x^2-8*x-4)+z^3*(4*x^2-5*x)+z^2*(x^2-3*x+2)+z*(2-x)+1
def f3 {F : Type} [CommRing F] (x z : F) := z^4*(48*x^2-39*x-26)+z^3*(-31*x^2+25*x+17)+z^2*(14*x^2-11*x-8)+z*(-4*x^2+3*x+2)+1

set_option maxHeartbeats 2500000 in
theorem check3 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^5 = -2*(x^2+3*x+2)^3) :
    e3 x z * f3 x z = 1 := by
  unfold e3 f3
  linear_combination (-11*x^4+15*x^3+48*x^2-41*x+z^3*(432*x^4-735*x^3-114*x^2+364*x+104)+z^2*(-87*x^4+77*x^3+168*x^2-106*x-68)+z*(50*x^4-139*x^3+90*x^2+23*x-20)-26)*hz + (x^7*(-864*z^3+174*z^2-100*z+22)+x^6*(-5442*z^3+1238*z^2-522*z+146)+x^5*(-11340*z^3+3130*z^2-656*z+258)+x^4*(-5006*z^3+2588*z^2+720*z-330)+x^3*(13234*z^3-2352*z^2+2046*z-1824)+x^2*(19798*z^3-6190*z^2+988*z-2640)+x*(-2*z^4+9988*z^3-4410*z^2-426*z-1696)+12*z^4+1659*z^3-1086*z^2-324*z-416)*hx

def U3 : Oˣ :=
  Units.mkOfMulEqOne (e3 T rO) (f3 T rO) (check3 T rO cubic_T rO_pow)

theorem mod3 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^4=0) (h2 : (2:F)=0) :
    (1)*e3 x z = 1+(x)*z+(x^2+x)*z^2+
      ((x^2+x)+(x)^3+(x)*(x^2+x))*z^3 := by
  unfold e3
  linear_combination (9*x^2-8*x-4)*hz+(-2*z^3)*hx+(2*x^2*z^3-5*x*z^3-2*x*z^2-x*z-z^3+z^2+z)*h2

theorem stamp3 : Stamp U3 (tR) (tR^2+tR) := by
  refine ⟨(1),(tR^2+tR),?_⟩
  change _ * red (toB (e3 T rO)) = _
  simpa only [e3,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_zero,
    t_reduce,r_reduce] using mod3 (ρ tR) rr rho_cubic r_zero two_zero

def e4 {F : Type} [CommRing F] (x z : F) := 2*x+z^4*(-9*x^2+8*x+4)+z^3*(-5*x^2+3*x+4)+z^2*(-2*x^2+x+2)+z*(x^2+2*x-3)+3
def f4 {F : Type} [CommRing F] (x z : F) := z^4*(-14*x^2+11*x+8)+z^3*(-2*x^2+x+2)+z^2*(2-x^2)+z*(-x^2-2*x+1)+1

set_option maxHeartbeats 2500000 in
theorem check4 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^5 = -2*(x^2+3*x+2)^3) :
    e4 x z * f4 x z = 1 := by
  unfold e4 f4
  linear_combination (4*x^4-14*x^3+22*x^2-7*x+z^3*(126*x^4-211*x^3-40*x^2+108*x+32)+z^2*(88*x^4-122*x^3-81*x^2+88*x+40)+z*(47*x^4-55*x^3-70*x^2+56*x+32)-8)*hz + (x^7*(-252*z^3-176*z^2-94*z-8)+x^6*(-1594*z^3-1164*z^2-642*z-36)+x^5*(-3348*z^3-2638*z^2-1518*z-36)+x^4*(-1538*z^3-1620*z^2-1004*z-6)+x^3*(3834*z^3+2618*z^2+1600*z-176)+x^2*(5858*z^3+4950*z^2+3298*z-478)+x*(5*z^4+3009*z^3+3005*z^2+2178*z-430)-30*z^4+506*z^3+635*z^2+512*z-130)*hx

def U4 : Oˣ :=
  Units.mkOfMulEqOne (e4 T rO) (f4 T rO) (check4 T rO cubic_T rO_pow)

theorem mod4 {F : Type} [CommRing F] (x z : F)
    (hx : x^3+x^2-2*x-1=0) (hz : z^4=0) (h2 : (2:F)=0) :
    (1)*e4 x z = 1+(x^2+1)*z+(x)*z^2+
      ((x^2+1)+(x^2+1)^3+(x^2+1)*(x))*z^3 := by
  unfold e4
  linear_combination (-9*x^2+8*x+4)*hz+(-x^3*z^3+x^2*z^3-6*x*z^3+6*z^3)*hx+(-13*x^2*z^3-x^2*z^2+4*x*z^3+x*z+x+4*z^3+z^2-2*z+1)*h2

theorem stamp4 : Stamp U4 (tR^2+1) (tR^2+1) := by
  refine ⟨(1),(tR),?_⟩
  change _ * red (toB (e4 T rO)) = _
  simpa only [e4,map_mul,map_add,map_sub,map_pow,map_neg,map_one,map_ofNat,map_zero,
    t_reduce,r_reduce] using mod4 (ρ tR) rr rho_cubic r_zero two_zero

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3.Dyadic
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3


theorem one_ne : (1:H) ≠ 0 := by
  intro h
  have he := (red_zero_iff 1).mp ((map_one red).trans h)
  change V 1 ≤ _ at he
  rw [map_one,← WithZero.exp_zero,WithZero.exp_le_exp] at he
  omega

theorem Stamp.congr {u : Oˣ} {a b c d : R} (hu : Stamp u a c)
    (ha : ρ a = ρ b) (hc : ρ c = ρ d) : Stamp u b d := by
  obtain ⟨x,y,h⟩ := hu
  exact ⟨x,y,by rw [h,ha,hc]⟩

def E0 := U0 * U1
def E1 := U1
def E2 := U4 * E0
def E3 := U0 * U2
def E4 := U1 * U3

theorem e0_stamp : Stamp E0 1 (tR^2+1) := by
  apply (stamp0.mul stamp1).congr <;> simp only [map_add,map_pow,map_one] <;>
    linear_combination (ρ tR)*two_zero

theorem e2_stamp : Stamp E2 (tR^2) 0 := by
  apply (stamp4.mul e0_stamp).congr <;> simp only [map_add,map_pow,map_one,map_zero]
  · linear_combination two_zero
  · linear_combination ((ρ tR)^2+1)*two_zero

theorem e3_stamp : Stamp E3 0 (tR+tR^2) := by
  apply (stamp0.mul stamp2).congr _ rfl
  rw [map_add,map_zero,← two_mul,two_zero,zero_mul]

theorem e4_stamp : Stamp E4 0 1 := by
  apply (stamp1.mul stamp3).congr
  · rw [map_add,map_zero,← two_mul,two_zero,zero_mul]
  · simp only [map_add,map_one]
    linear_combination (ρ (tR^2)+ρ tR)*two_zero

def bit {M : Type} [Zero M] (d : Bool) (x : M) := if d then x else 0
def takeU (d : Bool) (u : Oˣ) := if d then u else 1

theorem pick {u : Oˣ} {a c : R} (h : Stamp u a c) (j : Bool) :
    Stamp (takeU j u) (bit j a) (bit j c) := by
  cases j
  · exact Stamp.one
  · exact h

theorem independent (a b c : Bool)
    (h : ρ (bit a 1 + bit b tR + bit c (tR^2)) = 0) :
    a = false ∧ b = false ∧ c = false := by
  let x := ρ tR
  have hx : x^3+x^2-2*x-1=0 := rho_cubic
  cases a <;> cases b <;> cases c
  · exact ⟨rfl,rfl,rfl⟩
  all_goals
    simp only [bit,Bool.false_eq_true,ite_false,ite_true,map_add,map_one,map_pow,
      zero_add,add_zero] at h
    exfalso
    apply one_ne
  · linear_combination (x+1)*h+(-1)*hx+(-x)*two_zero
  · linear_combination (x^2+x)*h+(-1)*hx+(-x)*two_zero
  · linear_combination (x)*h+(-1)*hx+(-x)*two_zero
  · linear_combination (1)*h+(0)*hx+(0)*two_zero
  · linear_combination (x^2+x+1)*h+(-x)*hx+(-2*x^2-x)*two_zero
  · linear_combination (x^2)*h+(-1)*hx+(-x)*two_zero
  · linear_combination (x^2+1)*h+(-x)*hx+(-2*x^2-x)*two_zero

abbrev Idx := Bool × Bool × Bool × Bool × Bool

def tests (d : Idx) :=
  takeU d.1 E0 * takeU d.2.1 E1 * takeU d.2.2.1 E2 *
    takeU d.2.2.2.1 E3 * takeU d.2.2.2.2 E4

abbrev liftU (u : Oˣ) := algebraMap O L u.val

theorem tests_zero (d : Idx) (h : Pass (liftU (tests d))) :
    d = (false,false,false,false,false) := by
  obtain ⟨a,b,c,e,f⟩ := d
  obtain ⟨h1,h2⟩ := (((((pick e0_stamp a).mul (pick stamp1 b)).mul
    (pick e2_stamp c)).mul (pick e3_stamp e)).mul (pick e4_stamp f)).kill h
  have bz (i : Bool) : bit i (0:R) = 0 := by cases i <;> rfl
  rw [bz,bz,add_zero,add_zero] at h1
  obtain ⟨rfl,rfl,rfl⟩ := independent a b c h1
  have hb : ρ (bit f 1 + bit e tR + bit e (tR^2)) = 0 := by
    convert h2 using 2
    cases e <;> cases f <;> simp [bit]
    ring
  obtain ⟨rfl,rfl,_⟩ := independent f e e hb
  rfl

def diff (j k : Idx) : Idx :=
  (xor j.1 k.1,xor j.2.1 k.2.1,xor j.2.2.1 k.2.2.1,
    xor j.2.2.2.1 k.2.2.2.1,xor j.2.2.2.2 k.2.2.2.2)

theorem diff_eq (j k : Idx) :
    ∃ z : Oˣ, tests j * tests k = tests (diff j k) * z^2 := by
  have aux (u : Oˣ) (a b : Bool) :
      takeU a u * takeU b u = takeU (xor a b) u * (takeU (a && b) u)^2 := by
    cases a <;> cases b <;> simp [takeU,sq]
  refine ⟨tests (j.1 && k.1,j.2.1 && k.2.1,j.2.2.1 && k.2.2.1,
    j.2.2.2.1 && k.2.2.2.1,j.2.2.2.2 && k.2.2.2.2),?_⟩
  simp only [tests,diff]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (takeU _ _ * _ * _) (takeU _ E3),
    mul_mul_mul_comm (takeU _ _ * _) (takeU _ E2),mul_mul_mul_comm (takeU _ E0) (takeU _ E1),
    aux,aux,aux,aux,aux]
  simp only [mul_pow]
  ac_rfl

theorem tests_separate (j k : Idx) (h : Pass (liftU (tests j * tests k))) : j = k := by
  obtain ⟨z,hz⟩ := diff_eq j k
  rw [hz,liftU,Units.val_mul,Units.val_pow_eq_pow_val,map_mul,map_pow] at h
  have hn : liftU z ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O L)).mpr z.ne_zero
  have h' := h.mul (Pass.square (liftU z)).inv
  change Pass (liftU (tests (diff j k)) * liftU z ^ 2 * (liftU z ^ 2)⁻¹) at h'
  rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one] at h'
  have he := tests_zero _ h'
  simpa [diff,Prod.ext_iff] using he

end Fermat75.C3.Dyadic
end

noncomputable section
namespace Fermat75.C3
open NumberField IsDedekindDomain Descent DotFaltMumford
open scoped nonZeroDivisors

local instance : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f
local instance : Fact (Irreducible c3) := ⟨c3_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis c3_irreducible.ne_zero).finite
local instance : NumberField L := DotFaltMumford.supportRootNumberField c3

open Fermat75.C3.Dyadic Polynomial

def correction (u : Oˣ) := Units.map (NumberField.RingOfIntegers.norm K) u

def twist (u : Oˣ) := u * Units.map (algebraMap (𝓞 K) O : 𝓞 K →* O) (correction u)

theorem twist_norm (u : Oˣ) : unitNorm K L (↑(twist u)) = 1 := by
  have h : Units.map (NumberField.RingOfIntegers.norm K) (twist u) = correction u * correction u ^ 5 := by
    rw [twist,map_mul]
    apply congrArg (correction u * ·)
    apply Units.ext
    change NumberField.RingOfIntegers.norm K (algebraMap (𝓞 K) (𝓞 L) (correction u).val) = _
    rw [NumberField.RingOfIntegers.norm_algebraMap,relative_degree,Units.val_pow_eq_pow_val]
  apply (trivial_iff (Units.map (NumberField.RingOfIntegers.norm K) (twist u))).mpr
  exact ⟨correction u ^ 3,by rw [h,← pow_mul,pow_succ' (correction u) 5]⟩

theorem twist_global (u : Oˣ) :
    normSC K L (↑(incl L (twist u))) = 1 ∧ push (principal L) (↑(incl L (twist u))) = 1 := by
  constructor
  · change normSC K L (fromUnit L (↑(twist u))) = 1
    rw [← norm_of_unit,twist_norm,map_one]
  · rw [push_mk]
    have h : principal L (incl L (twist u)) = 1 := by
      apply Units.ext
      change FractionalIdeal.spanSingleton O⁰ (algebraMap O L (twist u).val) = 1
      rw [← FractionalIdeal.coeIdeal_span_singleton,
        Ideal.span_singleton_eq_top.mpr (twist u).isUnit,FractionalIdeal.coeIdeal_top]
    rw [h]
    rfl

theorem twist_scalar (u : Oˣ) :
    (incl L (twist u)).val = liftU u * i (algebraMap (𝓞 K) K (correction u).val) := by
  change algebraMap O L (u.val * algebraMap (𝓞 K) O (correction u).val) =
    _ * algebraMap K L (algebraMap (𝓞 K) K _)
  rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]

def adjustTest (j : Idx) : Global K L := ⟨_,twist_global (tests j)⟩

theorem pass_of_equal {x y : Lˣ} (h : (↑x : SC Lˣ) = ↑y) : Pass (x.val*y.val) := by
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp h
  have he : x*y = (x*z)^2 := by
    rw [mul_pow,show z^2 = x⁻¹*y from hz,sq,mul_assoc,mul_inv_cancel_left]
  change Pass (x*y).val
  rw [he,Units.val_pow_eq_pow_val]
  exact Pass.square _

theorem pass_remove {x y : L} (hy : y ≠ 0) (h : Pass (x*y)) : Pass y → Pass x := by
  intro hp
  have ht := h.mul hp.inv
  rwa [mul_assoc,mul_inv_cancel₀ hy,mul_one] at ht

theorem pass_twists {j k : Idx} (h : Pass ((incl L (twist (tests j))).val *
    (incl L (twist (tests k))).val)) : j = k := by
  have hn (u : Oˣ) : i (algebraMap (𝓞 K) K (correction u).val) ≠ 0 :=
    (map_ne_zero_iff i i.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr (correction u).ne_zero)
  rw [twist_scalar,twist_scalar,mul_mul_mul_comm] at h
  apply tests_separate
  rw [liftU,Units.val_mul,map_mul]
  exact pass_remove (mul_ne_zero (hn _) (hn _)) h ((Pass.scalar _).mul (Pass.scalar _))

abbrev Args := {u : K[X] // Represents c3 u}
def image := Set.range (fun u : Args => entry u.prop)

def prodG (x y : Global K L) : Global K L :=
  ⟨x.val*y.val,by rw [map_mul,x.prop.1,y.prop.1,mul_one],
    by rw [map_mul,x.prop.2,y.prop.2,mul_one]⟩

theorem distinct {u v : K[X]} (hu : Represents c3 u) (hv : Represents c3 v)
    {j k : Idx} (h : prodG (entry hu) (adjustTest j) = prodG (entry hv) (adjustTest k)) :
    j = k := by
  have he : (↑(rep hu) : SC Lˣ)* ↑(incl L (twist (tests j))) =
      ↑(rep hv)* ↑(incl L (twist (tests k))) := congrArg Subtype.val h
  rw [← QuotientGroup.mk_mul,← QuotientGroup.mk_mul] at he
  have hp := pass_of_equal he
  rw [Units.val_mul,Units.val_mul,mul_mul_mul_comm,mul_comm] at hp
  exact pass_twists (pass_remove (mul_ne_zero (rep hu).ne_zero (rep hv).ne_zero)
    hp ((local_pass (local_value hu)).mul (local_pass (local_value hv))))

theorem injection :
    Function.Injective (fun x : image × Idx => prodG x.1.val (adjustTest x.2)) := by
  rintro ⟨⟨_,⟨u,rfl⟩⟩,j⟩ ⟨⟨_,⟨v,rfl⟩⟩,k⟩ h
  have hj : j = k := distinct u.prop v.prop h
  subst k
  have he : (entry u.prop).val*(adjustTest j).val =
      (entry v.prop).val*(adjustTest j).val := congrArg Subtype.val h
  exact Prod.ext (Subtype.ext (Subtype.ext (mul_right_cancel he))) rfl

/-- All local and unit conditions leave at most two candidates per
element of the two-torsion of the ideal class group. -/
theorem image_bound : Nat.card image ≤ 2 * Nat.card (ClTwo L) := by
  let _ := finite_global
  have h := (Nat.card_le_card_of_injective _ injection).trans global_bound
  rw [Nat.card_prod,show Nat.card Idx = 32 by simp [Idx]] at h
  omega

theorem two_of_card (hc : Nat.card (ClTwo L) = 1) : TwoClasses c3 := by
  let _ := finite_global
  have hb := image_bound
  rw [hc,mul_one] at hb
  change image.ncard ≤ 2 at hb
  have h1 : Represents c3 1 := ⟨monic_one,by simp,isCoprime_one_left,0,one_dvd _⟩
  intro u v hu hv
  have hh : ({entry hu,entry hv,entry h1} : Set (Global K L)) ⊆ image := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨⟨_,hu⟩,rfl⟩
    · exact ⟨⟨_,hv⟩,rfl⟩
    · exact ⟨⟨_,h1⟩,rfl⟩
  by_cases h : entry hu = entry h1
  · exact Or.inl (same_of_equal hu h1 h)
  by_cases h' : entry hv = entry h1
  · exact Or.inr (Or.inl (same_of_equal hv h1 h'))
  right;right
  apply same_of_equal hu hv
  by_contra he
  have H := (Set.ncard_le_ncard hh (Set.toFinite _)).trans hb
  rw [Set.ncard_insert_of_notMem (by simp [he,h]),Set.ncard_insert_of_notMem (by simp [h']),
    Set.ncard_singleton] at H
  omega

end Fermat75.C3
end
