import Conjectures.Goldbach.Anon16Fermat5p41.Part10DHigherPack
import Conjectures.Goldbach.Anon16Fermat5p41.Part10Tools
import Conjectures.Goldbach.Anon16Fermat5p41.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p41.Part7DLow

noncomputable section
namespace Fermat541.D41.HigherD
open NumberField Ideal Fermat541.Certificate Polynomial
open Fermat541.CPack (val pol cast_val eval_pol deg_pol monic_pol)
open scoped nonZeroDivisors

private theorem hrad : lambda^41 = (rad:𝓞 K) := by
  simpa only [rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using lambda_pow

/- Adapt the power basis argument in Part7Norm to generators of any
   positive degree below 41, omitting trailing zero coefficients. -/
private theorem norm_short
    (e f : List ℤ) (c d : ℤ) (he : 0 < e.length) (he' : e.length < 41) (hc : c ≠ 0) (hf : f.length=40)
    (h : val (val lambda c e) 1 (d::f) = 0) :
    Algebra.norm ℤ (val lambda c e) = -d := by
  let z : K := (val lambda c e:𝓞 K)
  have hz : Algebra.adjoin ℚ ({z} : Set K) = ⊤ := by
    have hs := Subalgebra.isSimpleOrder_of_finrank_prime ℚ K (by rw [field_degree];decide)
    rcases hs.eq_bot_or_eq_top (Algebra.adjoin ℚ ({z} : Set K)) with h0|h0
    · have hm : z ∈ (⊥ : Subalgebra ℚ K) := h0 ▸ Algebra.subset_adjoin (Set.mem_singleton z)
      obtain ⟨q,hq⟩ := Algebra.mem_bot.mp hm
      let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ beta) beta_generates
      have hg : pb.gen = (lambda : K) := PowerBasis.ofAdjoinEqTop'_gen _ _
      have hpb := pb.finrank.symm.trans field_degree
      have ha : minpoly ℚ pb.gen ∣ pol c e - C q := by
        apply minpoly.dvd
        rw [map_sub,aeval_C,hg,eval_pol,←cast_val,hq,sub_self]
      have hdeg : (pol c e - C q).natDegree = e.length := by rw [natDegree_sub_C,deg_pol c hc]
      have hn := natDegree_le_of_dvd ha (by intro h1; simp [h1] at hdeg; omega)
      rw [pb.natDegree_minpoly,hpb,hdeg] at hn
      omega
    · exact h0
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ z) hz
  have pg : px.gen = z := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans field_degree
  have hh : minpoly ℚ px.gen = pol 1 (d::f) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen) (monic_pol _)
    · apply minpoly.dvd
      rw [pg,eval_pol,←cast_val,h]
      simp
    · rw [px.natDegree_minpoly,pd,deg_pol 1 (by decide),List.length_cons,hf]
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ z = _
  rw [←pg,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hh,pd,coeff_zero_eq_eval_zero,pol]
  norm_num

/- Each row represents H = 5^23 A in the power basis. Its coefficients
   come from the integral basis by clearing denominators. The second
   list is a monic polynomial for A, scaled before evaluation at H. -/
structure Row where
  c : ℤ
  e : List ℤ
  d : ℤ
  a : List ℤ

def coeff (i : ℕ) (c : ℤ) : ℤ := c * 5^(23 - 23*i/41)

def scale (i : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::l => coeff i a :: scale (i+1) l

def stretch : List ℤ → List ℤ
  | [] => []
  | a::l => (a * (5^23)^(l.length+1)) :: stretch l

def Row.top (t : Row) := coeff t.e.length t.c
def Row.low (t : Row) := scale 0 t.e
def Row.value (t : Row) := val lambda t.top t.low
def Row.constant (t : Row) : ℤ := t.d * (5^23)^41

private theorem scale_dvd (c : ℤ) (l : List ℤ) (i : ℕ) :
    (5:𝓞 K)^23 ∣ lambda^i * val lambda (coeff (i+l.length) c) (scale i l) := by
  have hh (i : ℕ) (a : ℤ) : (5:𝓞 K)^23 ∣ lambda^i * (coeff i a : 𝓞 K) := by
    rw [coeff,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_comm, mul_assoc]
    exact dvd_mul_of_dvd_right (scale_term i _ (by omega)) _
  induction l generalizing i with
  | nil => exact hh i c
  | cons a l ih =>
    rw [scale,val,mul_add,←mul_assoc,←pow_succ,List.length_cons,
      show i+(l.length+1)=i+1+l.length by omega]
    exact dvd_add (hh i a) (ih (i+1))

def Row.ok (n : ℕ) (t : Row) : Bool :=
  0 < t.low.length && t.low.length < 41 && t.top != 0 && (stretch t.a).length == 40 &&
    t.d.natAbs == n && test (test base t.top t.low) 1 (t.constant :: stretch t.a) == 0 &&
    size (rad * size 1 t.top t.low) 1 (t.constant :: stretch t.a) ≤ limit

private theorem norm_row {n : ℕ} {t : Row} (ht : t.ok n = true) :
    ∃ a : 𝓞 K, t.value = 5^23*a ∧ (Algebra.norm ℤ a).natAbs = n := by
  simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨he,hu⟩,hc⟩,hf⟩,hn⟩,hz⟩,hl⟩ := ht
  have hd : (5:𝓞 K)^23 ∣ t.value := by
    simpa only [zero_add,pow_zero,one_mul,Row.value,Row.top,Row.low] using scale_dvd t.c t.e 0
  obtain ⟨a,ha⟩ := hd
  refine ⟨a,ha,?_⟩
  have hv : Algebra.norm ℤ t.value = -t.constant :=
    norm_short t.low (stretch t.a) t.top t.constant he hu hc hf
      (cert hrad t.top t.low (t.constant :: stretch t.a) hu hz hl)
  have h5 : Algebra.norm ℤ (5:𝓞 K) = 5^41 := by
    simpa only [Nat.cast_ofNat,RingOfIntegers.rank,field_degree] using
      (Algebra.norm_natCast ℤ (S:=𝓞 K) 5)
  rw [ha,map_mul,map_pow,h5,Row.constant,←pow_mul,←pow_mul,
      show 41*23=23*41 by decide,mul_comm t.d,←mul_neg] at hv
  rw [mul_left_cancel₀ (by positivity : (5:ℤ)^(23*41) ≠ 0) hv,Int.natAbs_neg,hn]

def productAt (r : ℕ) : List Row → 𝓞 K
  | [] => lambda - r
  | t :: ts => t.value * productAt r ts

def code (r : ℕ) : List Row → ℤ
  | [] => (base : ℤ) - r
  | t :: ts => (test base t.top t.low * code r ts) % (modulus : ℤ)

def bound (r : ℕ) : List Row → ℕ
  | [] => 1 + r
  | t :: ts => rad * size 1 t.top t.low * bound r ts

private theorem enc_product (r n : ℕ) (ts : List Row) (ha : ts.all (Row.ok n) = true) :
    Enc lambda (productAt r ts) (code r ts : Z) (bound r ts) := by
  induction ts with
  | nil =>
    rw [productAt,code,bound,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    have hb : Enc lambda lambda (base:Z) 1 := by
      simpa using Enc.atom (b:=lambda) 1 1 (by decide)
    exact hb.sub (Enc.num lambda r)
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    have hl : t.low.length < 41 := by
      simp only [Row.ok,Bool.and_eq_true,decide_eq_true_eq] at ha
      exact ha.1.1.1.1.1.1.2
    rw [productAt,code,bound,ZMod.intCast_mod,Int.cast_mul]
    exact (encInput lambda t.top t.low hl).mul hrad (ih ha.2)

/- In the power basis the product of the scaled generators with
   lambda - r has all coefficients divisible by p. The quotient has
   leading coefficient z in degree 40 and lower coefficients q. -/
def covers (p r : ℕ) (ts : List Row) (z : ℤ) (q : List ℤ) : Bool :=
  q.length < 41 && (code r ts - (p : ℤ) * test base z q) % (modulus : ℤ) == 0 &&
    bound r ts + rad * p * size 1 z q ≤ limit

private theorem product_eq {p r n : ℕ} {ts : List Row} {z : ℤ} {q : List ℤ}
    (ha : ts.all (Row.ok n) = true) (hc : covers p r ts z q = true) :
    productAt r ts = p * val lambda z q := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have hz := congrArg (fun a : ℤ => (a : Z)) hc.1.2
  rw [ZMod.intCast_mod,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_zero] at hz
  have h := (enc_product r n ts ha).sub ((Enc.num lambda p).mul hrad
    (encInput lambda z q hc.1.1))
  rw [hz] at h
  exact sub_eq_zero.mp (h.sound hc.2)

def Certified (p f : ℕ) : Prop :=
  ∃ (r : ℕ) (ts : List Row) (z : ℤ) (q : List ℤ),
    (1 < p^f && ts.all (Row.ok (p^f)) && covers p r ts z q) = true

/- In a nonlinear residue field the residual linear factor cannot
   vanish. Since the candidate ideal avoids 5, clearing denominators
   preserves membership in the ideal. -/
theorem apply_cert (P : (Ideal (𝓞 K))⁰) (hc : Candidate 23 P)
    {p f : ℕ} (hn : absNorm (P : Ideal (𝓞 K)) = p^f)
    (ht : Certified p f) (hh : highNorm (p^f)) : Relation P := by
  obtain ⟨r,ts,z,q,h⟩ := ht
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hp,ha⟩,he⟩ := h
  have hP := Ideal.isPrime_of_prime hc.1
  have hm := Ideal.absNorm_mem (P : Ideal (𝓞 K))
  rw [hn,Nat.cast_pow] at hm
  have hm' : productAt r ts ∈ (P : Ideal (𝓞 K)) := by
    rw [product_eq ha he]
    exact Ideal.mul_mem_right _ _ (hP.mem_of_pow_mem f hm)
  have hx := high_not_linear field_degree (b:=lambda)
    (by simpa only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using lambda_pow)
    hc (by rwa [hn]) r
  clear he
  induction ts with
  | nil => exact (hx hm').elim
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true] at ha
    rw [productAt] at hm'
    rcases hP.mem_or_mem hm' with hmem|hmem
    · obtain ⟨a,ha',hv⟩ := norm_row ha.1
      rw [ha'] at hmem
      have ham : a ∈ (P:Ideal (𝓞 K)) := (hP.mem_or_mem hmem).resolve_left (by
        intro h5
        apply hc.2.2.1
        rw [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_ofNat]
        exact Ideal.mul_mem_left _ _ h5)
      exact relation_of_small ham (by rw [hv]; omega)
        (by rw [hv,hn]; exact lt_self_pow₀ hp (by decide))
    · exact ih ha.2 hmem

end Fermat541.D41.HigherD
end
