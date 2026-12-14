import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part048
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part011
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part045
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part013

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Real

 

theorem exists_log_truncation {M z : ℝ} (hM : 0≤M) (hz : 1<z) (hz' : z≤9/8) :
    ∃ K : ℕ, 0<K ∧ M*(z/(5/4))^K/(1-z/(5/4))≤(1/2:ℝ) ∧
      z^K ≤ exp (2*(z-1)) * (20*(1+M))^(10*(z-1)) := by
  let X : ℝ := 20*(1+M)
  have hX : 1≤X := by dsimp [X]; linarith
  have hXpos : 0<X := by linarith
  have hlog : 0≤10*log X := mul_nonneg (by norm_num) (log_nonneg hX)
  let K := ⌈10*log X⌉₊+1
  have hK : 0<K := by simp [K]
  have hklo : 10*log X≤(K:ℝ) := calc
    _ ≤ (⌈10*log X⌉₊:ℝ) := Nat.le_ceil _
    _ ≤ _ := by simp [K]
  have hkhi : (K:ℝ)≤10*log X+2 := by
    have h := Nat.ceil_lt_add_one hlog
    push_cast [K]
    linarith
  have hq : 0≤z/(5/4) := by linarith
  have hq' : z/(5/4)≤9/10 := by linarith
  have hqexp : z/(5/4) ≤ exp (-1/10) :=
    hq'.trans (by linarith [Real.add_one_le_exp (-1/10)])
  have hep : (z/(5/4))^K ≤ X⁻¹ := calc
    _ ≤ (exp (-1/10))^K := pow_le_pow_left₀ hq hqexp _
    _ = exp (-(K:ℝ)/10) := by rw [←Real.exp_nat_mul]; congr 1; ring
    _ ≤ exp (-(log X)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_neg,Real.exp_log hXpos]
  refine ⟨K,hK,?_,?_⟩
  · have hden : (1/10:ℝ)≤1-z/(5/4) := by linarith
    apply (div_le_iff₀ (by linarith)).mpr
    calc
      _ ≤ M*X⁻¹ := mul_le_mul_of_nonneg_left hep hM
      _ ≤ 1/20 := by
        rw [←div_eq_mul_inv]
        apply (div_le_iff₀ hXpos).mpr
        dsimp [X]
        linarith
      _ ≤ _ := by linarith
  · have hze : z≤exp (z-1) := by linarith [Real.add_one_le_exp (z-1)]
    calc
      _ ≤ (exp (z-1))^K := pow_le_pow_left₀ (by linarith) hze _
      _ = exp ((K:ℝ)*(z-1)) := by rw [←Real.exp_nat_mul]
      _ ≤ exp ((10*log X+2)*(z-1)) := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hkhi (by linarith))
      _ = _ := by
        rw [Real.rpow_def_of_pos (by linarith),←Real.exp_add]
        congr 1
        dsimp [X]
        ring

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open Complex
open scoped ComplexOrder

 


theorem positive_dirichlet_residue_bound
    {a : ℕ→ℂ} {H : ℂ→ℂ} {M z : ℝ}
    (ha : ∀ n,0≤a n) (ha1 : a 1=1)
    (hs : ∀ s : ℂ,1<s.re → LSeriesSummable a s)
    (hH : DifferentiableOn ℂ H {s : ℂ | (1/2:ℝ)<s.re})
    (hEq : ∀ s : ℂ,1<s.re → H s=(s-1)*LSeries a s)
    (hz : 1<z) (hz' : z≤9/8) (hM : 0≤M)
    (hB : ∀ w∈Metric.sphere (0:ℂ) (5/4), ‖H (2-w)-H 1‖≤M/4)
    (hneg : (H (2-(z:ℂ))/(1-(z:ℂ))).re≤0) :
    (z-1)/(2 * (Real.exp (2*(z-1)) * (20*(1+M))^(10*(z-1))))≤(H 1).re := by
  obtain ⟨K,hK,htail,hpow⟩ := exists_log_truncation hM hz hz'
  refine le_trans ?_ (residue_lower_positive_dirichlet ha ha1 hs hH hEq hz hz' hM hB hneg hK htail)
  apply div_le_div_of_nonneg_left (by linarith) (mul_pos (by norm_num) (pow_pos (by linarith) _))
  linarith

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiIdealCodeMul
open scoped NumberField
open Ideal IsDedekindDomain DedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

def idealMul (I J : NonzeroIdeal K) : NonzeroIdeal K :=
  ⟨I.1*J.1,mul_ne_zero I.2 J.2⟩

theorem primeFactors_mul (I J : NonzeroIdeal K) :
    idealPrimeFactors K (idealMul K I J)=idealPrimeFactors K I+idealPrimeFactors K J := by
  have he : idealMul K I J=idealOfPrimeFactors K (idealPrimeFactors K I+idealPrimeFactors K J) := by
    apply Subtype.ext
    change I.1*J.1=(idealOfPrimeFactors K (idealPrimeFactors K I+idealPrimeFactors K J):Ideal (𝓞 K))
    rw [idealOfPrimeFactors_coe,Multiset.map_add,Multiset.prod_add,←idealOfPrimeFactors_coe,
      ←idealOfPrimeFactors_coe,idealOfPrimeFactors_idealPrimeFactors,idealOfPrimeFactors_idealPrimeFactors]
  rw [he,idealPrimeFactors_idealOfPrimeFactors]

 


theorem code_mul (I J : NonzeroIdeal K) :
    idealPrimeCode K (idealMul K I J)=idealPrimeCode K I*idealPrimeCode K J := by
  rw [idealPrimeCode,primeFactors_mul,Multiset.map_add,Multiset.prod_add]
  rfl

theorem code_ne_zero (I : NonzeroIdeal K) : idealPrimeCode K I≠0 := by
  unfold idealPrimeCode
  exact Multiset.prod_ne_zero (fun h ↦ (prime_mem_idealPrimeCode_factors K I 0 h).ne_zero rfl)

end GoldbachDot.HinzMitsuiIdealCodeMul

end

section
namespace GoldbachDot.HinzMitsuiQuadraticCodePositivity
open ArithmeticFunction
open scoped Classical BigOperators ComplexOrder

def asArithmetic (a : ℕ →*₀ ℂ) : ArithmeticFunction ℂ := ⟨a,a.map_zero⟩

theorem asArithmetic_mul (a : ℕ →*₀ ℂ) : (asArithmetic a).IsMultiplicative :=
  ⟨a.map_one,fun {_ _} _ ↦ a.map_mul _ _⟩

private theorem code_prime_pow_formula (a b : ℕ →*₀ ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (asArithmetic a * asArithmetic b) (p^k) =
      ∑ i∈Finset.range (k+1), (a p)^(k-i)*(b p)^i := by
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y ↦ asArithmetic a x * asArithmetic b y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i≤k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : p^k/p^i=p^(k-i) := by
    rw [show p^k=p^i*p^(k-i) by rw [←pow_add,Nat.add_sub_of_le hil]]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  change a (p^k/p^i)*b (p^i)=_
  rw [he,map_pow,map_pow]

private theorem geom_nonneg_even (z : ℂ) (hz : z=0 ∨ z=1 ∨ z= -1) (k : ℕ) :
    (0≤∑ i∈Finset.range (k+1), z^i) ∧ (Even k → 1≤∑ i∈Finset.range (k+1),z^i) := by
  rcases hz with rfl | rfl | rfl
  · have h (j : ℕ) : (∑ i∈Finset.range (j+1),(0:ℂ)^i)=1 := by
      induction j with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ,ih,zero_pow (Nat.succ_ne_zero j),add_zero]
    rw [h]
    exact ⟨zero_le_one,fun _ ↦ le_rfl⟩
  · simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact ⟨Nat.cast_nonneg _,fun _ ↦ by exact_mod_cast Nat.succ_pos k⟩
  · rw [neg_one_geom_sum]
    constructor
    · split_ifs <;> first | exact le_rfl | exact zero_le_one
    · intro h
      have h' : ¬Even (k+1) := by
        intro g; obtain ⟨x,hx⟩ := h; obtain ⟨y,hy⟩ := g; omega
      simp [h']

theorem coded_convolution_nonneg (a b : ℕ →*₀ ℂ)
    (hyp : ∀ p : ℕ, p.Prime → (a p=0 ∧ b p=0) ∨
      (a p=1 ∧ (b p=0 ∨ b p=1 ∨ b p= -1))) (n : ℕ) :
    0≤(asArithmetic a * asArithmetic b) n := by
  by_cases hn : n=0
  · simp [hn]
  rw [((asArithmetic_mul a).mul (asArithmetic_mul b)).multiplicative_factorization _ hn,
    Finsupp.prod,Nat.support_factorization]
  apply Finset.prod_nonneg
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  rw [code_prime_pow_formula a b hpr]
  rcases hyp p hpr with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _))
  · simpa only [ha,one_pow,one_mul] using (geom_nonneg_even _ hb _).1

 

theorem coded_convolution_square (a b : ℕ →*₀ ℂ)
    (hyp : ∀ p : ℕ, p.Prime → (a p=0 ∧ b p=0) ∨
      (a p=1 ∧ (b p=0 ∨ b p=1 ∨ b p= -1))) (n : ℕ) (ha : a n=1) :
    1≤(asArithmetic a * asArithmetic b) (n^2) := by
  have hn : n≠0 := by rintro rfl; simp at ha
  rw [((asArithmetic_mul a).mul (asArithmetic_mul b)).multiplicative_factorization _ (pow_ne_zero _ hn),
    Finsupp.prod,Nat.support_factorization,Nat.primeFactors_pow _ (by decide : (2:ℕ)≠0)]
  apply Finset.one_le_prod₀
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpn : p∣n := Nat.dvd_of_mem_primeFactors hp
  have ha₀ : a p≠0 := by
    intro h
    obtain ⟨u,hu⟩ := hpn
    rw [hu,map_mul,h,zero_mul] at ha
    exact zero_ne_one ha
  obtain ⟨hpa,hpb⟩ := (hyp p hpr).resolve_left (fun h ↦ ha₀ h.1)
  rw [code_prime_pow_formula a b hpr]
  simp only [hpa,one_pow,one_mul]
  apply (geom_nonneg_even _ hpb _).2
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  exact ⟨n.factorization p,by omega⟩

end GoldbachDot.HinzMitsuiQuadraticCodePositivity

end

section
namespace GoldbachDot.HinzMitsuiActualQuadraticCoding
open scoped NumberField Classical ComplexOrder
open Set Ideal IsDedekindDomain DedekindZetaZeroFree.Odlyzko DedekindZetaZeroFree.AbelianQuotient
open HinzMitsuiIdealCodeMul HinzMitsuiQuadraticCodePositivity HinzGoldenEuler HinzVaughan
  HinzMitsuiAngle HinzMitsuiShifted HinzMitsuiFiniteEuler HinzMitsuiRealLocalPositivity
noncomputable section

variable (L : Type*) [Field L] [NumberField L]

set_option maxHeartbeats 800000 in
noncomputable def principalWeight : Ideal (𝓞 L) →*₀ ℂ where
  toFun J := if J=0 then 0 else 1
  map_zero' := if_pos rfl
  map_one' := if_neg one_ne_zero
  map_mul' I J := by
    by_cases hI : I=0
    · simp [hI]
    by_cases hJ : J=0
    · simp [hJ]
    rw [ite_eq_right (mul_ne_zero hI hJ),ite_eq_right hI,ite_eq_right hJ,one_mul]

set_option maxHeartbeats 800000 in
noncomputable def encodedWeight (g : Ideal (𝓞 L) →*₀ ℂ) : ℕ →*₀ ℂ :=
  Classical.choose (multiplicativeIdealEncoding L g)

set_option maxHeartbeats 800000 in
theorem encodedWeight_code (g : Ideal (𝓞 L) →*₀ ℂ) (I : NonzeroIdeal L) :
    encodedWeight L g (idealPrimeCode L I)=g I.1 := by
  unfold encodedWeight
  rw [(Classical.choose_spec (multiplicativeIdealEncoding L g)).1,
    extendByZero_apply _ (idealPrimeCode_injective L)]

set_option maxHeartbeats 800000 in
theorem encodedWeight_outside (g : Ideal (𝓞 L) →*₀ ℂ) {n : ℕ}
    (hn : n∉range (idealPrimeCode L)) : encodedWeight L g n=0 := by
  unfold encodedWeight
  rw [(Classical.choose_spec (multiplicativeIdealEncoding L g)).1,
    extendByZero_eq_zero_of_not_mem_range _ _ hn]

set_option maxHeartbeats 800000 in
theorem encodedWeight_prime (g : Ideal (𝓞 L) →*₀ ℂ) (p : Nat.Primes) :
    encodedWeight L g p = (primeIdealAtCode L (p:ℕ)).elim 0 (fun P ↦ g P.asIdeal) :=
  (Classical.choose_spec (multiplicativeIdealEncoding L g)).2 p

set_option maxHeartbeats 800000 in
noncomputable def codeConvolution (g : Ideal (𝓞 L) →*₀ ℂ) : ArithmeticFunction ℂ :=
  asArithmetic (encodedWeight L (principalWeight L))*asArithmetic (encodedWeight L g)

set_option maxHeartbeats 800000 in
theorem encoded_pair_prime (g : Ideal (𝓞 L) →*₀ ℂ)
    (hg : ∀ I : Ideal (𝓞 L), g I=0 ∨ g I=1 ∨ g I= -1)
    (p : ℕ) (hp : p.Prime) :
    (encodedWeight L (principalWeight L) p=0 ∧ encodedWeight L g p=0) ∨
      (encodedWeight L (principalWeight L) p=1 ∧
        (encodedWeight L g p=0 ∨ encodedWeight L g p=1 ∨ encodedWeight L g p= -1)) := by
  let P : Nat.Primes := ⟨p,hp⟩
  change ((encodedWeight L (principalWeight L) P=0 ∧ encodedWeight L g P=0) ∨ _)
  have h₁ := encodedWeight_prime L (principalWeight L) P
  have h₂ := encodedWeight_prime L g P
  rw [h₁,h₂]
  cases hh : primeIdealAtCode L p with
  | none => exact Or.inl ⟨rfl,rfl⟩
  | some J => exact Or.inr ⟨if_neg J.ne_bot,hg J.asIdeal⟩

set_option maxHeartbeats 800000 in
theorem codeConvolution_nonneg (g : Ideal (𝓞 L) →*₀ ℂ)
    (hg : ∀ I : Ideal (𝓞 L), g I=0 ∨ g I=1 ∨ g I= -1) (n : ℕ) :
    0≤codeConvolution L g n :=
  coded_convolution_nonneg _ _ (encoded_pair_prime L g hg) n

set_option maxHeartbeats 800000 in
theorem codeConvolution_square (g : Ideal (𝓞 L) →*₀ ℂ)
    (hg : ∀ I : Ideal (𝓞 L), g I=0 ∨ g I=1 ∨ g I= -1) (I : NonzeroIdeal L) :
    1≤codeConvolution L g (idealPrimeCode L (idealMul L I I)) := by
  rw [code_mul,←pow_two]
  exact coded_convolution_square _ _ (encoded_pair_prime L g hg) _
    ((encodedWeight_code L (principalWeight L) I).trans (if_neg I.2))

set_option maxHeartbeats 800000 in
local instance : Fact (¬IsSquare (QuadraticAlgebra.discr (1:ℚ) 1)) :=
  ⟨fun h => HinzBridge.discr_not_square (Rat.isSquare_intCast_iff.mp (by convert h using 1; norm_num
    [QuadraticAlgebra.discr_def]))⟩
set_option maxHeartbeats 800000 in
local instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

set_option maxHeartbeats 800000 in
noncomputable def goldenTwistWeight {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1) :
    Ideal (𝓞 K) →*₀ ℂ where
  toFun I := twistedIdeal ht hn hr ψ 0 (toGoldenIdeals I)
  map_zero' := by
    change twistedIdeal ht hn hr ψ 0 ((⊥ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom) = 0
    rw [Ideal.map_bot]
    simp [twistedIdeal]
  map_one' := by
    rw [Ideal.one_eq_top]
    change twistedIdeal ht hn hr ψ 0 ((⊤ : Ideal (𝓞 K)).map ringTransport.symm.toRingHom)=1
    rw [Ideal.map_top]
    exact twistedIdeal_one ht hn hr ψ (by simp [hp,wave])
  map_mul' I J := by
    change twistedIdeal ht hn hr ψ 0 ((I*J).map ringTransport.symm.toRingHom)=_
    rw [Ideal.map_mul,twistedIdeal_mul ht hn hr ψ (by simp [hp,wave])]
    rfl

set_option maxHeartbeats 800000 in
theorem goldenTwistWeight_cases {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ) (hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1)
    (hψ : ψ^2=1) (I : Ideal (𝓞 K)) :
    (goldenTwistWeight ht hn hr ψ hp) I=0 ∨
    (goldenTwistWeight ht hn hr ψ hp) I=1 ∨ (goldenTwistWeight ht hn hr ψ hp) I= -1 :=
  quadratic_ideal_value ht hn hr ψ hψ (toGoldenIdeals I)

end
end GoldbachDot.HinzMitsuiActualQuadraticCoding

end
