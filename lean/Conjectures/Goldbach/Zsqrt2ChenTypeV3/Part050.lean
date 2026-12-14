import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part049
import Mathlib.NumberTheory.LSeries.Convolution

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open ArithmeticFunction HinzMitsuiQuadraticCodePositivity HinzMitsuiActualQuadraticCoding
open scoped Classical BigOperators ComplexOrder NumberField

set_option maxHeartbeats 1400000 in
private theorem arith_prime_pow (A B : ArithmeticFunction ℂ) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : (A*B) (p^k) = ∑ i∈Finset.range (k+1), A (p^(k-i))*B (p^i) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal' (fun x y ↦ A x*B y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i≤k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have he : p^k/p^i=p^(k-i) := by
    rw [show p^k=p^i*p^(k-i) by rw [←pow_add,Nat.add_sub_of_le hil]]
    exact Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  rw [he]

set_option maxHeartbeats 1400000 in
private theorem pair_prime_pow (A B : ℕ →*₀ ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (asArithmetic A * asArithmetic B) (p^k) =
      ∑ i∈Finset.range (k+1), (A p)^(k-i)*(B p)^i := by
  rw [arith_prime_pow _ _ hp]
  exact Finset.sum_congr rfl (fun i _=>by change A (p^(k-i))*B (p^i)=_; rw [map_pow,map_pow])

set_option maxHeartbeats 1400000 in
private theorem zero_geom (n : ℕ) : (∑ j∈Finset.range (n+1),(0:ℂ)^j)=1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,zero_pow (Nat.succ_ne_zero n),add_zero]

set_option maxHeartbeats 1400000 in
private theorem geom_nonneg_local (z : ℂ) (hz : z=0 ∨ z=1 ∨ z= -1) (k : ℕ) :
    0≤∑ i∈Finset.range (k+1), z^i := by
  rcases hz with rfl | rfl | rfl
  · rw [zero_geom]; exact zero_le_one
  · simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    exact Nat.cast_nonneg _
  · rw [neg_one_geom_sum]; split_ifs <;> first | exact le_rfl | exact zero_le_one

set_option maxHeartbeats 1400000 in
private theorem pair_opp_nonneg (v : ℂ) (hv : v=0 ∨ v=1 ∨ v= -1) (k : ℕ) :
    0≤∑ i∈Finset.range (k+1), v^(k-i)*(-v)^i := by
  rcases hv with rfl | rfl | rfl
  · simp only [neg_zero]
    exact Finset.sum_nonneg (fun i _=>mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _))
  · simpa only [one_pow,one_mul] using geom_nonneg_local (-1) (Or.inr (Or.inr rfl)) k
  · simp only [neg_neg,one_pow,mul_one]
    rw [show (∑ i∈Finset.range (k+1), (-1:ℂ)^(k-i)) =
        ∑ i∈Finset.range (k+1), (-1:ℂ)^i from Finset.sum_range_reflect (fun i=> (-1:ℂ)^i) (k+1)]
    exact geom_nonneg_local (-1) (Or.inr (Or.inr rfl)) k




set_option maxHeartbeats 1400000 in
theorem four_coded_convolution_nonnegative (A B C D : ℕ→*₀ ℂ)
    (hpairs : ∀ p : ℕ, p.Prime →
      (A p=0 ∧ B p=0 ∧ C p=0 ∧ D p=0) ∨
      (A p=1 ∧ (B p=0 ∨ B p=1 ∨ B p= -1) ∧
        (C p=0 ∨ C p=1 ∨ C p= -1) ∧ D p=B p*C p))
    (n : ℕ) : 0≤((asArithmetic A*asArithmetic B)*(asArithmetic C*asArithmetic D)) n := by
  by_cases hn : n=0
  · simp [hn]
  rw [(((asArithmetic_mul A).mul (asArithmetic_mul B)).mul
      ((asArithmetic_mul C).mul (asArithmetic_mul D))).multiplicative_factorization _ hn,
    Finsupp.prod,Nat.support_factorization]
  apply Finset.prod_nonneg
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  generalize n.factorization p=k
  have hgroup :
      (asArithmetic A*asArithmetic B)*(asArithmetic C*asArithmetic D)=
      (asArithmetic A*asArithmetic C)*(asArithmetic B*asArithmetic D) := by ring
  rcases hpairs p hpr with ⟨ha,hb,hc,hd⟩ | ⟨ha,hb,hc,hd⟩
  · rw [arith_prime_pow _ _ hpr]
    apply Finset.sum_nonneg
    intro i _
    simp only [pair_prime_pow _ _ hpr,ha,hb,hc,hd]
    exact mul_nonneg (Finset.sum_nonneg (fun j _=>mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _)))
      (Finset.sum_nonneg (fun j _=>mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _)))
  · rcases hb with hb | hb | hb
    · rw [hgroup,arith_prime_pow _ _ hpr]
      apply Finset.sum_nonneg
      intro i _
      simp only [pair_prime_pow _ _ hpr,ha,hb,hd,zero_mul,one_pow,one_mul]
      exact mul_nonneg (geom_nonneg_local _ hc _) (Finset.sum_nonneg
        (fun j _=>mul_nonneg (pow_nonneg le_rfl _) (pow_nonneg le_rfl _)))
    · rw [hgroup,arith_prime_pow _ _ hpr]
      apply Finset.sum_nonneg
      intro i _
      simp only [pair_prime_pow _ _ hpr,ha,hb,hd,one_mul,one_pow]
      exact mul_nonneg (geom_nonneg_local _ hc _) (geom_nonneg_local _ hc _)
    · rw [arith_prime_pow _ _ hpr]
      apply Finset.sum_nonneg
      intro i _
      simp only [pair_prime_pow _ _ hpr,ha,hb,hd,neg_one_mul,one_pow,one_mul]
      exact mul_nonneg (geom_nonneg_local (-1) (Or.inr (Or.inr rfl)) _) (pair_opp_nonneg _ hc _)

end RootTwoDot.HinzMitsuiSiegelTaylor

end

section
namespace RootTwoDot.HinzMitsuiCodedProduct
open scoped NumberField Classical ComplexOrder BigOperators
open Set Ideal Complex RootTwoDedekindZetaZeroFree.Odlyzko RootTwoDedekindZetaZeroFree.AbelianQuotient
open HinzMitsuiQuadraticCodePositivity HinzMitsuiActualQuadraticCoding
noncomputable section



set_option maxHeartbeats 1000000 in
theorem convolution_weight_mul (a b : ℕ→ℂ) (h : ℕ→*₀ ℂ) (n : ℕ) :
    (LSeries.convolution (fun m ↦ a m*h m) (fun m ↦ b m*h m)) n=(LSeries.convolution a b) n*h n := by
  simp only [LSeries.convolution_def,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hpn := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [←hpn,map_mul]
  ring

set_option maxHeartbeats 1000000 in
private theorem term_at_zero {f : ℕ→ℂ} (hf : f 0=0) :
    LSeries.term f 0=f := by
  funext n
  by_cases hn : n=0
  · simp [hn,hf]
  · simp [LSeries.term_of_ne_zero hn]

set_option maxHeartbeats 1000000 in
theorem convolution_hasSum {a b : ℕ→ℂ} (a0 : a 0=0) (b0 : b 0=0) {A B : ℂ}
    (ha : HasSum a A) (hb : HasSum b B) : HasSum (LSeries.convolution a b) (A*B) := by
  have hA : LSeriesHasSum a 0 A := by
    unfold LSeriesHasSum
    rwa [term_at_zero a0]
  have hB : LSeriesHasSum b 0 B := by
    unfold LSeriesHasSum
    rwa [term_at_zero b0]
  have h := hA.convolution hB
  unfold LSeriesHasSum at h
  rwa [term_at_zero (LSeries.convolution_map_zero ..)] at h

variable (K₀ : Type*) [Field K₀] [NumberField K₀]

set_option maxHeartbeats 1000000 in
def normPower (z : ℂ) (I : NonzeroIdeal K₀) : ℂ :=
  (Ideal.absNorm I.1:ℂ)^(-z)

set_option maxHeartbeats 1000000 in
theorem code_norm_weight (w : Ideal (𝓞 K₀) →*₀ ℂ) (z : ℂ) (n : ℕ) :
    encodedWeight K₀ w n*encodedIdealSummand K₀ z n =
      extendByZero (idealPrimeCode K₀) (fun I ↦ w I.1*normPower K₀ z I) n := by
  by_cases hn : n∈range (idealPrimeCode K₀)
  · obtain ⟨I,rfl⟩ := hn
    rw [encodedWeight_code,encodedIdealSummand_idealPrimeCode,extendByZero_apply _ (idealPrimeCode_injective K₀)]
    rfl
  · rw [encodedWeight_outside K₀ w hn,zero_mul,extendByZero_eq_zero_of_not_mem_range _ _ hn]

set_option maxHeartbeats 1000000 in
theorem code_norm_weight_hasSum (w : Ideal (𝓞 K₀) →*₀ ℂ) {z S : ℂ}
    (h : HasSum (fun I : NonzeroIdeal K₀ ↦ w I.1*normPower K₀ z I) S) :
    HasSum (fun n ↦ encodedWeight K₀ w n*encodedIdealSummand K₀ z n) S := by
  simp_rw [code_norm_weight]
  exact hasSum_extendByZero _ (idealPrimeCode_injective K₀) h




set_option maxHeartbeats 1000000 in
theorem code_convolution_norm_hasSum (g : Ideal (𝓞 K₀) →*₀ ℂ) {z A B : ℂ}
    (hA : HasSum (fun I : NonzeroIdeal K₀ ↦ principalWeight K₀ I.1*normPower K₀ z I) A)
    (hB : HasSum (fun I : NonzeroIdeal K₀ ↦ g I.1*normPower K₀ z I) B) :
    HasSum (fun I : NonzeroIdeal K₀ ↦ codeConvolution K₀ g (idealPrimeCode K₀ I)*normPower K₀ z I) (A*B) := by
  let a := encodedWeight K₀ (principalWeight K₀)
  let b := encodedWeight K₀ g
  let h := encodedIdealSummand K₀ z
  let F := fun n ↦ codeConvolution K₀ g n*h n
  have hs0 (x : ℕ→*₀ ℂ) : x 0*h 0=0 := by simp
  have hyp := convolution_hasSum (hs0 a) (hs0 b) (code_norm_weight_hasSum K₀ _ hA)
    (code_norm_weight_hasSum K₀ _ hB)
  have hcode : (LSeries.convolution (fun m ↦ a m*h m) (fun m ↦ b m*h m))=F := by
    funext n
    rw [convolution_weight_mul]
    change (LSeries.convolution (asArithmetic a : ℕ→ℂ) (asArithmetic b : ℕ→ℂ)) n*h n =
      codeConvolution K₀ g n*h n
    rw [ArithmeticFunction.coe_mul]
    rfl
  change HasSum (LSeries.convolution (fun m ↦ a m*h m) (fun m ↦ b m*h m)) (A*B) at hyp
  rw [hcode] at hyp
  have hsupp : Function.support F ⊆ range (idealPrimeCode K₀) := by
    intro n hn
    have hm : h n≠0 := fun hm ↦ hn (by unfold F; rw [hm,mul_zero])
    exact (encodedIdealSummand_ne_zero_iff K₀ z n).1 hm
  have hres := (hasSum_subtype_iff_of_support_subset hsupp).2 hyp
  have hcomp := (idealPrimeCode_injective K₀).hasSum_range_iff.mp hres
  change HasSum (fun I : NonzeroIdeal K₀ ↦ codeConvolution K₀ g (idealPrimeCode K₀ I) *
    encodedIdealSummand K₀ z (idealPrimeCode K₀ I)) (A*B) at hcomp
  simpa only [encodedIdealSummand_idealPrimeCode,normPower] using hcomp

end
end RootTwoDot.HinzMitsuiCodedProduct

end

section
namespace RootTwoDot.HinzMitsuiIdealHarmonic
open scoped NumberField Topology
open Filter Set Complex Ideal
open RootTwoDedekindZetaZeroFree.Odlyzko RootTwoDedekindZetaZeroFree.AbelianQuotient




theorem ideal_harmonic_not_summable (K : Type*) [Field K] [NumberField K] :
    ¬ Summable (fun I : NonzeroIdeal K ↦ ((Ideal.absNorm I.1:ℝ))⁻¹) := by
  intro hsum
  let S := ∑' I : NonzeroIdeal K, ((Ideal.absNorm I.1:ℝ))⁻¹
  have hle {s : ℝ} (hs : 1<s) : (NumberField.dedekindZeta K (s:ℂ)).re≤S := by
    have h := Complex.hasSum_re (dedekindZeta_hasSum_nonzeroIdeals K (s:ℂ) (by simpa using hs))
    have hf (I : NonzeroIdeal K) : ((Ideal.absNorm I.1:ℂ)^(-(s:ℂ))).re =
        (Ideal.absNorm I.1:ℝ)^(-s) := by
      have hN : (0:ℝ)≤(Ideal.absNorm I.1:ℝ) := by positivity
      rw [←Complex.ofReal_natCast,←Complex.ofReal_neg,←Complex.ofReal_cpow hN,Complex.ofReal_re]
    simp_rw [hf] at h
    rw [←h.tsum_eq]
    refine h.summable.tsum_le_tsum (fun I ↦ ?_) hsum
    have hN : (1:ℝ)≤(Ideal.absNorm I.1:ℝ) := by
      have hN' := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.2)
      exact_mod_cast hN'
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hleft : Tendsto (fun s : ℝ ↦ (s-1)*(NumberField.dedekindZeta K (s:ℂ)).re)
      (𝓝[>] (1:ℝ)) (𝓝 (NumberField.dedekindZeta_residue K)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    simpa only [Function.comp_def,←Complex.ofReal_sub,←Complex.ofReal_one,Complex.re_ofReal_mul,
      Complex.ofReal_re] using h
  have hright : Tendsto (fun s : ℝ ↦ (s-1)*S) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    have h : Continuous (fun s : ℝ ↦ (s-1)*S) := by fun_prop
    simpa using (h.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] (1:ℝ), s ∈ Ioi 1 := self_mem_nhdsWithin
  have hfinal (s : ℝ) (hs : s∈Ioi 1) : (s-1)*(NumberField.dedekindZeta K (s:ℂ)).re ≤ (s-1)*S :=
    mul_le_mul_of_nonneg_left (hle hs) (sub_nonneg.mpr hs.le)
  exact (not_le_of_gt (NumberField.dedekindZeta_residue_pos K))
    (le_of_tendsto_of_tendsto hleft hright (hpos.mono hfinal))

end RootTwoDot.HinzMitsuiIdealHarmonic

end

section
namespace RootTwoDot.HinzMitsuiIdealProductNorm
open scoped NumberField Classical ComplexOrder BigOperators
open Set Complex Ideal RootTwoDedekindZetaZeroFree.Odlyzko
open HinzMitsuiActualQuadraticCoding HinzMitsuiCodedProduct HinzMitsuiIdealHarmonic HinzMitsuiIdealCodeMul
noncomputable section

variable (K₀ : Type*) [Field K₀] [NumberField K₀]

set_option maxHeartbeats 1000000 in
abbrev trueNorm (I : NonzeroIdeal K₀) : ℕ := Ideal.absNorm I.1

set_option maxHeartbeats 1000000 in
theorem trueNorm_pos (I : NonzeroIdeal K₀) : 0<trueNorm K₀ I :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr I.2)

set_option maxHeartbeats 1000000 in
abbrev normClass (n : ℕ) := {I : NonzeroIdeal K₀ // trueNorm K₀ I=n}

set_option maxHeartbeats 1000000 in
instance normClass_finite (n : ℕ) : Finite (normClass K₀ n) := by
  let h := Ring.HasFiniteQuotients.finite_absNorm_eq (S:=𝓞 K₀) n
  let : Fintype {J : Ideal (𝓞 K₀) // Ideal.absNorm J=n} := h.fintype
  apply Finite.of_injective (fun I : normClass K₀ n ↦ (⟨I.1.1,I.2⟩ :
    {J : Ideal (𝓞 K₀) // Ideal.absNorm J=n}))
  intro I J he
  exact Subtype.ext (Subtype.ext (congrArg (fun P : {J : Ideal (𝓞 K₀) // Ideal.absNorm J=n} ↦ P.1) he))

set_option maxHeartbeats 1000000 in
def normGroup (w : NonzeroIdeal K₀→ℂ) (n : ℕ) : ℂ :=
  ∑' I : normClass K₀ n, w I.1

set_option maxHeartbeats 1000000 in
theorem normGroup_nonneg {w : NonzeroIdeal K₀→ℂ} (hw : ∀ I, 0≤w I) (n : ℕ) :
    0≤normGroup K₀ w n := tsum_nonneg (fun I ↦ hw I.1)

set_option maxHeartbeats 1000000 in
theorem normGroup_term (w : NonzeroIdeal K₀→ℂ) (z : ℂ) (n : ℕ) :
    LSeries.term (normGroup K₀ w) z n =
      ∑' I : normClass K₀ n, w I.1*normPower K₀ z I.1 := by
  by_cases hn : n=0
  · subst n
    have : IsEmpty (normClass K₀ 0) := ⟨fun I ↦ (trueNorm_pos K₀ I.1).ne' I.2⟩
    simp
  · rw [LSeries.term_of_ne_zero hn,normGroup,div_eq_mul_inv,←Complex.cpow_neg]
    simp_rw [normPower,show ∀ I : normClass K₀ n, Ideal.absNorm I.1.1=n from fun I ↦ I.2,
      tsum_mul_right]



set_option maxHeartbeats 1000000 in
theorem normGroup_hasSum {w : NonzeroIdeal K₀→ℂ} {z A : ℂ}
    (h : HasSum (fun I ↦ w I*normPower K₀ z I) A) :
    LSeriesHasSum (normGroup K₀ w) z A := by
  let e := Equiv.sigmaFiberEquiv (trueNorm K₀)
  have hSigma : HasSum (fun p : (Σ n, normClass K₀ n) ↦ w p.2.1*normPower K₀ z p.2.1) A :=
    e.hasSum_iff.mpr h
  have hfiber (n : ℕ) : HasSum (fun I : normClass K₀ n ↦ w I.1*normPower K₀ z I.1)
      (LSeries.term (normGroup K₀ w) z n) := by
    rw [normGroup_term]
    let := Fintype.ofFinite (normClass K₀ n)
    exact (hasSum_fintype _).summable.hasSum
  exact hSigma.sigma hfiber

set_option maxHeartbeats 1000000 in
private theorem normPower_nonneg (y : ℝ) (I : NonzeroIdeal K₀) :
    0≤normPower K₀ (y:ℂ) I := by
  rw [normPower,←Complex.ofReal_natCast,←Complex.ofReal_neg,←Complex.ofReal_cpow (by positivity)]
  exact_mod_cast Real.rpow_nonneg (Nat.cast_nonneg (Ideal.absNorm I.1)) (-y)



set_option maxHeartbeats 1000000 in
theorem summable_ideal_of_normGroup {w : NonzeroIdeal K₀→ℂ}
    (hw : ∀ I, 0≤w I) {y : ℝ} (h : LSeriesSummable (normGroup K₀ w) (y:ℂ)) :
    Summable (fun I ↦ (w I*normPower K₀ (y:ℂ) I).re) := by
  let x := fun I ↦ w I*normPower K₀ (y:ℂ) I
  have hx (I : NonzeroIdeal K₀) : 0≤x I := mul_nonneg (hw I) (normPower_nonneg K₀ y I)
  let e := Equiv.sigmaFiberEquiv (trueNorm K₀)
  apply e.summable_iff.mp
  change Summable (fun p : (Σ n, normClass K₀ n) ↦ (x p.2.1).re)
  refine (summable_sigma_of_nonneg (fun p : (Σ n, normClass K₀ n) ↦ (Complex.nonneg_iff.mp (hx p.2.1)).1)).mpr ⟨?_,?_⟩
  · intro n
    let := Fintype.ofFinite (normClass K₀ n)
    exact (hasSum_fintype _).summable
  · have hn (n : ℕ) : (∑' I : normClass K₀ n, (x I.1).re) =
        (LSeries.term (normGroup K₀ w) (y:ℂ) n).re := by
      let := Fintype.ofFinite (normClass K₀ n)
      have h' : HasSum (fun I : normClass K₀ n ↦ x I.1)
          (LSeries.term (normGroup K₀ w) (y:ℂ) n) := by
        rw [normGroup_term]
        exact (hasSum_fintype _).summable.hasSum
      exact (Complex.hasSum_re h').tsum_eq
    simp_rw [hn]
    exact (Complex.hasSum_re h.hasSum).summable

set_option maxHeartbeats 1000000 in
def idealSquare (I : NonzeroIdeal K₀) : NonzeroIdeal K₀ := idealMul K₀ I I

set_option maxHeartbeats 1000000 in
theorem idealSquare_injective : Function.Injective (idealSquare K₀) := by
  intro I J h
  have he := congrArg (idealPrimeCode K₀) h
  change idealPrimeCode K₀ (idealMul K₀ I I)=idealPrimeCode K₀ (idealMul K₀ J J) at he
  rw [code_mul,code_mul,←pow_two,←pow_two] at he
  exact idealPrimeCode_injective K₀ (Nat.pow_left_injective (by decide : (2:ℕ)≠0) he)

set_option maxHeartbeats 1000000 in
theorem normPower_idealSquare_half (I : NonzeroIdeal K₀) :
    normPower K₀ ((1/2:ℝ):ℂ) (idealSquare K₀ I)=((trueNorm K₀ I:ℝ)⁻¹:ℝ) := by
  change (Ideal.absNorm (I.1*I.1):ℂ)^(-((1/2:ℝ):ℂ))=_
  rw [map_mul,←pow_two,←Complex.ofReal_natCast,←Complex.ofReal_neg,←Complex.ofReal_cpow (by positivity)]
  push_cast
  have hn : (0:ℝ)≤(trueNorm K₀ I:ℝ) := by positivity
  have hh : (((trueNorm K₀ I:ℝ)^2)^(-(1/2:ℝ)))=(trueNorm K₀ I:ℝ)⁻¹ := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hn,show ((2:ℕ):ℝ)*(-(1/2:ℝ))= -1 by norm_num,
      Real.rpow_neg_one]
  simpa only [Complex.ofReal_inv,Complex.ofReal_natCast] using congrArg Complex.ofReal hh



set_option maxHeartbeats 1000000 in
theorem normGroup_not_summable_half {w : NonzeroIdeal K₀→ℂ}
    (hw : ∀ I, 0≤w I) (hsq : ∀ I, 1≤w (idealSquare K₀ I)) :
    ¬ LSeriesSummable (normGroup K₀ w) ((1/2:ℝ):ℂ) := by
  intro h
  have hi := (summable_ideal_of_normGroup K₀ hw h).comp_injective (idealSquare_injective K₀)
  apply ideal_harmonic_not_summable K₀
  refine hi.of_nonneg_of_le (fun I ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
  intro I
  change (trueNorm K₀ I:ℝ)⁻¹ ≤ (w (idealSquare K₀ I)*normPower K₀ ((1/2:ℝ):ℂ) (idealSquare K₀ I)).re
  rw [normPower_idealSquare_half,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hh := (Complex.le_def.mp (hsq I)).1
  norm_num at hh
  exact le_mul_of_one_le_left (inv_nonneg.mpr (Nat.cast_nonneg _)) hh

end
end RootTwoDot.HinzMitsuiIdealProductNorm

end

section
namespace RootTwoDot.HinzMitsuiSiegelTaylor
open scoped NumberField Classical ComplexOrder BigOperators
open Set Ideal Complex RootTwoDedekindZetaZeroFree.Odlyzko RootTwoDedekindZetaZeroFree.AbelianQuotient
open HinzMitsuiQuadraticCodePositivity HinzMitsuiActualQuadraticCoding HinzMitsuiCodedProduct
  HinzMitsuiIdealCodeMul HinzMitsuiIdealProductNorm
noncomputable section

variable (K₀ : Type*) [Field K₀] [NumberField K₀]

set_option maxHeartbeats 1200000 in
def prodWeight (g h : Ideal (𝓞 K₀) →*₀ ℂ) : Ideal (𝓞 K₀) →*₀ ℂ where
  toFun I := g I * h I
  map_zero' := by simp only [map_zero,zero_mul]
  map_one' := by simp only [map_one,mul_one]
  map_mul' I J := by simp only [map_mul]; ring

set_option maxHeartbeats 1200000 in
abbrev codedArith (g : Ideal (𝓞 K₀) →*₀ ℂ) : ArithmeticFunction ℂ :=
  asArithmetic (encodedWeight K₀ g)

set_option maxHeartbeats 1200000 in
def fourArith (g h : Ideal (𝓞 K₀) →*₀ ℂ) : ArithmeticFunction ℂ :=
  (codedArith K₀ (principalWeight K₀)*codedArith K₀ g) *
    (codedArith K₀ h*codedArith K₀ (prodWeight K₀ g h))


set_option maxHeartbeats 1200000 in
theorem fourArith_nonneg (g h : Ideal (𝓞 K₀) →*₀ ℂ)
    (hg : ∀ I : Ideal (𝓞 K₀), g I=0 ∨ g I=1 ∨ g I= -1)
    (hh : ∀ I : Ideal (𝓞 K₀), h I=0 ∨ h I=1 ∨ h I= -1) (n : ℕ) :
    0≤fourArith K₀ g h n := by
  apply four_coded_convolution_nonnegative
  intro p hp
  let P : Nat.Primes := ⟨p,hp⟩
  let a := encodedWeight K₀ (principalWeight K₀)
  let b := encodedWeight K₀ g
  let c := encodedWeight K₀ h
  let d := encodedWeight K₀ (prodWeight K₀ g h)
  change (a P=0 ∧ b P=0 ∧ c P=0 ∧ d P=0) ∨
    (a P=1 ∧ (b P=0 ∨ b P=1 ∨ b P= -1) ∧
      (c P=0 ∨ c P=1 ∨ c P= -1) ∧ d P=b P*c P)
  dsimp only [a,b,c,d]
  rw [encodedWeight_prime K₀ _ P,encodedWeight_prime K₀ _ P,
    encodedWeight_prime K₀ _ P,encodedWeight_prime K₀ _ P]
  cases he : primeIdealAtCode K₀ p with
  | none => exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  | some J => exact Or.inr ⟨ite_eq_right J.ne_bot,hg J.asIdeal,hh J.asIdeal,rfl⟩

set_option maxHeartbeats 1200000 in
def fourNormCoeff (g h : Ideal (𝓞 K₀) →*₀ ℂ) : ℕ→ℂ :=
  normGroup K₀ (fun I=>fourArith K₀ g h (idealPrimeCode K₀ I))

set_option maxHeartbeats 1200000 in
theorem fourNormCoeff_nonneg (g h : Ideal (𝓞 K₀) →*₀ ℂ)
    (hg : ∀ I : Ideal (𝓞 K₀), g I=0 ∨ g I=1 ∨ g I= -1)
    (hh : ∀ I : Ideal (𝓞 K₀), h I=0 ∨ h I=1 ∨ h I= -1) (n : ℕ) :
    0≤fourNormCoeff K₀ g h n :=
  normGroup_nonneg K₀ (fun _ => fourArith_nonneg K₀ g h hg hh _) n

set_option maxHeartbeats 1200000 in
private theorem code_one :
    idealPrimeCode K₀ (⟨1,one_ne_zero⟩ : NonzeroIdeal K₀)=1 := by
  let I : NonzeroIdeal K₀ := ⟨1,one_ne_zero⟩
  have hi : idealMul K₀ I I=I := Subtype.ext (one_mul _)
  have hc := code_mul K₀ I I
  rw [hi] at hc
  have hh := code_ne_zero K₀ I
  change idealPrimeCode K₀ I=1
  apply mul_left_cancel₀ hh
  simpa only [mul_one] using hc.symm

set_option maxHeartbeats 1200000 in
theorem fourNormCoeff_one (g h : Ideal (𝓞 K₀) →*₀ ℂ) :
    fourNormCoeff K₀ g h 1=1 := by
  let J : normClass K₀ 1 := ⟨⟨1,one_ne_zero⟩,Ideal.absNorm_eq_one_iff.mpr Ideal.one_eq_top⟩
  have hu (I : normClass K₀ 1) : I=J := by
    apply Subtype.ext
    apply Subtype.ext
    exact (Ideal.absNorm_eq_one_iff.mp I.2).trans Ideal.one_eq_top.symm
  rw [fourNormCoeff,normGroup,tsum_eq_single J (fun I hI=>False.elim (hI (hu I)))]
  change fourArith K₀ g h (idealPrimeCode K₀ (⟨1,one_ne_zero⟩ : NonzeroIdeal K₀))=1
  rw [code_one]
  simp only [fourArith,ArithmeticFunction.mul_apply_one]
  change encodedWeight K₀ (principalWeight K₀) 1*encodedWeight K₀ g 1*
    (encodedWeight K₀ h 1*encodedWeight K₀ (prodWeight K₀ g h) 1)=1
  simp

set_option maxHeartbeats 1200000 in
theorem arith_weighted_hasSum_mul {A B : ArithmeticFunction ℂ} {u v : ℂ}
    (f : ℕ→*₀ ℂ) (ha : HasSum (fun n=>A n*f n) u) (hb : HasSum (fun n=>B n*f n) v) :
    HasSum (fun n=>(A*B) n*f n) (u*v) := by
  have hc := convolution_hasSum (show A 0*f 0=0 by simp) (show B 0*f 0=0 by simp) ha hb
  convert hc using 1
  funext n
  rw [convolution_weight_mul,ArithmeticFunction.coe_mul]




set_option maxHeartbeats 1200000 in
theorem fourNormCoeff_hasSum (g h : Ideal (𝓞 K₀) →*₀ ℂ) {z A B C D : ℂ}
    (hA : HasSum (fun I : NonzeroIdeal K₀=>principalWeight K₀ I.1*normPower K₀ z I) A)
    (hB : HasSum (fun I : NonzeroIdeal K₀=>g I.1*normPower K₀ z I) B)
    (hC : HasSum (fun I : NonzeroIdeal K₀=>h I.1*normPower K₀ z I) C)
    (hD : HasSum (fun I : NonzeroIdeal K₀=>prodWeight K₀ g h I.1*normPower K₀ z I) D) :
    LSeriesHasSum (fourNormCoeff K₀ g h) z ((A*B)*(C*D)) := by
  let f := encodedIdealSummand K₀ z
  have hcode : HasSum (fun n=>fourArith K₀ g h n*f n) ((A*B)*(C*D)) :=
    arith_weighted_hasSum_mul f
      (arith_weighted_hasSum_mul f (A:=codedArith K₀ (principalWeight K₀)) (B:=codedArith K₀ g)
        (code_norm_weight_hasSum K₀ _ hA) (code_norm_weight_hasSum K₀ _ hB))
      (arith_weighted_hasSum_mul f (A:=codedArith K₀ h) (B:=codedArith K₀ (prodWeight K₀ g h))
        (code_norm_weight_hasSum K₀ _ hC) (code_norm_weight_hasSum K₀ _ hD))
  have hSupp : Function.support (fun n=>fourArith K₀ g h n*f n) ⊆ range (idealPrimeCode K₀) := by
    intro n hn
    exact (encodedIdealSummand_ne_zero_iff K₀ z n).1 (fun e=>hn (by simp [f,e]))
  have hres := (hasSum_subtype_iff_of_support_subset hSupp).2 hcode
  have hres' : HasSum (fun n : range (idealPrimeCode K₀)=>fourArith K₀ g h n*f n)
      ((A*B)*(C*D)) := hres
  let e := Equiv.ofInjective (idealPrimeCode K₀) (idealPrimeCode_injective K₀)
  have ht : HasSum (fun I : NonzeroIdeal K₀=>fourArith K₀ g h (idealPrimeCode K₀ I)*
      f (idealPrimeCode K₀ I)) ((A*B)*(C*D)) := e.hasSum_iff.mpr hres'
  change HasSum (fun I : NonzeroIdeal K₀=>fourArith K₀ g h (idealPrimeCode K₀ I)*
    encodedIdealSummand K₀ z (idealPrimeCode K₀ I)) _ at ht
  exact normGroup_hasSum K₀ (by simpa only [encodedIdealSummand_idealPrimeCode,normPower] using ht)

end
end RootTwoDot.HinzMitsuiSiegelTaylor

end
