import Conjectures.Goldbach.Anon16Fermat5p59.Part4Curve
import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
import Conjectures.Goldbach.Anon16Fermat5p11.Part033
import Conjectures.Goldbach.Anon16Fermat5p59.Part9Tables
import Conjectures.Goldbach.Anon16Fermat5p59.Part9High
/- Adapted from Anon16Fermat5p43.Arch and Bounds and
   Anon16Fermat5p37.Part10Basis and Part10Class.
   Discriminant comparison from bangbangcow, Anon16Fermat5p11.Part033.
   Only the finite norm relations depend on the new certificate tables. -/
noncomputable section
namespace Fermat559.Bounds
open NumberField InfinitePlace Complex Fermat529.HalfPlane Fermat543.Bounds
open scoped Real Classical
variable {K : Type} [Field K] [NumberField K]
lemma arch59 (hd : Module.finrank ℚ K = 59) :
    commonArch K (11/10) ≤ Real.log |(discr K:ℝ)| / 2 - 57.9 := by
  have ht (w : InfinitePlace K) : archTerm w (11/10) ≤ -(w.mult : ℝ) := by
    unfold archTerm
    split
    · next h =>
      rw [h.mult_eq_one, Nat.cast_one]
      have hc : 2.719 * ((11/10/2:ℝ)+1) / π ≤ 1.4 :=
        (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10/2),
        log_est (by norm_num : 0 < (11/10/2:ℝ)+1) Real.pi_pos]
    · next h =>
      rw [(not_isReal_iff_isComplex.mp h).mult_eq_two,Nat.cast_ofNat]
      have hc : 2.719 * ((11/10:ℝ)+1) / (2*π) ≤ 10/11 :=
        (div_le_iff₀ (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_d20])
      linarith [psi_shift (by norm_num : (0:ℝ) < 11/10),
        log_est (by norm_num : 0 < (11/10:ℝ)+1) (by positivity : 0 < 2*π)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => ht v)
  rw [Finset.sum_neg_distrib,← Nat.cast_sum, sum_mult_eq,hd] at hs
  unfold commonArch
  linarith

end Fermat559.Bounds
end
noncomputable section
namespace Fermat559.Bounds
open Fermat543.Bounds
open NumberField Ideal IsDedekindDomain Fermat529.Certificate
open Fermat529.HalfPlane Complex
open OAI.NumberTheory.Transcendence.Arith
open scoped Real Topology Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
theorem detects59 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 59)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-105))^2 < Real.sqrt n)
    (χ : ClassGroup (𝓞 K) →* ℂˣ) (hχ₀ : χ ≠ 1) (hq : ∀ x, χ (x^2) = 1) :
    ∃ I : (Ideal (𝓞 K))⁰, absNorm (I:Ideal (𝓞 K)) ≤ n ∧ χ (ClassGroup.mk0 I) ≠ 1 := by
  by_contra! hχ
  have hc : ∀ ψ : CFT.Hecke K, (∀ v, ψ.Unramified v) → (∀ w, ψ.parityBit w = 0) →
      ψ⁻¹ = ψ → CompletionData ψ := by
    intro ψ hu hp hi
    obtain ⟨H,hd,hs,⟨C,_,hC⟩,he⟩ := completed_exists ψ hu hp hi
    exact ⟨H,hd,hs,⟨C,0,fun z _ => hC z⟩,he⟩
  obtain ⟨F,hf,he⟩ := compare_one hc 1 (by simp)
  obtain ⟨G,hg,he'⟩ := compare_one hc χ hq
  have hh (x : ℝ) (hx : 11/10 ≤ x) :
      ∃ u v : ℝ, F x = ↑(commonArch K x + 1 / (x-1) - u) ∧
        G x = ↑(commonArch K x - v) ∧
        HasSum (fun i : Powers K => term i x) u ∧
        HasSum (fun i : Powers K => sign χ i * term i x) v := by
    refine ⟨_,_,?_,?_,(summable_term hx).hasSum,(summable_twisted χ hx).hasSum⟩
    · simpa [sign] using he x hx
    · simpa only [ite_eq_right hχ₀,add_zero] using he' x hx
  obtain ⟨u,v,hu,hv,hu',hv'⟩ := hh (11/10) le_rfl
  rw [Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_ofNat] at hu hv
  apply poleN hn hf hg hu hv
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ 2)
      (by norm_num : (0:ℝ) ≤ 132/16900)) hs
    · have hp := (hf (11/10) (by norm_num)).2
      have hp' := (hg (11/10) (by norm_num)).2
      rw [hu,ofReal_re] at hp
      rw [hv,ofReal_re] at hp'
      linarith
    · linarith [arch59 hd,initial_bound hu' hv']
  obtain ⟨u₂,v₂,hu₂,hv₂,hu₂',hv₂'⟩ := hh 2 (by norm_num)
  refine ⟨Real.exp (Real.log n * 2) *
    ‖F (↑(2:ℝ)) - G (↑(2:ℝ)) - 1 / ((↑(2:ℝ):ℂ)-1)‖, fun x hx => ?_⟩
  obtain ⟨uₓ,vₓ,huₓ,hvₓ,huₓ',hvₓ'⟩ := hh x (by linarith)
  exact hasSum_le (fun i => term_boundN hn hχ i hx)
    ((difference huₓ hvₓ huₓ' hvₓ').mul_left _) ((difference hu₂ hv₂ hu₂' hv₂').mul_left _)

theorem least59 {n : ℕ} (hn : 0 < n) (d : ℝ) (hd : Module.finrank ℚ K = 59)
    (hb : Real.log |(discr K : ℝ)| ≤ d)
    (hs : 132 / 16900 * (130 + 3/5*(d-105))^2 < Real.sqrt n)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 K)) ≤ n := by
  obtain ⟨χ,hχ,hq⟩ := separate h.bad
  obtain ⟨I,hI,hne⟩ := detects59 hn d hd hb hs χ (by rintro rfl; exact hχ rfl) hq
  by_contra! hp
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp (h.least I (hI.trans_lt hp))
  exact hne (hx.symm ▸ hq x)


theorem least_pure (hd : Module.finrank ℚ K = 59)
    (hb : |discr K| ≤ 59^59 * 2^58)
    {P : (Ideal (𝓞 K))⁰} (h : Obstruction P) : absNorm (P : Ideal (𝓞 K)) ≤ 190000 := by
  apply least59 (by decide) 282 hd _ _ h
  · have hd0 : (0:ℝ) < |(discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
    have ht : |(discr K:ℝ)| ≤ 4^203 := by
      exact_mod_cast hb.trans (by decide : (59:ℤ)^59 * 2^58 ≤ 4^203)
    have hh := Real.log_le_log hd0 ht
    rw [Real.log_pow, show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith [Real.log_two_lt_d9]
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
end Fermat559.Bounds
end
namespace Fermat559.Certificate
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰}

theorem norm_power (h : Obstruction P) (hd : Module.finrank ℚ K = 59) :
    ∃ p f : ℕ, Nat.Prime p ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
      1 ≤ f ∧ f ≤ 29 ∧ absNorm (P:Ideal (𝓞 K)) = p^f := by
  have : (P:Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
  refine ⟨p,f,hp,hm,hf,?_,he⟩
  have hl := h.norm_lower 1 (p:𝓞 K) (by exact_mod_cast hp.ne_zero) (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using hm)
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,he,←pow_mul,
    ← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast, RingOfIntegers.rank,hd] at hl
  have := (pow_le_pow_iff_right₀ hp.one_lt).mp hl
  omega


end Fermat559.Certificate
namespace Fermat559.Certificate

open NumberField Polynomial Fermat529.Certificate
variable {K : Type*} [Field K] [NumberField K]
variable {F : Type*} [Field F]

def radicand (v : ℕ) : ℤ := 2*5^v

theorem pureBasis (hd : Module.finrank ℚ K = 59) {v : ℕ} {x : 𝓞 K}
    (hx : x^59 = (radicand v : 𝓞 K)) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 59 ∧ pb.gen = (x:K) := by
  have hi : Irreducible (X^59 - C (radicand v : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 59)
    intro b hb
    have hval := congrArg (padicValRat 2) hb
    have htwo : padicValRat 2 (2:ℚ) = 1 := by
      simpa using padicValRat.self (p := 2) (by decide)
    have hfive : padicValRat 2 (5:ℚ) = 0 := by
      rw [show (5 : ℚ) = ↑(5 : ℕ) from by norm_num, padicValRat.of_nat,
        multiplicity_eq_zero_of_not_dvd (by decide : ¬ (2 : ℕ) ∣ 5)]
      rfl
    simp only [radicand,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hval
    rw [padicValRat.pow, padicValRat.mul (by norm_num : (2:ℚ) ≠ 0)
      (by positivity : (5:ℚ)^v ≠ 0),padicValRat.pow,htwo,hfive] at hval
    simp only [mul_zero,add_zero] at hval
    omega
  let f := X^59 - C (radicand v : ℚ)
  let : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hpd : pb.dim = 59 := (AdjoinRoot.powerBasis_dim hi.ne_zero).trans (natDegree_X_pow_sub_C _)
  have hmon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hi.ne_zero
    rw [hmon.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  have hh : aeval (x:K) (minpoly ℚ pb.gen) = 0 := by
    rw [he, show f = X^59 - C (radicand v : ℚ) from rfl,map_sub,map_pow,aeval_X,aeval_C,
      map_intCast, RingOfIntegers.coe_eq_algebraMap, ← map_pow,hx,map_intCast,sub_self]
  let j := pb.lift (x:K) hh
  have hfd : Module.finrank ℚ (AdjoinRoot f) = Module.finrank ℚ K := by
    rw [pb.finrank,hpd,hd]
  have hinj : Function.Injective j := j.toRingHom.injective
  have hs : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfd (f:=j.toLinearMap)).mp hinj
  let e := AlgEquiv.ofBijective j ⟨hinj,hs⟩
  refine ⟨pb.map e, (pb.map_dim e).trans hpd, ?_⟩
  rw [PowerBasis.map_gen]
  exact pb.lift_gen (x:K) hh

theorem inj59 [Fintype F] (hc : (Fintype.card F - 1).Coprime 59) :
    Function.Injective (fun x : F => x^59) := by
  intro a b h
  change a^59 = b^59 at h
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 59 ≠ 0)] at h
    exact ha.trans (eq_zero_of_pow_eq_zero h.symm).symm
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 59 ≠ 0)] at h
    exact (eq_zero_of_pow_eq_zero h).trans hb.symm
  have hU : (Nat.card Fˣ).Coprime 59 := by rwa [Nat.card_units,Nat.card_eq_fintype_card]
  exact congrArg Units.val (hU.pow_left_bijective.injective
    (show Units.mk0 a ha ^ 59 = Units.mk0 b hb ^ 59 from Units.ext h))

theorem pure_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 59) {a : ℤ}
    (hx : pb.gen^59 = a) :
    Algebra.discr ℚ pb.basis = -(59^59 * (a:ℚ)^58) := by
  have hm : minpoly ℚ pb.gen = X^59 - C (a:ℚ) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
    · apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, hx, aeval_C, map_intCast, sub_self]
    · rw [natDegree_X_pow_sub_C, pb.natDegree_minpoly, hd]
  have hg : Algebra.norm ℚ pb.gen = a := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hd,
      coeff_sub, coeff_X_pow, coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm, hm, derivative_sub, derivative_C,
    sub_zero, derivative_X_pow, map_mul, aeval_C, map_natCast, map_pow, aeval_X,
    map_mul, Algebra.norm_natCast, map_pow, hg, pb.finrank, hd]
  norm_num

omit [NumberField K] in
theorem fixed (j : 𝓞 K →+* F) (σ : F →+* F) (b : 𝓞 K)
    (hs : σ (j b) = j b) {z : K} (hz : z ∈ Algebra.adjoin ℤ ({(b:K)} : Set K)) :
    ∃ t : 𝓞 K, (t:K) = z ∧ σ (j t) = j t := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨b,hx.symm,hs⟩
  | algebraMap r =>
    refine ⟨r, ?_, by rw [map_intCast,map_intCast]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_intCast,eq_intCast]
  | add _ _ _ _ ih ik =>
    obtain ⟨u,rfl,hu⟩ := ih
    obtain ⟨v,rfl,hv⟩ := ik
    refine ⟨u+v, ?_, by rw [map_add,map_add,hu,hv]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_add]
  | mul _ _ _ _ ih ik =>
    obtain ⟨u,rfl,hu⟩ := ih
    obtain ⟨v,rfl,hv⟩ := ik
    refine ⟨u*v, ?_, by rw [map_mul,map_mul,hu,hv]⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_mul]

theorem fixes_quotient (hd : Module.finrank ℚ K = 59) {v : ℕ} {b : 𝓞 K}
    (hb : b^59 = radicand v) (j : 𝓞 K →+* F) (hj : Function.Surjective j)
    (h59 : (59:F) ≠ 0) (hr : (radicand v:F) ≠ 0)
    (σ : F →+* F) (hs : σ (j b) = j b) (x : F) : σ x = x := by
  obtain ⟨y,rfl⟩ := hj x
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd hb
  have hint : IsIntegral ℤ pb.gen := hpg.symm ▸ b.prop
  have hx : pb.gen^59 = radicand v := by
    rw [hpg,RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_intCast]
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hint y.prop
  rw [pure_discr pb hpd hx, hpg, Algebra.smul_def,map_neg, map_mul,map_pow,map_pow,map_ofNat,
    map_intCast] at h
  obtain ⟨t,ht,hs'⟩ := fixed j σ b hs h
  have ht' : t = -(59^59 * (radicand v:𝓞 K)^58) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_neg,map_mul,map_pow,map_pow,
      map_ofNat,map_intCast]
    rfl
  simp only [ht',map_mul,map_neg,map_pow,map_ofNat,map_intCast] at hs'
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h59) (pow_ne_zero _ hr))) hs'

variable {p f : ℕ} [Fintype F] [CharP F p]

omit [CharP F p] in
theorem degree_dvd (hp : Nat.Prime p) (hc : Fintype.card F = p^f)
    (k : ℕ) (hs : ∀ x : F, x ^ (p^k) = x) : f ∣ k := by
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hp.one_lt, ← hc,
    ← FiniteField.forall_pow_eq_one_iff]
  intro u
  apply Units.ext
  apply mul_right_cancel₀ u.ne_zero
  change (u:F)^(p^k-1) * (u:F) = 1 * (u:F)
  rw [one_mul,←pow_succ,Nat.sub_add_cancel
    (Nat.one_le_pow _ _ hp.pos),hs]

theorem fermat (hp : Nat.Prime p) (h59 : p ≠ 59) : 59 ∣ p^58 - 1 := by
  have hn : (p:ZMod 59) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h59 ((hp.eq_one_or_self_of_dvd 59 h).resolve_left (by decide)).symm
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  exact hf

omit [Fintype F] in
theorem orbit (hp : Nat.Prime p) {d : ℕ} (hd : 59 ∣ p^d - 1) {x : F} (hx : x ≠ 0)
    {m : ℤ} (hm : x^59 = m) :
    x ^ (p^(d*59)) = x := by
  have : Fact p.Prime := ⟨hp⟩
  let σ := iterateFrobenius F p d
  let a := σ x / x
  have ha : a^59 = 1 := by
    rw [show a = σ x / x from rfl,div_pow,← map_pow,hm,map_intCast]
    rw [← hm,div_self (pow_ne_zero _ hx)]
  have hσ : σ a = a := by
    change a ^ (p^d) = a
    have he : a^(p^d-1) = 1 := by
      obtain ⟨k,hk⟩ := hd
      rw [hk,pow_mul,ha,one_pow]
    calc
      _ = a^(p^d-1)*a := by rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.pos)]
      _ = a := by rw [he,one_mul]
  have hi (i : ℕ) : x ^ (p^(d*i)) = a^i * x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,pow_mul]
      change σ (x^(p^(d*i))) = _
      rw [ih,map_mul,map_pow,hσ,pow_succ,mul_assoc,show a*x=σ x from div_mul_cancel₀ _ hx]
  have he := hi 59
  rw [ha,one_mul] at he
  exact he


open scoped nonZeroDivisors
open Ideal

def possible (v p q : ℕ) : Prop :=
  ∀ k : ℕ, q-1 = 59*k → (radicand v ^ k - 1) % (p:ℤ) = 0

theorem degree {P : (Ideal (𝓞 K))⁰} (h : Obstruction P)
    (hd : Module.finrank ℚ K = 59) {v : ℕ} {b : 𝓞 K} (hb : b^59 = radicand v)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hp : Nat.Prime p)
    (h59 : (59:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) :
    (∀ d : ℕ, 59 ∣ p^d-1 → f ∣ d*59) ∧ ((p^f-1).Coprime 59 → f ∣ 1) ∧ possible v p (p^f) := by
  let I := (P:Ideal (𝓞 K))
  have : I.IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have : Fact p.Prime := ⟨hp⟩
  have hc : Fintype.card (𝓞 K ⧸ I) = p^f := by
    rw [← hn,Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  let j := Ideal.Quotient.mk I
  have h59' : (59:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_ofNat j 59]
    exact fun e => h59 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hx : (j b)^59 = radicand v := by rw [← map_pow,hb,map_intCast]
  have hne : j b ≠ 0 := fun hz => hr' (by rw [← hx,hz,zero_pow (by decide : 59 ≠ 0)])
  have hfix := fixes_quotient hd hb j Ideal.Quotient.mk_surjective h59' hr'
  refine ⟨?_,?_,?_⟩
  · intro d hd'
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p (d*59))
    exact orbit hp hd' hne hx
  · intro hcop
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p 1)
    apply inj59 (by rwa [hc])
    dsimp only
    rw [←map_pow,hx,map_intCast]
  · intro k hk
    apply Int.emod_eq_zero_of_dvd
    apply (CharP.intCast_eq_zero_iff (𝓞 K ⧸ I) p _).mp
    rw [Int.cast_sub,Int.cast_one,Int.cast_pow,← hx,←pow_mul,← hk,← hc,
      FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

end Fermat559.Certificate
namespace Fermat559.Cert
open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]

theorem pb_minpoly (pb : PowerBasis ℚ K) (hd : pb.dim = 59)
    (hx : pb.gen^59 = 2) : minpoly ℚ pb.gen = X^59 - C 2 := by
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic pb.isIntegral_gen) (monic_X_pow_sub_C _ (by decide))
  · apply minpoly.dvd
    rw [map_sub,map_pow,aeval_X,hx,aeval_C,map_ofNat,sub_self]
  · rw [natDegree_X_pow_sub_C,pb.natDegree_minpoly,hd]

theorem pb_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 59)
    (hx : pb.gen^59 = 2) : Algebra.discr ℚ pb.basis = -(59^59*2^58) := by
  have hm := pb_minpoly pb hd hx
  have hg : Algebra.norm ℚ pb.gen = 2 := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm,hd,
      coeff_sub,coeff_X_pow,coeff_C_zero]
    norm_num
  rw [Algebra.discr_powerBasis_eq_norm,hm,derivative_sub,derivative_C,
    sub_zero,derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X,
    map_mul,Algebra.norm_natCast,map_pow,hg,pb.finrank,hd]
  norm_num

theorem field_discr_bound (pb : PowerBasis ℚ K) (hd : pb.dim = 59)
    (b : 𝓞 K) (hgen : pb.gen = (b:K)) (hb : b^59=2) :
    |discr K| ≤ 59^59 * 2^58 := by
  have hx : pb.gen^59 = 2 := by
    rw [hgen,RingOfIntegers.coe_eq_algebraMap, ←map_pow,hb,map_ofNat]
  let w : Fin pb.dim → 𝓞 K := fun i => b^i.val
  have hw : (fun i => (w i:K)) = pb.basis := by
    funext i
    rw [pb.basis_eq_pow,hgen]
    simp only [w, RingOfIntegers.coe_eq_algebraMap,map_pow]
  let E := Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans pb.finrank)
  have hk : Algebra.discr ℤ w = -(59^59*2^58) := by
    apply Int.cast_injective (α := ℚ)
    rw [Fermat511.NormCert.discr_of_int,hw,pb_discr pb hd hx]
    norm_num
  have h := Algebra.discr_of_matrix_vecMul E (E.toMatrix w)
  rw [E.toMatrix_map_vecMul,discr_eq_discr K E,hk] at h
  apply Int.le_of_dvd (by norm_num)
  rw [abs_dvd, ← dvd_neg, h]
  exact dvd_mul_left _ _

open Ideal
open Fermat529.Certificate (Obstruction)
open scoped nonZeroDivisors

/- Adapted from Anon16Fermat5p29.Part1Parity. -/
/-- In a finite group a nontrivial kernel of squaring gives a class outside
    its image. Minimize among all integral representatives of all such classes. -/
theorem minimal {c : ClassGroup (𝓞 K)} (hc : c^2 = 1) (hne : c ≠ 1) :
    ∃ P : (Ideal (𝓞 K))⁰, Obstruction P := by
  classical
  have nall : ¬ ∀ g : ClassGroup (𝓞 K), IsSquare g := by
    intro hall
    have hs : Function.Surjective (fun a : ClassGroup (𝓞 K) => a^2) := by
      intro g
      obtain ⟨a,ha⟩ := (hall g).exists_sq
      exact ⟨a,ha.symm⟩
    exact hne (Finite.injective_iff_surjective.mpr hs (hc.trans (one_pow 2).symm))
  obtain ⟨g,hg⟩ := not_forall.mp nall
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective g
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ¬ IsSquare (ClassGroup.mk0 J)
  have he : ∃ k, S k := ⟨_,I,rfl,hg⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  refine ⟨P,hbad,?_⟩
  intro J hj
  by_contra hn
  exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hn⟩

end Fermat559.Cert


namespace Fermat559.Certificate
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem possibilities (p f : ℕ) (hp : p.Prime) (hb : p^f ≤ 190000)
    (hf : 2 ≤ f ∧ f ≤ 29) (hn : ¬ 59 ∣ p-1) (hi : 59 ∣ p^f-1) :
    p = 353 ∧ f = 2 := by
  have he : ∀ a : Fin 436, ∀ d : Fin 30,
      2 ≤ d.val → a.val^d.val ≤ 190000 → ¬ 59 ∣ a.val-1 → 59 ∣ a.val^d.val-1 → a.val.Prime →
      a.val = 353 ∧ d.val = 2 := by decide +kernel
  have hl : p < 436 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hh := Nat.pow_le_pow_right hp.pos hf.1
    omega
  exact he ⟨p,hl⟩ ⟨f,by omega⟩ hf.1 hb hn hi hp
end Fermat559.Certificate

open Fermat529.Certificate (Relation)
/- Adapted from Anon16Fermat5p29 Part7CProof and Anon16Fermat5p43 CProof. -/

/-!
Principality certificates for the small primes in the pure field.

The tables contain integer vectors in the monomial basis for X^59 - 2.
The search factored norms of sparse signed polynomials, combined relations
by integer elimination and used units to reduce the sizes of generators.
Only the resulting vectors enter the proof. We check products by substituting
B = 2^232 and reducing modulo B^59 - 2. The coefficient bound in Enc.sound makes this substitution
injective on the differences occurring in the checks.

The data over 353 include one linear factor and 29 quadratic factors.
Every record certifies g h = p and g dividing a monic polynomial in b.
For the selected record h lies outside the prime ideal, so g lies inside.
The discriminant calculation shows that b generates the quotient by g.
The degree bound on the monic polynomial then forces equality of ideals.

For a linear prime the cofactor reduces to a multiple of the geometric
sum at the specified root. For higher degrees a combination of the
cofactors equals one modulo p, ensuring coverage of every prime above p.
-/

namespace Fermat559.CPack
open Finset
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 59) :
     Enc b ((c:R)*b^i) ((c:Z)*(base:Z)^i) c.natAbs
 | add {x y : R} {u v : Z} {n m : ℕ} :
     Enc b x u n → Enc b y v m → Enc b (x+y) (u+v) (n+m)
 | weaken {x : R} {u : Z} {n m : ℕ} : Enc b x u n → n ≤ m → Enc b x u m

theorem Enc.num (b : R) (p : ℕ) : Enc b (p:R) (p:Z) p := by
  simpa using Enc.atom (b:=b) (p:ℤ) 0 (by decide)

theorem Enc.neg (h : Enc b x u n) : Enc b (-x) (-u) n := by
  induction h with
  | atom c i hi => simpa using Enc.atom (b:=b) (-c) i hi
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb
  | weaken _ h ih => exact ih.weaken h

theorem Enc.sub (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x-y) (u-v) (n+m) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem base_pow : (base:Z)^59 = 2 := by
  rw [← Nat.cast_pow,show base^59 = modulus+2 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^59 = 2) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (2*n*m) := by
  induction h with
  | add _ _ ha hc =>
    rw [add_mul,add_mul,mul_add,add_mul]
    exact ha.add hc
  | weaken _ hl ih => exact ih.weaken (by gcongr)
  | atom c i hi =>
    induction k with
    | add _ _ ha hc =>
      rw [mul_add,mul_add,mul_add]
      exact ha.add hc
    | weaken _ hl ih => exact ih.weaken (by gcongr)
    | atom d j hj =>
      rw [mul_mul_mul_comm,←pow_add,mul_mul_mul_comm (c:Z),←pow_add,
        ← Int.cast_mul,← Int.cast_mul]
      by_cases ht : i+j < 59
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=59+(i+j-59) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*2) (i+j-59) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_ofNat,Int.cast_ofNat,show (2:ℤ).natAbs = 2 by decide,
          show c.natAbs*d.natAbs*2 = 2*c.natAbs*d.natAbs by ring] at he
        exact he

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 59, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 59, (f i:Z)*(base:Z)^i) = u := by
  induction h with
  | atom c j hj =>
    refine ⟨fun i => if j=i then c else 0, fun i => ?_,?_,?_⟩
    · dsimp only; split <;> simp
    · simp [ite_mul, hj]
    · simp [ite_mul, hj]
  | add _ _ ha hk =>
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,rfl⟩ := hk
    refine ⟨fun i => f i + g i,fun i =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)),?_,?_⟩ <;>
      simp [add_mul,Finset.sum_add_distrib]
  | weaken _ hl ih =>
    obtain ⟨f,hf,hx,hu⟩ := ih
    exact ⟨f,fun i => (hf i).trans hl,hx,hu⟩

def atBase (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * (base:ℤ)^i

theorem expand (f : ℕ → ℤ) (n : ℕ) :
    atBase f (n+1) = atBase (fun i => f (i+1)) n * base + f 0 := by
  simp [atBase,sum_range_succ',sum_mul,pow_succ,mul_assoc]

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^229) (n : ℕ) :
    2*(atBase f n).natAbs + 1 ≤ base^n := by
  induction n generalizing f with
  | zero => simp [atBase]
  | succ n ih =>
    rw [expand,pow_succ]
    have hl := Nat.mul_le_mul_right base (ih (fun i => f (i+1)) (fun i => hf _))
    apply le_trans _ hl
    have h := Int.natAbs_add_le (atBase (fun i => f (i+1)) n * base) (f 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have := hf 0
    unfold base at *
    omega

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^229) (n : ℕ)
    (he : atBase f n = 0) : (∑ i ∈ range n, (f i:R)*b^i) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [expand,add_eq_zero_iff_eq_neg'] at he
    have hd : (base:ℤ) ∣ f 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (lt_of_le_of_lt (hf 0) (by decide))
    rw [hz,eq_neg_iff_add_eq_zero,zero_add] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf _)
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rw [sum_range_succ',hz,Int.cast_zero,zero_mul,add_zero]
    simpa only [sum_mul,pow_succ,mul_assoc,zero_mul] using congrArg (· * b) hh

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^229) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 59 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 59
  rw [show base^59 = modulus+2 by decide] at ht
  have hm : 2 < modulus := by decide
  omega

end Fermat559.CPack


namespace Fermat559.CPack
variable {R : Type*} [CommRing R] {b : R} {n p a : ℕ}

def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * ones n

def digits (b : R) (a : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, u => ((u % (2*a):ℕ):R) - a + b * digits b a n (u/(2*a))

def packed (a n u : ℕ) : ℤ := (spread (2*a) n u:ℤ) - (a:ℤ)*ones n

theorem encDigits (b : R) (ha : 0 < a) (n i u : ℕ) (hi : i+n ≤ 59) :
    Enc b (digits b a n u * b^i) ((packed a n u:Z)*(base:Z)^i) (n*a) := by
  induction n generalizing u i with
  | zero =>
    simp only [digits,zero_mul,packed,spread,ones,Nat.cast_zero,mul_zero,sub_self,Int.cast_zero]
    simpa using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) ((u % (2*a):ℕ) - (a:ℤ)) i (by omega)
    have ht := Nat.mod_lt u (by omega : 0 < 2*a)
    have hh := (he.weaken (m:=a) (by omega)).add (ih (i+1) (u/(2*a)) (by omega))
    rw [digits,Nat.succ_mul,Nat.add_comm]
    simp only [packed,spread,ones,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Int.cast_sub,
      Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hh ⊢
    convert hh using 1 <;> ring_nf

theorem encVec (b : R) (ha : 0 < a) (u : ℕ) :
    Enc b (digits b a 59 u) ((spread (2*a) 59 u:Z) - (offset a:Z)) (59*a) := by
  have he := encDigits b ha 59 0 u (by decide)
  rw [packed,pow_zero,pow_zero,mul_one,mul_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,show ones 59 = ((base^59-1)/(base-1)) by decide] at he
  rwa [offset,Nat.cast_mul]

def geo (b : R) (p r : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, c => (c:R) * b^n + geo b p r n (c*r % p)

theorem encGeo (b : R) (r c : ℕ) (hn : n ≤ 59) (hc : c < p) :
    Enc b (geo b p r n c) ((series p r n c):Z) (n*p) := by
  induction n generalizing c with
  | zero => simpa [geo,series] using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) (c:ℤ) n (by omega)
    rw [Int.cast_natCast,Int.cast_natCast,Int.natAbs_natCast] at he
    rw [geo,series,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.succ_mul,add_comm (n*p)]
    exact (he.weaken hc.le).add (ih _ (by omega) (Nat.mod_lt _ (by omega)))

set_option maxHeartbeats 1500000 in
theorem line_identity (hb : b^59 = 2) {r c d u v : ℕ} (hp : p ≤ 190000) (hc : c < p)
    (ha : 0 < a) (ha' : a ≤ 2^95) (hd : 0 < d) (hd' : d ≤ 2^95)
    (ok : line p r c a d u v = true) :
    digits b a 59 u * (geo b p r 59 c + p * digits b d 59 v) = (p:R) := by
  have h := ((encVec b ha u).mul hb ((encGeo b r c (by decide : 59 ≤ 59) hc).add
    ((Enc.num b p).mul hb (encVec b hd v)))).sub (Enc.num b p)
  unfold line at ok
  simp only [beq_iff_eq] at ok
  have e := (ZMod.natCast_eq_natCast_iff _ _ modulus).mpr ok
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have he : ((spread (2*a) 59 u:Z) - (offset a:Z)) *
      ((series p r 59 c:Z) + p * ((spread (2*d) 59 v:Z) - (offset d:Z))) - (p:Z) = 0 := by
    linear_combination e
  rw [he] at h
  apply sub_eq_zero.mp (h.sound _)
  apply le_trans (b:=2*(59*2^95)*(59*190000 + 2*190000*(59*2^95)) + 190000)
  · gcongr
  · decide

end Fermat559.CPack


namespace Fermat559.CPack
open NumberField Polynomial Ideal Fermat559.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}
variable {p f : ℕ} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem generated (hd : Module.finrank ℚ E = 59) (hb : b^59 = 2)
    {S : Type*} [CommRing S] [Nontrivial S] [Fact p.Prime] [CharP S p] [Algebra (ZMod p) S]
    (j : 𝓞 E →+* S) (hj : Function.Surjective j) (hp : p ≠ 2) (hq : p ≠ 59) :
    Algebra.adjoin (ZMod p) ({j b} : Set S) = ⊤ := by
  let A := Algebra.adjoin (ZMod p) ({j b} : Set S)
  have hx : b^59 = radicand 0 := by simpa [radicand] using hb
  obtain ⟨pb,he,hg⟩ := pureBasis hd hx
  have hi : IsIntegral ℤ pb.gen := hg.symm ▸ b.prop
  have he' : pb.gen^59 = (2:ℤ) := by
    rw [hg,RingOfIntegers.coe_eq_algebraMap,← map_pow,hb,map_ofNat,Int.cast_ofNat]
  have hmem {z : E} (hz : z ∈ Algebra.adjoin ℤ ({(b:E)} : Set E)) :
      ∃ t : 𝓞 E, (t:E) = z ∧ j t ∈ A := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨b,hx.symm,Algebra.subset_adjoin (Set.mem_singleton _)⟩
    | algebraMap r =>
      refine ⟨r,?_,?_⟩
      · rw [RingOfIntegers.coe_eq_algebraMap,map_intCast,eq_intCast]
      · rw [map_intCast]; exact intCast_mem A r
    | add _ _ _ _ ih ik =>
      obtain ⟨u,rfl,hu⟩ := ih
      obtain ⟨v,rfl,hv⟩ := ik
      exact ⟨u+v,rfl,by rw [map_add]; exact A.add_mem hu hv⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨u,rfl,hu⟩ := ih
      obtain ⟨v,rfl,hv⟩ := ik
      exact ⟨u*v,rfl,by rw [map_mul]; exact A.mul_mem hu hv⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hj x
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hi y.prop
  rw [pure_discr pb he he',neg_smul,neg_mem_iff,hg,Algebra.smul_def,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast,Int.cast_ofNat] at h
  obtain ⟨t,ht,hm⟩ := hmem h
  have ht' : t = (59^59 * 2^58) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow,
      map_ofNat,map_ofNat]
    rfl
  let k : ZMod p := 59^59 * 2^58
  have nz {q : ℕ} (h : q.Prime) (hn : p ≠ q) : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => hn ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp hh)
  have nk : k ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by simpa using nz (by decide : Nat.Prime 59) hq))
    (pow_ne_zero _ (by simpa using nz Nat.prime_two hp))
  have hm' : algebraMap (ZMod p) S k * j y ∈ A := by
    simpa only [k,ht',map_mul,map_pow,map_ofNat] using hm
  have hh := A.mul_mem (A.algebraMap_mem k⁻¹) hm'
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nk,map_one,one_mul] at hh
  exact hh

set_option maxHeartbeats 1200000 in
theorem principal (hd : Module.finrank ℚ E = 59) (hb : b^59 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 59)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p^f)
    {g h : 𝓞 E} (he : g*h = p) (hh : h ∉ (P:Ideal (𝓞 E)))
    (A : ℤ[X]) (ha : A.Monic) (hf : A.natDegree ≤ f) (hg : g ∣ aeval b A) :
    Relation P := by
  let I := Ideal.span {g}
  have hi : I ≤ (P:Ideal (𝓞 E)) := (Ideal.span_singleton_le_iff_mem _).mpr
    (((Ideal.isPrime_of_prime hP).mem_or_mem (he.symm ▸ hm : g*h ∈ (P:Ideal (𝓞 E)))).resolve_right hh)
  have ip : (p:𝓞 E) ∈ I := Ideal.mem_span_singleton.mpr ⟨h,he.symm⟩
  have ine : I ≠ ⊥ := by
    intro h0
    rw [h0,Ideal.mem_bot] at ip
    exact hp.ne_zero (by exact_mod_cast ip)
  let S := 𝓞 E ⧸ I
  let j := Ideal.Quotient.mk I
  let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (fun e => (Ideal.isPrime_of_prime hP).ne_top (top_unique (e ▸ hi)))
  let : Fact p.Prime := ⟨hp⟩
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast j]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ip)
  let : Algebra (ZMod p) S := ZMod.algebra _ _
  let : Finite S := Ring.HasFiniteQuotients.finiteQuotient ine
  have hgen := generated hd hb j Ideal.Quotient.mk_surjective h2 hq
  have hint := IsIntegral.of_finite (ZMod p) (j b)
  have hav : aeval (j b) (A.map (algebraMap ℤ (ZMod p))) = 0 := by
    have h0 : j (aeval b A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr hg)
    rw [aeval_def,eval₂_map]
    rw [aeval_def,hom_eval₂] at h0
    convert h0 using 2
    exact RingHom.ext_int _ _
  have hcard : absNorm I ≤ absNorm (P:Ideal (𝓞 E)) := by
    rw [hn,Ideal.absNorm_eq_natCard]
    change Nat.card S ≤ p^f
    rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card,
      (PowerBasis.ofAdjoinEqTop hint hgen).finrank,PowerBasis.ofAdjoinEqTop_dim]
    exact Nat.pow_le_pow_right hp.pos ((natDegree_le_of_dvd (minpoly.dvd _ _ hav)
      (ha.map _).ne_zero).trans (natDegree_map_le.trans hf))
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hi
  have hj := congrArg absNorm hJ
  rw [map_mul] at hj
  have hpos : 0 < absNorm J := Nat.pos_of_mul_pos_left (hj ▸ Ideal.absNorm_pos_of_nonZeroDivisors
    (⟨I,mem_nonZeroDivisors_of_ne_zero ine⟩ : (Ideal (𝓞 E))⁰))
  have hle : absNorm J ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (absNorm_pos_of_nonZeroDivisors P)
    rw [← hj,mul_one]
    exact hcard
  rw [Ideal.absNorm_eq_one_iff.mp (show absNorm J = 1 by omega), Ideal.mul_top] at hJ
  left
  rw [(ClassGroup.mk0_eq_one_iff P.prop).mpr ⟨g,hJ.symm⟩]
  exact ⟨1,(one_mul 1).symm⟩

end Fermat559.CPack


namespace Fermat559.CPack
open Polynomial NumberField Ideal Fermat559.Certificate
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] {b x y : R} {n m p f u v : ℕ}

theorem Enc.eq (hx : Enc b x (u:Z) n) (hy : Enc b y (v:Z) m)
    (h : u % modulus = v % modulus) (hl : n+m ≤ 2^229) : x = y := by
  have hz := hx.sub hy
  rw [(ZMod.natCast_eq_natCast_iff _ _ modulus).mpr h, sub_self] at hz
  exact sub_eq_zero.mp (hz.sound hl)

def elem (b : R) := digits b radius 59

theorem encWord (b : R) (u : ℕ) : Enc b (elem b u) (word u:Z) (59*radius) := by
  rw [word,Nat.cast_sub ((show offset radius ≤ modulus by decide).trans (Nat.le_add_left _ _)),Nat.cast_add,ZMod.natCast_self,add_zero]
  exact encVec b (by decide : 0 < radius) _

theorem encMonic (b : R) (hn : n ≤ 4) (u : ℕ) :
    Enc b (b^n + digits b 512 n u) (monicWord n u:Z) (1+n*512) := by
  have hx := encDigits b (by decide : 0 < 512) n 0 u (by omega)
  rw [pow_zero,pow_zero,mul_one,mul_one,packed,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hx
  have ha := Enc.atom (b:=b) 1 n (by omega)
  rw [Int.cast_one,Int.cast_one,one_mul,one_mul,Int.natAbs_one] at ha
  have he : (base^n-1)/(base-1) = ones n := by interval_cases n <;> decide
  have hl : 512 * ones n ≤ modulus := by interval_cases n <;> decide
  rw [monicWord,he,Nat.cast_sub (hl.trans (Nat.le_add_left _ _)),Nat.cast_add,
    ZMod.natCast_self,add_zero,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,add_sub_assoc]
  exact ha.add hx

noncomputable def poly : ℕ → ℕ → ℤ[X]
  | 0, _ => 0
  | n+1,u => C ((u % 1024:ℕ) - (512:ℤ)) + X * poly n (u/1024)

theorem poly_deg (n u : ℕ) : (poly n u).degree < n := by
  induction n generalizing u with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos n)
    · rw [degree_mul,degree_X,Nat.cast_succ,add_comm (1:WithBot ℕ)]
      exact WithBot.add_lt_add_right (by simp) (ih _)

theorem poly_val (b : R) (n u : ℕ) : aeval b (poly n u) = digits b 512 n u := by
  induction n generalizing u with
  | zero => simp [poly,digits]
  | succ n ih =>
    rw [poly,digits,map_add,aeval_C,map_mul,aeval_X,ih,algebraMap_int_eq,
      Int.coe_castRingHom]
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat]

def dotAt (b : R) : List HighRow → R
  | [] => 0
  | r::rs => elem b r.weight * elem b r.cofac + dotAt b rs

theorem encDot (hb : b^59 = 2) (rs : List HighRow) :
    Enc b (dotAt b rs) (dot rs:Z) (rs.length * (2*(59*radius)*(59*radius))) := by
  induction rs with
  | nil => simpa [dot,dotAt] using Enc.num b 0
  | cons r rs ih =>
    rw [dotAt,dot,Nat.cast_add,Nat.cast_mul,List.length_cons,Nat.succ_mul,add_comm (rs.length*_)]
    exact ((encWord b _).mul hb (encWord b _)).add ih

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem highPrincipal (hd : Module.finrank ℚ E = 59) (hb : z^59 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 59) (hl : p ≤ 707) (hf : f ≤ 4)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p^f) (ok : HasRows p f) : Relation P := by
  obtain ⟨rs,t,hs⟩ := ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hs
  have hsum : dotAt z rs = 1 + p * elem z t := by
    have right := (Enc.num z 1).add ((Enc.num z p).mul hb (encWord z t))
    rw [Nat.cast_one,Nat.cast_one] at right
    refine (encDot hb rs).eq (m:=1+2*p*(59*radius)) (v:=1+p*word t) ?_ hs.2 ?_
    · rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]; exact right
    · have := hs.1.1; unfold radius; omega
  have hex : ∃ r ∈ rs, elem z r.cofac ∉ (P:Ideal (𝓞 E)) := by
    by_contra! hall
    have aux (s : List HighRow) (hs : ∀ r ∈ s, elem z r.cofac ∈ (P:Ideal (𝓞 E))) :
        dotAt z s ∈ (P:Ideal (𝓞 E)) := by
      induction s with
      | nil => exact zero_mem _
      | cons r s ih =>
        exact add_mem (Ideal.mul_mem_left _ _ (hs _ (by simp))) (ih fun r hr => hs r (by simp [hr]))
    have ha := aux rs hall
    rw [hsum] at ha
    exact (Ideal.isPrime_of_prime hP).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using sub_mem ha (Ideal.mul_mem_right (elem z t) _ hm)))
  obtain ⟨r,hr,hh⟩ := hex
  have hv := hs.1.2 r hr
  simp only [HighRow.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hdg := hv.1.1.2.trans hf
  have he : elem z r.gen * elem z r.cofac = (p:𝓞 E) := by
    have hx := (encWord z r.gen).mul hb (encWord z r.cofac)
    rw [← Nat.cast_mul] at hx
    exact hx.eq (Enc.num z p) hv.1.2 (by unfold radius; omega)
  have he' : (z^r.degree + digits z 512 r.degree r.coeff) * elem z r.cofac =
      (p:𝓞 E) * elem z r.quot := by
    have hx := (encMonic z hdg r.coeff).mul hb (encWord z r.cofac)
    have hy := (Enc.num z p).mul hb (encWord z r.quot)
    rw [← Nat.cast_mul] at hx hy
    exact hx.eq hy hv.2 (by unfold radius; omega)
  apply principal hd hb hp h2 hq hP hm hn he hh (X^r.degree + poly r.degree r.coeff)
    (monic_X_pow_add (poly_deg _ _))
  · apply le_trans (natDegree_add_le _ _)
    rw [natDegree_X_pow]
    exact max_le hv.1.1.2 ((natDegree_le_of_degree_le (poly_deg _ _).le).trans hv.1.1.2)
  · rw [map_add,aeval_X_pow,poly_val]
    refine ⟨elem z r.quot,mul_right_cancel₀ (show elem z r.cofac ≠ 0 from fun hz => hh (by rw [hz]; exact zero_mem _)) ?_⟩
    rw [he',mul_right_comm _ (elem z r.quot),he]


end Fermat559.CPack
namespace Fermat559.CPack
open Polynomial Fermat559.Certificate

variable {p r t lo : ℕ} {ts : List ℕ}

theorem nonresidue (hp : p.Prime) (h : possible 0 p p) (hd : (p-1) % 59 = 0) :
    2^((p-1)/59) % p = 1 := by
  have he := Int.dvd_of_emod_eq_zero (h ((p-1)/59)
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm)
  have hx : (1:ℤ) ≡ ((2:ℕ)^((p-1)/59):ℕ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa [radicand] using he
  have ha := Int.natCast_modEq_iff.mp hx
  change 1 % p = 2^((p-1)/59) % p at ha
  exact ha.symm.trans (Nat.mod_eq_of_lt hp.one_lt)

theorem asc (h : ascending p lo ts = true) :
    (ts.map (· % p)).Pairwise (· < ·) ∧
    ∀ r ∈ ts.map (· % p), lo < r ∧ ∃ t, row p r t = true := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    rw [ascending,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hw,hr⟩ := ih h.2
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨⟨fun r h => (hr r h).1,hw⟩,?_⟩
    intro r hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨h.1.1,_,h.1.2⟩
    · exact ⟨h.1.1.trans (hr _ hm).1,(hr _ hm).2⟩

variable {F : Type*} [Field F] [CharP F p] {x : F}

theorem row_root (hr : row p r t = true) : (r:F)^59 = 2 := by
  simp only [row,Bool.and_eq_true,beq_iff_eq] at hr
  rw [← Nat.cast_pow,CharP.cast_eq_mod F p,hr.1.1,Nat.cast_ofNat]

theorem split_coverage (hp : p.Prime) (hx : x^59 = 2)
    (ht : ts.length = 59) (ha : ascending p 0 ts = true) :
    ∃ r t, row p r t = true ∧ x = r := by
  classical
  let s := ts.map (· % p)
  obtain ⟨hpair,hr⟩ := asc ha
  let g : ℕ → F := fun a => (a:F)
  have hil : ∀ a ∈ s, a < p := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ hp.pos
  have hi : Set.InjOn g (↑s.toFinset) := by
    intro a ha c hc he
    exact ((CharP.natCast_eq_natCast F p).mp he).eq_of_lt_of_lt
      (hil a (List.mem_toFinset.mp ha)) (hil c (List.mem_toFinset.mp hc))
  let A := (X^59 - C 2 : F[X])
  have ha0 : A ≠ 0 := (monic_X_pow_sub_C (2:F) (by decide : 59 ≠ 0)).ne_zero
  have hm (a : F) : a ∈ A.roots.toFinset ↔ a^59 = 2 := by
    rw [Multiset.mem_toFinset,mem_roots ha0,IsRoot.def]
    simp [A,sub_eq_zero]
  have he : s.toFinset.image g = A.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro a hh
      obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨t,ht⟩ := (hr r (List.mem_toFinset.mp h)).2
      exact (hm _).mpr (row_root ht)
    · rw [Finset.card_image_of_injOn hi,List.toFinset_card_of_nodup hpair.nodup,
        List.length_map,ht]
      exact A.roots.toFinset_card_le.trans ((card_roots' A).trans
        (natDegree_X_pow_sub_C (2:F)).le)
  have hxm := (hm x).mpr hx
  rw [← he] at hxm
  obtain ⟨r,h,he⟩ := Finset.mem_image.mp hxm
  obtain ⟨t,ht⟩ := (hr r (List.mem_toFinset.mp h)).2
  exact ⟨r,t,ht,he.symm⟩

theorem coverage [Fintype F] (hp : p.Prime) (hq : p ≠ 59) (hx : x^59 = 2)
    (hn : Fintype.card F = p) (hpos : possible 0 p p) (hv : valid p ts = true) :
    ∃ r t, row p r t = true ∧ x = r := by
  cases ts with
  | nil =>
    simp only [valid,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hv
    obtain ⟨hd,hn⟩ := hv.resolve_left hq
    exact (hn (nonresidue hp hpos hd)).elim
  | cons d ts =>
    cases ts with
    | nil =>
      simp only [valid,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
        decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hl,hh⟩,hd⟩|⟨hd,hr⟩
      · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)
        omega
      · have hc : (Fintype.card F-1).Coprime 59 := by
          rw [hn,Nat.coprime_comm,(by decide : Nat.Prime 59).coprime_iff_not_dvd]
          exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
        exact ⟨_,_,hr,inj59 hc (hx.trans (row_root hr).symm)⟩
    | cons e ts =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
      exact split_coverage hp hx hv.1 hv.2

end Fermat559.CPack


namespace Fermat559.CPack
open Polynomial NumberField Ideal Fermat559.Certificate
open scoped nonZeroDivisors
variable {R S : Type*} [CommRing R] [CommRing S] {p r c : ℕ} {b : R}

theorem cast_rem (hz : (p:S) = 0) (n : ℕ) : ((n % p:ℕ):S) = (n:S) := by
  have h := congrArg (Nat.cast : ℕ → S) (Nat.mod_add_div n p)
  simpa only [Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero] using h

theorem geo_mul (j : R →+* S) (hz : (p:S) = 0) (n : ℕ) :
    (j b - r) * j (geo b p r n c) = (c:S) * (j b ^ n - (r:S)^n) := by
  induction n generalizing c with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,map_add,map_mul,map_natCast,map_pow,mul_add,ih,cast_rem hz,Nat.cast_mul]
    ring

theorem geo_eval (j : R →+* S) (hz : (p:S) = 0) (hr : j b = r) (n : ℕ) :
    j (geo b p r (n+1) c) = ((n:S)+1) * c * (r:S)^n := by
  induction n generalizing c with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,map_add,map_mul,map_natCast,map_pow,hr,ih,cast_rem hz,Nat.cast_mul,Nat.cast_succ]
    ring

theorem linear_dvd [IsDomain R] (hb : b^59 = 2) (hr : r^59 % p = 2)
    {g w : R} (h : g * (geo b p r 59 c + p*w) = (p:R)) (hn : (p:R) ≠ 0) :
    g ∣ b - r := by
  let I := Ideal.span {(p:R)}
  let j := Ideal.Quotient.mk I
  have hz : (p:R ⧸ I) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm : (p:R) ∣ (b-r)*(geo b p r 59 c + p*w) := by
    rw [← Ideal.mem_span_singleton]
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    rw [map_mul,map_sub,map_natCast,map_add,map_mul,map_natCast,hz,zero_mul,add_zero,
      geo_mul j hz,←map_pow,hb,map_ofNat,←Nat.cast_pow,←cast_rem hz (r^59),hr,Nat.cast_ofNat,
      sub_self,mul_zero]
  obtain ⟨t,ht⟩ := hm
  have hu : geo b p r 59 c + p*w ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact hn h.symm
  exact ⟨t,mul_right_cancel₀ hu (by rw [ht,mul_right_comm g t,h])⟩

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1500000 in
theorem linearPrincipal (allRows : Good 3 190001) (hd : Module.finrank ℚ E = 59) (hb : z^59 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 59) (hl : p ≤ 190000)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p) (hpos : possible 0 p p) : Relation P := by
  let I := (P : Ideal (𝓞 E))
  let : I.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let F := 𝓞 E ⧸ I
  let : Field F := Ideal.Quotient.field I
  let : Finite F := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype F := Fintype.ofFinite _
  let j := Ideal.Quotient.mk I
  have hz : (p:F) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  have hcard : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
    exact hn
  have hx : (j z)^59 = 2 := by rw [← map_pow,hb,map_ofNat]
  have h3 := hp.two_le
  obtain ⟨ts,ht⟩ := allRows p (by omega) (by omega) (Nat.odd_iff.mp (hp.odd_of_ne_two h2))
  obtain ⟨r,t,hr,hzr⟩ := coverage hp hq hx hcard hpos ht
  have bounds (i : ℕ) : 0 < scale (i % 128) ∧ scale (i % 128) ≤ 2^95 := by
    unfold scale
    split
    · constructor <;> omega
    · exact ⟨by positivity, Nat.pow_le_pow_right (by decide) (by omega)⟩
  let a := scale ((t/p) % 128)
  let d := scale ((t/p/128) % 128)
  let c := t % p
  have hc : c < p := Nat.mod_lt _ hp.pos
  simp only [row,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hr
  have he := line_identity (a:=a) (d:=d) hb hl hc
    (bounds (t/p)).1 (bounds (t/p)).2 (bounds (t/p/128)).1 (bounds (t/p/128)).2 hr.2
  have hne : (c:F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact fun h => (show c ≠ 0 from hr.1.2) (Nat.eq_zero_of_dvd_of_lt h hc)
  have h59 : (59:F) ≠ 0 := by
    have hn : ((59:ℕ):F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact fun h => hq ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 59)).mp h)
    simpa using hn
  have hzr0 : (r:F) ≠ 0 := by
    intro e
    have hz2 : (2:F) = 0 := by rw [←hx,hzr,e,zero_pow (by decide : 59 ≠ 0)]
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using hz2)))
  refine principal hd hb hp h2 hq hP hm (f:=1) (by simpa using hn) he ?_
    (X - C (r:ℤ)) (monic_X_sub_C _) (natDegree_X_sub_C _).le ?_
  · intro ha
    have hn' := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr ha
    rw [map_add,map_mul,map_natCast,hz,zero_mul,add_zero,geo_eval j hz hzr 58] at hn'
    have h59' : ((58:ℕ):F)+1 ≠ 0 := by norm_num; exact h59
    exact mul_ne_zero (mul_ne_zero h59' hne) (pow_ne_zero _ hzr0) hn'
  · rw [map_sub,aeval_X,aeval_C,map_natCast]
    exact linear_dvd hb hr.1.1 he (by exact_mod_cast hp.ne_zero)

end Fermat559.CPack

namespace Fermat559.CPack

/- The first six generators are the cyclotomic polynomials at the pure
   generator for indices 2, 4, 3, 10, 12, 8 respectively. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem firstRows : Good 3 19 :=
  batch 8 0x53e65a9588bfcc0
  [[0x300000000000000300000000000000000000000000009c00e],
   [0x500000000000000baaaaaaaaaaaaaaaaaaaaaaaaaab10c030],
   [0x7000000000000019aaaaaaaaaaaaaaaaaaaaaaaaaaba3c05f],
   [0x755555555555559eaaaaaaaaaaaaaaaaaaaaaaaaac2cfc0cc],
   [0xa6666666666666ccaaaaaaaaaaaaaaaaaaaaaaaaad254c125],
   [0x66000000000000005aaaaaaaaaaaaaaaaaaaaaaaaaf302c16d]] (by decide +kernel)

theorem allRows : Good 3 190001 := join firstRows tailRows

end Fermat559.CPack

namespace F559Curve
open Fermat559.CPack
open NumberField IsDedekindDomain Ideal Fermat559.Certificate
open Fermat529.Certificate (Obstruction Relation)
open scoped nonZeroDivisors
local instance : Fact (Irreducible f) := ⟨irr⟩

theorem small_obstruction {P : (Ideal (𝓞 T))⁰} (h : Obstruction P) :
    absNorm (P : Ideal (𝓞 T)) ≤ 190000 := by
  obtain ⟨pb,hd,hg⟩ := pureBasis dim (x := betaInt) (v := 0)
    (by simpa [radicand] using betaInt_pow)
  exact Fermat559.Bounds.least_pure dim
    (Fermat559.Cert.field_discr_bound pb hd betaInt hg betaInt_pow) h

/-- For every degree-one prime, give a norm relation excluding minimality.
    The last condition filters primes congruent to one modulo 59. -/
theorem linear_relations {P : (Ideal (𝓞 T))⁰} {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hp59 : p ≠ 59) (hb : p ≤ 190000)
    (hP : Prime (P:Ideal (𝓞 T))) (hm : (p:𝓞 T) ∈ (P:Ideal (𝓞 T)))
    (hn : absNorm (P:Ideal (𝓞 T)) = p) (hpos : possible 0 p p) : Relation P := by
  exact linearPrincipal allRows dim betaInt_pow hp hp2 hp59 hb hP hm hn hpos

set_option maxRecDepth 5000 in
/-- The quadratic factors of X^59-2 over the field with 353 elements
    account for every remaining candidate. -/
theorem quadratic_relations {P : (Ideal (𝓞 T))⁰}
    (hP : Prime (P:Ideal (𝓞 T))) (hm : (353:𝓞 T) ∈ (P:Ideal (𝓞 T)))
    (hn : absNorm (P:Ideal (𝓞 T)) = 353^2) : Relation P := by
  exact highPrincipal (p:=353) (f:=2) (P:=P) dim betaInt_pow (by decide) (by decide) (by decide)
    (by decide) (by decide : 2 ≤ 4) hP (by simpa only [Nat.cast_ofNat] using hm) hn high353

theorem no_obstruction {P : (Ideal (𝓞 T))⁰}
    (h : Obstruction P) : False := by
  let w : HeightOneSpectrum (𝓞 T) :=
    ⟨P,Ideal.isPrime_of_prime h.prime,nonZeroDivisors.coe_ne_zero P⟩
  have h59 : (59:𝓞 T) ∉ (P:Ideal (𝓞 T)) := by
    intro hm
    have ht : span {(59 : 𝓞 T)} = (P : Ideal (𝓞 T))^59 := (ram59 w hm).2
    have he : ClassGroup.mk0 P ^ 59 = 1 := by
      rw [← map_pow, SubmonoidClass.mk_pow]
      exact (ClassGroup.mk0_eq_one_iff (pow_mem P.prop 59)).mpr ⟨_,ht.symm⟩
    apply h.bad
    refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 P ^ 30,?_⟩
    rw [← pow_mul,show 30*2=59+1 by decide,pow_succ,he,one_mul]
  have h2 : (2:𝓞 T) ∉ (P:Ideal (𝓞 T)) := by
    intro hm
    have eq : dyadic.asIdeal = w.asIdeal := by
      apply dyadic.isMaximal.eq_of_le w.isPrime.ne_top
      change Ideal.span {betaInt} ≤ w.asIdeal
      rw [Ideal.span_singleton_le_iff_mem]
      exact w.isPrime.mem_of_pow_mem 59 (by rw [betaInt_pow]; exact hm)
    have he : ClassGroup.mk0 P = 1 :=
      (ClassGroup.mk0_eq_one_iff P.prop).mpr ⟨betaInt,eq.symm⟩
    exact h.bad (by rw [he]; exact ⟨1,by simp⟩)
  obtain ⟨p,k,hp,hm,hl,hu,hn⟩ := norm_power h dim
  have hb := small_obstruction h
  rw [hn] at hb
  have hp2 : p ≠ 2 := by rintro rfl; exact h2 (by simpa using hm)
  have hp59 : p ≠ 59 := by rintro rfl; exact h59 (by simpa using hm)
  obtain ⟨hd,hc,hpos⟩ := Fermat559.Certificate.degree h dim (b := betaInt) (v := 0)
    (by simpa [radicand] using betaInt_pow) hm hp h59 (by simpa [radicand] using h2) hn
  apply h.excludes
  by_cases hk : k = 1
  · subst k
    rw [pow_one] at hn hb hpos
    exact linear_relations hp hp2 hp59 hb h.prime hm hn hpos
  have hnd : ¬ 59 ∣ p-1 := by
    intro hdv
    have hv := hd 1 (by simpa using hdv)
    rw [one_mul] at hv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 59)).mp hv with rfl | rfl <;> omega
  have hdv : 59 ∣ p^k-1 := by
    by_contra he
    exact hk (Nat.eq_one_of_dvd_one (hc
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 59)).mpr he).symm))

  obtain ⟨rfl,rfl⟩ := possibilities p k hp hb ⟨by omega,hu⟩ hnd hdv
  exact quadratic_relations h.prime (by simpa only [Nat.cast_ofNat] using hm) hn

theorem odd_class : Odd (classNumber T) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card (G := ClassGroup (𝓞 T)) 2 (even_iff_two_dvd.mp he)
  have hs : x^2 = 1 := hx ▸ pow_orderOf_eq_one x
  have hne : x ≠ 1 := fun he => by rw [he,orderOf_one] at hx; contradiction
  obtain ⟨P,h⟩ := Fermat559.Cert.minimal hs hne
  exact no_obstruction h

end F559Curve
