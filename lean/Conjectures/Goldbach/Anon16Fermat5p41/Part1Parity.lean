import Conjectures.Goldbach.Anon16Fermat5p41.Part1Field

namespace Fermat541.Certificate
open NumberField Ideal
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-- A smallest integral ideal whose class is outside the image of squaring. -/
structure Obstruction (P : (Ideal (𝓞 K))⁰) : Prop where
  bad : ¬IsSquare (ClassGroup.mk0 P)
  least : ∀ J : (Ideal (𝓞 K))⁰, absNorm (J:Ideal (𝓞 K)) < absNorm (P:Ideal (𝓞 K)) →
    IsSquare (ClassGroup.mk0 J)

variable {P : (Ideal (𝓞 K))⁰}

theorem Obstruction.prime (h : Obstruction P) : Prime (P:Ideal (𝓞 K)) := by
  have hunit : ¬ IsUnit (P:Ideal (𝓞 K)) := by
    intro hu
    have he : P = 1 := Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
    apply h.bad
    rw [he, map_one]
    exact ⟨1,(one_mul 1).symm⟩
  refine UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_iff.mpr ⟨hunit,?_⟩)
  intro I J he
  by_contra! hne
  have hp := absNorm_pos_of_nonZeroDivisors P
  rw [he,map_mul] at hp
  have hi := Nat.pos_of_mul_pos_right hp
  have hj := Nat.pos_of_mul_pos_left hp
  have hi' : 1 < absNorm I := lt_of_le_of_ne hi
    (Ne.symm fun hx => hne.1 (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp hx)))
  have hj' : 1 < absNorm J := lt_of_le_of_ne hj
    (Ne.symm fun hx => hne.2 (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp hx)))
  let i : (Ideal (𝓞 K))⁰ := ⟨I,absNorm_pos_iff_mem_nonZeroDivisors.mp hi⟩
  let j : (Ideal (𝓞 K))⁰ := ⟨J,absNorm_pos_iff_mem_nonZeroDivisors.mp hj⟩
  have si := h.least i (by
    rw [he,map_mul]
    exact (mul_one (absNorm I)).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hj' hi))
  have sj := h.least j (by
    rw [he,map_mul]
    exact (one_mul (absNorm J)).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hi' hj))
  apply h.bad
  rw [show P = i*j from Subtype.ext he, map_mul]
  exact si.mul sj

/-- A certificate may use an arbitrary square multiplier. The residual ideal
    need only have smaller norm, and need not be principal. -/
theorem Obstruction.norm_lower (h : Obstruction P) (J : (Ideal (𝓞 K))⁰)
    (a : 𝓞 K) (ha : a ≠ 0) (hm : a ∈ (P:Ideal (𝓞 K)) * (J:Ideal (𝓞 K))^2) :
    absNorm (P:Ideal (𝓞 K))^2 * absNorm (J:Ideal (𝓞 K))^2 ≤
      (Algebra.norm ℤ a).natAbs := by
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hn : (Algebra.norm ℤ a).natAbs =
      absNorm (P:Ideal (𝓞 K)) * absNorm (J:Ideal (𝓞 K))^2 * absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, map_mul, map_pow]
  have hi : I ≠ 0 := by
    intro hz
    rw [hz,mul_zero,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] at hI
    exact ha hI
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  have hcl : ClassGroup.mk0 P = (ClassGroup.mk0 (J^2*A))⁻¹ := by
    apply ClassGroup.mk0_eq_mk0_inv_iff.mpr
    exact ⟨a,ha,(mul_assoc _ _ _).symm.trans hI.symm⟩
  rw [hn, sq (absNorm (P:Ideal (𝓞 K))), mul_right_comm (absNorm (P:Ideal (𝓞 K))) _ _]
  apply Nat.mul_le_mul_left
  by_contra! hlt
  apply h.bad
  rw [hcl, map_mul, map_pow]
  exact (IsSquare.mul ⟨_,sq _⟩ (h.least A hlt)).inv


theorem Obstruction.norm_power (h : Obstruction P) (hd : Module.finrank ℚ K = 41) :
    ∃ p f : ℕ, Nat.Prime p ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
      1 ≤ f ∧ f ≤ 20 ∧ absNorm (P:Ideal (𝓞 K)) = p^f := by
  have : (P:Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
  refine ⟨p,f,hp,hm,hf,?_,he⟩
  have hl := h.norm_lower 1 (p:𝓞 K) (by exact_mod_cast hp.ne_zero) (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using hm)
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,he,←pow_mul,
    ← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast, RingOfIntegers.rank,hd] at hl
  have := (pow_le_pow_iff_right₀ hp.one_lt).mp hl
  omega


end Fermat541.Certificate
namespace Fermat541.Certificate

open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]
variable {F : Type*} [Field F]

def radicand (v : ℕ) : ℤ := 2*5^v

theorem pureBasis (hd : Module.finrank ℚ K = 41) {v : ℕ} {x : 𝓞 K}
    (hx : x^41 = (radicand v : 𝓞 K)) :
    ∃ pb : PowerBasis ℚ K, pb.dim = 41 ∧ pb.gen = (x:K) := by
  have hi : Irreducible (X^41 - C (radicand v : ℚ)) := by
    apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 41)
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
  let f := X^41 - C (radicand v : ℚ)
  let : Fact (Irreducible f) := ⟨hi⟩
  let pb := AdjoinRoot.powerBasis hi.ne_zero
  have hpd : pb.dim = 41 := (AdjoinRoot.powerBasis_dim hi.ne_zero).trans (natDegree_X_pow_sub_C _)
  have hmon : f.Monic := monic_X_pow_sub_C _ (by decide)
  have he : minpoly ℚ pb.gen = f := by
    rw [show pb.gen = AdjoinRoot.root f from AdjoinRoot.powerBasis_gen _]
    have h := AdjoinRoot.minpoly_root hi.ne_zero
    rw [hmon.leadingCoeff,inv_one,C_1,mul_one] at h
    exact h
  have hh : aeval (x:K) (minpoly ℚ pb.gen) = 0 := by
    rw [he, show f = X^41 - C (radicand v : ℚ) from rfl,map_sub,map_pow,aeval_X,aeval_C,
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

theorem inj41 [Fintype F] (hc : (Fintype.card F - 1).Coprime 41) :
    Function.Injective (fun x : F => x^41) := by
  intro a b h
  change a^41 = b^41 at h
  by_cases ha : a = 0
  · rw [ha,zero_pow (by decide : 41 ≠ 0)] at h
    exact ha.trans (eq_zero_of_pow_eq_zero h.symm).symm
  by_cases hb : b = 0
  · rw [hb,zero_pow (by decide : 41 ≠ 0)] at h
    exact (eq_zero_of_pow_eq_zero h).trans hb.symm
  have hU : (Nat.card Fˣ).Coprime 41 := by rwa [Nat.card_units,Nat.card_eq_fintype_card]
  exact congrArg Units.val (hU.pow_left_bijective.injective
    (show Units.mk0 a ha ^ 41 = Units.mk0 b hb ^ 41 from Units.ext h))

theorem pure_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 41) {a : ℤ}
    (hx : pb.gen^41 = a) :
    Algebra.discr ℚ pb.basis = (41^41 * (a:ℚ)^40) := by
  have hm : minpoly ℚ pb.gen = X^41 - C (a:ℚ) := by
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

theorem fixes_quotient (hd : Module.finrank ℚ K = 41) {v : ℕ} {b : 𝓞 K}
    (hb : b^41 = radicand v) (j : 𝓞 K →+* F) (hj : Function.Surjective j)
    (h41 : (41:F) ≠ 0) (hr : (radicand v:F) ≠ 0)
    (σ : F →+* F) (hs : σ (j b) = j b) (x : F) : σ x = x := by
  obtain ⟨y,rfl⟩ := hj x
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd hb
  have hint : IsIntegral ℤ pb.gen := hpg.symm ▸ b.prop
  have hx : pb.gen^41 = radicand v := by
    rw [hpg,RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_intCast]
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hint y.prop
  rw [pure_discr pb hpd hx, hpg, Algebra.smul_def,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast] at h
  obtain ⟨t,ht,hs'⟩ := fixed j σ b hs h
  have ht' : t = (41^41 * (radicand v:𝓞 K)^40) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow,
      map_ofNat,map_intCast]
    rfl
  simp only [ht',map_mul,map_pow,map_ofNat,map_intCast] at hs'
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h41) (pow_ne_zero _ hr)) hs'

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

theorem fermat (hp : Nat.Prime p) (h41 : p ≠ 41) : 41 ∣ p^40 - 1 := by
  have hn : (p:ZMod 41) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h41 ((hp.eq_one_or_self_of_dvd 41 h).resolve_left (by decide)).symm
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  exact hf

omit [Fintype F] in
theorem orbit (hp : Nat.Prime p) {d : ℕ} (hd : 41 ∣ p^d - 1) {x : F} (hx : x ≠ 0)
    {m : ℤ} (hm : x^41 = m) :
    x ^ (p^(d*41)) = x := by
  have : Fact p.Prime := ⟨hp⟩
  let σ := iterateFrobenius F p d
  let a := σ x / x
  have ha : a^41 = 1 := by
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
  have he := hi 41
  rw [ha,one_mul] at he
  exact he


open scoped nonZeroDivisors
open Ideal

def possible (v p q : ℕ) : Prop :=
  ∀ k : ℕ, q-1 = 41*k → (radicand v ^ k - 1) % (p:ℤ) = 0

theorem Obstruction.degree {P : (Ideal (𝓞 K))⁰} (h : Obstruction P)
    (hd : Module.finrank ℚ K = 41) {v : ℕ} {b : 𝓞 K} (hb : b^41 = radicand v)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hp : Nat.Prime p)
    (h41 : (41:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) :
    (∀ d : ℕ, 41 ∣ p^d-1 → f ∣ d*41) ∧ ((p^f-1).Coprime 41 → f ∣ 1) ∧ possible v p (p^f) := by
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
  have h41' : (41:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_ofNat j 41]
    exact fun e => h41 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hx : (j b)^41 = radicand v := by rw [← map_pow,hb,map_intCast]
  have hne : j b ≠ 0 := fun hz => hr' (by rw [← hx,hz,zero_pow (by decide : 41 ≠ 0)])
  have hfix := fixes_quotient hd hb j Ideal.Quotient.mk_surjective h41' hr'
  refine ⟨?_,?_,?_⟩
  · intro d hd'
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p (d*41))
    exact orbit hp hd' hne hx
  · intro hcop
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p 1)
    apply inj41 (by rwa [hc])
    dsimp only
    rw [←map_pow,hx,map_intCast]
  · intro k hk
    apply Int.emod_eq_zero_of_dvd
    apply (CharP.intCast_eq_zero_iff (𝓞 K ⧸ I) p _).mp
    rw [Int.cast_sub,Int.cast_one,Int.cast_pow,← hx,←pow_mul,← hk,← hc,
      FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

end Fermat541.Certificate

namespace Fermat541.Certificate
open NumberField Ideal IsDedekindDomain
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰} {n v p f : ℕ}

/-- In a finite group a nontrivial kernel of squaring gives a class outside
    its image. Minimize among all integral representatives of all such classes. -/
theorem obstruction_exists (hb : ∀ c : ClassGroup (𝓞 K),
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = c ∧ absNorm (I : Ideal (𝓞 K)) ≤ n)
    {c : ClassGroup (𝓞 K)} (hc : c^2 = 1) (hne : c ≠ 1) :
    ∃ P : (Ideal (𝓞 K))⁰, Obstruction P ∧ absNorm (P : Ideal (𝓞 K)) ≤ n := by
  classical
  have nall : ¬ ∀ g : ClassGroup (𝓞 K), IsSquare g := by
    intro hall
    have hs : Function.Surjective (fun a : ClassGroup (𝓞 K) => a^2) := by
      intro g
      obtain ⟨a,ha⟩ := (hall g).exists_sq
      exact ⟨a,ha.symm⟩
    exact hne (Finite.injective_iff_surjective.mpr hs (hc.trans (one_pow 2).symm))
  obtain ⟨g,hg⟩ := not_forall.mp nall
  obtain ⟨I,rfl,hi⟩ := hb g
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ¬ IsSquare (ClassGroup.mk0 J)
  have he : ∃ k, S k := ⟨_,I,rfl,hg⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  refine ⟨P,⟨hbad,?_⟩,hp.le.trans ((Nat.find_min' he ⟨I,rfl,hg⟩).trans hi)⟩
  intro J hj
  by_contra hn
  exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hn⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem Obstruction.not_total (h : Obstruction P) (hd : Module.finrank ℚ K = 41)
    (hp : Nat.Prime p) (hm : (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^41) : False := by
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P,Ideal.isPrime_of_prime h.prime,nonZeroDivisors.coe_ne_zero P⟩
  have ht : span {(p : 𝓞 K)} = (P : Ideal (𝓞 K))^41 := (F541Good.total w hd hp (by change (p : 𝓞 K) ∈ (P : Ideal (𝓞 K))^41; exact hm)).2
  have he : ClassGroup.mk0 P ^ 41 = 1 := by
    rw [← map_pow, SubmonoidClass.mk_pow]
    exact (ClassGroup.mk0_eq_one_iff (pow_mem P.prop 41)).mpr ⟨_,ht.symm⟩
  apply h.bad
  refine (isSquare_iff_exists_sq _).mpr ⟨ClassGroup.mk0 P ^ 21,?_⟩
  rw [← pow_mul,show 21*2=41+1 by decide,pow_succ,he,one_mul]

/-- Necessary conditions on a prime of least norm in a nonsquare class. -/
def Candidate (v : ℕ) (P : (Ideal (𝓞 K))⁰) : Prop :=
  Prime (P : Ideal (𝓞 K)) ∧ (41:𝓞 K) ∉ (P:Ideal (𝓞 K)) ∧
  (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)) ∧
  ∃ p f : ℕ, p.Prime ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
    absNorm (P:Ideal (𝓞 K)) = p^f ∧ (f=1 ∨ f=2 ∨ f=4 ∨ f=5 ∨ f=8 ∨ f=10 ∨ f=20) ∧
    (∀ d : ℕ, 41 ∣ p^d-1 → f ∣ d*41) ∧
    ((p^f-1).Coprime 41 → f ∣ 1) ∧ possible v p (p^f)

theorem Obstruction.candidate (h : Obstruction P)
    (hd : Module.finrank ℚ K = 41) {b : 𝓞 K} (hx : b^41 = radicand v)
    (h41 : (41:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K))) :
    Candidate v P := by
  obtain ⟨p,f,hp,hm,hlo,hhi,he⟩ := h.norm_power hd
  obtain ⟨hdeg,hcop,hpos⟩ := h.degree hd hx hm hp h41 hr he
  refine ⟨h.prime,h41,hr,p,f,hp,hm,he,?_,hdeg,hcop,hpos⟩
  have hn : p ≠ 41 := by rintro rfl;exact h41 (by simpa using hm)
  have hf := hdeg 40 (fermat hp hn)
  clear hdeg hcop hpos
  interval_cases f <;> omega

/-- A relation can use any square multiplier and a strictly smaller cofactor. -/
def Relation (P : (Ideal (𝓞 K))⁰) : Prop :=
  IsSquare (ClassGroup.mk0 P) ∨
    ∃ (J : (Ideal (𝓞 K))⁰) (a : 𝓞 K), a ≠ 0 ∧
      a ∈ (P:Ideal (𝓞 K)) * (J:Ideal (𝓞 K))^2 ∧
      (Algebra.norm ℤ a).natAbs < absNorm (P:Ideal (𝓞 K))^2 * absNorm (J:Ideal (𝓞 K))^2

theorem Obstruction.excludes (h : Obstruction P) (hr : Relation P) : False := by
  rcases hr with hs | ⟨J,a,ha,hm,hlt⟩
  · exact h.bad hs
  · exact hlt.not_ge (h.norm_lower J a ha hm)

end Fermat541.Certificate

namespace Fermat541.Certificate
open NumberField Ideal
open scoped nonZeroDivisors

/-- The finite set of possible nonlinear prime norms below the analytic cutoff. -/
def highNorm (q : ℕ) : Prop := q = 163^2 ∨ q = 3^8

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem small_form {K : Type*} [Field K] [NumberField K] {v : ℕ}
    {P : (Ideal (𝓞 K))⁰} (hc : Candidate v P)
    (hle : absNorm (P:Ideal (𝓞 K)) ≤ 166464) :
    (absNorm (P:Ideal (𝓞 K))).Prime ∨ highNorm (absNorm (P:Ideal (𝓞 K))) := by
  obtain ⟨_,_,hr,p,f,hp,hm,hn,hf,hdeg,hcop,_⟩ := hc
  rw [hn] at hle ⊢
  rcases hf with rfl|hf
  · left
    rwa [pow_one]
  right
  have h1 : ¬ 41 ∣ p-1 := by
    intro he
    have hh := hdeg 1 (by simpa using he)
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> revert hh <;> decide
  have hh : 41 ∣ p^f-1 := by
    by_contra h
    have hh := hcop (((by decide : Nat.Prime 41).coprime_iff_not_dvd.mpr h).symm)
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> revert hh <;> decide
  rcases hf with rfl|hf
  · have hl : p < 409 := by
      by_contra! h
      exact (show 166464 < 409^2 by decide).not_ge ((Nat.pow_le_pow_left h 2).trans hle)
    have test : ∀ i : Fin 409, let t := i.val
        41 ∣ t^2-1 → ¬41 ∣ t-1 → t.Prime → highNorm (t^2) := by
      unfold highNorm
      decide +kernel
    exact test ⟨p,hl⟩ hh h1 hp
  · have hl : p < 21 := by
      by_contra! h
      have he : 4 ≤ f := by omega
      exact (show 166464 < 21^4 by decide).not_ge
        ((Nat.pow_le_pow_left h 4).trans ((Nat.pow_le_pow_right hp.pos he).trans hle))
    have test : ∀ i : Fin 21, let t := i.val
        ∀ j : Fin 21, let k := j.val
        4 ≤ k → t.Prime → t^k ≤ 166464 → 41 ∣ t^k-1 →
        (k=4 ∨ k=5 ∨ k=8 ∨ k=10 ∨ k=20) → highNorm (t^k) := by
      unfold highNorm
      decide +kernel
    exact test ⟨p,hl⟩ ⟨f,by omega⟩ (by dsimp; omega) hp hle hh hf

end Fermat541.Certificate
