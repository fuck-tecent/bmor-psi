import Conjectures.Goldbach.Anon16Fermat5p23.Part2Norm

/- Adapted from the team’s exponent 17 ClassBound, ClassCheck and
   ClassDegree drafts. Minimality is taken modulo squares, so that a
   principal relation can have a square ideal and a smaller cofactor. -/
namespace Fermat523.D23.Certificate
open NumberField Ideal Fermat511.NormCert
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


variable {v : ℕ}

theorem Obstruction.no_row (h : Obstruction P) {x : 𝓞 K}
    (hd : Module.finrank ℚ K = 23) (hx : x^23 = radicand v)
    (h5 : (5:𝓞 K)^v ∉ (P:Ideal (𝓞 K))) {u : Row}
    (hv : valid v u = true) (hlt : u.1 < absNorm (P:Ideal (𝓞 K))^2)
    (hm : valAt x (weighted v 0 u.2) ∈ (P:Ideal (𝓞 K))) : False := by
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd hx
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hc := norm_value pb hpd x hpg hx _ hv.1.1.1 hv.2
  have hz := weighted_dvd hx 0 u.2
  rw [pow_zero,one_mul] at hz
  obtain ⟨a,ha⟩ := hz
  rw [ha] at hm
  have ham := ((Ideal.isPrime_of_prime h.prime).mem_or_mem hm).resolve_left h5
  have he := hv.1.2
  rw [hc,Int.natAbs_neg,ha,map_mul,map_pow] at he
  have hn : Algebra.norm ℤ (5:𝓞 K) = 5^23 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank, hd] using
      (Algebra.norm_natCast ℤ (S := 𝓞 K) 5)
  rw [hn,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,←pow_mul, Nat.mul_comm 23 v,
    pow_mul] at he
  have hnorm : (Algebra.norm ℤ a).natAbs = u.1 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < ((5:ℕ)^v)^23) he
  have hne : a ≠ 0 := by
    intro heq
    have hpos := hv.1.1.2
    rw [← hnorm, heq,Algebra.norm_zero,Int.natAbs_zero] at hpos
    exact lt_irrefl _ hpos
  have hl := h.norm_lower 1 a hne (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using ham)
  simp only [OneMemClass.coe_one, map_one,one_pow,mul_one,hnorm] at hl
  exact hlt.not_ge hl

theorem Obstruction.norm_power (h : Obstruction P) (hd : Module.finrank ℚ K = 23) :
    ∃ p f : ℕ, Nat.Prime p ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
      1 ≤ f ∧ f ≤ 11 ∧ absNorm (P:Ideal (𝓞 K)) = p^f := by
  have : (P:Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
  refine ⟨p,f,hp,hm,hf,?_,he⟩
  have hl := h.norm_lower 1 (p:𝓞 K) (by exact_mod_cast hp.ne_zero) (by simpa only [OneMemClass.coe_one,one_pow,mul_one] using hm)
  simp only [OneMemClass.coe_one,map_one,one_pow,mul_one,he,←pow_mul,
    ← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast, RingOfIntegers.rank,hd] at hl
  have := (pow_le_pow_iff_right₀ hp.one_lt).mp hl
  omega

theorem Obstruction.no_rows (h : Obstruction P) {x : 𝓞 K}
    (hd : Module.finrank ℚ K = 23) (hx : x^23 = radicand v)
    (h5 : (5:𝓞 K)^v ∉ (P:Ideal (𝓞 K))) {p : ℕ} (hp : Nat.Prime p)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) {r : ℤ} {rows : List Row}
    (hv : rows.all (valid v) = true)
    (hc : covers v p (absNorm (P:Ideal (𝓞 K))) r rows = true) : False := by
  let I := (P:Ideal (𝓞 K))
  have : I.IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  have : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk I),Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have he : absNorm (P:Ideal (𝓞 K)) = Fintype.card (𝓞 K ⧸ I) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hb : (Ideal.Quotient.mk I x)^23 = radicand v := by rw [← map_pow,hx,map_intCast]
  rw [he] at hc
  obtain ⟨u,hu,hl,hz⟩ := covers_sound hb hc
  apply h.no_row hd hx h5 (List.all_eq_true.mp hv u hu) (by rwa [he])
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
  rw [valAt_map,hz]

theorem Obstruction.no_table (h : Obstruction P) {x : 𝓞 K}
    (hd : Module.finrank ℚ K = 23) (hx : x^23 = radicand v)
    (h5 : (5:𝓞 K)^v ∉ (P:Ideal (𝓞 K))) {p f : ℕ} (hp : Nat.Prime p)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hf : 1 ≤ f) (hf' : f ≤ 11)
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) (hb : p^f ≤ 8065580297779646753) (hc : Checked v p) : False := by
  obtain ⟨r,rows,hr⟩ := hc
  rw [table,Bool.and_eq_true] at hr
  apply h.no_rows hd hx h5 hp hm (r:=r) hr.1
  rw [hn,show f=f-1+1 by omega]
  have ht := List.all_eq_true.mp hr.2 (f-1) (List.mem_range.mpr (by omega))
  have he : f-1+1 = f := by omega
  rw [he, Bool.or_eq_true, decide_eq_true_eq] at ht
  rw [he]
  exact ht.resolve_left hb.not_gt

end Fermat523.D23.Certificate

namespace Fermat523.D23.Certificate

open NumberField Polynomial
variable {K : Type*} [Field K] [NumberField K]
variable {F : Type*} [Field F]

theorem pure_discr (pb : PowerBasis ℚ K) (hd : pb.dim = 23) {a : ℤ}
    (hx : pb.gen^23 = a) :
    Algebra.discr ℚ pb.basis = -(23^23 * (a:ℚ)^22) := by
  have hm : minpoly ℚ pb.gen = X^23 - C (a:ℚ) := by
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

theorem fixes_quotient (hd : Module.finrank ℚ K = 23) {v : ℕ} {b : 𝓞 K}
    (hb : b^23 = radicand v) (j : 𝓞 K →+* F) (hj : Function.Surjective j)
    (h23 : (23:F) ≠ 0) (hr : (radicand v:F) ≠ 0)
    (σ : F →+* F) (hs : σ (j b) = j b) (x : F) : σ x = x := by
  obtain ⟨y,rfl⟩ := hj x
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd hb
  have hint : IsIntegral ℤ pb.gen := hpg.symm ▸ b.prop
  have hx : pb.gen^23 = radicand v := by
    rw [hpg,RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_intCast]
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hint y.prop
  rw [pure_discr pb hpd hx, hpg, Algebra.smul_def,map_neg,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast] at h
  obtain ⟨t,ht,hs'⟩ := fixed j σ b hs h
  have ht' : t = -(23^23 * (radicand v:𝓞 K)^22) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_neg,map_mul,map_pow,map_pow,
      map_ofNat,map_intCast]
    rfl
  simp only [ht',map_mul,map_neg,map_pow,map_ofNat,map_intCast] at hs'
  exact mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h23) (pow_ne_zero _ hr))) hs'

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

theorem fermat (hp : Nat.Prime p) (h23 : p ≠ 23) : 23 ∣ p^22 - 1 := by
  have hn : (p:ZMod 23) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => h23 ((hp.eq_one_or_self_of_dvd 23 h).resolve_left (by decide)).symm
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hf := ZMod.pow_card_sub_one_eq_one hn
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
    Nat.cast_pow,Nat.cast_one,sub_eq_zero]
  exact hf

omit [Fintype F] in
theorem orbit (hp : Nat.Prime p) {d : ℕ} (hd : 23 ∣ p^d - 1) {x : F} (hx : x ≠ 0)
    {m : ℤ} (hm : x^23 = m) :
    x ^ (p^(d*23)) = x := by
  have : Fact p.Prime := ⟨hp⟩
  let σ := iterateFrobenius F p d
  let a := σ x / x
  have ha : a^23 = 1 := by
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
  have he := hi 23
  rw [ha,one_mul] at he
  exact he


open scoped nonZeroDivisors
open Ideal

def possible (v p q : ℕ) : Prop :=
  ∀ k : ℕ, q-1 = 23*k → (radicand v ^ k - 1) % (p:ℤ) = 0

theorem Obstruction.degree {P : (Ideal (𝓞 K))⁰} (h : Obstruction P)
    (hd : Module.finrank ℚ K = 23) {v : ℕ} {b : 𝓞 K} (hb : b^23 = radicand v)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hp : Nat.Prime p)
    (h23 : (23:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) :
    (∀ d : ℕ, 23 ∣ p^d-1 → f ∣ d*23) ∧ ((p^f-1).Coprime 23 → f ∣ 1) ∧ possible v p (p^f) := by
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
  have h23' : (23:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_ofNat j 23]
    exact fun e => h23 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hx : (j b)^23 = radicand v := by rw [← map_pow,hb,map_intCast]
  have hne : j b ≠ 0 := fun hz => hr' (by rw [← hx,hz,zero_pow (by decide : 23 ≠ 0)])
  have hfix := fixes_quotient hd hb j Ideal.Quotient.mk_surjective h23' hr'
  refine ⟨?_,?_,?_⟩
  · intro d hd'
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p (d*23))
    exact orbit hp hd' hne hx
  · intro hcop
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p 1)
    apply inj23 (by rwa [hc])
    dsimp only
    rw [←map_pow,hx,map_intCast]
  · intro k hk
    apply Int.emod_eq_zero_of_dvd
    apply (CharP.intCast_eq_zero_iff (𝓞 K ⧸ I) p _).mp
    rw [Int.cast_sub,Int.cast_one,Int.cast_pow,← hx,←pow_mul,← hk,← hc,
      FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

end Fermat523.D23.Certificate
