import Conjectures.Goldbach.Anon16Fermat5p29.Part7Low

/- Extension of the Part1Parity minimum argument to arbitrary subgroups.
   A least ideal class outside H need not be a nonsquare. -/
namespace Fermat529.Cert.High
open NumberField Ideal IsDedekindDomain Fermat529.Certificate
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {P : (Ideal (𝓞 K))⁰} {H : Subgroup (ClassGroup (𝓞 K))}

structure Outside (H : Subgroup (ClassGroup (𝓞 K))) (P : (Ideal (𝓞 K))⁰) : Prop where
  bad : ClassGroup.mk0 P ∉ H
  least : ∀ J : (Ideal (𝓞 K))⁰, absNorm (J:Ideal (𝓞 K)) < absNorm (P:Ideal (𝓞 K)) →
    ClassGroup.mk0 J ∈ H

theorem Outside.prime (h : Outside H P) : Prime (P:Ideal (𝓞 K)) := by
  have hunit : ¬ IsUnit (P:Ideal (𝓞 K)) := by
    intro hu
    have he : P = 1 := Subtype.ext ((Ideal.isUnit_iff.mp hu).trans Ideal.one_eq_top.symm)
    apply h.bad
    rw [he, map_one]
    exact H.one_mem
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
  exact H.mul_mem si sj

theorem Outside.extremal (h : Outside H P) : Extremal P := by
  refine ⟨h.prime,?_⟩
  intro a ha hm
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hm)
  have hi : I ≠ 0 := by
    intro hz
    rw [hz,mul_zero,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] at hI
    exact ha hI
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hi⟩
  have hcl : ClassGroup.mk0 P = (ClassGroup.mk0 A)⁻¹ :=
    ClassGroup.mk0_eq_mk0_inv_iff.mpr ⟨a,ha,hI.symm⟩
  rw [← Ideal.absNorm_span_singleton, hI, map_mul, sq]
  apply Nat.mul_le_mul_left
  by_contra! hlt
  apply h.bad
  rw [hcl]
  exact H.inv_mem (h.least A hlt)

theorem Extremal.norm_power (h : Extremal P) (hd : Module.finrank ℚ K = 29) :
    ∃ p f : ℕ, Nat.Prime p ∧ (p:𝓞 K) ∈ (P:Ideal (𝓞 K)) ∧
      1 ≤ f ∧ f ≤ 14 ∧ absNorm (P:Ideal (𝓞 K)) = p^f := by
  have : (P:Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime h.prime).isMaximal (nonZeroDivisors.coe_ne_zero P)
  obtain ⟨p,f,hf,hm,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow (P:Ideal (𝓞 K))
  refine ⟨p,f,hp,hm,hf,?_,he⟩
  have hl := h.lower (p:𝓞 K) (by exact_mod_cast hp.ne_zero) hm
  rw [he,←pow_mul,← Ideal.absNorm_span_singleton,Ideal.absNorm_span_natCast,
    RingOfIntegers.rank,hd] at hl
  have := (pow_le_pow_iff_right₀ hp.one_lt).mp hl
  omega

variable {p f v : ℕ}

theorem Extremal.degree {P : (Ideal (𝓞 K))⁰} (h : Extremal P)
    (hd : Module.finrank ℚ K = 29) {v : ℕ} {b : 𝓞 K} (hb : b^29 = radicand v)
    (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K))) (hp : Nat.Prime p)
    (h29 : (29:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) :
    (∀ d : ℕ, 29 ∣ p^d-1 → f ∣ d*29) ∧ ((p^f-1).Coprime 29 → f ∣ 1) ∧ possible v p (p^f) := by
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
  have h29' : (29:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_ofNat j 29]
    exact fun e => h29 (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hr' : (radicand v:𝓞 K ⧸ I) ≠ 0 := by
    rw [← map_intCast j]
    exact fun e => hr (Ideal.Quotient.eq_zero_iff_mem.mp e)
  have hx : (j b)^29 = radicand v := by rw [← map_pow,hb,map_intCast]
  have hne : j b ≠ 0 := fun hz => hr' (by rw [← hx,hz,zero_pow (by decide : 29 ≠ 0)])
  have hfix := fixes_quotient hd hb j Ideal.Quotient.mk_surjective h29' hr'
  refine ⟨?_,?_,?_⟩
  · intro d hd'
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p (d*29))
    exact orbit hp hd' hne hx
  · intro hcop
    apply degree_dvd hp hc
    apply hfix (iterateFrobenius _ p 1)
    apply inj29 (by rwa [hc])
    dsimp only
    rw [←map_pow,hx,map_intCast]
  · intro k hk
    apply Int.emod_eq_zero_of_dvd
    apply (CharP.intCast_eq_zero_iff (𝓞 K ⧸ I) p _).mp
    rw [Int.cast_sub,Int.cast_one,Int.cast_pow,← hx,←pow_mul,← hk,← hc,
      FiniteField.pow_card_sub_one_eq_one _ hne, sub_self]

theorem Extremal.candidate (h : Extremal P)
    (hd : Module.finrank ℚ K = 29) {b : 𝓞 K} (hx : b^29 = radicand v)
    (h29 : (29:𝓞 K) ∉ (P:Ideal (𝓞 K))) (hr : (radicand v:𝓞 K) ∉ (P:Ideal (𝓞 K))) :
    Candidate v P := by
  obtain ⟨p,f,hp,hm,hlo,hhi,he⟩ := h.norm_power hd
  obtain ⟨hdeg,hcop,hpos⟩ := h.degree hd hx hm hp h29 hr he
  refine ⟨h.prime,h29,hr,p,f,hp,hm,he,?_,hdeg,hcop,hpos⟩
  have hn : p ≠ 29 := by rintro rfl;exact h29 (by simpa using hm)
  have hf := hdeg 28 (fermat hp hn)
  clear hdeg hcop hpos
  interval_cases f <;> omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem Extremal.low (h : Extremal P) (hd : Module.finrank ℚ K = 29)
    {b : 𝓞 K} (hb : b^29 = 2)
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ 2660292872242386)
    (hl : 500000 < absNorm (P : Ideal (𝓞 K))) : LowPrime b P := by
  have hP := Ideal.isPrime_of_prime h.prime
  let w : HeightOneSpectrum (𝓞 K) :=
    ⟨P,hP,nonZeroDivisors.coe_ne_zero P⟩
  have hsmall {q : ℕ} (hp : q.Prime) (hm : (q:𝓞 K) ∈ (P:Ideal (𝓞 K))^29) :
      500000 < q := hl.trans_eq (F529Good.total w hd hp hm).1
  have ht : (29:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    intro hm
    have := hsmall (by decide : Nat.Prime 29) (by
      rw [Nat.cast_ofNat]
      exact F529Good.prime_mem_power hP hb hm)
    omega
  have hr : (radicand 0:𝓞 K) ∉ (P:Ideal (𝓞 K)) := by
    simp only [radicand,pow_zero,mul_one,Int.cast_ofNat]
    intro hm
    have := hsmall (by decide : Nat.Prime 2) (by
      rw [Nat.cast_ofNat,←hb]
      exact Ideal.pow_mem_pow (hP.mem_of_pow_mem 29 (by rw [hb];exact hm)) 29)
    omega
  exact low_of_extremal hd hb P h
    (h.candidate hd (b:=b) (by simpa [radicand] using hb) ht hr) hn hl

/-- A subgroup containing the indicated ideal classes contains every
    class with an integral representative within the Minkowski bound. -/
theorem contains_bounded (hd : Module.finrank ℚ K = 29) {b : 𝓞 K} (hb : b^29 = 2)
    (hs : ∀ J : (Ideal (𝓞 K))⁰, absNorm (J:Ideal (𝓞 K)) ≤ 500000 → ClassGroup.mk0 J ∈ H)
    (hl : ∀ J : (Ideal (𝓞 K))⁰, LowPrime b J → ClassGroup.mk0 J ∈ H)
    (I : (Ideal (𝓞 K))⁰) (hn : absNorm (I:Ideal (𝓞 K)) ≤ 2660292872242386) :
    ClassGroup.mk0 I ∈ H := by
  classical
  by_contra hi
  let S := fun k : ℕ => ∃ J : (Ideal (𝓞 K))⁰,
    absNorm (J : Ideal (𝓞 K)) = k ∧ ClassGroup.mk0 J ∉ H
  have he : ∃ k, S k := ⟨_,I,rfl,hi⟩
  obtain ⟨P,hp,hbad⟩ := Nat.find_spec he
  have h : Outside H P := by
    refine ⟨hbad, fun J hj => ?_⟩
    by_contra hJ
    exact Nat.find_min he (hj.trans_eq hp) ⟨J,rfl,hJ⟩
  have hu := hp.le.trans ((Nat.find_min' he ⟨I,rfl,hi⟩).trans hn)
  have hgt := lt_of_not_ge (fun hle => hbad (hs P hle))
  exact hbad (hl P (h.extremal.low hd hb hu hgt))

end Fermat529.Cert.High
