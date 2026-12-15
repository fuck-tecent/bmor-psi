import Conjectures.Goldbach.Anon16Fermat5p29.Part7HighNorm

namespace Fermat529.Cert.High
open Fermat511.NormCert NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
variable {p f : ℕ} {r : ℤ} {c a : List ℤ} {L : List (List ℤ)}

omit [NumberField K] in
theorem mul_eval (hb : b^29 = 2) (x y : List ℤ) :
    valAt b (mulRow x y) = valAt b x * valAt b y := by
  rw [mulRow, High.valAt_reduce (m := 2) (by simpa using hb : b^29 = ((2:ℤ):𝓞 K)), valAt_times]

omit [NumberField K] in
theorem total (hb : b^29 = 2) (ht : traceTest p r c L = true) :
    valAt b c * valAt b (rows L) = p := by
  induction L generalizing c with
  | nil =>
    simp only [traceTest, beq_iff_eq] at ht
    have hzero (n : ℕ) : valAt b (List.replicate n 0) = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, valAt, ih]
    rw [ht, rows, valAt, hzero]
    simp [valAt]
  | cons x xs ih =>
    simp only [traceTest, Bool.and_eq_true] at ht
    rw [rows, mul_eval hb, ← mul_assoc, ← mul_eval hb, ih ht.2]

theorem trace_nonunit (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    {z : List ℤ} (hl : z.length ≤ 29) (ht : 29 * z.headD 0 % (p:ℤ) ≠ 0)
    {x : 𝓞 K} (he : x * valAt b z = (p:𝓞 K)) : ¬ IsUnit x := by
  obtain ⟨pb, hpd, hpg⟩ := pureBasis hd (v := 0) (x := b) (by simpa [radicand] using hb)
  have hx : pb.gen^29 = ((2:ℤ):K) := by
    rw [hpg, RingOfIntegers.coe_eq_algebraMap, ← map_pow, hb, map_ofNat, Int.cast_ofNat]
  have htr : Algebra.trace ℤ (𝓞 K) (valAt b z) = 29 * z.headD 0 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_trace_int, RingOfIntegers.coe_eq_algebraMap, valAt_map]
    rw [RingOfIntegers.coe_eq_algebraMap] at hpg
    rw [← hpg, val_trace pb hpd hx z hl]
  rintro ⟨u, rfl⟩
  have hz : valAt b z = (p:ℤ) • (↑u⁻¹ : 𝓞 K) := by
    rw [zsmul_eq_mul, Int.cast_natCast, ← he, mul_right_comm, Units.mul_inv, one_mul]
  apply ht
  rw [← htr, hz, map_smul, smul_eq_mul]
  exact Int.emod_eq_zero_of_dvd (dvd_mul_right _ _)

theorem degree_lb (hb : b^29 = 2) (hp : Nat.Prime p)
    (hr : (r^29 - 2) % (p:ℤ) = 0)
    (ho : ∀ i : ℕ, i < f → i = 0 ∨ (p^i - 1) % 29 ≠ 0)
    (ha : atInt a r % (p:ℤ) ≠ 0) (hu : ¬ IsUnit (valAt b a))
    (hd : valAt b a ∣ (p:𝓞 K)) :
    p^f ≤ (Algebra.norm ℤ (valAt b a)).natAbs := by
  have hn : (p:𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hne : valAt b a ≠ 0 := ne_zero_of_dvd_ne_zero hn hd
  obtain ⟨Q,hQ,hIQ⟩ := Ideal.exists_le_maximal (Ideal.span {valAt b a})
    (fun e => hu (Ideal.span_singleton_eq_top.mp e))
  have hm := (Ideal.span_singleton_le_iff_mem Q).mp hIQ
  have hpQ := Ideal.mem_of_dvd Q hd hm
  have hnQ : Q ≠ ⊥ := fun h => hn (Ideal.mem_bot.mp (h ▸ hpQ))
  let : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  let : Finite (𝓞 K ⧸ Q) := Ring.HasFiniteQuotients.finiteQuotient hnQ
  let : Fintype (𝓞 K ⧸ Q) := Fintype.ofFinite _
  let : CharP (𝓞 K ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast (Ideal.Quotient.mk Q),Ideal.Quotient.eq_zero_iff_mem]
    exact hpQ)
  have : Fact (Nat.Prime p) := ⟨hp⟩
  obtain ⟨d,_,hd'⟩ := FiniteField.card (𝓞 K ⧸ Q) p
  have hfd : f ≤ d := by
    by_contra! h
    have hnd := (ho d h).resolve_left d.ne_zero
    have hcop : (Fintype.card (𝓞 K ⧸ Q) - 1).Coprime 29 := by
      rw [hd', Nat.coprime_comm, (by decide : Nat.Prime 29).coprime_iff_not_dvd]
      exact fun h => hnd (Nat.mod_eq_zero_of_dvd h)
    let j := Ideal.Quotient.mk Q
    have he : j b = (r:𝓞 K ⧸ Q) := by
      apply inj29 hcop
      have hz := (CharP.intCast_eq_zero_iff (𝓞 K ⧸ Q) p _).mpr (Int.dvd_of_emod_eq_zero hr)
      rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, sub_eq_zero] at hz
      dsimp only
      rw [← map_pow, hb, map_ofNat, hz]
    have hz : j (valAt b a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [valAt_map, he] at hz
    have hg := valAt_map (Int.castRingHom (𝓞 K ⧸ Q)) r a
    rw [valAt_int] at hg
    apply ha
    exact Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff (𝓞 K ⧸ Q) p _).mp (hg.trans hz))
  have hq : Q.absNorm = p^(d:ℕ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card, hd']
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le hIQ
  rw [Ideal.absNorm_span_singleton] at hdiv
  apply le_trans _ (Nat.le_of_dvd (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hne)) hdiv)
  rw [hq]
  exact Nat.pow_le_pow_right hp.pos hfd

variable {P : (Ideal (𝓞 K))⁰}

/-- The only two properties of a least class outside a subgroup used
    for the factor tables. -/
structure Extremal (P : (Ideal (𝓞 K))⁰) : Prop where
  prime : Prime (P:Ideal (𝓞 K))
  lower : ∀ z : 𝓞 K, z ≠ 0 → z ∈ (P:Ideal (𝓞 K)) →
    absNorm (P:Ideal (𝓞 K))^2 ≤ (Algebra.norm ℤ z).natAbs

theorem gain (h : Extremal P) (hn : absNorm (P:Ideal (𝓞 K)) = p^f)
    {z : 𝓞 K} (hne : z ≠ 0) (hm : z ∈ (P:Ideal (𝓞 K))) :
    p^(f+f) ≤ (Algebra.norm ℤ z).natAbs := by
  simpa only [hn, pow_add, sq] using h.lower z hne hm

/-- A product of k tested factors has norm at least p^(kf). A factor
    belonging to the obstruction would cost an extra p^f. -/
theorem budget (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (hp : Nat.Prime p) (hr : (r^29 - 2) % (p:ℤ) = 0)
    (ho : ∀ i : ℕ, i < f → i = 0 ∨ (p^i - 1) % 29 ≠ 0)
    (h : Extremal P) (hn : absNorm (P:Ideal (𝓞 K)) = p^f)
    (ht : traceTest p r c L = true) :
    p^(L.length*f) ≤ (Algebra.norm ℤ (valAt b (rows L))).natAbs ∧
    (valAt b (rows L) ∈ (P:Ideal (𝓞 K)) →
      p^(L.length*f+f) ≤ (Algebra.norm ℤ (valAt b (rows L))).natAbs) := by
  induction L generalizing c with
  | nil =>
    have hu := (Ideal.isPrime_of_prime h.prime).one_notMem
    simp [rows, valAt, hu]
  | cons x xs ih =>
    have he : valAt b x * valAt b (mulRow c (rows xs)) = p := by
      rw [mul_eval hb, mul_left_comm, ← mul_eval hb, ← rows.eq_2]
      exact total hb ht
    simp only [traceTest, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    have hx := trace_nonunit hd hb ht.1.1.1 ht.1.1.2 he
    have hdvd : valAt b x ∣ (p:𝓞 K) := ⟨_,he.symm⟩
    have hlow := degree_lb hb hp hr ho ht.1.2 hx hdvd
    obtain ⟨hy,hy'⟩ := ih ht.2
    rw [rows, mul_eval hb, map_mul, Int.natAbs_mul, List.length_cons, Nat.succ_mul, add_comm (xs.length * f), pow_add]
    refine ⟨Nat.mul_le_mul hlow hy,fun hm => ?_⟩
    rcases (Ideal.isPrime_of_prime h.prime).mem_or_mem hm with ha | ha
    · have hz := ne_zero_of_dvd_ne_zero (show (p:𝓞 K) ≠ 0 by exact_mod_cast hp.ne_zero) hdvd
      rw [add_right_comm, pow_add]
      exact Nat.mul_le_mul (gain h hn hz ha) hy
    · rw [add_assoc, pow_add]
      exact Nat.mul_le_mul hlow (hy' ha)

theorem Certified.excludes (ht : Certified p f) (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (hp : Nat.Prime p) (hf : 1 < f)
    (h : Extremal P) (hm : (p:𝓞 K) ∈ (P:Ideal (𝓞 K)))
    (hn : absNorm (P:Ideal (𝓞 K)) = p^f) : False := by
  obtain ⟨r,c,L,ht⟩ := ht
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at ht
  obtain ⟨⟨⟨hlen,hr⟩,ho⟩,ht⟩ := ht
  have he := total hb ht
  have hp0 : (p:𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hc := left_ne_zero_of_mul (he.symm ▸ hp0 : valAt b c * valAt b (rows L) ≠ 0)
  have hn' : (Algebra.norm ℤ (valAt b c)).natAbs *
      (Algebra.norm ℤ (valAt b (rows L))).natAbs = p^29 := by
    rw [← Int.natAbs_mul, ← map_mul, he, ← Ideal.absNorm_span_singleton,
      Ideal.absNorm_span_natCast, RingOfIntegers.rank, hd]
  obtain ⟨hl,hl'⟩ := budget hd hb hp hr ho h hn ht
  rw [hlen] at hl hl'
  apply (pow_lt_pow_right₀ hp.one_lt (show 29 < 28+f by omega)).not_ge
  rw [← hn']
  rw [← he] at hm
  rcases (Ideal.isPrime_of_prime h.prime).mem_or_mem hm with hx | hx
  · rw [add_comm, pow_add]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)).trans
      (gain h hn hc hx)) hl
  · exact (hl' hx).trans (Nat.le_mul_of_pos_left _
      (Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hc)))

end Fermat529.Cert.High
