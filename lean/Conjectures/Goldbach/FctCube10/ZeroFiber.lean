import Conjectures.Goldbach.FctCube10.ZeroEven
import Conjectures.Goldbach.FctCube10.ZeroGood
import Conjectures.Goldbach.FctCube10.CleanWeightedNorm
section
-- C10ZeroFiber
open NumberField Module IsDedekindDomain Polynomial
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
noncomputable section
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem inertia_one (w : HeightOneSpectrum (𝓞 K)) (k : ℕ) (ha : A-k ∈ w.asIdeal) :
    w.asIdeal.inertiaDeg ℤ=1 := by
  let v := w.under ℤ
  let φ : (ℤ ⧸ v.asIdeal) →+* ((𝓞 K) ⧸ w.asIdeal) :=
    Ideal.quotientMap w.asIdeal (algebraMap ℤ (𝓞 K)) le_rfl
  have hs : Function.Surjective φ := by
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z,hz⟩ := reduce_inside w.asIdeal k ha x
    refine ⟨Ideal.Quotient.mk v.asIdeal z,?_⟩
    rw [show φ _ = _ from Ideal.quotientMap_mk,eq_comm,Ideal.Quotient.eq]
    exact hz
  have h0 : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  have h1 : v.asIdeal.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp v.isPrime.ne_top
  have : Finite (ℤ ⧸ v.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp h0
  have hcard : w.asIdeal.absNorm ≤ v.asIdeal.absNorm := by
    rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
    exact Nat.card_le_card_of_surjective φ hs
  have hn := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
  have hp := w.asIdeal.inertiaDeg_pos ℤ
  refine le_antisymm ?_ hp
  apply (Nat.pow_le_pow_iff_right (show 1<v.asIdeal.absNorm by omega)).mp
  rw [pow_one,hn]
  exact hcard
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem at_two (w : HeightOneSpectrum (𝓞 K)) (h : (2:ℤ) ∈ (w.under ℤ).asIdeal) :
    A-(0:ℕ) ∈ w.asIdeal := by
  rw [Nat.cast_zero,sub_zero]
  apply w.isPrime.mem_of_pow_mem (n:=5)
  rw [A5]
  change algebraMap ℤ (𝓞 K) (2:ℤ) ∈ w.asIdeal at h
  simpa using h
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem at_five (w : HeightOneSpectrum (𝓞 K)) (h : (5:ℤ) ∈ (w.under ℤ).asIdeal) :
    A-(2:ℕ) ∈ w.asIdeal := by
  change algebraMap ℤ (𝓞 K) (5:ℤ) ∈ w.asIdeal at h
  rw [Nat.cast_ofNat]
  apply w.isPrime.mem_of_pow_mem (n:=5)
  rw [show (A-2)^5=5*(-2*A^4+8*A^3-16*A^2+16*A-6) by linear_combination A5]
  exact w.asIdeal.mul_mem_right _ (by simpa using h)
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem bad_fibre (w : HeightOneSpectrum (𝓞 K))
    (hw : (2:ℤ) ∈ (w.under ℤ).asIdeal ∨ (5:ℤ) ∈ (w.under ℤ).asIdeal) :
    primesAbove ℤ (𝓞 K) {w.under ℤ} = {w} ∧ w.asIdeal.inertiaDeg ℤ = 1 := by
  have aux (p k : ℕ) (hp : Nat.Prime p) (h : (p:ℤ) ∈ (w.under ℤ).asIdeal)
      (H : ∀ z : HeightOneSpectrum (𝓞 K), (p:ℤ) ∈ (z.under ℤ).asIdeal → A-k ∈ z.asIdeal) :
      primesAbove ℤ (𝓞 K) {w.under ℤ} = {w} ∧ w.asIdeal.inertiaDeg ℤ = 1 := by
    refine ⟨?_,inertia_one w k (H w h)⟩
    have e (z : HeightOneSpectrum (𝓞 K)) (hz : (p:ℤ) ∈ (z.under ℤ).asIdeal) :
        z.asIdeal=Ideal.span {(p:𝓞 K),A-k} := by
      refine linear_eq z.isPrime hp ?_ k (H z hz)
      change algebraMap ℤ (𝓞 K) (p:ℤ) ∈ z.asIdeal at hz
      simpa using hz
    ext z
    rw [mem_primesAbove_singleton_iff,Set.mem_singleton_iff]
    exact ⟨fun hz => HeightOneSpectrum.ext ((e z (by rwa [hz])).trans (e w h).symm),
      fun he => by rw [he]⟩
  rcases hw with h|h
  · exact aux 2 0 (by decide) h at_two
  · exact aux 5 2 (by decide) h at_five
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
def quartic : 𝓞 K := A^4-A^3+A^2-A+1
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem factor_three : (A+1)*quartic=3 := by
  unfold quartic;linear_combination A5
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem absNorm_linear : (Ideal.span {A+1}).absNorm=3 := by
  have hy : aeval (2 : ZMod 3) (minpoly ℤ pbZ.gen) = 0 := by
    rw [pbZ_gen,minpoly_b A_relation]
    exact aeval_F (by decide)
  let φ := (pbZ.lift (2 : ZMod 3) hy).toRingHom
  have h : φ A = 2 := by rw [← pbZ_gen]; exact pbZ.lift_gen _ hy
  have hs : Function.Surjective φ := by
    intro y
    exact ⟨(y.val:𝓞 K),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have hk : RingHom.ker φ = Ideal.span {A+1} := by
    have hp : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
    have h3 : (↑(3:ℕ):𝓞 K)∈RingHom.ker φ := by rw [RingHom.mem_ker,map_natCast];decide
    have h2 : A-(2:ℕ)∈RingHom.ker φ := by rw [RingHom.mem_ker,map_sub,map_natCast,h];decide
    exact (linear_eq hp (by decide : Nat.Prime 3) h3 2 h2).trans (ideal_3 A A5)
  rw [←hk,Ideal.absNorm_eq_natCard,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem absNorm_quartic : (Ideal.span {quartic}).absNorm=81 := by
  have hN : (Ideal.span {(3:𝓞 K)}).absNorm=243 := by
    have hn : Algebra.norm ℤ (3:𝓞 K)=243 := by
      simpa [RingOfIntegers.rank,degree] using (Algebra.norm_natCast (S:=𝓞 K) ℤ 3)
    rw [Ideal.absNorm_span_singleton,hn]; rfl
  rw [←factor_three,←Ideal.span_singleton_mul_span_singleton,map_mul,absNorm_linear] at hN
  omega
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem three_norm (w:HeightOneSpectrum (𝓞 K)) (h:(3:ℤ)∈(w.under ℤ).asIdeal) :
    w.asIdeal.absNorm=3^(w.asIdeal.inertiaDeg ℤ) := by
  have hi : Ideal.span {(3:ℤ)} = (w.under ℤ).asIdeal := by
    have h1 := (Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    exact (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide))).eq_of_le
      (w.under ℤ).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)
  have h3 : (w.under ℤ).asIdeal.absNorm=3 := by
    rw [←hi,Ideal.absNorm_span_singleton]
    norm_num
  rw [←Ideal.absNorm_pow_inertiaDeg (w.under ℤ).asIdeal w.asIdeal,h3]
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem quartic_case (w:HeightOneSpectrum (𝓞 K)) (h:(3:ℤ)∈(w.under ℤ).asIdeal)
    (hq:quartic∈w.asIdeal) :
    w.asIdeal=Ideal.span {quartic} ∧ w.asIdeal.inertiaDeg ℤ=4 := by
  let I := w.asIdeal
  have h3 : (3:𝓞 K)∈I := by
    change algebraMap ℤ (𝓞 K) (3:ℤ) ∈ w.asIdeal at h
    simpa using h
  have hlin : A+1∉I := by
    intro hh
    have h5 : (5:𝓞 K)∈I := by
      rw [show (5:𝓞 K)=quartic+(-A^3+2*A^2-3*A+4)*(A+1) by unfold quartic;ring]
      exact I.add_mem hq (I.mul_mem_left _ hh)
    apply w.isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    rw [show (1:𝓞 K)=2*3-5 by norm_num]
    exact I.sub_mem (I.mul_mem_left _ h3) h5
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr hq)
  have hN := absNorm_quartic
  rw [hJ,map_mul] at hN
  let n := w.asIdeal.inertiaDeg ℤ
  have he : I.absNorm=3^n := three_norm w h
  have hn : 0<n := w.asIdeal.inertiaDeg_pos ℤ
  have hu : n≤4 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    rw [←he]
    exact Nat.le_of_dvd (by decide : 0<3^4) ⟨J.absNorm,hN.symm⟩
  let := w.isPrime.isMaximal w.ne_bot
  let := Ideal.Quotient.field I
  have hcard : Nat.card ((𝓞 K) ⧸ I) = 3^n := by rw [← Ideal.absNorm_eq_natCard];exact he
  let : Finite ((𝓞 K) ⧸ I) := Nat.finite_of_card_ne_zero (hcard.trans_ne (by positivity))
  let := Fintype.ofFinite ((𝓞 K) ⧸ I)
  let φ := Ideal.Quotient.mk I
  let x := -φ A
  have h0 : φ 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
  rw [map_ofNat] at h0
  have hx : x^5=1 := by
    change (-φ A)^5=1
    rw [neg_pow,←map_pow,A5,map_ofNat]
    linear_combination -h0
  have hx0 : x≠0 := by intro hx'; rw [hx'] at hx; simp at hx
  have hx1 : x≠1 := by
    intro he'
    apply hlin
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ (A+1)=0
    rw [map_add,map_one]
    change -φ A=1 at he'
    linear_combination -he'
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have horder := orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx0)
  rw [orderOf_eq_prime hx hx1,← Nat.card_eq_fintype_card,hcard] at horder
  have hn4 : n=4 := by interval_cases n <;> first | rfl | exact absurd horder (by decide)
  rw [he,hn4] at hN
  exact ⟨by rw [hJ,Ideal.absNorm_eq_one_iff.mp (show J.absNorm=1 by omega),Ideal.mul_top],hn4⟩
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem three_above (w:HeightOneSpectrum (𝓞 K)) (hq:quartic∈w.asIdeal) :
    (3:ℤ)∈(w.under ℤ).asIdeal := by
  change algebraMap ℤ (𝓞 K) (3:ℤ) ∈ w.asIdeal
  rw [map_ofNat,←factor_three];exact w.asIdeal.mul_mem_left _ hq
set_option maxHeartbeats 1700000 in
set_option synthInstance.maxSize 2048 in
theorem exists_quartic : ∃ q:HeightOneSpectrum (𝓞 K),
    q.asIdeal=Ideal.span {A^4-A^3+A^2-A+1} := by
  have hb : Ideal.span {quartic}≠⊤ :=
    fun h => absurd (Ideal.absNorm_eq_one_iff.mpr h) (by rw [absNorm_quartic];decide)
  obtain ⟨I,hm,hle⟩ := Ideal.exists_le_maximal _ hb
  have hq : quartic∈I := hle (Ideal.subset_span (Set.mem_singleton _))
  have hi : I≠⊥ := by
    intro h
    have h3 : (3:𝓞 K)∈I := by rw [←factor_three];exact I.mul_mem_left _ hq
    rw [h,Ideal.mem_bot] at h3
    norm_num at h3
  let w : HeightOneSpectrum (𝓞 K) := ⟨I,hm.isPrime,hi⟩
  exact ⟨w,(quartic_case w (three_above w hq) hq).1⟩
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
section
-- C10ZeroBad
open NumberField Module IsDedekindDomain Polynomial
open IsDedekindDomain.HeightOneSpectrum
namespace FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
noncomputable section
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem under_three (w:HeightOneSpectrum (𝓞 K)) (h:(3:ℤ)∈(w.under ℤ).asIdeal) :
    (w.under ℤ).asIdeal=Ideal.span {(3:ℤ)} := by
  have h1 := (Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr
    (Int.prime_iff_natAbs_prime.mpr (by decide))
  exact ((h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide))).eq_of_le
    (w.under ℤ).isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem three_linear (w:HeightOneSpectrum (𝓞 K)) (h:(3:ℤ)∈(w.under ℤ).asIdeal)
    (hne:w.asIdeal≠Ideal.span {quartic}) :
    w.asIdeal=Ideal.span {A+1} ∧ w.asIdeal.inertiaDeg ℤ=1 := by
  have h3 : (3:𝓞 K)∈w.asIdeal := by
    change algebraMap ℤ (𝓞 K) (3:ℤ) ∈ w.asIdeal at h
    simpa using h
  have hx : A+1 ∈ w.asIdeal := by
    refine (w.isPrime.mem_or_mem (show (A+1)*quartic∈w.asIdeal by rwa [factor_three])).resolve_right ?_
    intro hq;exact hne (quartic_case w h hq).1
  have ha : A-(2:ℕ)∈w.asIdeal := by
    rw [Nat.cast_ofNat,show A-2=A+1-3 by ring]
    exact w.asIdeal.sub_mem hx h3
  exact ⟨(linear_eq w.isPrime (by decide : Nat.Prime 3) (by simpa using h3)
    2 ha).trans (ideal_3 A A5),inertia_one w 2 ha⟩
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem three_pair (w:HeightOneSpectrum (𝓞 K)) (h:(3:ℤ)∈(w.under ℤ).asIdeal)
    (hne:w.asIdeal≠Ideal.span {quartic}) :
    ∃ q:HeightOneSpectrum (𝓞 K), primesAbove ℤ (𝓞 K) {w.under ℤ} = {w,q} ∧
      w≠q ∧ w.asIdeal.inertiaDeg ℤ=1 ∧ q.asIdeal.inertiaDeg ℤ=4 := by
  obtain ⟨q,hq⟩ := exists_quartic
  have hq' : q.asIdeal=Ideal.span {quartic} := hq
  have hmem : quartic∈q.asIdeal := by rw [hq'];exact Ideal.subset_span (Set.mem_singleton _)
  have hu : q.under ℤ=w.under ℤ := HeightOneSpectrum.ext
    ((under_three q (three_above q hmem)).trans (under_three w h).symm)
  refine ⟨q,?_,fun hh => hne (hh ▸ hq'),(three_linear w h hne).2,
    (quartic_case q (three_above q hmem) hmem).2⟩
  ext z
  rw [mem_primesAbove_singleton_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hz
    by_cases he:z.asIdeal=Ideal.span {quartic}
    · exact .inr (HeightOneSpectrum.ext (he.trans hq'.symm))
    · exact .inl (HeightOneSpectrum.ext
        ((three_linear z (by rw [hz];exact h) he).1.trans (three_linear w h hne).1.symm))
  · rintro (rfl|rfl)
    · rfl
    · exact hu
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxSize 2048 in
theorem even_except (z:Units.ModPow K 2) (hn:z ∈ Model.N.ker)
    (w:HeightOneSpectrum (𝓞 K)) (hw:w.under ℤ ∈ Model.bad)
    (hne:w.asIdeal ≠ Ideal.span {A^4-A^3+A^2-A+1}) :
    w.valuationOfNeZeroMod 2 z=1 := by
  induction z using QuotientGroup.induction_on with
  | H u =>
    have h : (w.under ℤ).valuationOfNeZeroMod 2 (Model.N u) = 1 := by
      rw [show Model.N u = 1 from hn,map_one]
    rw [Model.N,Units.ModPow.map_mk,valuationOfNeZeroMod_mk_eq_one_iff,
      toAdd_valuationOfNeZero_norm (𝓞 K)] at h
    apply (valuationOfNeZeroMod_mk_eq_one_iff w 2 u).mpr
    by_cases h3:(3:ℤ)∈(w.under ℤ).asIdeal
    · obtain ⟨q,he,hq,hi,hj⟩ := three_pair w h3 hne
      have hne' : w∉({q}:Set (HeightOneSpectrum (𝓞 K))) := by simpa using hq
      rw [he,finsum_mem_insert _ hne' (Set.finite_singleton q),finsum_mem_singleton,hi,hj,
        Nat.cast_one,one_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h
      exact (dvd_add_left (dvd_mul_of_dvd_left (by decide : (2:ℤ)∣4) _)).mp h
    · have h25 : (2:ℤ)∈(w.under ℤ).asIdeal ∨ (5:ℤ)∈(w.under ℤ).asIdeal := by
        rcases hw with hh|hh|hh
        · exact .inl hh
        · exact (h3 hh).elim
        · exact .inr hh
      obtain ⟨he,hi⟩ := bad_fibre w h25
      rw [he,finsum_mem_singleton,hi,Nat.cast_one,one_mul] at h
      exact h
end
end FctCube10.PureCubic.Five.ZeroSeed.Model.Pure
end
