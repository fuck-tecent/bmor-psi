import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/- Adapted from @zhengjieji, Part012 (108bb05fa), and CMGold.CycloPrimes.
   Goldbach community proofs, Apache License 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Conductor 20 has two ramified prime ideals of norm 5 and four conjugate pairs. -/

open NumberField CMGold Filter Topology
open scoped Classical
open Seven (mertens_oneDegree oneDegreePrimes oneDegreePrimes_sum mertensCoeff_at_prime
  mertensCoeff prime_of_prime_norm)
noncomputable section
namespace Twenty

section Split
variable (K : Type) [Field K] [NumberField K]

lemma mertensCoeff_twenty [IsCyclotomicExtension {20} ℚ K] {p : ℕ} (hp : p.Prime) :
    mertensCoeff K p = (if p = 5 then 2 else if p ≡ 1 [MOD 20] then 8 else 0 : ℝ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [mertensCoeff_at_prime K hp]
  have hover (I) (hi : I ∈ idealLayer K p) : I ∈ idealOver K p := by
    obtain ⟨_,hn⟩ := mem_idealLayer.mp hi
    have hpI := prime_of_prime_norm K (show (Ideal.absNorm I).Prime by rwa [hn])
    exact mem_idealOver_of_mem hp hpI (by rw [← hn]; exact Ideal.absNorm_mem I)
  have := IsCyclotomicExtension.isGalois {20} ℚ K
  have hm := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (Ideal.span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K,
    IsCyclotomicExtension.Rat.finrank 20 K, show Nat.totient 20 = 8 by decide] at hm
  split
  · rename_i h
    subst p
    have ho : orderOf ((5 : ℕ) : ZMod 4) = 1 := by
      rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one]
    have hs : idealLayer K 5 = idealOver K 5 := by
      ext I
      refine ⟨hover I,fun hi => ?_⟩
      obtain ⟨hprime,hL⟩ := (mem_idealOver hp).mp hi
      refine mem_idealLayer.mpr ⟨(prime_of_mem_idealOver hp hi).ne_zero,?_⟩
      rw [← Ideal.pow_inertiaDeg 5 I, IsCyclotomicExtension.Rat.inertiaDeg_eq
        20 (p := 5) (k := 0) (m := 4) K I rfl (by decide),ho,pow_one]
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq
      20 (p := 5) (k := 0) (m := 4) K rfl (by decide),
      IsCyclotomicExtension.Rat.inertiaDegIn_eq
      20 (p := 5) (k := 0) (m := 4) K rfl (by decide), ho, mul_one, pow_zero,
      one_mul, show 5 - 1 = 4 by decide] at hm
    rw [hs, idealOver_card K hp]
    exact_mod_cast (show (Ideal.primesOver (Ideal.span {((5 : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 by
      omega)
  rename_i h5
  have hu (I) (hi : I ∈ idealLayer K p) : p ≡ 1 [MOD 20] := by
    obtain ⟨hprime,hL⟩ := (mem_idealOver hp).mp (hover I hi)
    have hn := (mem_idealLayer.mp hi).2
    have hd : ¬p ∣ 20 := by
      intro h
      rcases hp.dvd_mul.mp (show p ∣ 2 ^ 2 * 5 from h) with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)
        subst he
        have ho : orderOf ((2 : ℕ) : ZMod 5) = 4 :=
          orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
        rw [← Ideal.pow_inertiaDeg 2 I, IsCyclotomicExtension.Rat.inertiaDeg_eq
          20 (p := 2) (k := 1) (m := 5) K I rfl (by decide), ho] at hn
        norm_num at hn
      · exact h5 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp h)
    have he : (p : ZMod 20) = 1 := by
      rw [← hn, ← Ideal.pow_inertiaDeg p I,
        IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K I hd,
        Nat.cast_pow, pow_orderOf_eq_one]
    exact (ZMod.natCast_eq_natCast_iff p 1 20).mp (by simpa using he)
  split
  · rename_i h
    have he : (p : ZMod 20) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff p 1 20).mpr h
    have hd : ¬p ∣ 20 := hp.coprime_iff_not_dvd.mp
      ((ZMod.isUnit_iff_coprime p 20).mp (he.symm ▸ isUnit_one))
    have hs : idealLayer K p = idealOver K p := by
      ext I
      refine ⟨hover I,fun hi => ?_⟩
      obtain ⟨hprime,hL⟩ := (mem_idealOver hp).mp hi
      refine mem_idealLayer.mpr ⟨(prime_of_mem_idealOver hp hi).ne_zero,?_⟩
      rw [← Ideal.pow_inertiaDeg p I,
        IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K I hd,he,orderOf_one,pow_one]
    rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hd,
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hd, he, orderOf_one,
      one_mul, mul_one] at hm
    rw [hs,idealOver_card K hp,hm,Nat.cast_ofNat]
  · rename_i h
    have hs : idealLayer K p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun I hi => h (hu I hi)
    simp [hs]

def splitRange (Z : ℝ) : Finset ℕ :=
  (Finset.Ioc 0 ⌊Z⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 20]

lemma mem_splitRange {p : ℕ} {Z : ℝ} (hZ : 0 ≤ Z) :
    p ∈ splitRange Z ↔ p.Prime ∧ p ≡ 1 [MOD 20] ∧ (p:ℝ) ≤ Z := by
  simp only [splitRange, Finset.mem_filter, Finset.mem_Ioc, Nat.le_floor_iff hZ]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩, fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

lemma oneDegreePrimes_twenty [IsCyclotomicExtension {20} ℚ K] (R : ℝ)
    (hR : 5 ≤ Real.exp R) :
    (∑ I ∈ oneDegreePrimes K R, 1 / (Ideal.absNorm I : ℝ)) =
      2/5 + 8 * ∑ p ∈ splitRange (Real.exp R), 1 / (p : ℝ) := by
  rw [oneDegreePrimes_sum, splitRange, Finset.sum_filter, Finset.mul_sum]
  have hset : Finset.Icc 1 ⌊Real.exp R⌋₊ = Finset.Ioc 0 ⌊Real.exp R⌋₊ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have h5 : 5 ∈ Finset.Ioc 0 ⌊Real.exp R⌋₊ := by
    exact Finset.mem_Ioc.mpr ⟨by decide, Nat.le_floor (by simpa using hR)⟩
  have hadd : (2/5 : ℝ) =
      ∑ p ∈ Finset.Ioc 0 ⌊Real.exp R⌋₊, (if p = 5 then (2/5 : ℝ) else 0) := by
    simp [h5]
  rw [hset, hadd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ite_eq_left hp, mertensCoeff_twenty K hp]
    simp only [hp, true_and]
    by_cases he : p = 5
    · subst p
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide : ¬(5 ≡ 1 [MOD 20]))]
      norm_num
    · rw [ite_eq_right he, ite_eq_right he]
      split_ifs <;> ring
  · have he : p ≠ 5 := by rintro rfl; exact hp Nat.prime_five
    simp [hp,he]

theorem mertens_splitRange :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop,
      |8 * (∑ p ∈ splitRange Z, 1 / (p : ℝ)) - Real.log (Real.log Z)| ≤ C := by
  let _ : IsCyclotomicExtension {20} ℚ Twenty.K :=
    CyclotomicField.isCyclotomicExtension 20 ℚ
  obtain ⟨C,hC,he⟩ := mertens_oneDegree Twenty.K
  refine ⟨C + 2/5,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually he, eventually_ge_atTop (5 : ℝ)] with Z h hZ
  have h0 : 0 < Z := by linarith
  rw [oneDegreePrimes_twenty _ _ (by rwa [Real.exp_log h0]), Real.exp_log h0] at h
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

def splitLevel (N : ℕ) (Z : ℝ) : Finset ℕ := (splitRange Z).filter (N < ·)

lemma splitLevel_data {N : ℕ} {Z : ℝ} (hN : 20 ≤ N) (p : ℕ) (hp : p ∈ splitLevel N Z) :
    p.Prime ∧ 20 < p ∧ p ≡ 1 [MOD 20] ∧ ¬p ∣ N := by
  have h := Finset.mem_filter.mp hp
  have h' := (Finset.mem_filter.mp h.1).2
  exact ⟨h'.1,hN.trans_lt h.2,h'.2,fun hd => (not_le.mpr h.2)
    (Nat.le_of_dvd (by omega) hd)⟩

lemma splitLevel_missing {N : ℕ} {Z : ℝ} {T : Finset ℕ}
    (hs : T ⊆ splitLevel N Z) (hc : (splitLevel N Z).card ≤ T.card + 1) :
    T ⊆ splitRange Z ∧ (splitRange Z \ T).card ≤ N + 1 := by
  have hsub : splitLevel N Z ⊆ splitRange Z := Finset.filter_subset _ _
  have hlt : splitRange Z \ splitLevel N Z ⊆ Finset.Ioc 0 N := by
    intro p hp
    obtain ⟨hp,hn⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.pos, le_of_not_gt
      (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))⟩
  have hcard := Finset.card_le_card hlt
  rw [Nat.card_Ioc, Nat.sub_zero, Finset.card_sdiff_of_subset hsub] at hcard
  refine ⟨hs.trans hsub,?_⟩
  rw [Finset.card_sdiff_of_subset (hs.trans hsub)]
  omega

def splitB (T : Finset ℕ) : ℕ := (∏ p ∈ T, p)^4

def splitEta (T : Finset ℕ) : ℝ := (∏ p ∈ T, (1 - 1 / (p : ℝ)))^4

lemma splitE_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - 1 / (p : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < p)).mpr (by linarith))

lemma splitEta_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitEta T :=
  pow_pos (Finset.prod_pos fun p h => splitE_pos (hp p h)) _

lemma splitB_pos {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) : 0 < splitB T :=
  pow_pos (Finset.prod_pos fun p h => (hp p h).pos) _

lemma splitB_mul_splitEta {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    (splitB T : ℝ) * splitEta T = ((∏ p ∈ T, (p-1) : ℕ) : ℝ)^4 := by
  rw [splitB, splitEta, Nat.cast_pow, ← mul_pow, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p h => ?_
  rw [Nat.cast_sub (hp p h).one_lt.le, Nat.cast_one, mul_sub, mul_one,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (hp p h).ne_zero)]

lemma splitB_log {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    Real.log (splitB T : ℝ) = 4 * ∑ p ∈ T, Real.log (p : ℝ) := by
  rw [splitB, Nat.cast_pow, Nat.cast_prod, Real.log_pow,
    Real.log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
  norm_num

lemma splitE_log {p : ℕ} (hp : p.Prime) :
    0 ≤ -Real.log (1 - 1 / (p : ℝ)) - 1/p ∧
    -Real.log (1 - 1 / (p : ℝ)) - 1/p ≤ 2 * (1 / (p : ℝ)^2) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hl := splitE_pos hp
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [Real.log_inv] at hu
  constructor
  · linarith [Real.log_le_sub_one_of_pos hl]
  calc
    _ ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 - 1/p := by linarith
    _ = 1 / ((p:ℝ) * (p - 1)) := by
      rw [show 1-1/(p:ℝ) = (p - 1)/p by field_simp]
      field_simp
      ring
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith

lemma splitEta_log {T : Finset ℕ} (hp : ∀ p ∈ T, Nat.Prime p) :
    0 ≤ -Real.log (splitEta T) - 4 * ∑ p ∈ T, 1 / (p:ℝ) ∧
    -Real.log (splitEta T) - 4 * (∑ p ∈ T, 1 / (p:ℝ)) ≤
      8 * ∑' n : ℕ, 1 / (n:ℝ)^2 := by
  rw [splitEta, Real.log_pow, Real.log_prod (fun p h => (splitE_pos (hp p h)).ne')]
  have h0 := Finset.sum_nonneg (s := T) (fun p h => (splitE_log (hp p h)).1)
  have h1 := Finset.sum_le_sum (s := T) (fun p h => (splitE_log (hp p h)).2)
  have h2 := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum T
    (fun n _ => by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h0 h1
  rw [← Finset.mul_sum] at h1
  push_cast
  constructor <;> linarith

theorem mertens_splitLevel (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ, T ⊆ splitLevel N Z →
      (splitLevel N Z).card ≤ T.card + 1 →
      |8 * (∑ p ∈ T, 1 / (p : ℝ)) - Real.log (Real.log Z)| ≤ C := by
  obtain ⟨C,hC,he⟩ := mertens_splitRange
  refine ⟨C + 8*((N:ℝ)+1), by positivity, ?_⟩
  filter_upwards [he] with Z hZ
  intro T hT hc
  obtain ⟨hs, hm⟩ := splitLevel_missing hT hc
  have hlo : 0 ≤ ∑ p ∈ splitRange Z \ T, 1 / (p:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hhi : (∑ p ∈ splitRange Z \ T, 1 / (p:ℝ)) ≤ (N:ℝ)+1 := by
    calc
      _ ≤ ∑ _ ∈ splitRange Z \ T, (1:ℝ) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hh : 1 ≤ p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1.one_lt.le
        exact one_div_le_one_div_of_le (by norm_num) (Nat.one_le_cast.mpr hh) |>.trans_eq
          (one_div_one : (1:ℝ)/1 = 1)
      _ ≤ _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hm
  rw [Finset.sum_sdiff_eq_sub hs] at hlo hhi
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hZ).1], by linarith [(abs_le.mp hZ).2]⟩

/-- Uniform in the possible deletion of a single split prime. -/
theorem splitEta_eventually (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ,
      T ⊆ splitLevel N Z → (splitLevel N Z).card ≤ T.card + 1 →
      c ≤ splitEta T * Real.sqrt (Real.log Z) ∧ splitEta T * Real.sqrt (Real.log Z) ≤ C := by
  obtain ⟨C,hC,he⟩ := mertens_splitLevel N
  let D := 8 * ∑' n : ℕ, 1 / (n:ℝ)^2
  refine ⟨Real.exp (-(C/2 + D)), Real.exp (C/2), Real.exp_pos _, Real.exp_pos _, ?_⟩
  filter_upwards [he, eventually_gt_atTop (1:ℝ)] with Z h hZ
  intro T ht hc
  have hp (p : ℕ) (h : p ∈ T) := (Finset.mem_filter.mp (Finset.mem_filter.mp (ht h)).1).2.1
  have hh := splitEta_log hp
  have hs := abs_le.mp (h T ht hc)
  have hsqrt : 0 < Real.sqrt (Real.log Z) := Real.sqrt_pos_of_pos (Real.log_pos hZ)
  have hr : - (C/2+D) ≤ Real.log (splitEta T * Real.sqrt (Real.log Z)) ∧
      Real.log (splitEta T * Real.sqrt (Real.log Z)) ≤ C/2 := by
    rw [Real.log_mul (splitEta_pos hp).ne' hsqrt.ne', Real.log_sqrt (Real.log_pos hZ).le]
    unfold D
    constructor <;> linarith
  have hp' := mul_pos (splitEta_pos hp) hsqrt
  exact ⟨(Real.exp_le_exp.mpr hr.1).trans_eq (Real.exp_log hp'),
    (Real.exp_log hp').symm.trans_le (Real.exp_le_exp.mpr hr.2)⟩

theorem splitB_eventually (N : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ T : Finset ℕ, T ⊆ splitLevel N Z →
      (splitLevel N Z).card ≤ T.card + 1 →
      Z / 4 ≤ Real.log (splitB T : ℝ) ∧ Real.log (splitB T : ℝ) ≤ Z := by
  have hlim : Tendsto (fun Z => (∑ p ∈ splitRange Z, Real.log (p:ℝ)) / Z)
      atTop (𝓝 ((8:ℝ)⁻¹)) := by
    simpa only [splitRange, show Nat.totient 20 = 8 by decide,
      Nat.cast_ofNat] using Chebyshev.tendsto_sum_log_prime_modEq_div_atTop
        (by decide : Nat.Coprime 1 20)
  have hlim' : Tendsto (fun Z => ((N:ℝ)+1) * (Real.log Z / Z)) atTop (𝓝 0) := by
    simpa only [mul_zero, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul ((N:ℝ) + 1)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    hlim.eventually (lt_mem_nhds (show (1:ℝ)/10 < 8⁻¹ by norm_num)),
    hlim.eventually (gt_mem_nhds (show (8:ℝ)⁻¹ < 1/4 by norm_num)),
    hlim'.eventually (gt_mem_nhds (show (0:ℝ) < 1/40 by norm_num))]
    with Z hZ hlow high herr
  have hz : 0 < Z := by linarith
  rw [← mul_div_assoc] at herr
  have hlow' := (lt_div_iff₀ hz).mp hlow
  have high' := (div_lt_iff₀ hz).mp high
  have herr' := (div_lt_iff₀ hz).mp herr
  intro T ht hc
  obtain ⟨hs, hm⟩ := splitLevel_missing ht hc
  have hp (p : ℕ) (h : p ∈ splitRange Z) := (mem_splitRange hz.le).mp h
  have hlo : 0 ≤ ∑ p ∈ splitRange Z \ T, Real.log (p:ℝ) :=
    Finset.sum_nonneg fun p h => Real.log_nonneg (Nat.one_le_cast.mpr
      (hp p (Finset.mem_sdiff.mp h).1).1.one_lt.le)
  have hhi : (∑ p ∈ splitRange Z \ T, Real.log (p:ℝ)) ≤ ((N:ℝ)+1)*Real.log Z := by
    calc
      _ ≤ ∑ _ ∈ splitRange Z \ T, Real.log Z := Finset.sum_le_sum fun p h =>
        Real.log_le_log (Nat.cast_pos.mpr (hp p (Finset.mem_sdiff.mp h).1).1.pos)
          (hp p (Finset.mem_sdiff.mp h).1).2.2
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.log_pos hZ).le
  rw [Finset.sum_sdiff_eq_sub hs] at hlo hhi
  rw [splitB_log (fun p h => (hp p (hs h)).1)]
  constructor <;> linarith

def splitScale (Y : ℕ) : ℝ := (Real.log (Y:ℝ)) ^ (1/240:ℝ)

theorem splitScale_atTop : Tendsto splitScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/240:ℝ))).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma splitScale_sq {Y : ℕ} (hY : 1 < Y) :
    splitScale Y ^ 2 = (Real.log (Y : ℝ)) ^ (1/120 : ℝ) := by
  rw [splitScale, sq, ← Real.rpow_add (Real.log_pos (by exact_mod_cast hY))]
  norm_num

theorem splitScale_bounds (N : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ Y : ℕ in atTop, ∀ T : Finset ℕ,
      T ⊆ splitLevel N (splitScale Y) → (splitLevel N (splitScale Y)).card ≤ T.card + 1 →
      (splitScale Y / 4 ≤ Real.log (splitB T : ℝ) ∧ Real.log (splitB T : ℝ) ≤ splitScale Y) ∧
      c ≤ splitEta T * Real.sqrt (Real.log (Real.log (Y:ℝ))) ∧
      splitEta T * Real.sqrt (Real.log (Real.log (Y:ℝ))) ≤ C := by
  obtain ⟨c,C,hc,hC,he⟩ := splitEta_eventually N
  let d := Real.sqrt (1/240:ℝ)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨c/d,C/d, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 1, splitScale_atTop.eventually he,
    splitScale_atTop.eventually (splitB_eventually N)] with Y hY h hB
  intro T ht hm
  have hlog : 0 < Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast hY)
  have hη := h T ht hm
  rw [splitScale, Real.log_rpow hlog, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/240)] at hη
  refine ⟨hB T ht hm, (div_le_iff₀ hd).mpr (hη.1.trans_eq ?_),
    (le_div_iff₀ hd).mpr (le_trans (le_of_eq ?_) hη.2)⟩ <;> unfold d <;> ring

theorem splitScale_level_norm (N W : ℕ) (hW : 0 < W) :
    ∀ᶠ Y : ℕ in atTop,
      (↑(W * (∏ p ∈ splitLevel N (splitScale Y), p)^8) : ℝ) ≤
        Real.exp ((Real.log (Y:ℝ)) ^ (1/120:ℝ)) := by
  filter_upwards [eventually_gt_atTop 1, splitScale_atTop.eventually (splitB_eventually N),
    splitScale_atTop.eventually (eventually_ge_atTop 3),
    splitScale_atTop.eventually (eventually_ge_atTop (Real.log W))] with Y hY hB h3 hw
  let S := splitLevel N (splitScale Y)
  have h : Real.log (splitB S : ℝ) ≤ splitScale Y :=
    (hB S (Finset.Subset.refl _) (Nat.le_succ S.card)).2
  have hp : 0 < splitB S :=
    splitB_pos (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.1)
  have he : (∏ p ∈ S,p)^8 = splitB S ^ 2 := by rw [splitB, ← pow_mul]
  change (↑(W * (∏ p ∈ S,p)^8) : ℝ) ≤ _
  rw [he, Nat.cast_mul, Nat.cast_pow, ← splitScale_sq hY]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  nlinarith

end Split
end Twenty
end
