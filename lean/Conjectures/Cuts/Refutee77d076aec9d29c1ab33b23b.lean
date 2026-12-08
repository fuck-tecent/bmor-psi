import Conjectures.Goldbach.KcShiftLem72MultiplierMass

namespace KcShiftRefute

open Finset Filter Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337

private lemma singular_eq_S_factor (n : ℕ) :
    CentralSelberg.singular n =
      ∏ p ∈ (n : ℤ).natAbs.primeFactors,
        if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
  rw [Int.natAbs_natCast]
  unfold CentralSelberg.singular
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  split_ifs with hp2
  · have h2 : (2 : ℝ) < p := by exact_mod_cast hp2
    have hsub : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [one_add_div hsub]
    ring
  · rfl

private lemma twin_prod_ge_half :
    (1 / 2 : ℝ) ≤
      ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
  simpa [KcLem72Hunt.twin] using KcLem72Hunt.twin_convergence.2

private lemma exists_huge_singular (M : ℝ) :
    ∃ n : ℕ, 2 ∣ n ∧ 0 < n ∧ M < CentralSelberg.singular n := by
  let Y : ℕ := max 2 (Nat.ceil (Real.exp (2 * M)))
  let n : ℕ := primorial Y
  have hY2 : 2 ≤ Y := le_max_left _ _
  have hn2 : 2 ∣ n := Nat.prime_two.dvd_primorial_iff.mpr hY2
  have hn0 : 0 < n := primorial_pos Y
  have h2Y : 2 ∈ Y.primesLE := Nat.mem_primesLE.mpr ⟨hY2, Nat.prime_two⟩
  have hpf : n.primeFactors = Y.primesLE := primeFactors_primorial Y
  have hfilt : n.primeFactors.filter (fun p => 2 < p) = Y.primesLE.erase 2 := by
    ext p
    rw [hpf, Finset.mem_filter, Finset.mem_erase, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hpY, hpP⟩, hp2⟩
      exact ⟨by omega, hpY, hpP⟩
    · rintro ⟨hpne, hpY, hpP⟩
      have := hpP.two_le
      exact ⟨⟨hpY, hpP⟩, by omega⟩
  have hharm := CentralSelberg.harmonic_product Y
  have hsplit : ∏ p ∈ Y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ =
      (1 - (2 : ℝ)⁻¹)⁻¹ * ∏ p ∈ Y.primesLE.erase 2, (1 - (p : ℝ)⁻¹)⁻¹ :=
    (Finset.mul_prod_erase Y.primesLE (fun p => (1 - (p : ℝ)⁻¹)⁻¹) h2Y).symm
  have h2val : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
  have hterm : ∀ p ∈ Y.primesLE.erase 2,
      (1 - (p : ℝ)⁻¹)⁻¹ ≤ 1 + 1 / ((p : ℝ) - 2) := by
    intro p hp
    have hp_mem := Finset.mem_erase.mp hp
    have hpP := Nat.prime_of_mem_primesLE hp_mem.2
    have hp2 : 2 < p := by have := hpP.two_le; omega
    have hpr : (2 : ℝ) < p := by exact_mod_cast hp2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hrew : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp0, hp1]
    have hrew2 : 1 + 1 / ((p : ℝ) - 2) = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hp2']
      ring
    rw [hrew, hrew2, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hterm0 : ∀ p ∈ Y.primesLE.erase 2, 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    intro p hp
    have hpP := Nat.prime_of_mem_primesLE (Finset.mem_erase.mp hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpP.one_lt
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    exact inv_nonneg.mpr (by linarith)
  have hprod_le : ∏ p ∈ Y.primesLE.erase 2, (1 - (p : ℝ)⁻¹)⁻¹ ≤
      CentralSelberg.singular n := by
    unfold CentralSelberg.singular
    rw [hfilt]
    exact Finset.prod_le_prod₀ hterm0 hterm
  have hlog_sing : Real.log ((Y : ℝ) + 1) ≤ 2 * CentralSelberg.singular n := by
    calc Real.log ((Y : ℝ) + 1)
        ≤ ∏ p ∈ Y.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := hharm
      _ = 2 * ∏ p ∈ Y.primesLE.erase 2, (1 - (p : ℝ)⁻¹)⁻¹ := by rw [hsplit, h2val]
      _ ≤ 2 * CentralSelberg.singular n := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
  have hexp_lt : Real.exp (2 * M) < (Y : ℝ) + 1 := by
    have h1 : Real.exp (2 * M) ≤ (Nat.ceil (Real.exp (2 * M)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (2 * M)) : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast le_max_right 2 (Nat.ceil (Real.exp (2 * M)))
    linarith
  have hM_lt : 2 * M < Real.log ((Y : ℝ) + 1) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_lt
  exact ⟨n, hn2, hn0, by linarith⟩

private noncomputable def sievingPrimes (a y : ℕ) : Finset ℕ :=
  y.primesLE.filter (fun p => ¬ p ∣ a)

private noncomputable def sievingProd (a y : ℕ) : ℕ :=
  ∏ p ∈ sievingPrimes a y, p

private lemma sievingProd_dvd (a y : ℕ) : sievingProd a y ∣ primorial y := by
  unfold sievingProd sievingPrimes
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private lemma sievingProd_squarefree (a y : ℕ) : Squarefree (sievingProd a y) :=
  (squarefree_primorial y).squarefree_of_dvd (sievingProd_dvd a y)

private lemma sievingProd_primeFactors (a y : ℕ) :
    (sievingProd a y).primeFactors = sievingPrimes a y := by
  unfold sievingProd
  exact Nat.primeFactors_prod (fun p hp =>
    Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)

private lemma sievingProd_coprime (a y : ℕ) : (sievingProd a y).Coprime a := by
  unfold sievingProd sievingPrimes
  refine Nat.Coprime.prod_left (fun p hp => ?_)
  obtain ⟨hpY, hpnd⟩ := Finset.mem_filter.mp hp
  exact (Nat.prime_of_mem_primesLE hpY).coprime_iff_not_dvd.mpr hpnd

private noncomputable def affSieve (n a T P : ℕ) (hn : 2 ∣ n) (hP : Squarefree P) :
    BoundingSieve :=
  PrimePairSieve.imageSieve (Finset.Ico 1 (1 + T)) (fun q => q * (a * q + n)) P hP
    (goldbachSieveDensity n) (goldbachSieveDensity_isMultiplicative n)
    (fun p hp _ => goldbachSieveDensity_prime_pos n p hp)
    (fun p hp _ => goldbachSieveDensity_prime_lt_one n p hp (fun _ => hn))

private lemma affSieve_rootCount (n a j : ℕ) [NeZero j] (hja : j.Coprime a) :
    (Finset.univ.filter (fun x : ZMod j => x * ((a : ZMod j) * x + (n : ZMod j)) = 0)).card =
      goldbachSieveRootCount n j := by
  classical
  rw [goldbachSieveRootCount_eq_filter_card]
  let u : (ZMod j)ˣ := ZMod.unitOfCoprime a hja.symm
  have hu : (u : ZMod j) = (a : ZMod j) := ZMod.coe_unitOfCoprime a hja.symm
  let e : ZMod j ≃ ZMod j :=
    { toFun := fun x => -((u : ZMod j) * x)
      invFun := fun y => -((u⁻¹ : (ZMod j)ˣ) * y)
      left_inv := fun x => by
        calc -(((u⁻¹ : (ZMod j)ˣ) : ZMod j) * -((u : ZMod j) * x))
            = (((u⁻¹ : (ZMod j)ˣ) : ZMod j) * (u : ZMod j)) * x := by ring
          _ = (((u⁻¹ * u : (ZMod j)ˣ) : ZMod j)) * x := by rw [Units.val_mul]
          _ = x := by simp
      right_inv := fun y => by
        calc -((u : ZMod j) * -(((u⁻¹ : (ZMod j)ˣ) : ZMod j) * y))
            = ((u : ZMod j) * ((u⁻¹ : (ZMod j)ˣ) : ZMod j)) * y := by ring
          _ = (((u * u⁻¹ : (ZMod j)ˣ) : ZMod j)) * y := by rw [Units.val_mul]
          _ = y := by simp }
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have he : e x = -((a : ZMod j) * x) := by simp [e, hu]
    rw [he]
    calc -((a : ZMod j) * x) * ((n : ZMod j) - -((a : ZMod j) * x))
        = -((a : ZMod j) * (x * ((a : ZMod j) * x + (n : ZMod j)))) := by ring
      _ = 0 := by rw [hx, mul_zero, neg_zero]
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hy' : (e (e.symm y)) * ((n : ZMod j) - e (e.symm y)) = 0 := by
      simpa only [e.apply_symm_apply] using hy
    have he : e (e.symm y) = -((u : ZMod j) * e.symm y) := rfl
    rw [he] at hy'
    have hmul : (u : ZMod j) * (e.symm y * ((a : ZMod j) * e.symm y + (n : ZMod j))) = 0 := by
      rw [← hu]
      linear_combination -hy'
    have h0 := congrArg (fun z => ((u⁻¹ : (ZMod j)ˣ) : ZMod j) * z) hmul
    simp only [mul_zero] at h0
    calc e.symm y * ((a : ZMod j) * e.symm y + (n : ZMod j))
        = (((u⁻¹ * u : (ZMod j)ˣ) : ZMod j)) *
            (e.symm y * ((a : ZMod j) * e.symm y + (n : ZMod j))) := by simp
      _ = ((u⁻¹ : (ZMod j)ˣ) : ZMod j) *
            ((u : ZMod j) * (e.symm y * ((a : ZMod j) * e.symm y + (n : ZMod j)))) := by
          rw [Units.val_mul, mul_assoc]
      _ = 0 := h0

private lemma affSieve_remainder (n a T P j : ℕ) (hn : 2 ∣ n) (hP : Squarefree P)
    [NeZero j] (hja : j.Coprime a) :
    |(affSieve n a T P hn hP).rem j| ≤ goldbachSieveRootCount n j := by
  classical
  have hf : (Finset.Ico 1 (1 + T)).filter (fun q => j ∣ q * (a * q + n)) =
      (Finset.Ico 1 (1 + T)).filter (fun q : ℕ =>
        (q : ZMod j) * ((a : ZMod j) * (q : ZMod j) + (n : ZMod j)) = 0) := by
    apply Finset.filter_congr
    intro q _
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  unfold affSieve
  rw [PrimePairSieve.imageSieve_rem, hf, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h := zmod_predicate_Ico_discrepancy j
    (fun x : ZMod j => x * ((a : ZMod j) * x + (n : ZMod j)) = 0) 1 T
  rw [affSieve_rootCount n a j hja] at h
  simpa only [goldbachSieveDensity_apply, div_mul_eq_mul_div, ← mul_div_assoc, mul_comm] using h

private lemma affSieve_sifted_bound (n a T P z : ℕ) (hn : 2 ∣ n) (hP : Squarefree P)
    (hPa : P.Coprime a) (hz : 1 ≤ z) :
    (((Finset.Ico 1 (1 + T)).filter (fun q => P.Coprime (q * (a * q + n)))).card : ℝ) ≤
      (T : ℝ) / GoldbachSelberg.denominator n P z + (z : ℝ) ^ 2 * (1 + Real.log z) ^ 4 := by
  let s := affSieve n a T P hn hP
  have hnorm : SelbergOptimal.normalizer s z = GoldbachSelberg.denominator n P z := by
    unfold SelbergOptimal.normalizer GoldbachSelberg.denominator
    apply Finset.sum_congr rfl
    intro l _
    rw [BoundingSieve.selbergTerms_apply]
    rfl
  have h := SelbergOptimal.siftedSum_le_log_error s hz (by
    intro d₁ hd₁ d₂ hd₂
    change d₁ ∈ P.divisors at hd₁
    change d₂ ∈ P.divisors at hd₂
    let : NeZero d₁ := ⟨(Nat.pos_of_mem_divisors hd₁).ne'⟩
    let : NeZero d₂ := ⟨(Nat.pos_of_mem_divisors hd₂).ne'⟩
    let : NeZero (d₁.lcm d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
    have hlcm_dvd : d₁.lcm d₂ ∣ P :=
      Nat.lcm_dvd (Nat.dvd_of_mem_divisors hd₁) (Nat.dvd_of_mem_divisors hd₂)
    have hcop : (d₁.lcm d₂).Coprime a := hPa.coprime_dvd_left hlcm_dvd
    have ha' := goldbachSieveRootCount_le_two_pow n d₁
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₁))
    have hb' := goldbachSieveRootCount_le_two_pow n d₂
      (hP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd₂))
    calc
      |s.rem (d₁.lcm d₂)| ≤ (goldbachSieveRootCount n (d₁.lcm d₂) : ℝ) :=
        affSieve_remainder n a T P (d₁.lcm d₂) hn hP hcop
      _ ≤ _ := by
        exact_mod_cast (goldbachSieveRootCount_lcm_le n d₁ d₂).trans
          (Nat.mul_le_mul ha' hb'))
  rw [hnorm] at h
  have hs : s.siftedSum = _ := PrimePairSieve.imageSieve_siftedSum _ _ _ _ _ _ _ _
  rw [hs] at h
  have hm : s.totalMass = T := by
    change ((Finset.Ico 1 (1 + T)).card : ℝ) = T
    simp
  rwa [hm] at h

private lemma sievingProd_denominator_lower (n a y : ℕ) (hn : 2 ∣ n) (hnp : 0 < n)
    (ha : 1 ≤ a) (hap : ∀ p ∈ a.primeFactors, 5 ≤ p) (hacard : a.primeFactors.card ≤ 7)
    (hy : 2 ≤ y) :
    (Real.log (y : ℝ)) ^ 2 ≤
      512 * CentralSelberg.singular n *
        GoldbachSelberg.denominator n (sievingProd a y) (y ^ 8) := by
  let SaP := sievingPrimes a y
  let P := sievingProd a y
  have hP_sq := sievingProd_squarefree a y
  have hP_ne := hP_sq.ne_zero
  have hP_pf := sievingProd_primeFactors a y
  have hdenom : GoldbachSelberg.denominator n P (y ^ 8) =
      ∑ t ∈ SaP.powerset,
        if CentralSelberg.index t ≤ y ^ 8 then CentralSelberg.weight n t else 0 := by
    classical
    have prime (t : Finset ℕ) (ht : t ∈ SaP.powerset) : ∀ p ∈ t, p.Prime :=
      fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp ((Finset.mem_powerset.mp ht) hp)).1
    have hfac (t : Finset ℕ) (ht : t ∈ SaP.powerset) :
        (CentralSelberg.index t).primeFactors = t := Nat.primeFactors_prod (prime t ht)
    have hmap : P.divisors = SaP.powerset.image CentralSelberg.index := by
      ext d
      constructor
      · intro hd
        have hsq := hP_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
        have hmono := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hP_ne
        rw [hP_pf] at hmono
        exact Finset.mem_image.mpr ⟨d.primeFactors, Finset.mem_powerset.mpr hmono,
          Nat.prod_primeFactors_of_squarefree hsq⟩
      · intro hd
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
        exact Nat.mem_divisors.mpr
          ⟨Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp ht), hP_ne⟩
    unfold GoldbachSelberg.denominator
    change (∑ d ∈ P.divisors, _) = _
    rw [hmap, Finset.sum_image (fun a₁ ha₁ b₁ hb₁ hh =>
      (hfac a₁ ha₁).symm.trans ((congrArg Nat.primeFactors hh).trans (hfac b₁ hb₁)))]
    refine Finset.sum_congr rfl fun t ht => ?_
    split_ifs
    · rw [hfac t ht, CentralSelberg.index,
        (goldbachSieveDensity_isMultiplicative n).map_prod_of_prime t (prime t ht)]
      exact (Finset.prod_mul_distrib).symm
    · rfl
  let massP : ℝ := ∏ p ∈ SaP, (1 + CentralSelberg.wgt n p)
  let D : ℝ := GoldbachSelberg.denominator n P (y ^ 8)
  have hSaP_prime : ∀ p ∈ SaP, p.Prime :=
    fun p hp => Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
  have hmassP : 0 ≤ massP := Finset.prod_nonneg (fun p hp => by
    linarith [CentralSelberg.wgt_pos n hn p (hSaP_prime p hp)])
  have hretained : massP ≤ 2 * D := by
    let T := SaP.powerset
    let W := CentralSelberg.weight n
    have wp (t : Finset ℕ) (ht : t ∈ T) : 0 ≤ W t :=
      Finset.prod_nonneg fun p hp =>
        (CentralSelberg.wgt_pos n hn p (hSaP_prime p ((Finset.mem_powerset.mp ht) hp))).le
    have total : (∑ t ∈ T, W t) = massP := (Finset.prod_one_add _).symm
    have heavy_point (t : Finset ℕ) (ht : t ∈ T) :
        (if y ^ 8 < CentralSelberg.index t then W t else 0) * (8 * Real.log y) ≤
          W t * Real.log (CentralSelberg.index t) := by
      have hip : 0 < CentralSelberg.index t :=
        Finset.prod_pos fun p hp => (hSaP_prime p ((Finset.mem_powerset.mp ht) hp)).pos
      split
      · rename_i hl
        apply mul_le_mul_of_nonneg_left _ (wp t ht)
        have hlog := Real.log_le_log (show (0 : ℝ) < ((y ^ 8 : ℕ) : ℝ) by positivity)
          (show ((y ^ 8 : ℕ) : ℝ) ≤ CentralSelberg.index t by exact_mod_cast hl.le)
        simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hlog
      · rw [zero_mul]
        exact mul_nonneg (wp t ht) (Real.log_nonneg (by exact_mod_cast hip))
    have mean := CentralSelberg.powerset_moment SaP (CentralSelberg.wgt n)
      (fun p => Real.log (p : ℝ))
      (fun p hp => (CentralSelberg.wgt_pos n hn p (hSaP_prime p hp)).le)
    have hsumlog (t : Finset ℕ) (ht : t ∈ T) :
        Real.log (CentralSelberg.index t) = ∑ p ∈ t, Real.log (p : ℝ) := by
      unfold CentralSelberg.index
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (hSaP_prime p ((Finset.mem_powerset.mp ht) hp)).ne_zero
    have bound_y : (∑ p ∈ y.primesLE,
        CentralSelberg.wgt n p / (1 + CentralSelberg.wgt n p) * Real.log p) ≤
        4 * Real.log y := by
      calc
        _ ≤ ∑ p ∈ y.primesLE, 2 * (Real.log p / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpP := Nat.prime_of_mem_primesLE hp
          have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpP.one_le)
          rw [CentralSelberg.wgt_ratio n hn p hpP]
          unfold CentralSelberg.rho
          rw [goldbachSieveDensity_prime n p hpP]
          split_ifs <;> ring_nf <;>
            first | rfl | nlinarith [mul_nonneg hlog (inv_nonneg.mpr (Nat.cast_nonneg p : (0 : ℝ) ≤ _))]
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          linarith [CentralSelberg.weighted_harmonic y (by omega)]
    have bound_SaP : (∑ p ∈ SaP,
        CentralSelberg.wgt n p / (1 + CentralSelberg.wgt n p) * Real.log p) ≤
        4 * Real.log y := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_) bound_y
      intro p hp _
      have hpP := Nat.prime_of_mem_primesLE hp
      have hw0 := (CentralSelberg.wgt_pos n hn p hpP).le
      have hl0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
      positivity
    have moment : (∑ t ∈ T, W t * Real.log (CentralSelberg.index t)) ≤
        massP * (4 * Real.log y) := by
      calc
        _ = ∑ t ∈ SaP.powerset, (∏ p ∈ t, CentralSelberg.wgt n p) * (∑ p ∈ t, Real.log p) :=
          Finset.sum_congr rfl (fun t ht => by rw [hsumlog t ht]; rfl)
        _ = _ := mean
        _ ≤ _ := mul_le_mul_of_nonneg_left bound_SaP hmassP
    have hdiff : (∑ t ∈ T, if y ^ 8 < CentralSelberg.index t then W t else 0) = massP - D := by
      rw [← total, show D = _ from hdenom, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : CentralSelberg.index t ≤ y ^ 8 <;> simp [h, not_lt.mpr, lt_of_not_ge, W]
    have hh := (Finset.sum_le_sum heavy_point).trans moment
    rw [← Finset.sum_mul, hdiff] at hh
    have hl : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    change massP ≤ 2 * D
    apply le_of_mul_le_mul_right (a := Real.log (y : ℝ)) _ hl
    linarith only [hh]
  let BaP := y.primesLE.filter (fun p => p ∣ a)
  have hmass_split : CentralSelberg.mass n y =
      (∏ p ∈ BaP, (1 + CentralSelberg.wgt n p)) * massP := by
    unfold CentralSelberg.mass
    exact (Finset.prod_filter_mul_prod_filter_not y.primesLE (fun p => p ∣ a)
      (fun p => 1 + CentralSelberg.wgt n p)).symm
  have hBaP_sub : BaP ⊆ a.primeFactors := by
    intro p hp
    obtain ⟨hpY, hp_dvd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpY, hp_dvd, by omega⟩
  have hBaP_card : BaP.card ≤ 7 := (Finset.card_le_card hBaP_sub).trans hacard
  have hBaP_factor : ∀ p ∈ BaP, 1 + CentralSelberg.wgt n p ≤ 2 := by
    intro p hp
    have hp_pf := hBaP_sub hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hap p hp_pf
    have hpP := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    unfold CentralSelberg.wgt CentralSelberg.rho
    rw [goldbachSieveDensity_prime n p hpP]
    split_ifs
    · have hp0 : (p : ℝ) ≠ 0 := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hp1 : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by
        intro h
        have : (p : ℝ) = 1 := by
          field_simp [hp0] at h
          linarith
        linarith
      rw [show (1 : ℝ) + 1 / (p : ℝ) * (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) by
        field_simp [hp0, hp1]
        ring]
      rw [div_le_iff₀ h2]
      linarith
    · have hp0 : (p : ℝ) ≠ 0 := by linarith
      have h2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
      have hp2 : (1 : ℝ) - 2 / (p : ℝ) ≠ 0 := by
        intro h
        have : (p : ℝ) = 2 := by
          field_simp [hp0] at h
          linarith
        linarith
      rw [show (1 : ℝ) + 2 / (p : ℝ) * (1 - 2 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 2) by
        field_simp [hp0, hp2]
        ring]
      rw [div_le_iff₀ h2]
      linarith
  have hBaP_prod : (∏ p ∈ BaP, (1 + CentralSelberg.wgt n p)) ≤ 128 := by
    calc (∏ p ∈ BaP, (1 + CentralSelberg.wgt n p))
        ≤ ∏ _p ∈ BaP, (2 : ℝ) := Finset.prod_le_prod₀
          (fun p hp => by
            linarith [CentralSelberg.wgt_pos n hn p
              (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1)])
          hBaP_factor
      _ = (2 : ℝ) ^ BaP.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ 7 := pow_le_pow_right₀ (by norm_num) hBaP_card
      _ = 128 := by norm_num
  have hmass_le : CentralSelberg.mass n y ≤ 128 * massP := by
    rw [hmass_split]
    exact mul_le_mul_of_nonneg_right hBaP_prod hmassP
  have hy0 : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
  have hlog_le : Real.log (y : ℝ) ≤ Real.log ((y : ℝ) + 1) :=
    Real.log_le_log hy0 (by linarith)
  have hsq_le : (Real.log (y : ℝ)) ^ 2 ≤ (Real.log ((y : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg hy1) hlog_le 2
  have heu := CentralSelberg.euler_mass n y hn hnp
  change (Real.log ((y : ℝ) + 1)) ^ 2 ≤ 2 * CentralSelberg.singular n * CentralSelberg.mass n y at heu
  have hsing0 : 0 ≤ CentralSelberg.singular n :=
    le_trans zero_le_one (CentralSelberg.singular_one_le n)
  calc (Real.log (y : ℝ)) ^ 2
      ≤ (Real.log ((y : ℝ) + 1)) ^ 2 := hsq_le
    _ ≤ 2 * CentralSelberg.singular n * CentralSelberg.mass n y := heu
    _ ≤ 2 * CentralSelberg.singular n * (128 * massP) :=
        mul_le_mul_of_nonneg_left hmass_le (by linarith)
    _ ≤ 2 * CentralSelberg.singular n * (128 * (2 * D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hretained (by norm_num)) (by linarith)
    _ = 512 * CentralSelberg.singular n * D := by ring

private lemma rw_le_Qgood (n a T : ℕ) (x : ℝ)
    (ha : 1 ≤ a) (hx3 : 3 ≤ x) (hT : Nat.floor x / a < T) :
    (∑ p ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
      (((Finset.Ico 1 (1 + T)).filter
          (fun q => Nat.Prime q ∧ Nat.Prime (a * q + n))).card : ℝ) *
        (Real.log x) ^ 2 := by
  classical
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx3])
  let Qgood : Finset ℕ :=
    (Finset.Ico 1 (1 + T)).filter (fun q => Nat.Prime q ∧ Nat.Prime (a * q + n))
  let R : Finset ℕ := Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1)
  change (∑ p ∈ R, ∑ q ∈ R,
      if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
          (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
      then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
      (Qgood.card : ℝ) * (Real.log x) ^ 2
  rw [Finset.sum_comm]
  have hinner : ∀ q ∈ R,
      (∑ p ∈ R,
        if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        if q ∈ Qgood then (Real.log x) ^ 2 else 0 := by
    intro q _
    by_cases hq : q ∈ Qgood
    · rw [ite_eq_left hq]
      calc (∑ p ∈ R,
            if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
                (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
            then Real.log (p : ℝ) * Real.log (q : ℝ) else 0)
          ≤ ∑ p ∈ R, if p = a * q + n then (Real.log x) ^ 2 else 0 := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            split_ifs with hcond hpeq
            · rcases hcond with ⟨hpP, hqP, -, hpx, -⟩
              have hq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqP.one_le)
              have hqp : q ≤ p := by
                have h1 : q ≤ a * q := Nat.le_mul_of_pos_left q ha
                omega
              have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast hqp) hpx
              have hlp : Real.log (p : ℝ) ≤ Real.log x :=
                Real.log_le_log (by exact_mod_cast hpP.pos) hpx
              have hlq : Real.log (q : ℝ) ≤ Real.log x :=
                Real.log_le_log (by exact_mod_cast hqP.pos) hqx
              rw [sq]
              exact mul_le_mul hlp hlq hq0 hlogx0
            · exfalso
              apply hpeq
              have hsub := hcond.2.2.2.2
              zify
              linarith only [hsub]
            · exact sq_nonneg _
            · exact le_rfl
        _ = if a * q + n ∈ R then (Real.log x) ^ 2 else 0 :=
            Finset.sum_ite_eq' R (a * q + n) (fun _ => (Real.log x) ^ 2)
        _ ≤ (Real.log x) ^ 2 := by
            split_ifs
            · exact le_rfl
            · exact sq_nonneg _
    · rw [ite_eq_right hq]
      have hzero : ∀ p ∈ R,
          (if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) = 0 := by
        intro p _
        split_ifs with hcond
        · exfalso
          apply hq
          rcases hcond with ⟨hpP, hqP, -, hpx, hsub⟩
          have hpeq : p = a * q + n := by zify; linarith only [hsub]
          have hpfl : p ≤ Nat.floor x := Nat.le_floor hpx
          have haq : a * q ≤ Nat.floor x := by omega
          have hqdiv : q ≤ Nat.floor x / a :=
            (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact haq)
          have hqI : q ∈ Finset.Ico 1 (1 + T) := Finset.mem_Ico.mpr ⟨hqP.one_le, by omega⟩
          refine Finset.mem_filter.mpr ⟨hqI, hqP, ?_⟩
          rwa [← hpeq]
        · rfl
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  calc (∑ q ∈ R, ∑ p ∈ R,
        if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0)
      ≤ ∑ q ∈ R, (if q ∈ Qgood then (Real.log x) ^ 2 else 0) := Finset.sum_le_sum hinner
    _ = ∑ q ∈ R.filter (· ∈ Qgood), (Real.log x) ^ 2 := (Finset.sum_filter _ _).symm
    _ ≤ ∑ _q ∈ Qgood, (Real.log x) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun _ hq => (Finset.mem_filter.mp hq).2)
          (fun _ _ _ => sq_nonneg _)
    _ = (Qgood.card : ℝ) * (Real.log x) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]

private lemma rw_le_sieve (n a y : ℕ) (x : ℝ)
    (hn : 2 ∣ n) (hnp : 0 < n) (ha : 1 ≤ a)
    (hap : ∀ p ∈ a.primeFactors, 5 ≤ p) (hacard : a.primeFactors.card ≤ 7)
    (hy : 2 ≤ y) (hx3 : 3 ≤ x) (hax : (a : ℝ) ≤ x)
    (hlogxy : (Real.log x) ^ 2 ≤ 625 * (Real.log (y : ℝ)) ^ 2) :
    (∑ p ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
      ∑ q ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
        if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
            (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
        then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
      640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) +
        (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
          (Real.log x) ^ 2) := by
  classical
  let T : ℕ := Nat.floor x / a + 1
  let Qgood : Finset ℕ :=
    (Finset.Ico 1 (1 + T)).filter (fun q => Nat.Prime q ∧ Nat.Prime (a * q + n))
  have hx0 : 0 ≤ x := by linarith only [hx3]
  have hRw_le :
      (∑ p ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
        ∑ q ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (Qgood.card : ℝ) * (Real.log x) ^ 2 :=
    rw_le_Qgood n a T x ha hx3 (by dsimp [T]; omega)
  let P := sievingProd a y
  have hP_sq := sievingProd_squarefree a y
  have hP_cop := sievingProd_coprime a y
  have hP_dvd := sievingProd_dvd a y
  have hsmall : (Qgood.filter (fun q => q ≤ y)).card ≤ y := by
    have hsub : Qgood.filter (fun q => q ≤ y) ⊆ Finset.Icc 1 y := by
      intro q hq
      obtain ⟨hqQ, hqy⟩ := Finset.mem_filter.mp hq
      have hq1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hqQ).1).1
      exact Finset.mem_Icc.mpr ⟨hq1, hqy⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hlarge : (Qgood.filter (fun q => ¬ q ≤ y)).card ≤
      ((Finset.Ico 1 (1 + T)).filter (fun q => P.Coprime (q * (a * q + n)))).card := by
    refine Finset.card_le_card (fun q hq => ?_)
    obtain ⟨hqQ, hqy⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqI, hqP, haqnP⟩ := Finset.mem_filter.mp hqQ
    have hq_ndvd_prim : ¬ q ∣ primorial y := fun h => hqy (hqP.dvd_primorial_iff.mp h)
    have hq_ndvd_P : ¬ q ∣ P := fun h => hq_ndvd_prim (h.trans hP_dvd)
    have hPq : P.Coprime q := (hqP.coprime_iff_not_dvd.mpr hq_ndvd_P).symm
    have hgt : y < a * q + n := by
      have h1 : q ≤ a * q := Nat.le_mul_of_pos_left q ha
      omega
    have haqn_ndvd_prim : ¬ (a * q + n) ∣ primorial y :=
      fun h => (not_le.mpr hgt) (haqnP.dvd_primorial_iff.mp h)
    have haqn_ndvd_P : ¬ (a * q + n) ∣ P := fun h => haqn_ndvd_prim (h.trans hP_dvd)
    have hPaqn : P.Coprime (a * q + n) := (haqnP.coprime_iff_not_dvd.mpr haqn_ndvd_P).symm
    exact Finset.mem_filter.mpr ⟨hqI, hPq.mul_right hPaqn⟩
  have hQcard : (Qgood.card : ℝ) ≤
      (((Finset.Ico 1 (1 + T)).filter (fun q => P.Coprime (q * (a * q + n)))).card : ℝ) + y := by
    have hsplit := Finset.card_filter_add_card_filter_not (fun q => q ≤ y) (s := Qgood)
    exact_mod_cast (show Qgood.card ≤
      ((Finset.Ico 1 (1 + T)).filter (fun q => P.Coprime (q * (a * q + n)))).card + y by omega)
  have hz : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hsift := affSieve_sifted_bound n a T P (y ^ 8) hn hP_sq hP_cop hz
  let D := GoldbachSelberg.denominator n P (y ^ 8)
  have hDpos : 0 < D := GoldbachSelberg.denominator_pos n P hn hP_sq hz
  have hDlower := sievingProd_denominator_lower n a y hn hnp ha hap hacard hy
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hT_le : (T : ℝ) ≤ 2 * x / (a : ℝ) := by
    have hdiv : ((Nat.floor x / a : ℕ) : ℝ) ≤ x / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos]
      have hmul : (Nat.floor x / a : ℕ) * a ≤ Nat.floor x := Nat.div_mul_le_self _ _
      exact le_trans (by exact_mod_cast hmul) (Nat.floor_le hx0)
    have h1x : (1 : ℝ) ≤ x / (a : ℝ) := (one_le_div ha_pos).mpr hax
    have hT_cast : (T : ℝ) = ((Nat.floor x / a : ℕ) : ℝ) + 1 := by
      dsimp [T]
      push_cast
      rfl
    calc (T : ℝ) = ((Nat.floor x / a : ℕ) : ℝ) + 1 := hT_cast
      _ ≤ x / (a : ℝ) + x / (a : ℝ) := add_le_add hdiv h1x
      _ = 2 * x / (a : ℝ) := by ring
  have hsing0 : 0 ≤ CentralSelberg.singular n :=
    le_trans zero_le_one (CentralSelberg.singular_one_le n)
  have hmain : (T : ℝ) / D * (Real.log x) ^ 2 ≤
      640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) := by
    have hlog2_le : (Real.log x) ^ 2 ≤ 625 * (512 * CentralSelberg.singular n * D) :=
      hlogxy.trans (mul_le_mul_of_nonneg_left hDlower (by norm_num))
    have hT_div : (T : ℝ) / D ≤ (2 * x / (a : ℝ)) / D :=
      div_le_div_of_nonneg_right hT_le hDpos.le
    have hTD_nonneg : 0 ≤ (2 * x / (a : ℝ)) / D :=
      div_nonneg (div_nonneg (mul_nonneg (by norm_num) hx0) ha_pos.le) hDpos.le
    have hmul := mul_le_mul hT_div hlog2_le (sq_nonneg _) hTD_nonneg
    have hDne : D ≠ 0 := hDpos.ne'
    have hane : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hrhs : (2 * x / (a : ℝ)) / D * (625 * (512 * CentralSelberg.singular n * D)) =
        640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) := by
      calc (2 * x / (a : ℝ)) / D * (625 * (512 * CentralSelberg.singular n * D))
          = 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) * (D / D) := by ring
        _ = 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) * 1 := by
            rw [div_self hDne]
        _ = 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) := mul_one _
    exact hmul.trans_eq hrhs
  have hcard_mul : (Qgood.card : ℝ) * (Real.log x) ^ 2 ≤
      ((T : ℝ) / D + ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4)) *
        (Real.log x) ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 : (Qgood.card : ℝ) ≤
        ((T : ℝ) / D + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) + (y : ℝ) :=
      hQcard.trans (add_le_add hsift (le_refl (y : ℝ)))
    exact h1.trans_eq (by ring)
  calc (∑ p ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
        ∑ q ∈ Finset.range (Nat.floor (x + ((n : ℤ).natAbs : ℝ)) + 1),
          if (Nat.Prime p ∧ Nat.Prime q ∧ 0 ≤ (p : ℝ) ∧ (p : ℝ) ≤ x ∧
              (p : ℤ) - (n : ℤ) = (a : ℤ) * (q : ℤ))
          then Real.log (p : ℝ) * Real.log (q : ℝ) else 0)
      ≤ (Qgood.card : ℝ) * (Real.log x) ^ 2 := hRw_le
    _ ≤ ((T : ℝ) / D + ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4)) *
          (Real.log x) ^ 2 := hcard_mul
    _ = (T : ℝ) / D * (Real.log x) ^ 2 +
          ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
            (Real.log x) ^ 2 := by ring
    _ ≤ 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) +
          ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
            (Real.log x) ^ 2 := add_le_add hmain le_rfl

end KcShiftRefute

open Conjectures.Goldbach.ShiftPairSieve.Foundation

theorem Conjectures.Cuts.Refutee77d076aec9d29c1ab33b23b : ¬ (let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i; let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1)); let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1); let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0; ∀ k : ℕ, 7 ≤ k → ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → |(∑ a ∈ mset k B x, Rw x N a 0 x) - S N * x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ))| ≤ ε * (S N * x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ)))) := by
  classical
  intro H
  let mult := fun (k : ℕ) (B x : ℝ) (a : ℕ) => ∃ f : Fin k → ℕ, (∀ i : Fin k, Nat.Prime (f i)) ∧ (∀ i : Fin k, (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) < (f i : ℝ) ∧ (f i : ℝ) ≤ (Real.log x) ^ (2 * (7 : ℝ) ^ (i : ℕ) * B)) ∧ a = ∏ i : Fin k, f i
  let mset := fun (k : ℕ) (B x : ℝ) => @Finset.filter ℕ (mult k B x) (Classical.decPred (mult k B x)) (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1))
  let S := fun (N : ℤ) => 2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) * (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  let Sa := fun (N : ℤ) (a : ℕ) => S N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)
  let Rw := fun (x : ℝ) (N : ℤ) (a : ℕ) (u v : ℝ) => ∑ p ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), ∑ q ∈ Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1), if (Nat.Prime p ∧ Nat.Prime q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) ≤ v ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ)) then Real.log (p : ℝ) * Real.log (q : ℝ) else 0
  change ∀ k : ℕ, 7 ≤ k → ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B → ∀ N : ℤ, N ≠ 0 → Even N → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → |(∑ a ∈ mset k B x, Rw x N a 0 x) - S N * x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ))| ≤ ε * (S N * x * (∑ a ∈ mset k B x, Sa N a / (a : ℝ))) at H
  obtain ⟨B, hB, hH⟩ := H 7 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Mtarget : ℝ := 6000000 / (Real.log 2) ^ 7
  obtain ⟨n, hn2, hn0, hsing_big⟩ := KcShiftRefute.exists_huge_singular Mtarget
  let N : ℤ := (n : ℤ)
  have hN0 : N ≠ 0 := by dsimp [N]; exact_mod_cast hn0.ne'
  have hNe : Even N := by
    obtain ⟨m, hm⟩ := hn2
    exact ⟨(m : ℤ), by dsimp [N]; omega⟩
  have hsing_le_SN : CentralSelberg.singular n ≤ S N := by
    have htwin := KcShiftRefute.twin_prod_ge_half
    have h2twin : 1 ≤ 2 * ∏' p : ℕ,
        if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by linarith only [htwin]
    have hsing0 : 0 ≤ CentralSelberg.singular n :=
      le_trans zero_le_one (CentralSelberg.singular_one_le n)
    have heq := KcShiftRefute.singular_eq_S_factor n
    change CentralSelberg.singular n =
      ∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 at heq
    dsimp [S]
    rw [← heq]
    calc CentralSelberg.singular n
        = 1 * CentralSelberg.singular n := (one_mul _).symm
      _ ≤ (2 * ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
            CentralSelberg.singular n := mul_le_mul_of_nonneg_right h2twin hsing0
  have hSN_big : Mtarget < S N := lt_of_lt_of_le hsing_big hsing_le_SN
  have hSN1 : 1 ≤ S N := le_trans (CentralSelberg.singular_one_le n) hsing_le_SN
  have hSN_pos : 0 < S N := by linarith only [hSN1]
  have hmass := Conjectures.Goldbach.KcShiftLem72MultiplierMass 7 (by norm_num) B hB N hN0 hNe
  rcases hmass with ⟨C, hC, x₀, hx₀, hx_mass⟩
  obtain ⟨x₁, hx₁, hx_H⟩ := hH B le_rfl N hN0 hNe (1 / 2 : ℝ) (by norm_num)
  let Mexp : ℝ := ((7 : ℝ) ^ (7 : ℕ) - 1) * B / 3
  let Kceil : ℕ := Nat.ceil Mexp + 10
  have hMexp_le : Mexp ≤ (Kceil : ℝ) := by
    have := Nat.le_ceil Mexp
    dsimp [Kceil]
    push_cast
    linarith only [this]
  have hlog_littleO := (isLittleO_log_rpow_rpow_atTop ((Kceil + 6 : ℕ) : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 5)).bound (by norm_num : (0 : ℝ) < 1 / 96)
  have h_ev : ∀ᶠ x : ℝ in Filter.atTop,
      x₀ ≤ x ∧ x₁ ≤ x ∧ Real.exp (Real.exp (2 * C)) ≤ x ∧ Real.exp 100 ≤ x ∧
        ‖(Real.log x) ^ ((Kceil + 6 : ℕ) : ℝ)‖ ≤ (1 / 96 : ℝ) * ‖x ^ (1 / 5 : ℝ)‖ :=
    (Filter.eventually_ge_atTop x₀).and
      ((Filter.eventually_ge_atTop x₁).and
        ((Filter.eventually_ge_atTop (Real.exp (Real.exp (2 * C)))).and
          ((Filter.eventually_ge_atTop (Real.exp 100)).and hlog_littleO)))
  obtain ⟨x, hxx₀, hxx₁, hxexp, hx100, hxo⟩ := h_ev.exists
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 100) hx100
  have hx_ge3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hlogx_ge60 : 60 ≤ Real.log x := by
    have h1 : 100 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx100
    linarith only [h1]
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_ge60]
  have hlogx_ge2 : 2 ≤ Real.log x := by linarith only [hlogx_ge60]
  have hmass_x := hx_mass x hxx₀
  have hH_x := hx_H x hxx₁
  clear H hH hx_mass hx_H
  have hloglog : 2 * C ≤ Real.log (Real.log x) := by
    have h1 : Real.exp (2 * C) ≤ Real.log x :=
      (Real.le_log_iff_exp_le hx_pos).mpr hxexp
    exact (Real.le_log_iff_exp_le hlogx_pos).mpr h1
  have hloglog_pos : 0 < Real.log (Real.log x) := by linarith only [hC, hloglog]
  have hC_half : C / Real.log (Real.log x) ≤ 1 / 2 := by
    rw [div_le_iff₀ hloglog_pos]
    linarith only [hloglog]
  have hSa_lower : (1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N ≤
      ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ) := by
    have h1 : |∑ a ∈ mset 7 B x, Sa N a / (a : ℝ) - (Real.log 2) ^ 7 * S N| ≤
        C * (Real.log 2) ^ 7 * S N / Real.log (Real.log x) := by
      simpa only [mset, mult, S, Sa] using hmass_x.2.1
    have h2 : C * (Real.log 2) ^ 7 * S N / Real.log (Real.log x) ≤
        (1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N := by
      have hfac : 0 ≤ (Real.log 2) ^ 7 * S N := by positivity
      calc C * (Real.log 2) ^ 7 * S N / Real.log (Real.log x)
          = (C / Real.log (Real.log x)) * ((Real.log 2) ^ 7 * S N) := by ring
        _ ≤ (1 / 2 : ℝ) * ((Real.log 2) ^ 7 * S N) := mul_le_mul_of_nonneg_right hC_half hfac
        _ = (1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N := by ring
    have h3 := (abs_le.mp h1).1
    linarith only [h2, h3]
  have hSa_upper : ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ) ≤ 2 * S N := by
    simpa only [mset, mult, S, Sa] using hmass_x.2.2.2
  have hrecip_sum : ∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ) ≤ 2 := by
    have hterm : ∀ a ∈ mset 7 B x, S N * ((1 : ℝ) / (a : ℝ)) ≤ Sa N a / (a : ℝ) := by
      intro a _
      have hprod1 : 1 ≤ ∏ p ∈ a.primeFactors,
          if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
        apply Finset.one_le_prod₀
        intro p _
        split_ifs with hp2
        · have h2r : (2 : ℝ) < p := by exact_mod_cast hp2
          rw [le_div_iff₀ (by linarith only [h2r])]
          linarith only [h2r]
        · exact le_rfl
      have hSa_ge : S N ≤ Sa N a := by
        dsimp [Sa]
        exact le_mul_of_one_le_right hSN_pos.le hprod1
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hSa_ge (Nat.cast_nonneg _)
    have hsum_le : S N * ∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ) ≤ S N * 2 := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum hterm).trans (by linarith only [hSa_upper])
    exact le_of_mul_le_mul_left hsum_le hSN_pos
  have hlower : ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * (S N) ^ 2) * x ≤
      ∑ a ∈ mset 7 B x, Rw x N a 0 x := by
    have hR0 : 0 ≤ S N * x * ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ) := by
      have hsum0 : 0 ≤ ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ) := by
        have hpos : 0 ≤ (1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N := by positivity
        exact hpos.trans hSa_lower
      positivity
    have hH1 := (abs_le.mp hH_x).1
    have hhalf : (1 / 2 : ℝ) * (S N * x * ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ)) ≤
        ∑ a ∈ mset 7 B x, Rw x N a 0 x := by linarith only [hR0, hH1]
    have hmul : (1 / 2 : ℝ) * (S N * x * ((1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N)) ≤
        (1 / 2 : ℝ) * (S N * x * ∑ a ∈ mset 7 B x, Sa N a / (a : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hSa_lower (by positivity)
    have hrew : (1 / 2 : ℝ) * (S N * x * ((1 / 2 : ℝ) * (Real.log 2) ^ 7 * S N)) =
        ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * (S N) ^ 2) * x := by ring
    linarith only [hhalf, hmul, hrew]
  have hlogpow_bound : 96 * (Real.log x) ^ (Kceil + 6) ≤ x ^ (1 / 5 : ℝ) := by
    have h1 : 0 ≤ (Real.log x) ^ ((Kceil + 6 : ℕ) : ℝ) := Real.rpow_nonneg hlogx_pos.le _
    have h2 : 0 ≤ x ^ (1 / 5 : ℝ) := Real.rpow_nonneg hx_pos.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2,
      Real.rpow_natCast] at hxo
    linarith only [hxo]
  have hceil_le : ((Nat.ceil ((Real.log x) ^ Mexp) + 1 : ℕ) : ℝ) ≤ x := by
    have hx_big : x ^ (1 / 5 : ℝ) ≤ x := by
      have hx1 : 1 ≤ x := by linarith only [hx_ge3]
      calc x ^ (1 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have h1 : (Real.log x) ^ Mexp ≤ (Real.log x) ^ (Kceil : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hMexp_le
    rw [Real.rpow_natCast] at h1
    have h2 : (1 : ℝ) ≤ (Real.log x) ^ 6 := one_le_pow₀ (by linarith only [hlogx_ge2])
    have h3 : (Nat.ceil ((Real.log x) ^ Mexp) : ℝ) < (Real.log x) ^ Mexp + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hlogx_pos.le _)
    have h4 : ((Nat.ceil ((Real.log x) ^ Mexp) + 1 : ℕ) : ℝ) ≤
        96 * (Real.log x) ^ (Kceil + 6) := by
      push_cast
      have hk1 : 1 ≤ (Real.log x) ^ Kceil := one_le_pow₀ (by linarith only [hlogx_ge2])
      have hk6 : (Real.log x) ^ Kceil ≤ (Real.log x) ^ (Kceil + 6) := by
        rw [pow_add (Real.log x) Kceil 6]
        exact le_mul_of_one_le_right (by linarith only [hk1]) h2
      linarith only [h1, h3, hk1, hk6]
    exact h4.trans (hlogpow_bound.trans hx_big)
  let y : ℕ := Nat.floor (x ^ (1 / 20 : ℝ))
  have hy_ge2_and_log : 2 ≤ y ∧ (Real.log x) ^ 2 ≤ 625 * (Real.log (y : ℝ)) ^ 2 := by
    let w : ℝ := x ^ (1 / 100 : ℝ)
    have hw_pos : 0 < w := Real.rpow_pos_of_pos hx_pos _
    have hw2 : 2 ≤ w := by
      have hexp1 : Real.exp 1 ≤ w := by
        have heq : Real.exp 1 = (Real.exp 100) ^ (1 / 100 : ℝ) := by
          rw [← Real.exp_mul]
          norm_num
        rw [heq]
        exact Real.rpow_le_rpow (Real.exp_pos 100).le hx100 (by norm_num)
      have he2 : 2 < Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        have hne : Real.exp 1 ≠ 2 := by
          intro h
          have h2 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith only [this]
          have h1 : (2 : ℝ) < Real.exp 1 := by
            have := Real.exp_one_gt_d9
            linarith only [this]
          linarith only [h, h1]
        have := Real.exp_one_gt_d9
        linarith only [this]
      linarith only [hexp1, he2]
    have hw4 : x ^ (1 / 25 : ℝ) = w ^ 4 := by
      rw [show w ^ 4 = x ^ ((1 / 100 : ℝ) * 4) from (Real.rpow_mul_natCast hx_pos.le _ _).symm]
      norm_num
    have hw5 : x ^ (1 / 20 : ℝ) = w ^ 5 := by
      rw [show w ^ 5 = x ^ ((1 / 100 : ℝ) * 5) from (Real.rpow_mul_natCast hx_pos.le _ _).symm]
      norm_num
    have hv16 : (16 : ℝ) ≤ x ^ (1 / 25 : ℝ) := by
      rw [hw4]
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ w ^ 4 := pow_le_pow_left₀ (by norm_num) hw2 4
    have hvu : x ^ (1 / 25 : ℝ) + 1 ≤ x ^ (1 / 20 : ℝ) := by
      rw [hw4, hw5, pow_succ]
      have hw4_ge : 16 ≤ w ^ 4 := by rw [← hw4]; exact hv16
      have hmul : 2 * w ^ 4 ≤ w ^ 4 * w := by
        rw [mul_comm (w ^ 4) w]
        exact mul_le_mul_of_nonneg_right hw2 (by positivity)
      linarith only [hw4_ge, hmul]
    have hvy : x ^ (1 / 25 : ℝ) < (y : ℝ) := by
      have hlt := Nat.lt_floor_add_one (x ^ (1 / 20 : ℝ))
      change x ^ (1 / 20 : ℝ) < (y : ℝ) + 1 at hlt
      linarith only [hvu, hlt]
    have hy2 : 2 ≤ y := by
      by_contra hlt
      have hyr : (y : ℝ) < 2 := by exact_mod_cast (by omega : y < 2)
      linarith only [hv16, hvy, hyr]
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hlog_v : Real.log (x ^ (1 / 25 : ℝ)) ≤ Real.log (y : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hvy.le
    rw [Real.log_rpow hx_pos] at hlog_v
    have hlogxy : Real.log x ≤ 25 * Real.log (y : ℝ) := by linarith only [hlog_v]
    have hsq : (Real.log x) ^ 2 ≤ (25 * Real.log (y : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogx_pos.le hlogxy 2
    exact ⟨hy2, by linarith only [hsq, show (25 * Real.log (y : ℝ)) ^ 2 = 625 * (Real.log (y : ℝ)) ^ 2 by ring]⟩
  have hy2 : 2 ≤ y := hy_ge2_and_log.1
  have hlogxy : (Real.log x) ^ 2 ≤ 625 * (Real.log (y : ℝ)) ^ 2 := hy_ge2_and_log.2
  have h_each : ∀ a ∈ mset 7 B x,
      Rw x N a 0 x ≤ 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) +
        (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
          (Real.log x) ^ 2) := by
    intro a ha
    have ha_mem : a ∈ Finset.range (Nat.ceil ((Real.log x) ^ Mexp) + 1) ∧ mult 7 B x a := by
      simpa only [mset, Finset.mem_filter] using ha
    have ha_range : a < Nat.ceil ((Real.log x) ^ Mexp) + 1 := Finset.mem_range.mp ha_mem.1
    have hax : (a : ℝ) ≤ x := by
      have ha_le : (a : ℝ) ≤ ((Nat.ceil ((Real.log x) ^ Mexp) + 1 : ℕ) : ℝ) := by
        exact_mod_cast ha_range.le
      exact ha_le.trans hceil_le
    obtain ⟨f, hfP, hfb, hfa⟩ := ha_mem.2
    have ha1 : 1 ≤ a := by
      rw [hfa]
      exact Finset.prod_pos (fun i _ => (hfP i).pos)
    have hap : ∀ p ∈ a.primeFactors, 5 ≤ p := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [hfa] at hpd
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
      have heq : p = f i := (Nat.prime_dvd_prime_iff_eq hpP (hfP i)).mp hi
      have hexp : 1 ≤ (7 : ℝ) ^ (i : ℕ) * B := by
        have h7 : (1 : ℝ) ≤ 7 ^ (i : ℕ) := one_le_pow₀ (by norm_num)
        have hmul : 1 * 2 ≤ (7 : ℝ) ^ (i : ℕ) * B :=
          mul_le_mul h7 hB (by norm_num) (by positivity)
        linarith only [hmul]
      have hlog_pow : Real.log x ≤ (Real.log x) ^ ((7 : ℝ) ^ (i : ℕ) * B) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hexp
        rwa [Real.rpow_one] at h
      have hpr5 : (5 : ℝ) < (p : ℝ) := by
        rw [heq]
        linarith only [hlogx_ge60, hlog_pow, (hfb i).1]
      exact_mod_cast hpr5.le
    have hacard : a.primeFactors.card ≤ 7 := by
      have hsub : a.primeFactors ⊆ Finset.univ.image f := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        rw [hfa] at hpd
        obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpP.prime _).mp hpd
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i,
          ((Nat.prime_dvd_prime_iff_eq hpP (hfP i)).mp hi).symm⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
    exact KcShiftRefute.rw_le_sieve n a y x hn2 hn0 ha1 hap hacard hy2 hx_ge3 hax hlogxy
  have hsum_Rw : ∑ a ∈ mset 7 B x, Rw x N a 0 x ≤
      640000 * CentralSelberg.singular n * x * (∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ)) +
        ((mset 7 B x).card : ℝ) *
          (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
            (Real.log x) ^ 2) := by
    calc ∑ a ∈ mset 7 B x, Rw x N a 0 x
        ≤ ∑ a ∈ mset 7 B x, (640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) +
            (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
              (Real.log x) ^ 2)) := Finset.sum_le_sum h_each
      _ = ∑ a ∈ mset 7 B x, 640000 * CentralSelberg.singular n * x * (1 / (a : ℝ)) +
            ∑ _a ∈ mset 7 B x,
              (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
                (Real.log x) ^ 2) := Finset.sum_add_distrib
      _ = 640000 * CentralSelberg.singular n * x * (∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ)) +
            ((mset 7 B x).card : ℝ) *
              (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
                (Real.log x) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have herr_le_x : ((mset 7 B x).card : ℝ) *
      (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
        (Real.log x) ^ 2) ≤ x := by
    have hy_le : (y : ℝ) ≤ x ^ (1 / 20 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hy8_le_x : ((y ^ 8 : ℕ) : ℝ) ≤ x := by
      rw [Nat.cast_pow]
      calc (y : ℝ) ^ 8 ≤ (x ^ (1 / 20 : ℝ)) ^ 8 := pow_le_pow_left₀ hy_pos.le hy_le 8
        _ = x ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul_natCast hx_pos.le]
            congr 1
            norm_num
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge3]) (by norm_num)
        _ = x := Real.rpow_one x
    have hy16_le : ((y ^ 8 : ℕ) : ℝ) ^ 2 ≤ x ^ (4 / 5 : ℝ) := by
      rw [Nat.cast_pow, ← pow_mul]
      calc (y : ℝ) ^ 16 ≤ (x ^ (1 / 20 : ℝ)) ^ 16 := pow_le_pow_left₀ hy_pos.le hy_le 16
        _ = x ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_mul_natCast hx_pos.le]
            congr 1
            norm_num
    have hy_le_x45 : (y : ℝ) ≤ x ^ (4 / 5 : ℝ) := by
      calc (y : ℝ) ≤ x ^ (1 / 20 : ℝ) := hy_le
        _ ≤ x ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx_ge3]) (by norm_num)
    have hlog_y8 : 1 + Real.log ((y ^ 8 : ℕ) : ℝ) ≤ 2 * Real.log x := by
      have h1 : Real.log ((y ^ 8 : ℕ) : ℝ) ≤ Real.log x :=
        Real.log_le_log (by positivity) hy8_le_x
      linarith only [h1, hlogx_ge2]
    have hlog_y8_0 : 0 ≤ 1 + Real.log ((y ^ 8 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ (y ^ 8 : ℕ) := by exact_mod_cast (Nat.one_le_pow _ _ (by omega : 1 ≤ y))
      linarith only [Real.log_nonneg h1]
    have hlog_y8_4 : (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 ≤ (2 * Real.log x) ^ 4 :=
      pow_le_pow_left₀ hlog_y8_0 hlog_y8 4
    have hbracket : (y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 ≤
        32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 := by
      have h1_le_log4 : 1 ≤ (2 * Real.log x) ^ 4 := one_le_pow₀ (by linarith only [hlogx_ge2])
      have hpart1 : (y : ℝ) ≤ x ^ (4 / 5 : ℝ) * (2 * Real.log x) ^ 4 := by
        calc (y : ℝ) ≤ x ^ (4 / 5 : ℝ) := hy_le_x45
          _ = x ^ (4 / 5 : ℝ) * 1 := (mul_one _).symm
          _ ≤ x ^ (4 / 5 : ℝ) * (2 * Real.log x) ^ 4 :=
              mul_le_mul_of_nonneg_left h1_le_log4 (Real.rpow_nonneg hx_pos.le _)
      have hpart2 : ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 ≤
          x ^ (4 / 5 : ℝ) * (2 * Real.log x) ^ 4 :=
        mul_le_mul hy16_le hlog_y8_4 (pow_nonneg hlog_y8_0 4) (Real.rpow_nonneg hx_pos.le _)
      linarith only [hpart1, hpart2, show 2 * (x ^ (4 / 5 : ℝ) * (2 * Real.log x) ^ 4) =
        32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 by ring]
    have hcard_le : ((mset 7 B x).card : ℝ) ≤ 3 * (Real.log x) ^ Kceil := by
      have hsub : (mset 7 B x).card ≤ Nat.ceil ((Real.log x) ^ Mexp) + 1 := by
        have hflt := Finset.card_le_card (Finset.filter_subset (mult 7 B x)
          (Finset.range (Nat.ceil ((Real.log x) ^ Mexp) + 1)))
        simpa only [mset, Finset.card_range] using hflt
      have hsubR : ((mset 7 B x).card : ℝ) ≤ (Nat.ceil ((Real.log x) ^ Mexp) : ℝ) + 1 := by
        exact_mod_cast hsub
      have hceil_lt : (Nat.ceil ((Real.log x) ^ Mexp) : ℝ) < (Real.log x) ^ Mexp + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hlogx_pos.le _)
      have hpow_le : (Real.log x) ^ Mexp ≤ (Real.log x) ^ (Kceil : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge2]) hMexp_le
      rw [Real.rpow_natCast] at hpow_le
      have hk1 : 1 ≤ (Real.log x) ^ Kceil := one_le_pow₀ (by linarith only [hlogx_ge2])
      linarith only [hsubR, hceil_lt, hpow_le, hk1]
    have hprod_le : ((mset 7 B x).card : ℝ) *
        (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
          (Real.log x) ^ 2) ≤
        x ^ (4 / 5 : ℝ) * (96 * (Real.log x) ^ (Kceil + 6)) := by
      have h1 : 0 ≤ ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
          (Real.log x) ^ 2 := by
        have : 0 ≤ (y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 := by
          positivity
        positivity
      have h2 : ((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
          (Real.log x) ^ 2 ≤ 32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 6 := by
        calc _ ≤ (32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4) * (Real.log x) ^ 2 :=
              mul_le_mul_of_nonneg_right hbracket (sq_nonneg _)
          _ = 32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 6 := by ring
      calc ((mset 7 B x).card : ℝ) *
            (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
              (Real.log x) ^ 2)
          ≤ (3 * (Real.log x) ^ Kceil) * (32 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 6) :=
            mul_le_mul hcard_le h2 h1 (by positivity)
        _ = x ^ (4 / 5 : ℝ) * (96 * (Real.log x) ^ (Kceil + 6)) := by
            rw [pow_add]
            ring
    calc ((mset 7 B x).card : ℝ) *
          (((y : ℝ) + ((y ^ 8 : ℕ) : ℝ) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4) *
            (Real.log x) ^ 2)
        ≤ x ^ (4 / 5 : ℝ) * (96 * (Real.log x) ^ (Kceil + 6)) := hprod_le
      _ ≤ x ^ (4 / 5 : ℝ) * x ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogpow_bound (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ ((4 / 5 : ℝ) + (1 / 5 : ℝ)) := (Real.rpow_add hx_pos _ _).symm
      _ = x := by norm_num
  have hupper : ∑ a ∈ mset 7 B x, Rw x N a 0 x ≤ 1280001 * S N * x := by
    have h1 : 640000 * CentralSelberg.singular n * x * (∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ)) ≤
        1280000 * S N * x := by
      have hsing0 : 0 ≤ CentralSelberg.singular n :=
        le_trans zero_le_one (CentralSelberg.singular_one_le n)
      calc 640000 * CentralSelberg.singular n * x * (∑ a ∈ mset 7 B x, (1 : ℝ) / (a : ℝ))
          ≤ 640000 * CentralSelberg.singular n * x * 2 :=
            mul_le_mul_of_nonneg_left hrecip_sum (by positivity)
        _ = 1280000 * CentralSelberg.singular n * x := by ring
        _ ≤ 1280000 * S N * x := by
            apply mul_le_mul_of_nonneg_right _ hx_pos.le
            exact mul_le_mul_of_nonneg_left hsing_le_SN (by norm_num)
    have h2 : x ≤ S N * x := le_mul_of_one_le_left hx_pos.le hSN1
    linarith only [hsum_Rw, herr_le_x, h1, h2]
  have hcomb : ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * (S N) ^ 2) * x ≤ 1280001 * S N * x :=
    hlower.trans hupper
  have hSNx_pos : 0 < S N * x := mul_pos hSN_pos hx_pos
  have hdiv : (1 / 4 : ℝ) * (Real.log 2) ^ 7 * S N ≤ 1280001 := by
    have hcomb' : ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * S N) * (S N * x) ≤ 1280001 * (S N * x) := by
      linarith only [hcomb,
        show ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * (S N) ^ 2) * x =
          ((1 / 4 : ℝ) * (Real.log 2) ^ 7 * S N) * (S N * x) by ring,
        show 1280001 * S N * x = 1280001 * (S N * x) by ring]
    exact le_of_mul_le_mul_right hcomb' hSNx_pos
  have htarget_lt : 1500000 < (1 / 4 : ℝ) * (Real.log 2) ^ 7 * S N := by
    have hl7 : 0 < (Real.log 2) ^ 7 := pow_pos hlog2_pos 7
    have hlt := mul_lt_mul_of_pos_left hSN_big hl7
    have heq : (Real.log 2) ^ 7 * Mtarget = 6000000 := by
      dsimp [Mtarget]
      field_simp [hl7.ne']
    linarith only [hlt, heq]
  linarith only [hdiv, htarget_lt]
