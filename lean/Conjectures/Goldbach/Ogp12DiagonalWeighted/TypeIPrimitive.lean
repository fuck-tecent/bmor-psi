import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIWeights

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset
noncomputable section

def coprimeExtra (a b q : ℕ) : ℕ :=
  ∏ p ∈ (2 * a * b).primeFactors \ q.primeFactors, p

lemma coprimeExtra_pos (a b q : ℕ) : 0 < coprimeExtra a b q :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos

lemma coprimeExtra_dvd (a b q : ℕ) : coprimeExtra a b q ∣ 2 * a * b :=
  (prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans (Nat.prod_primeFactors_dvd (2 * a * b))

lemma coprimeExtra_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) :
    coprimeExtra a b q ≤ 2 * a * b :=
  Nat.le_of_dvd (by positivity) (coprimeExtra_dvd a b q)

lemma coprimeExtra_coprime_q {a b q : ℕ} (hq : 0 < q) : (coprimeExtra a b q).Coprime q := by
  unfold coprimeExtra
  refine Nat.Coprime.prod_left fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  refine hp'.coprime_iff_not_dvd.mpr fun hd => ?_
  exact (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr ⟨hp', hd, hq.ne'⟩)

def coprimeMod (a b q : ℕ) : ℕ := coprimeExtra a b q * q

lemma tau_le_self {n : ℕ} (hn : 0 < n) : tau n ≤ (n : ℝ) := by
  unfold tau
  have hsub : n.divisors ⊆ Icc 1 n := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)⟩
  have hcard : n.divisors.card ≤ n := by
    refine (card_le_card hsub).trans ?_
    rw [Nat.card_Icc]; omega
  exact_mod_cast hcard

lemma coprimeMod_bounds {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    q ≤ coprimeMod a b q ∧ coprimeMod a b q ≤ 2 * a * b * q ∧
    tau (coprimeMod a b q) ≤ (2 * a * b : ℝ) * tau q := by
  have hepos := coprimeExtra_pos a b q
  have hele := coprimeExtra_le ha hb q
  have htauE : tau (coprimeExtra a b q) ≤ (2 * a * b : ℝ) := by
    refine (tau_le_self hepos).trans ?_
    exact_mod_cast hele
  refine ⟨Nat.le_mul_of_pos_left _ hepos, Nat.mul_le_mul_right q hele,
    (tau_submul _ _).trans (mul_le_mul_of_nonneg_right htauE (zero_le_one.trans (one_le_tau hq)))⟩

def coprimeUnits (a b q : ℕ) : Finset ℕ :=
  (range (coprimeExtra a b q)).filter fun r => r.Coprime (coprimeExtra a b q)

lemma coprimeUnits_card_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (q : ℕ) :
    ((coprimeUnits a b q).card : ℝ) ≤ 2 * (a : ℝ) * b := by
  have hle : (coprimeUnits a b q).card ≤ 2 * a * b :=
    ((card_le_card (filter_subset _ _)).trans (by rw [card_range])).trans (coprimeExtra_le ha hb q)
  exact_mod_cast hle

def coprimeLift {a b q : ℕ} (hq : 0 < q) (c r : ℕ) : ℕ :=
  (Nat.chineseRemainder (coprimeExtra_coprime_q (a := a) (b := b) hq) r c).val

lemma coprimeLift_spec {a b q : ℕ} (hq : 0 < q) {c r : ℕ}
    (hc : c.Coprime q) (hr : r.Coprime (coprimeExtra a b q)) :
    (coprimeLift (a := a) (b := b) hq c r).Coprime (coprimeMod a b q) ∧
    ∀ n : ℕ, Nat.ModEq (coprimeMod a b q) n (coprimeLift (a := a) (b := b) hq c r) ↔
      Nat.ModEq q n c ∧ Nat.ModEq (coprimeExtra a b q) n r := by
  set cr := Nat.chineseRemainder (coprimeExtra_coprime_q (a := a) (b := b) hq) r c
  have h1 : cr.val.Coprime (coprimeExtra a b q) := cr.property.1.gcd_eq.trans hr
  have h2 : cr.val.Coprime q := cr.property.2.gcd_eq.trans hc
  refine ⟨h1.mul_right h2, fun n => ?_⟩
  rw [coprimeMod, ← Nat.modEq_and_modEq_iff_modEq_mul (coprimeExtra_coprime_q hq)]
  exact ⟨fun h => ⟨h.2.trans cr.property.2, h.1.trans cr.property.1⟩,
    fun h => ⟨h.2.trans cr.property.1.symm, h.1.trans cr.property.2.symm⟩⟩

lemma coprime_two_ab_iff_extra {a b q c n : ℕ} (ha : 0 < a) (hb : 0 < b) (_hq : 0 < q)
    (hc : c.Coprime q) (hmod : Nat.ModEq q n c) :
    Odd n ∧ n.Coprime (a * b) ↔ n.Coprime (coprimeExtra a b q) := by
  have h2ab : Odd n ∧ n.Coprime (a * b) ↔ n.Coprime (2 * a * b) := by
    rw [show 2 * a * b = 2 * (a * b) by ring]
    exact ⟨fun h => (Nat.coprime_two_right.mpr h.1).mul_right h.2,
      fun h => ⟨Nat.coprime_two_right.mp (Nat.Coprime.coprime_mul_right_right h),
        Nat.Coprime.coprime_mul_left_right h⟩⟩
  rw [h2ab]
  constructor
  · intro h
    exact h.coprime_dvd_right (coprimeExtra_dvd a b q)
  · intro hex
    have hnq : n.Coprime q := hmod.gcd_eq.trans hc
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hg
    have hpn : p ∣ n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hp2 : p ∣ 2 * a * b := hpd.trans (Nat.gcd_dvd_right _ _)
    by_cases hpq : p ∣ q
    · exact hp.ne_one (Nat.dvd_one.mp (hnq ▸ Nat.dvd_gcd hpn hpq))
    · have hpmem : p ∈ (2 * a * b).primeFactors \ q.primeFactors := by
        rw [mem_sdiff]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hp2, by positivity⟩, fun h => ?_⟩
        exact hpq (Nat.dvd_of_mem_primeFactors h)
      have hpE : p ∣ coprimeExtra a b q := dvd_prod_of_mem _ hpmem
      exact hp.ne_one (Nat.dvd_one.mp (hex ▸ Nat.dvd_gcd hpn hpE))

lemma label_coprimeMod {a b d q : ℕ} (ho : Odd d) (hd : d.Coprime (a * b * q)) :
    d.Coprime (coprimeMod a b q) := by
  have hd_ab : d.Coprime (a * b) := Nat.Coprime.coprime_mul_right_right hd
  have hd_q : d.Coprime q := Nat.Coprime.coprime_mul_left_right hd
  have hd_2ab : d.Coprime (2 * a * b) := by
    rw [mul_assoc, Nat.coprime_mul_iff_right, Nat.coprime_two_right]
    exact ⟨ho, hd_ab⟩
  exact (hd_2ab.coprime_dvd_right (coprimeExtra_dvd a b q)).mul_right hd_q

def diskPrimes (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Real.sqrt X⌋₊).filter fun n : ℕ => n.Prime ∧ X ^ (3 / 8 : ℝ) < (n : ℝ)

def coprimeDisk (a b : ℕ) (X : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (retained a b X q c).filter fun z => Odd (normSq a b z) ∧ (normSq a b z).Coprime (a * b)

lemma coprimeDisk_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    {q c : ℕ} (hq : 0 < q) (hc : c.Coprime q) (f : ℕ × ℤ → ℝ) :
    ∑ z ∈ coprimeDisk a b X q c, f z =
      ∑ r ∈ coprimeUnits a b q,
        ∑ z ∈ fullDisk a b (diskPrimes X) ⌊X⌋₊ (coprimeMod a b q)
          (coprimeLift (a := a) (b := b) hq c r), f z := by
  have hepos := coprimeExtra_pos a b q
  have hmaps : ∀ z ∈ coprimeDisk a b X q c, normSq a b z % coprimeExtra a b q ∈ coprimeUnits a b q := by
    intro z hz
    obtain ⟨hret, ho, hab⟩ := mem_filter.mp hz
    have hpair := (mem_filter.mp hret).1
    have hmod : Nat.ModEq q (normSq a b z) c := (mem_pairs.mp hpair).2.2.2.2.2
    have hex := (coprime_two_ab_iff_extra ha hb hq hc hmod).mp ⟨ho, hab⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hepos),
      (Nat.mod_modEq (normSq a b z) (coprimeExtra a b q)).gcd_eq.trans hex⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun r hr => ?_
  have hrlt : r < coprimeExtra a b q := mem_range.mp (mem_filter.mp hr).1
  have hrcop : r.Coprime (coprimeExtra a b q) := (mem_filter.mp hr).2
  have hspec := (coprimeLift_spec (a := a) (b := b) hq hc hrcop).2
  congr 1
  ext ⟨n, m⟩
  simp only [mem_filter, disk_mem ha hb, coprimeDisk, retained, diskPrimes, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hpair, hp, hgt⟩, ho, hab⟩, hrem⟩
    have hax := (axis_le ha hb hx hpair).1
    have hmp := mem_pairs.mp hpair
    have hmodE : Nat.ModEq (coprimeExtra a b q) (normSq a b (n, m)) r := by
      unfold Nat.ModEq; rw [hrem, Nat.mod_eq_of_lt hrlt]
    exact ⟨⟨⟨hmp.1, hax⟩, hp, hgt⟩, hmp.1, hmp.2.2.2.2.1, (hspec _).mpr ⟨hmp.2.2.2.2.2, hmodE⟩⟩
  · rintro ⟨⟨⟨h1, hax⟩, hp, hgt⟩, _, hle, hmodQ⟩
    obtain ⟨hmodq, hmodE⟩ := (hspec _).mp hmodQ
    have hrem : normSq a b (n, m) % coprimeExtra a b q = r :=
      Eq.trans hmodE (Nat.mod_eq_of_lt hrlt)
    have hex : (normSq a b (n, m)).Coprime (coprimeExtra a b q) := hmodE.gcd_eq.trans hrcop
    obtain ⟨ho, hab⟩ := (coprime_two_ab_iff_extra ha hb hq hc hmodq).mpr hex
    have hn_le : n ≤ ⌊X⌋₊ := by
      have hsq : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
      have hns := hle; rw [normSq_eq] at hns; nlinarith
    have hm_le : m.natAbs ≤ ⌊X⌋₊ := by
      have hsq : m.natAbs ≤ m.natAbs ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) m.natAbs
      have hns := hle; rw [normSq_eq] at hns; nlinarith
    have hpair : (n, m) ∈ pairs a b X q c :=
      mem_pairs.mpr ⟨h1, hn_le, by omega, by omega, hle, hmodq⟩
    exact ⟨⟨⟨hpair, hp, hgt⟩, ho, hab⟩, hrem⟩

def excludedDisk (a b : ℕ) (X : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  coprimeDisk a b X q c \ primitivePairs a b X q c

lemma excluded_subset (a b : ℕ) (X : ℝ) (q c : ℕ) :
    excludedDisk a b X q c ⊆ pairs a b X q c :=
  fun _ hz => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).1

private lemma tau_prime_sq {n : ℕ} (hn : n.Prime) : tau (n ^ 2) ≤ 4 := by
  have h1 : tau n = 2 := by
    unfold tau; rw [hn.divisors, card_pair hn.ne_one.symm]; norm_num
  rw [sq]
  exact (tau_submul n n).trans (by rw [h1]; norm_num)

lemma excluded_moment {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X) (q c : ℕ) :
    ∑ z ∈ excludedDisk a b X q c, tau (normSq a b z) ^ 2 ≤
      32 * (a + b : ℝ) * X ^ (3 / 4 : ℝ) * (1 + Real.log ((a + b : ℝ) * X)) ^ 4 := by
  have hx0 : 0 < X := by linarith
  have hx1 : 1 ≤ X := by linarith
  let M := ⌊X ^ (1 / 8 : ℝ)⌋₊
  let U := Icc (-(M : ℤ)) (M : ℤ)
  let P := (Icc 1 ⌊Real.sqrt X⌋₊).filter Nat.Prime
  let R := P ×ˢ U
  have hs : excludedDisk a b X q c ⊆ R.image (fun p => (p.1, (p.1 : ℤ) * p.2)) := by
    rintro ⟨n, m⟩ hz
    obtain ⟨hz, hnot⟩ := mem_sdiff.mp hz
    obtain ⟨hret, ho, hab⟩ := mem_filter.mp hz
    obtain ⟨hpair, hp, hn⟩ := mem_filter.mp hret
    have hd : n ∣ m.natAbs := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hret, hp.coprime_iff_not_dvd.mpr h, ho, hab⟩)
    obtain ⟨k, rfl⟩ := Int.natCast_dvd.mpr hd
    obtain ⟨hn', hm⟩ := axis_le ha hb hx hpair
    refine mem_image.mpr ⟨(n, k), mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hn'⟩, hp⟩, mem_Icc.mpr ?_⟩, rfl⟩
    have hbound : (((n : ℤ) * k).natAbs : ℝ) ≤ Real.sqrt X :=
      (Nat.cast_le.mpr hm).trans (Nat.floor_le (Real.sqrt_nonneg _))
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul] at hbound
    have hless : (k.natAbs : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < n)
      refine hbound.trans ?_
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 3 / 8 + 1 / 8 by norm_num, Real.rpow_add hx0]
      exact mul_le_mul_of_nonneg_right hn.le (by positivity)
    have : k.natAbs ≤ M := Nat.le_floor hless
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℤ => (p.1, (p.1 : ℤ) * p.2)) R := by
    rintro ⟨n₁, k₁⟩ h₁ ⟨n₂, k₂⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, hk⟩ := he
    have hn1 : (n₁ : ℤ) ≠ 0 := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp h₁).1).1).1; omega
    exact Prod.ext rfl (mul_left_cancel₀ hn1 hk)
  have hstep1 : ∑ z ∈ excludedDisk a b X q c, tau (normSq a b z) ^ 2 ≤
      ∑ n ∈ P, ∑ k ∈ U, 16 * tau (a + b * k.natAbs ^ 2) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold tau; positivity)).trans ?_
    rw [sum_image hinj, sum_product]
    refine sum_le_sum fun n hn => sum_le_sum fun k _ => ?_
    have hnorm : normSq a b (n, (n : ℤ) * k) = n ^ 2 * (a + b * k.natAbs ^ 2) := by
      rw [normSq_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_pow]; ring
    rw [hnorm]
    have ht1 : tau (n ^ 2 * (a + b * k.natAbs ^ 2)) ≤ 4 * tau (a + b * k.natAbs ^ 2) :=
      (tau_submul _ _).trans (mul_le_mul_of_nonneg_right
        (tau_prime_sq (mem_filter.mp hn).2) (by unfold tau; positivity))
    have hsq := pow_le_pow_left₀ (by unfold tau; positivity) ht1 2
    linarith only [hsq]
  have hUsum : ∑ k ∈ U, tau (a + b * k.natAbs ^ 2) ^ 2 ≤
      2 * ∑ j ∈ Icc 0 M, tau (a + b * j ^ 2) ^ 2 := by
    have hsub : U ⊆ (Icc 0 M).image (fun j : ℕ => (j : ℤ)) ∪
        (Icc 0 M).image (fun j : ℕ => -(j : ℤ)) := by
      intro k hk
      rw [mem_union, mem_image, mem_image]
      have hk' := mem_Icc.mp hk
      by_cases h0 : 0 ≤ k
      · left; exact ⟨k.natAbs, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · right; exact ⟨k.natAbs, mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold tau; positivity)).trans ?_
    have hui := sum_union_inter (s₁ := (Icc 0 M).image (fun j : ℕ => (j : ℤ)))
      (s₂ := (Icc 0 M).image (fun j : ℕ => -(j : ℤ)))
      (f := fun k : ℤ => tau (a + b * k.natAbs ^ 2) ^ 2)
    have hnn_inter : 0 ≤ ∑ k ∈ (Icc 0 M).image (fun j : ℕ => (j : ℤ)) ∩
        (Icc 0 M).image (fun j : ℕ => -(j : ℤ)), tau (a + b * k.natAbs ^ 2) ^ 2 :=
      sum_nonneg fun _ _ => by unfold tau; positivity
    rw [sum_image (g := fun j : ℕ => (j : ℤ)) (fun x _ y _ h => Int.ofNat.inj h),
      sum_image (g := fun j : ℕ => -(j : ℤ)) (fun x _ y _ h => Int.ofNat.inj (neg_inj.mp h))] at hui
    simp only [Int.natAbs_natCast, Int.natAbs_neg] at hui
    linarith
  let N := a + b * M ^ 2
  have hNpos : 1 ≤ N := by unfold N; omega
  have hNsum : ∑ j ∈ Icc 0 M, tau (a + b * j ^ 2) ^ 2 ≤
      (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 4 := by
    have hmaps : (Icc 0 M).image (fun j => a + b * j ^ 2) ⊆ Icc 1 N := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
      have hjM := (mem_Icc.mp hj).2
      exact mem_Icc.mpr ⟨by omega, by unfold N; gcongr⟩
    have hinjN : Set.InjOn (fun j : ℕ => a + b * j ^ 2) (Icc 0 M) := by
      intro j₁ _ j₂ _ he
      have h1 : b * j₁ ^ 2 = b * j₂ ^ 2 := Nat.add_left_cancel he
      have h2 : j₁ ^ 2 = j₂ ^ 2 := Nat.eq_of_mul_eq_mul_left hb h1
      nlinarith
    have hle1 : ∑ j ∈ Icc 0 M, tau (a + b * j ^ 2) ^ 2 ≤ ∑ r ∈ Icc 1 N, tau r ^ 2 := by
      rw [← sum_image (f := fun r => tau r ^ 2) hinjN]
      exact sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by unfold tau; positivity)
    have htm := tau_moment (Nat.one_le_cast.mpr hNpos : (1 : ℝ) ≤ N) 2
    rw [Nat.floor_natCast] at htm
    exact hle1.trans (by simpa using htm)
  have hM2 : (M : ℝ) ^ 2 ≤ X ^ (1 / 4 : ℝ) := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ X ^ (1 / 8 : ℝ))
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.rpow_mul_natCast hx0.le, show (1 / 8 : ℝ) * ↑(2 : ℕ) = 1 / 4 by norm_num] at h2
    exact h2
  have hNX : (N : ℝ) ≤ (a + b : ℝ) * X ^ (1 / 4 : ℝ) := by
    have h14 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have ha1 : (a : ℝ) ≤ (a : ℝ) * X ^ (1 / 4 : ℝ) := le_mul_of_one_le_right (by positivity) h14
    have hb1 : (b : ℝ) * (M : ℝ) ^ 2 ≤ (b : ℝ) * X ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    unfold N; push_cast; linarith
  have hNX2 : (N : ℝ) ≤ (a + b : ℝ) * X := by
    have h14 : X ^ (1 / 4 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
    exact hNX.trans (mul_le_mul_of_nonneg_left h14 (by positivity))
  have hPcard : (P.card : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
    have h1 : P.card ≤ ⌊Real.sqrt X⌋₊ := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [Nat.card_Icc]; omega
    rw [← Real.sqrt_eq_rpow]
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  refine hstep1.trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_sum]
  have hlog_le : 1 + Real.log (N : ℝ) ≤ 1 + Real.log ((a + b : ℝ) * X) := by
    gcongr
  have hNnn : 0 ≤ 1 + Real.log (N : ℝ) := by
    have := Real.log_nonneg (Nat.one_le_cast.mpr hNpos : (1 : ℝ) ≤ N); linarith
  have hinner : ∑ k ∈ U, tau (a + b * k.natAbs ^ 2) ^ 2 ≤
      2 * ((a + b : ℝ) * X ^ (1 / 4 : ℝ)) * (1 + Real.log ((a + b : ℝ) * X)) ^ 4 := by
    have hNb : ∑ j ∈ Icc 0 M, tau (a + b * j ^ 2) ^ 2 ≤
        (a + b : ℝ) * X ^ (1 / 4 : ℝ) * (1 + Real.log ((a + b : ℝ) * X)) ^ 4 :=
      hNsum.trans (mul_le_mul hNX (pow_le_pow_left₀ hNnn hlog_le 4) (by positivity) (by positivity))
    exact (hUsum.trans (mul_le_mul_of_nonneg_left hNb (by norm_num))).trans_eq (by ring)
  have hcomb := mul_le_mul hPcard (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 16))
    (by positivity) (by positivity)
  refine hcomb.trans_eq ?_
  have hrp : X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  calc
    X ^ (1 / 2 : ℝ) * (16 * (2 * ((a + b : ℝ) * X ^ (1 / 4 : ℝ)) *
        (1 + Real.log ((a + b : ℝ) * X)) ^ 4))
      = 32 * (a + b : ℝ) * (X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) *
        (1 + Real.log ((a + b : ℝ) * X)) ^ 4 := by ring
    _ = _ := by rw [hrp]

lemma mode_total_log {a b : ℕ} {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) {D : Finset ℕ}
    (hd : D ⊆ Icc 1 ⌊X⌋₊) (hcop : ∀ d ∈ D, d.Coprime a ∧ d.Coprime b)
    {z : ℕ × ℤ} (hz : 1 ≤ normSq a b z) :
    ∑ d ∈ D, |modes a b d z| ≤ 10 * Real.log X ^ 2 * tau (normSq a b z) ^ 2 := by
  have hn : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  have ht := one_le_pow₀ (one_le_tau hz) (n := 2)
  have hl' := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le (by linarith : 0 ≤ X))
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log ⌊X⌋₊)
    (by linarith : 1 + Real.log ⌊X⌋₊ ≤ 2 * Real.log X) 2
  refine (mode_total hn hd hcop hz).trans ?_
  linarith only [he, mul_le_mul_of_nonneg_right (one_le_pow₀ hl (n := 2)) (sq_nonneg (tau (normSq a b z))),
    mul_le_mul_of_nonneg_left ht (sq_nonneg (Real.log X))]

def excludedCost (a b : ℕ) (X : ℝ) : ℝ :=
  960 * (a + b : ℝ) * ((a + b : ℝ) + 2) ^ 4 * Real.log X ^ 8 * X ^ (3 / 4 : ℝ)

theorem excluded_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) {U V : ℕ} (hd : U * V ≤ ⌊X⌋₊) (q c : ℕ) :
    |∑ d ∈ labels a b U V q, ∑ z ∈ excludedDisk a b X q c, diskTerm a b U V d z| ≤
      excludedCost a b X := by
  have h0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hsub : labels a b U V q ⊆ Icc 1 ⌊X⌋₊ :=
    Subset.trans (filter_subset _ _) (Icc_subset_Icc_right hd)
  have hcop : ∀ d ∈ labels a b U V q, d.Coprime a ∧ d.Coprime b := by
    intro d hh
    have h3 := (mem_filter.mp hh).2.2
    have hab := Nat.Coprime.coprime_mul_right_right h3
    exact ⟨Nat.Coprime.coprime_mul_right_right hab, Nat.Coprime.coprime_mul_left_right hab⟩
  have hlog (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : Real.log n ≤ Real.log X :=
    Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le h0.le))
  have hlog_ab : 1 + Real.log ((a + b : ℝ) * X) ≤ ((a + b : ℝ) + 2) * Real.log X := by
    have hab_pos : (0 : ℝ) < a + b := by positivity
    rw [Real.log_mul hab_pos.ne' h0.ne']
    have hlab : Real.log (a + b : ℝ) ≤ (a + b : ℝ) :=
      (Real.log_le_sub_one_of_pos hab_pos).trans (by linarith)
    nlinarith
  rw [sum_comm]
  calc
    _ ≤ ∑ z ∈ excludedDisk a b X q c, 30 * Real.log X ^ 4 * tau (normSq a b z) ^ 2 := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
      have hp := excluded_subset a b X q c hz
      have hn := normSq_mem ha hp
      have hu := (mem_product.mp (mem_filter.mp hp).1).1
      have hm := mode_total_log (by linarith : 1 ≤ X) hl hsub hcop (mem_Icc.mp hn).1
      refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
        ((mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ Real.log X * (3 * Real.log X))).trans_eq (by ring)))
      rw [mul_sum]
      refine sum_le_sum fun d hh => ?_
      rw [diskTerm, abs_mul, abs_mul,
        abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (mem_Icc.mp hu).1))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hlog _ hu)
        (weight_bound (mem_Icc.mp (hsub hh)).1 (hlog _ (hsub hh)) (mem_Icc.mp hn).1 (hlog _ hn))
        (abs_nonneg _) hL.le) (abs_nonneg _)
    _ ≤ 30 * Real.log X ^ 4 * (32 * (a + b : ℝ) * X ^ (3 / 4 : ℝ) *
        (((a + b : ℝ) + 2) * Real.log X) ^ 4) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((excluded_moment ha hb hx q c).trans ?_) (by positivity)
      have hnn : 0 ≤ 1 + Real.log ((a + b : ℝ) * X) := by
        have h1 : (1 : ℝ) ≤ (a + b : ℝ) * X := by
          have : (1 : ℝ) ≤ a + b := by exact_mod_cast (by omega : 1 ≤ a + b)
          nlinarith
        linarith [Real.log_nonneg h1]
      gcongr
    _ = _ := by rw [excludedCost, mul_pow]; ring

theorem highSum_reduce {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X θ : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) (hd : smallCut X θ * largeCut X ≤ ⌊X⌋₊) (q c : ℕ) :
    |highSum a b X θ q c| ≤
      |∑ d ∈ labels a b (smallCut X θ) (largeCut X) q,
        ∑ z ∈ coprimeDisk a b X q c, diskTerm a b (smallCut X θ) (largeCut X) d z| +
      excludedCost a b X := by
  have hs : primitivePairs a b X q c ⊆ coprimeDisk a b X q c := fun _ hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.2⟩
  have he (d : ℕ) : ∑ z ∈ primitivePairs a b X q c, diskTerm a b (smallCut X θ) (largeCut X) d z =
      (∑ z ∈ coprimeDisk a b X q c, diskTerm a b (smallCut X θ) (largeCut X) d z) -
        ∑ z ∈ excludedDisk a b X q c, diskTerm a b (smallCut X θ) (largeCut X) d z := by
    rw [excludedDisk, sum_sdiff_eq_sub hs]; ring
  change |∑ d ∈ labels a b (smallCut X θ) (largeCut X) q, ∑ z ∈ primitivePairs a b X q c,
    diskTerm a b (smallCut X θ) (largeCut X) d z| ≤ _
  simp_rw [he, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add_right (excluded_bound ha hb hx hl hd q c) _)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
