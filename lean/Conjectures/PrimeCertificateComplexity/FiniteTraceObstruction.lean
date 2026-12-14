import Mathlib

theorem Conjectures.PrimeCertificateComplexity.FiniteTraceObstruction : (by
  classical
  exact
    ∀ T : Finset ℤ, (∀ t ∈ T, Even t) → ∀ B : ℕ,
     ∃ p : ℕ, p.Prime ∧ max B 3 < p ∧ ∀ t ∈ T, t^2 ≤ 4*(p : ℤ) ∧
     ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ (p : ℤ)+1-t=2*(d : ℤ)*(e : ℤ)) := by
  classical
  intro T hEven B
  have hclasses : ∃ m a : ℕ, 0 < m ∧ a.Coprime m ∧
      ∀ t ∈ T, ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ∣ m ∧
        (a : ℤ) ≡ t - 1 [ZMOD (q : ℤ)] := by
    clear B
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, 0, by decide, by decide, ?_⟩
      simp
    | insert t T ht ih =>
      obtain ⟨m, a, hm, ha, hT⟩ := ih fun x hx => hEven x (Finset.mem_insert_of_mem hx)
      obtain ⟨q, hq_bound, hq⟩ :=
        Nat.exists_infinite_primes (max m (max 2 (t - 1).natAbs) + 1)
      have hmq : m < q := by omega
      have hq_two : 2 < q := by omega
      have hq_trace : (t - 1).natAbs < q := by omega
      have hco : m.Coprime q := (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hm hmq)).symm
      let r := ((t - 1) % (q : ℤ)).toNat
      have hr_cast : (r : ℤ) = (t - 1) % (q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero))
      have hr_mod : (r : ℤ) ≡ t - 1 [ZMOD (q : ℤ)] := by
        change (r : ℤ) % (q : ℤ) = (t - 1) % (q : ℤ)
        rw [hr_cast, Int.emod_emod]
      have hrco : r.Coprime q := by
        apply (hq.coprime_iff_not_dvd.mpr ?_).symm
        intro hd
        have hd_int : (q : ℤ) ∣ (r : ℤ) := by exact_mod_cast hd
        have hd_trace : (q : ℤ) ∣ t - 1 := by
          have hdiff := hr_mod.dvd
          have h := dvd_add hdiff hd_int
          convert h using 1
          ring
        obtain ⟨k, hk⟩ := hEven t (Finset.mem_insert_self t T)
        have ht_ne : t - 1 ≠ 0 := by omega
        have hle := Int.natAbs_le_of_dvd_ne_zero hd_trace ht_ne
        have hle' : q ≤ (t - 1).natAbs := hle
        omega
      obtain ⟨b, hbm, hbq⟩ := Nat.chineseRemainder hco a r
      have hbm_co : b.Coprime m := by
        change b.gcd m = 1
        rw [hbm.gcd_eq]
        exact ha
      have hbq_co : b.Coprime q := by
        change b.gcd q = 1
        rw [hbq.gcd_eq]
        exact hrco
      refine ⟨m * q, b, Nat.mul_pos hm hq.pos, hbm_co.mul_right hbq_co, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · refine ⟨q, hq, hq_two, dvd_mul_left q m, ?_⟩
        exact (Int.natCast_modEq_iff.mpr hbq).trans hr_mod
      · obtain ⟨d, hd, hd_two, hdm, hda⟩ := hT x hx
        refine ⟨d, hd, hd_two, hdm.trans (dvd_mul_right m q), ?_⟩
        exact (Int.natCast_modEq_iff.mpr (hbm.of_dvd hdm)).trans hda
  obtain ⟨m, a, hm, ha, hT⟩ := hclasses
  let S := ∑ t ∈ T, (t.natAbs ^ 2 + t.natAbs)
  obtain ⟨p, hp_big, hp, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 3 + 2 * m + S) hm.ne' ha
  have hp_three : 3 < p := by omega
  refine ⟨p, hp, by omega, ?_⟩
  intro t ht
  obtain ⟨q, hq, hq_two, hqm, hat⟩ := hT t ht
  have ht_sum : t.natAbs ^ 2 + t.natAbs ≤ S :=
    Finset.single_le_sum (fun x (_ : x ∈ T) => Nat.zero_le (x.natAbs ^ 2 + x.natAbs)) ht
  have htsq : ((t.natAbs ^ 2 : ℕ) : ℤ) = t ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have hsq_bound : t ^ 2 ≤ 4 * (p : ℤ) := by
    have hn : t.natAbs ^ 2 ≤ p := by omega
    have hi : ((t.natAbs ^ 2 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hn
    omega
  refine ⟨hsq_bound, ?_⟩
  have hpt : (p : ℤ) ≡ t - 1 [ZMOD (q : ℤ)] :=
    (Int.natCast_modEq_iff.mpr (hp_mod.of_dvd hqm)).trans hat
  let n : ℤ := (p : ℤ) + 1 - t
  have hq_div : (q : ℤ) ∣ n := by
    have hh := dvd_neg.mpr hpt.dvd
    convert hh using 1
    dsimp only [n]
    ring
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hEven t ht
  have hTwo : (2 : ℤ) ∣ n := by
    refine ⟨(j : ℤ) + 1 - k, ?_⟩
    dsimp only [n]
    omega
  have hcoprime : (2 : ℕ).Coprime q := (hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hq_two)).symm
  have hboth : (2 * (q : ℤ)) ∣ n := by
    have hmod : (0 : ℤ) ≡ n [ZMOD (2 * (q : ℤ))] :=
      (Int.modEq_and_modEq_iff_modEq_mul (m := 2) (n := (q : ℤ)) hcoprime).mp
        ⟨Int.modEq_iff_dvd.mpr (by simpa only [sub_zero] using hTwo),
          Int.modEq_iff_dvd.mpr (by simpa only [sub_zero] using hq_div)⟩
    simpa only [sub_zero] using hmod.dvd
  obtain ⟨e, he⟩ := hboth
  have hq_le : q ≤ m := Nat.le_of_dvd hm hqm
  have ht_le : t ≤ (t.natAbs : ℤ) := Int.le_natAbs
  have hN : 2 * (q : ℤ) < n := by
    have hp_b : 2 * q + t.natAbs < p := by omega
    have hh : ((2 * q + t.natAbs : ℕ) : ℤ) < (p : ℤ) := by exact_mod_cast hp_b
    push_cast at hh
    dsimp only [n]
    omega
  have he_gt : 1 < e := by
    by_contra! he_le
    have hpos : 0 ≤ 2 * (q : ℤ) := by positivity
    have hh := mul_le_mul_of_nonneg_left he_le hpos
    omega
  refine ⟨q, e.toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ e)]
  exact he
