import Conjectures.Goldbach.Anon07Local.Base333

-- OurGoldbachProofs/anon-manuscript (Apache-2.0), aeb26a667.
-- Adapted AllScalesEPSElliott/Applications/ShiftedSmoothPairSieve.lean to the community modules.


-- Prefix adaptation to [1,N], using the CRT and model from Ogp00Joint.
namespace Sq333.Pre
open AllScalesEPSElliott Finset MeasureTheory Real Filter
open scoped Classical
noncomputable section

/-- Initial segment count of a prescribed `shiftedPrimes z M h`-smooth pair along `n ≡ b [ZMOD M]`. -/
def prefixPairCount (N z M h : ℕ) (b : ℤ) (j : ℕ × ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)] ∧
    smoothPartOn (shiftedPrimes z M h) n = j.1 ∧
    smoothPartOn (shiftedPrimes z M h) (n + h) = j.2)).card

/-- Direct shifted/AP sieve comparison on `[1,N]` for any admissible `(d, e)`. -/
theorem prefixPairSieve (input : FundamentalSieveLemmaInput) :
    ∃ c > (0 : ℝ), ∀ {z M h d e N : ℕ} {b : ℤ}, 1 ≤ M → 1 ≤ h → 2 ≤ z →
      admissibleShiftedPair z M h (d, e) → M * (d * e) < N → ∀ {D : ℝ}, (z : ℝ) < D →
      let P := shiftedPairModelMass z M h (d, e)
      let V := shiftedPairProduct z M h d e
      |(prefixPairCount N z M h b (d, e) : ℝ) - ((N : ℝ) / M) * P| ≤
        c * ((((N : ℝ) / M) * P + V) * exp (-(log D / log z)) + D * log D) + 1 := by
  obtain ⟨c, hc, hsieve⟩ := smoothSieve_interval_bound input
  refine ⟨c, hc, ?_⟩
  intro z M h d e N b hM hh hz had hN D hD
  have ⟨hd, he, hde, hsd, hse⟩ := had
  dsimp only at hd he hde hsd hse
  have hpr : ∀ p ∈ shiftedPrimes z M h, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
  have hN0 : 0 < N := (Nat.zero_le _).trans_lt hN
  have hq : 0 < M * (d * e) := mul_pos hM (mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero he))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  dsimp only
  by_cases hpar : 2 ∣ M * h ∨ 2 ∣ d * e
  · obtain ⟨hdM, heM⟩ := admissibleShiftedPair_coprime_mod had
    obtain ⟨r, hr, hcrt⟩ := shifted_crt_residue (h := h) (b := b) hM hd he hde hdM heM
    obtain ⟨_, hdR, heR⟩ := (hcrt r).mpr Nat.ModEq.rfl
    obtain ⟨u, hu⟩ := hdR
    obtain ⟨v, hv⟩ := heR
    have hrel : d * u + h = e * v := by rw [← hu, hv]
    let q := M * (d * e)
    let A := (0 : ℕ)
    let B := N
    let a : ℤ := if r = 0 then 0 else -1
    let b' : ℕ := (B - r) / q
    have ha0 : -1 ≤ a := by unfold a; split <;> omega
    have hr' : r < q := hr
    have hab : a < (b' : ℤ) := by
      unfold a
      split
      · have hp : 1 ≤ b' := (Nat.le_div_iff_mul_le hq).mpr (by rw [one_mul]; omega)
        omega
      · exact lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (Int.natCast_nonneg b')
    have hbad_adm : ∀ p ∈ primesTo (z : ℝ),
        (shiftedPairBad M h d e u v p).card ≤ min 2 (p - 1) ∧ ∀ x ∈ shiftedPairBad M h d e u v p, x < p := by
      intro p hp
      have hpm : p ∈ Nat.primesLE z := by simpa [primesTo] using hp
      have hprime := Nat.prime_of_mem_primesLE hpm
      refine ⟨?_, fun x hx => ?_⟩
      · rw [shiftedPairBad_card hrel hprime]
        by_cases h1 : p ∣ M * h
        · rw [ite_eq_left h1]; exact Nat.zero_le _
        · rw [ite_eq_right h1]; split_ifs with h2
          · have := hprime.two_le; omega
          · have hp2 : p ≠ 2 := by
              rintro rfl; rcases hpar with h1' | h2' <;> contradiction
            have := hprime.two_le; omega
      · by_cases h1 : p ∣ M * h
        · simp [shiftedPairBad, h1] at hx
        · let _ : Fact p.Prime := ⟨hprime⟩
          have hcond : p.Prime ∧ ¬ p ∣ M * h := ⟨hprime, h1⟩
          rw [shiftedPairBad, dite_eq_left hcond] at hx
          obtain ⟨y, _, rfl⟩ := mem_image.mp hx; exact y.val_lt
    have H := hsieve (z : ℝ) D a (b' : ℤ) (by exact_mod_cast hz) hD hab
      (shiftedPairBad M h d e u v) hbad_adm
    have hV : (∏ p ∈ primesTo (z : ℝ), (1 - ((shiftedPairBad M h d e u v p).card : ℝ) / p)) =
        shiftedPairProduct z M h d e := by
      have hpr' : primesTo (z : ℝ) = Nat.primesLE z := by simp [primesTo]
      rw [hpr', shiftedPairProduct, ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE z) (fun p => ¬ p ∣ M * h)]
      have h1 : (∏ p ∈ (Nat.primesLE z).filter (fun p => ¬ ¬ p ∣ M * h),
          (1 - ((shiftedPairBad M h d e u v p).card : ℝ) / p)) = 1 := by
        apply Finset.prod_eq_one; intro p hp
        have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
        have hdiv : p ∣ M * h := not_not.mp (mem_filter.mp hp).2
        simp [shiftedPairBad_card hrel hprime, hdiv]
      rw [h1, mul_one]; apply Finset.prod_congr rfl; intro p hp
      have hprime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hnd : ¬ p ∣ M * h := (mem_filter.mp hp).2
      rw [shiftedPairBad_card hrel hprime, ite_eq_right hnd]; split_ifs <;> norm_num
    have hcard_eq : prefixPairCount N z M h b (d, e) =
        ((Ioc (a : ℤ) (b' : ℤ)).filter fun k => ∀ p ∈ primesTo (z : ℝ),
          (k % (p : ℤ)).toNat ∉ shiftedPairBad M h d e u v p).card := by
      have hI : Icc 1 N = Ioc A B := by ext n; simp only [mem_Icc, mem_Ioc, A, B]; omega
      rw [prefixPairCount, hI]
      have hon (k : ℕ) (hn : 0 < r + q * k) :
          (smoothPartOn (shiftedPrimes z M h) (r + q * k) = d ∧
            smoothPartOn (shiftedPrimes z M h) (r + q * k + h) = e) ↔
          ∀ p ∈ primesTo (z : ℝ), (((k : ℤ) % (p : ℤ)).toNat) ∉ shiftedPairBad M h d e u v p := by
        have h0 : r + q * k = d * (u + (M * e) * k) := by dsimp [q]; rw [hu]; ring
        have h1 : r + q * k + h = e * (v + (M * d) * k) := by
          dsimp [q]; calc r + M * (d * e) * k + h = (d * u + h) + M * (d * e) * k := by rw [hu]; ring
            _ = e * v + M * (d * e) * k := by rw [hrel]
            _ = e * (v + M * d * k) := by ring
        have hu0 : u + (M * e) * k ≠ 0 := by intro hz'; rw [h0, hz', mul_zero] at hn; exact hn.false
        have hv0 : v + (M * d) * k ≠ 0 := by intro hz'; rw [hz', mul_zero] at h1; omega
        rw [h1, h0, smoothPartOn_mul_eq_iff hpr hd hu0 hsd, smoothPartOn_mul_eq_iff hpr he hv0 hse]
        have hpr' : primesTo (z : ℝ) = Nat.primesLE z := by simp [primesTo]
        rw [hpr']; constructor
        · intro hall p hp
          by_cases hnd : ¬ p ∣ M * h
          · have hpP : p ∈ shiftedPrimes z M h := mem_filter.mpr ⟨hp, hnd⟩
            rw [shiftedPairBad_mem hrel (Nat.prime_of_mem_primesLE hp) hnd, not_or]
            have hcast (x y : ℕ) : (p : ℤ) ∣ x + ((y : ℕ) : ℤ) * (k : ℤ) ↔ p ∣ x + y * k := by exact_mod_cast Iff.rfl
            rw [hcast, hcast]; exact ⟨hall.1 p hpP, hall.2 p hpP⟩
          · simp [shiftedPairBad, not_not.mp hnd]
        · intro hall
          have hcast (x y p : ℕ) : (p : ℤ) ∣ x + ((y : ℕ) : ℤ) * (k : ℤ) ↔ p ∣ x + y * k := by exact_mod_cast Iff.rfl
          constructor <;> intro p hpP
          · have hmem := (mem_filter.mp hpP).1; have hnd := (mem_filter.mp hpP).2
            have hnot := hall p hmem
            rw [shiftedPairBad_mem hrel (Nat.prime_of_mem_primesLE hmem) hnd, not_or, hcast, hcast] at hnot
            exact hnot.1
          · have hmem := (mem_filter.mp hpP).1; have hnd := (mem_filter.mp hpP).2
            have hnot := hall p hmem
            rw [shiftedPairBad_mem hrel (Nat.prime_of_mem_primesLE hmem) hnd, not_or, hcast, hcast] at hnot
            exact hnot.2
      have hint (k : ℕ) : A < r + q * k ∧ r + q * k ≤ B ↔ a < (k:ℤ) ∧ k ≤ b' := by
        have hv : 0 < q*k ↔ 0 < k := by
          constructor
          · intro h0; by_contra! hk; rw [show k = 0 by omega,mul_zero] at h0; omega
          · exact fun hk => Nat.mul_pos hq hk
        dsimp [a,b',A]
        rw [Nat.le_div_iff_mul_le hq,Nat.mul_comm k q]
        split <;> omega
      have hnEq (n : ℕ) (hn : n ∈ (Ioc A B).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (M : ℤ)] ∧
          smoothPartOn (shiftedPrimes z M h) n = d ∧ smoothPartOn (shiftedPrimes z M h) (n + h) = e)) :
          n = r + q * (n / q) := by
        obtain ⟨_, hnb, hs1, hs2⟩ := mem_filter.mp hn
        have hmod := (hcrt n).mp ⟨hnb, hs1 ▸ smoothPartOn_dvd _ n, hs2 ▸ smoothPartOn_dvd _ (n + h)⟩
        have hm : n % q = r := Eq.trans hmod (Nat.mod_eq_of_lt hr)
        simpa only [hm] using (Nat.mod_add_div n q).symm
      apply Finset.card_nbij' (fun n : ℕ => ((n / q : ℕ) : ℤ)) (fun k : ℤ => r + q * k.toNat)
      · intro n hn
        have hn' := hnEq n hn
        obtain ⟨hi, _, h1, h2⟩ := mem_filter.mp hn
        obtain ⟨hAn, hnB⟩ := mem_Ioc.mp hi
        have hk := (hint (n / q)).mp (hn' ▸ ⟨hAn, hnB⟩)
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk.1, Int.ofNat_le.mpr hk.2⟩, ?_⟩
        exact (hon (n / q) (hn' ▸ (Nat.zero_le A).trans_lt hAn)).mp ⟨hn' ▸ h1, hn' ▸ h2⟩
      · intro k hk
        obtain ⟨hi, hres⟩ := mem_filter.mp hk; obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hi
        have hk0 : (0 : ℤ) ≤ k := by omega
        have heqi := Int.toNat_of_nonneg hk0
        have hnb := (hint k.toNat).mpr ⟨by omega, Int.ofNat_le.mp (heqi ▸ hhi)⟩
        have hcrt_k := (hcrt (r + q * k.toNat)).mpr (by
          change (r + q * k.toNat) % q = r % q; rw [Nat.add_mul_mod_self_left])
        have hsm := (hon k.toNat ((Nat.zero_le A).trans_lt hnb.1)).mpr (by simpa only [heqi] using hres)
        exact mem_filter.mpr ⟨mem_Ioc.mpr hnb, hcrt_k.1, hsm.1, hsm.2⟩
      · intro n hn; change r + q * (Int.ofNat (n / q)).toNat = n; exact (hnEq n hn).symm
      · intro k hk
        have hlo := (mem_Ioc.mp (mem_filter.mp hk).1).1
        have hk0 : (0 : ℤ) ≤ k := by omega
        change (((r + q * k.toNat) / q : ℕ) : ℤ) = k
        rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add, Int.toNat_of_nonneg hk0]
    rw [hV, ← hcard_eq] at H
    simp only [Int.cast_natCast] at H
    let V := shiftedPairProduct z M h d e
    let E := exp (-(log D / log z))
    let y : ℝ := (N : ℝ) / (q : ℝ)
    let x : ℝ := (b' : ℝ) - (a : ℝ)
    have hend : |x - y| ≤ 1 := by
      have hb' : (q : ℝ) * (b' : ℝ) + ((N - r) % q : ℕ) = (N : ℝ) - r := by
        rw [← Nat.cast_sub (by omega : r ≤ N)]
        exact_mod_cast Nat.div_add_mod (N - r) q
      have hmb : (((N - r) % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt (N - r) hq
      have hqr : (0 : ℝ) < q := by exact_mod_cast hq
      have hrr : (r:ℝ) < q := by exact_mod_cast hr'
      have h0 := Nat.cast_nonneg (α := ℝ) ((N-r) % q)
      have h1 := Nat.cast_nonneg (α := ℝ) r
      dsimp [x,y,a]
      rw [abs_le, le_sub_comm, div_le_iff₀ hqr, sub_le_comm, le_div_iff₀ hqr]
      split <;> push_cast
      · rename_i hzero
        rw [hzero,Nat.cast_zero] at hb'
        rw [hzero] at hmb h0
        constructor <;> linarith only [hb',hmb,h0,hqr]
      · constructor <;> linarith only [hb',hmb,h0,h1,hrr]
    have hVb := shiftedPairProduct_bounds z M h d e
    have hdiff : |x * V - y * V| ≤ 1 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hVb.1]
      exact (mul_le_mul hend hVb.2 hVb.1 zero_le_one).trans_eq (one_mul 1)
    have hxy : x ≤ y + 1 := by linarith only [(abs_le.mp hend).2]
    have hP_eq : ((N : ℝ) / M) * shiftedPairModelMass z M h (d, e) = y * V := by
      rw [shiftedPair_sieve_density_eq_model had]; dsimp [y, q, V]; push_cast; ring
    rw [hP_eq]
    have hmono : x * V * E ≤ (y * V + V) * E :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hxy, hVb.1]) (exp_pos _).le
    refine (abs_sub_le _ (x * V) _).trans (add_le_add (H.trans ?_) hdiff)
    exact mul_le_mul_of_nonneg_left (add_le_add hmono le_rfl) hc.le
  · push Not at hpar
    have h2mem : 2 ∈ shiftedPrimes z M h := mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩, hpar.1⟩
    have hV0 : shiftedPairProduct z M h d e = 0 := by
      apply Finset.prod_eq_zero h2mem; norm_num [hpar.2]
    have hP0 : shiftedPairModelMass z M h (d, e) = 0 := by
      rw [shiftedPair_sieve_density_eq_model had, hV0, zero_div]
    have hcnt0 : prefixPairCount N z M h b (d, e) = 0 := by
      rw [prefixPairCount, Finset.card_eq_zero, filter_eq_empty_iff]
      intro n hn ⟨_, hs1, hs2⟩
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      have hodd {x a : ℕ} (hx : x ≠ 0) (ha : a ≠ 0) (hsub : a.primeFactors ⊆ shiftedPrimes z M h)
          (hsm : smoothPartOn (shiftedPrimes z M h) x = a) (h2a : ¬ 2 ∣ a) : ¬ 2 ∣ x := by
        obtain ⟨k, rfl⟩ := (hsm ▸ smoothPartOn_dvd _ x : a ∣ x)
        have hk : k ≠ 0 := by rintro rfl; simp at hx
        exact fun h2x => (Nat.prime_two.dvd_mul.mp h2x).elim h2a
          ((smoothPartOn_mul_eq_iff hpr ha hk hsub).mp hsm 2 h2mem)
      have h1 := hodd hn0 hd hsd hs1 (fun h2d => hpar.2 (dvd_mul_of_dvd_left h2d e))
      have h2 := hodd (by omega) he hse hs2 (fun h2e => hpar.2 (dvd_mul_of_dvd_right h2e d))
      have hhodd : ¬ 2 ∣ h := fun h2h => hpar.1 (dvd_mul_of_dvd_right h2h M)
      omega
    rw [hcnt0, hP0, hV0]; simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero, zero_add]
    have hz1 : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    have hD1 : 1 ≤ D := by linarith
    positivity [Real.log_nonneg hD1]

end
end Sq333.Pre
