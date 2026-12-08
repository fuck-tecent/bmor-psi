import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.GrhShortIntervalL2A

namespace KcDeviationSmallPrimeGrh

open scoped BigOperators
open Finset Complex Real MeasureTheory KcDev.SingularWheel

noncomputable section

/-- Coprime pair count in `Ioc x1 x2` vs `(hi - lo) * SV z n`, for both signs `n - t` and `n + t`. -/
lemma coprime_count_vs_SV {z n x1 x2 : ℕ} {lo hi : ℝ}
    (_hz : 2 ≤ z) (hx12 : x1 ≤ x2) (hxn : x2 < n)
    (hlen : |((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)| ≤ 2) (sgn : Bool) :
    let q := V z
    let TS' := (Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t q)
    |((q : ℝ) / (q.totient : ℝ)) ^ 2 *
        (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
      (hi - lo) * SV z n| ≤ 4 * (q : ℝ) ^ 3 := by
  intro q TS'
  have hqpos : 0 < q := V_pos z
  have : NeZero q := ⟨hqpos.ne'⟩
  have hphi_pos : 0 < q.totient := V_totient_pos z
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  have hphiR : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hblock : ∀ a : ℕ, a + q ≤ n →
      ((Finset.Ioc a (a + q)).filter (fun t =>
        Nat.Coprime t q ∧ Nat.Coprime (if sgn then n - t else n + t) q)).card =
      goldbachCoprimeCount n q := by
    intro a han
    rw [goldbachCoprimeCount_eq_card]
    refine Finset.card_bij (fun t _ => if sgn then (t : ZMod q) else -(t : ZMod q)) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ht
      rw [mem_goldbachUnitSet]
      have hcop_t : IsUnit (t : ZMod q) := (ZMod.isUnit_iff_coprime t q).mpr ht.2.1
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at ht ⊢
        have hcop_nt : IsUnit ((n + t : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime (n + t) q).mpr ht.2.2
        have hsub : (n : ZMod q) - -(t : ZMod q) = ((n + t : ℕ) : ZMod q) := by push_cast; ring
        rw [hsub]
        exact ⟨hcop_t.neg, hcop_nt⟩
      · simp only [↓reduceIte] at ht ⊢
        have hcop_nt : IsUnit ((n - t : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime (n - t) q).mpr ht.2.2
        have hsub : (n : ZMod q) - (t : ZMod q) = ((n - t : ℕ) : ZMod q) := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        exact ⟨hcop_t, hcop_nt⟩
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_filter, Finset.mem_Ioc] at ht1 ht2
      have hzmod : (t1 : ZMod q) = (t2 : ZMod q) := by
        cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte] at heq; exact neg_inj.mp heq
        · simpa only [↓reduceIte] using heq
      have hmod : t1 % q = t2 % q := by
        have := congrArg ZMod.val hzmod
        simpa only [ZMod.val_natCast] using this
      have hdvd : q ∣ (if t1 ≤ t2 then t2 - t1 else t1 - t2) := by
        split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod
        · exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      by_contra hne
      have hpos : 0 < (if t1 ≤ t2 then t2 - t1 else t1 - t2) := by split_ifs <;> omega
      have hlt : (if t1 ≤ t2 then t2 - t1 else t1 - t2) < q := by split_ifs <;> omega
      have := Nat.le_of_dvd hpos hdvd
      omega
    · intro c hc
      rw [mem_goldbachUnitSet] at hc
      let c' : ZMod q := if sgn then c else -c
      let r := ((c'.val + q - (a + 1) % q) % q)
      let t := a + 1 + r
      have hr_lt : r < q := Nat.mod_lt _ hqpos
      have ht_Ioc : t ∈ Finset.Ioc a (a + q) := by
        simp only [Finset.mem_Ioc, t]; omega
      have ht_cast : (t : ZMod q) = c' := by
        have hmod : t % q = c'.val := by
          dsimp only [t, r]
          have hle : (a + 1) % q < q := Nat.mod_lt _ hqpos
          have h1 : (a + 1 + (c'.val + q - (a + 1) % q) % q) % q =
              ((a + 1) % q + (c'.val + q - (a + 1) % q)) % q := by
            simp [Nat.add_mod]
          rw [h1]
          have h2 : (a + 1) % q + (c'.val + q - (a + 1) % q) = c'.val + q := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt c'.val_lt]
        have : ((t % q : ℕ) : ZMod q) = (c'.val : ZMod q) := by rw [hmod]
        rwa [ZMod.natCast_mod, ZMod.natCast_zmod_val] at this
      refine ⟨t, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨ht_Ioc, ?_, ?_⟩
        · rw [← ZMod.isUnit_iff_coprime, ht_cast]
          cases sgn
          · simpa [c'] using hc.1.neg
          · simpa [c'] using hc.1
        · rw [← ZMod.isUnit_iff_coprime]
          cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have : ((n + t : ℕ) : ZMod q) = (n : ZMod q) - c := by
              push_cast; rw [ht_cast]; simp [c']; ring
            rw [this]; exact hc.2
          · simp only [↓reduceIte]
            have ht_le_n : t ≤ n := by
              have := (Finset.mem_Ioc.mp ht_Ioc).2; omega
            rw [Nat.cast_sub ht_le_n, ht_cast]
            simpa [c'] using hc.2
      · cases sgn
        · simp only [Bool.false_eq_true, ↓reduceIte, ht_cast, c', neg_neg]
        · simp only [↓reduceIte, ht_cast, c']
  let f : ℕ → Prop := fun t => Nat.Coprime t q ∧ Nat.Coprime (if sgn then n - t else n + t) q
  have hsum_eq : (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) =
      (((Finset.Ioc x1 x2).filter f).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext t
    simp only [TS', f, Finset.mem_filter, and_assoc]
  rw [hsum_eq]
  let k := (x2 - x1) / q
  let rem := (x2 - x1) % q
  have hdiv : x1 + k * q + rem = x2 := by
    have := Nat.div_add_mod (x2 - x1) q
    dsimp only [k, rem]; rw [mul_comm] at this; omega
  have hblocks : ∀ m : ℕ, x1 + m * q ≤ n →
      ((Finset.Ioc x1 (x1 + m * q)).filter f).card = m * goldbachCoprimeCount n q := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : x1 + 0 * q = x1 := by omega
      rw [h0, Finset.Ioc_eq_empty_of_le (le_refl x1), Finset.filter_empty, Finset.card_empty, zero_mul]
    | succ m ih =>
      intro hm
      have hdisj : Disjoint (Finset.Ioc x1 (x1 + m * q))
          (Finset.Ioc (x1 + m * q) (x1 + m * q + q)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_Ioc] at ht1 ht2; omega
      have hunion : Finset.Ioc x1 (x1 + (m + 1) * q) =
          Finset.Ioc x1 (x1 + m * q) ∪ Finset.Ioc (x1 + m * q) (x1 + m * q + q) := by
        ext t; simp only [Finset.mem_union, Finset.mem_Ioc]; ring_nf; omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), ih (by nlinarith), hblock (x1 + m * q) (by nlinarith)]
      ring
  have hrem_disj : Disjoint (Finset.Ioc x1 (x1 + k * q)) (Finset.Ioc (x1 + k * q) x2) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2; simp only [Finset.mem_Ioc] at ht1 ht2; omega
  have hrem_union : Finset.Ioc x1 x2 = Finset.Ioc x1 (x1 + k * q) ∪ Finset.Ioc (x1 + k * q) x2 := by
    ext t; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
  have hcard_split : ((Finset.Ioc x1 x2).filter f).card =
      k * goldbachCoprimeCount n q + ((Finset.Ioc (x1 + k * q) x2).filter f).card := by
    rw [hrem_union, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter hrem_disj), hblocks k (by omega)]
  have hrem_card : ((Finset.Ioc (x1 + k * q) x2).filter f).card ≤ q := by
    calc
      _ ≤ (Finset.Ioc (x1 + k * q) x2).card := Finset.card_filter_le _ _
      _ = x2 - (x1 + k * q) := Nat.card_Ioc _ _
      _ = rem := by omega
      _ ≤ q := (Nat.mod_lt _ hqpos).le
  have hSV_eq : SV z n = (q : ℝ) / ((q.totient : ℝ) ^ 2) * (goldbachCoprimeCount n q : ℝ) := rfl
  have hSV_le : SV z n ≤ (q : ℝ) := by
    calc
      SV z n ≤ (q : ℝ) / (q.totient : ℝ) := SV_le_ratio z n
      _ ≤ (q : ℝ) := div_le_self (by positivity) hphiR
  have hSV_nn : 0 ≤ SV z n := SV_nonneg z n
  have hkq : ((k : ℝ) * (q : ℝ)) = ((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) := by
    have h1 : (x1 : ℝ) + (k : ℝ) * (q : ℝ) + (rem : ℝ) = (x2 : ℝ) := by exact_mod_cast hdiv
    linarith
  have hmain_eq : ((q : ℝ) / (q.totient : ℝ)) ^ 2 * ((k * goldbachCoprimeCount n q : ℕ) : ℝ) =
      ((k : ℝ) * (q : ℝ)) * SV z n := by
    rw [hSV_eq]; push_cast; ring
  have hrem_lt : (rem : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt _ hqpos).le
  have hratio_le : ((q : ℝ) / (q.totient : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
    have : (q : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) := div_le_self (by positivity) hphiR
    nlinarith [div_nonneg (show (0 : ℝ) ≤ q by positivity) (show (0 : ℝ) ≤ q.totient by positivity)]
  rw [hcard_split, Nat.cast_add, mul_add, hmain_eq, hkq]
  have herr1 : |((q : ℝ) / (q.totient : ℝ)) ^ 2 * (((Finset.Ioc (x1 + k * q) x2).filter f).card : ℝ)| ≤ (q : ℝ) ^ 3 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))]
    have hrc : (((Finset.Ioc (x1 + k * q) x2).filter f).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hrem_card
    calc
      _ ≤ (q : ℝ) ^ 2 * (q : ℝ) := mul_le_mul hratio_le hrc (Nat.cast_nonneg _) (by positivity)
      _ = (q : ℝ) ^ 3 := by ring
  have herr2 : |(((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) - (hi - lo)) * SV z n| ≤ 3 * (q : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg hSV_nn]
    have hdiff : |((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) - (hi - lo)| ≤ 2 + (q : ℝ) := by
      calc
        |((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) - (hi - lo)|
          = |(((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)) - (rem : ℝ)| := by ring_nf
        _ ≤ |((x2 : ℝ) - (x1 : ℝ)) - (hi - lo)| + |(rem : ℝ)| := abs_sub _ _
        _ ≤ 2 + (q : ℝ) := add_le_add hlen (by rw [abs_of_nonneg (Nat.cast_nonneg rem)]; exact hrem_lt)
    have h2q : 2 + (q : ℝ) ≤ 3 * (q : ℝ) := by linarith
    have hq2 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith
    calc
      _ ≤ (3 * (q : ℝ)) * (q : ℝ) := mul_le_mul (hdiff.trans h2q) hSV_le hSV_nn (by positivity)
      _ = 3 * (q : ℝ) ^ 2 := by ring
      _ ≤ 3 * (q : ℝ) ^ 3 := by linarith
  calc
    |((x2 : ℝ) - (x1 : ℝ) - (rem : ℝ)) * SV z n +
        ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (((Finset.Ioc (x1 + k * q) x2).filter f).card : ℝ) -
        (hi - lo) * SV z n|
      = |(((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) - (hi - lo)) * SV z n +
          ((q : ℝ) / (q.totient : ℝ)) ^ 2 * (((Finset.Ioc (x1 + k * q) x2).filter f).card : ℝ)| := by
        congr 1; ring
    _ ≤ |(((x2 : ℝ) - (x1 : ℝ)) - (rem : ℝ) - (hi - lo)) * SV z n| +
        |((q : ℝ) / (q.totient : ℝ)) ^ 2 * (((Finset.Ioc (x1 + k * q) x2).filter f).card : ℝ)| :=
      abs_add_le _ _
    _ ≤ 3 * (q : ℝ) ^ 3 + (q : ℝ) ^ 3 := add_le_add herr2 herr1
    _ = 4 * (q : ℝ) ^ 3 := by ring

/-- Fourier coefficient of `D(x) * K(x)` equals the smoothed convolution `∑_{t ∈ TS'} a(n ∓ t)`. -/
lemma fourier_coeff_mul_kernel {N : ℝ} (hN : 0 < N) (a : ℕ → ℝ) {B : ℝ}
    (ha : ∀ k, |a k| ≤ B * ((k : ℝ) + 1)) (TS' : Finset ℕ) (sgn : Bool) (n : ℕ)
    (hn : ∀ t ∈ TS', t ≤ n) :
    let D : ℝ → ℂ := fun x => ∑' k : ℕ, (a k : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)
    let K : ℝ → ℂ := fun x => ∑ t ∈ TS', eC ((if sgn then (t : ℝ) else -(t : ℝ)) * x)
    (∫ x in (0 : ℝ)..1, (D x * K x) * eC (-(n : ℝ) * x)) =
      ∑ t ∈ TS', ((a (if sgn then n - t else n + t) : ℝ) : ℂ) *
        Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N) := by
  intro D K
  have hsum_bd : ∀ k : ℕ, ∀ x : ℝ,
      ‖(a k : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)‖ ≤
        |a k| * Real.exp (-(k : ℝ) / N) := by
    intro k x
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
  have hsum_norm : Summable (fun k : ℕ => |a k| * Real.exp (-(k : ℝ) / N)) := by
    have h1 := summable_exp_decay_complex hN (fun k => ((|a k| : ℝ) : ℂ)) (B := B) (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]; exact ha k)
    exact (h1.norm).congr fun k => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp_int : (fun x : ℝ => (D x * K x) * eC (-(n : ℝ) * x)) =
      fun x => ∑ t ∈ TS', D x * (eC ((if sgn then (t : ℝ) else -(t : ℝ)) * x) * eC (-(n : ℝ) * x)) := by
    ext x; dsimp only [K]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hD_cont : Continuous D := by
    refine continuous_tsum
      (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
      hsum_norm (fun k x => hsum_bd k x)
  rw [hexp_int, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_congr rfl fun t ht => ?_
    let ph : ℝ → ℂ := fun x => eC ((if sgn then (t : ℝ) else -(t : ℝ)) * x) * eC (-(n : ℝ) * x)
    have hmul_eq : (fun x : ℝ => D x * ph x) =
        fun x => ∑' k : ℕ, ((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
          eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x) := by
      ext x
      dsimp only [D, ph]
      rw [← tsum_mul_right]
      refine tsum_congr fun k => ?_
      rw [mul_assoc, ← eC_add, ← eC_add]
      congr 2
      cases sgn <;> simp <;> push_cast <;> ring
    rw [hmul_eq]
    have hterm_int : ∀ k : ℕ,
        IntegrableOn (fun x : ℝ => ((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
          eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)) (Set.Ioc 0 1) volume :=
      fun k => (Continuous.continuousOn
        (continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))).integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hsum_int : Summable (fun k : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1,
        ‖((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
          eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)‖) := by
      refine Summable.of_nonneg_of_le (fun k => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))
        (fun k => ?_) hsum_norm
      have hpt : ∀ x : ℝ, ‖((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
          eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)‖ =
          |a k| * Real.exp (-(k : ℝ) / N) := by
        intro x
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
      simp_rw [hpt]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
      norm_num
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_tsum (fun k => (hterm_int k).aestronglyMeasurable) (by
      have h1 : ∀ k, ∫⁻ x in Set.Ioc (0 : ℝ) 1,
          ‖((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
            eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)‖ₑ =
          ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1,
            ‖((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
              eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)‖) := by
        intro k
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hterm_int k)]
      simp_rw [h1]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _)) hsum_int]
      exact ENNReal.ofReal_ne_top)]
    have hterm_eval : ∀ k : ℕ,
        (∫ x in Set.Ioc (0 : ℝ) 1, ((a k : ℂ) * Real.exp (-(k : ℝ) / N)) *
          eC (((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) : ℤ) * x)) =
        if k = (if sgn then n - t else n + t) then
          ((a k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N)
        else 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, integral_eC_int]
      have htn : t ≤ n := hn t ht
      have hiff : ((k : ℤ) + (if sgn then (t : ℤ) else -(t : ℤ)) - (n : ℤ) = 0) ↔
          k = (if sgn then n - t else n + t) := by
        cases sgn <;> simp <;> omega
      by_cases hk : k = (if sgn then n - t else n + t)
      · rw [if_pos (hiff.mpr hk), if_pos hk, mul_one]
      · rw [if_neg (mt hiff.mp hk), if_neg hk, mul_zero]
    simp_rw [hterm_eval]
    rw [tsum_ite_eq]
  · intro t _
    exact (hD_cont.mul ((continuous_eC.comp (continuous_const.mul continuous_id)).mul
      (continuous_eC.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 1

lemma sq_sub_add_le_three (a b c : ℝ) :
    (a - b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (b + c)]

lemma continuous_const_div_mul (c d : ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    (hd : d ≠ 0) (hf0 : ∀ u, f u ≠ 0) :
    Continuous (fun u : ℝ => c / (d * f u)) := by
  have h1 : Continuous (fun u : ℝ => d * f u) := continuous_const.mul hf
  have h2 : Continuous (fun u : ℝ => (d * f u)⁻¹) := h1.inv₀ (fun u => mul_ne_zero hd (hf0 u))
  have h3 : Continuous (fun u : ℝ => c * (d * f u)⁻¹) := continuous_const.mul h2
  exact h3.congr fun u => (div_eq_mul_inv c (d * f u)).symm

set_option maxHeartbeats 1600000 in
/-- Main GRH short-interval wheel L2 bound for both signs. -/
theorem grh_short_interval_wheel_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 3 ≤ N → 16 ≤ h → h ≤ Real.sqrt N →
      ∀ (z : ℕ), 2 ≤ z → (V z : ℝ) ≤ Real.log h →
      ∀ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo → lo ≤ hi → hi ≤ h →
      let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
      let TS' := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
         (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t (V z))
      (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n - t)) - (hi - lo) * SV z n) ^ 2)
        ≤ C * (V z : ℝ) ^ 3 * N * h * (Real.log (3 * N)) ^ 2 ∧
      (∑ n ∈ NS, (((V z : ℝ) / ((V z).totient : ℝ)) * (∑ t ∈ TS', w (n + t)) - (hi - lo) * SV z n) ^ 2)
        ≤ C * (V z : ℝ) ^ 3 * N * h * (Real.log (3 * N)) ^ 2 := by
  obtain ⟨Cgrid, hCgrid_pos, hgrid_main⟩ := KcDeviation.kc_deviation_grid_mean_square_under_grh hGRH
  let C_tot : ℝ := 6 * Real.exp 4 * (4 * Cgrid + 1000000) + 1000
  refine ⟨C_tot, by positivity, ?_⟩
  intro N h hN hh16 hh_hi z hz hV_logh lo hi lc rc hlo hlohi hhi NS TS'
  set q := V z with hq_def
  set L := Real.log (3 * N) with hL_def
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < h := by linarith
  have hqpos : 0 < q := V_pos z
  have hq1 : 1 ≤ q := hqpos
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hphi_pos : 0 < q.totient := V_totient_pos z
  have hphiR : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hratio_le_q : (q : ℝ) / (q.totient : ℝ) ≤ (q : ℝ) := div_le_self (by positivity) hphiR
  have hsqrtN_ge16 : 16 ≤ Real.sqrt N := by linarith
  have hN_ge256 : 256 ≤ N := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hsqrtN_ge16 2
    rw [Real.sq_sqrt hN0.le] at this
    linarith
  have hh_le_N2 : h ≤ N / 2 := by
    have h1 : Real.sqrt N ≤ N / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hlogh_le_sqrt : Real.log h ≤ Real.sqrt h := by
    have h1 : Real.log (Real.sqrt h) ≤ Real.sqrt h / 2 := by
      have h2 : Real.log (Real.sqrt h / 2) ≤ Real.sqrt h / 2 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (Real.sqrt_pos.mpr hh0).ne' (by norm_num)] at h2
      have hl2 : Real.log 2 ≤ 1 := by
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at this
      linarith
    rw [Real.log_sqrt hh0.le] at h1
    linarith
  have hq_le_sqrth : (q : ℝ) ≤ Real.sqrt h := hV_logh.trans hlogh_le_sqrt
  have hq2_le_h : (q : ℝ) ^ 2 ≤ h := by
    have := pow_le_pow_left₀ (by positivity) hq_le_sqrth 2
    rwa [Real.sq_sqrt hh0.le] at this
  have hq_le_N2 : (q : ℝ) ≤ N / 2 := by
    have : (q : ℝ) ≤ h := by nlinarith
    linarith
  have hq_le_N : (q : ℝ) ≤ N := by linarith
  have hL_ge2 : 2 ≤ L := by
    have h1 : Real.exp 2 ≤ 3 * N := by
      have he1 := Real.exp_one_lt_d9
      have hp1 := Real.exp_pos 1
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hq_le_L : (q : ℝ) ≤ L := hV_logh.trans (Real.log_le_log hh0 (by linarith))
  obtain ⟨x1, x2, hx12, hx2_le_h, hTS_eq, hlen_eq⟩ := interval_filter_eq_Ioc hlo hlohi hhi
  have hTS'_eq : TS' = (Finset.Ioc x1 x2).filter (fun t => Nat.Coprime t q) := by
    have h1 : TS' = ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
        (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))).filter (fun t => Nat.Coprime t q) := by
      ext t; simp only [TS', Finset.mem_filter, q]; tauto
    rw [h1, hTS_eq]
  have hTS'_card : (TS'.card : ℝ) ≤ h := by
    have h1 : TS'.card ≤ (Finset.Icc 1 (Nat.floor h)).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hh0.le)
  have hNS_card : (NS.card : ℝ) ≤ 2 * N := by
    have hsub : NS ⊆ Finset.Icc 1 (Nat.floor (2 * N)) := by
      intro n hn
      have h := (Finset.mem_filter.mp hn).1
      simp only [Finset.mem_Icc] at h ⊢; omega
    have h1 : NS.card ≤ (Finset.Icc 1 (Nat.floor (2 * N))).card := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
  let g : ℕ → ℝ := fun k => (ArithmeticFunction.vonMangoldt k : ℝ) -
    ((q : ℝ) / (q.totient : ℝ)) * (if Nat.Coprime k q then (1 : ℝ) else 0)
  have hg_bd : ∀ k : ℕ, |g k| ≤ (q : ℝ) * ((k : ℝ) + 1) := by
    intro k
    have hvm_nn : 0 ≤ (ArithmeticFunction.vonMangoldt k : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
    have hvm_le : (ArithmeticFunction.vonMangoldt k : ℝ) ≤ (k : ℝ) := by
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have h1 := ArithmeticFunction.vonMangoldt_le_log (n := k)
        have h2 : Real.log (k : ℝ) ≤ (k : ℝ) := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega))]
        exact h1.trans h2
    have h2_le : ((q : ℝ) / (q.totient : ℝ)) * (if Nat.Coprime k q then (1 : ℝ) else 0) ≤ (q : ℝ) := by
      split_ifs
      · simpa using hratio_le_q
      · simp
    have h2_nn : 0 ≤ ((q : ℝ) / (q.totient : ℝ)) * (if Nat.Coprime k q then (1 : ℝ) else 0) := by
      split_ifs <;> positivity
    rw [abs_le]; constructor <;> dsimp only [g] <;> nlinarith
  have hmain_sgn : ∀ sgn : Bool,
      (∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) *
        (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2) ≤
      C_tot * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
    intro sgn
    let D : ℝ → ℂ := fun x => ∑' k : ℕ, (g k : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)
    let F : ℝ → ℂ := fun x => ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
      Real.exp (-(k : ℝ) / N) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))
    let Mq : ℝ → ℂ := fun x => ((q : ℂ) / (q.totient : ℂ)) * ∑' k : ℕ,
      (if Nat.Coprime k q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)
    let K : ℝ → ℂ := fun x => ∑ t ∈ TS', eC ((if sgn then (t : ℝ) else -(t : ℝ)) * x)
    have hsum_F : ∀ x : ℝ, Summable (fun k : ℕ => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
        Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)) := by
      intro x
      have h1 := summable_exp_decay_complex hN0 (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * eC ((k : ℝ) * x)) (B := 1) (fun k => by
        rw [norm_mul, norm_eC, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have h2 := ArithmeticFunction.vonMangoldt_le_log (n := k)
          have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := by
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega))]
          linarith)
      exact h1.congr fun k => by ring
    have hsum_M : ∀ x : ℝ, Summable (fun k : ℕ =>
        (if Nat.Coprime k q then (1 : ℂ) else 0) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x)) := by
      intro x
      have h1 := summable_exp_decay_complex hN0 (fun k => (if Nat.Coprime k q then (1 : ℂ) else 0) * eC ((k : ℝ) * x)) (B := 1) (fun k => by
        rw [norm_mul, norm_eC, mul_one]; split_ifs <;> simp <;> positivity)
      exact h1.congr fun k => by ring
    have hD_eq_FM : ∀ x : ℝ, D x = F x - Mq x := by
      intro x
      dsimp only [D, F, Mq]
      have hF_eC : (∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) =
          ∑' k : ℕ, ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * Real.exp (-(k : ℝ) / N) * eC ((k : ℝ) * x) := by
        refine tsum_congr fun k => ?_; unfold eC; congr 2; push_cast; ring
      rw [hF_eC, ← tsum_mul_left, ← (hsum_F x).tsum_sub ((hsum_M x).mul_left _)]
      refine tsum_congr fun k => ?_
      dsimp only [g]
      by_cases hck : Nat.Coprime k q
      · rw [if_pos hck, if_pos hck]; push_cast; ring
      · rw [if_neg hck, if_neg hck]; push_cast; ring
    have hD_cont : Continuous D := by
      have hnorm_g : Summable (fun k : ℕ => |g k| * Real.exp (-(k : ℝ) / N)) := by
        have h1 := summable_exp_decay_complex hN0 (fun k => ((|g k| : ℝ) : ℂ)) (B := (q : ℝ)) (fun k => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]; exact hg_bd k)
        exact (h1.norm).congr fun k => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine continuous_tsum
        (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
        hnorm_g (fun k x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
    have hK_cont : Continuous K :=
      continuous_sum_aux TS' (fun t x => eC ((if sgn then (t : ℝ) else -(t : ℝ)) * x))
        (fun t _ => continuous_eC.comp (continuous_const.mul continuous_id))
    have hDK_per : ∀ x : ℝ, ‖D (x + 1) * K (x + 1)‖ ^ 2 = ‖D x * K x‖ ^ 2 := by
      intro x
      have hD1 : D (x + 1) = D x := by
        dsimp only [D]; refine tsum_congr fun k => ?_
        have : (k : ℝ) * (x + 1) = (k : ℝ) * x + ((k : ℤ) : ℝ) := by push_cast; ring
        rw [this, eC_add, eC_int, mul_one]
      have hK1 : K (x + 1) = K x := by
        dsimp only [K]; refine Finset.sum_congr rfl fun t _ => ?_
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have : -(t : ℝ) * (x + 1) = -(t : ℝ) * x + ((-(t : ℤ) : ℤ) : ℝ) := by push_cast; ring
          rw [this, eC_add, eC_int, mul_one]
        · have : (t : ℝ) * (x + 1) = (t : ℝ) * x + ((t : ℤ) : ℝ) := by push_cast; ring
          rw [this, eC_add, eC_int, mul_one]
      rw [hD1, hK1]
    have hbessel :
        ∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 ≤
        ∫ x in (0 : ℝ)..1, ‖D x * K x‖ ^ 2 := by
      have h1 := bessel_unit_interval (fun x => D x * K x) (hD_cont.mul hK_cont) NS
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_ge : ∀ t ∈ TS', t ≤ n := by
        intro t ht
        have ht_le : t ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
        have hn_lo : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hfl : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
        omega
      rw [fourier_coeff_mul_kernel hN0 g hg_bd TS' sgn n hn_ge]
      have hcast : (∑ t ∈ TS', ((g (if sgn then n - t else n + t) : ℝ) : ℂ) *
          Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) =
          ((∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    let R : ℝ := 1 / (2 * (q : ℝ))
    have hR0 : 0 < R := by positivity
    have hR1 : R ≤ 1 := by dsimp only [R]; rw [div_le_one (by positivity)]; linarith
    have hper_eq := integral_unit_eq_sum_grid hq1 (fun x => ‖D x * K x‖ ^ 2)
      ((hD_cont.mul hK_cont).norm.pow 2) hDK_per
    let wu : ℝ → ℂ := fun u => ((N : ℂ)⁻¹ - 2 * Real.pi * Complex.I * (u : ℂ))
    let sb : ℕ → ℝ → ℂ := fun b u =>
      (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (b : ℂ) / (q : ℂ)))) /
      ((q.totient : ℂ) * wu u)
    have hwu_ne : ∀ u : ℝ, wu u ≠ 0 := by
      intro u h
      have hre : (wu u).re = N⁻¹ := by simp [wu, Complex.normSq_ofReal]
      rw [h, Complex.zero_re] at hre
      exact (inv_pos.mpr hN0).ne' hre.symm
    have hF_cont : Continuous F := by
      have hnorm_vm : Summable (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℝ) * Real.exp (-(k : ℝ) / N)) := by
        have h1 := summable_exp_decay_complex hN0 (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (B := 1) (fun k => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have h2 := ArithmeticFunction.vonMangoldt_le_log (n := k)
            have h3 : Real.log (k : ℝ) ≤ (k : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by exact_mod_cast (show 0 < k by omega))]
            linarith)
        exact (h1.norm).congr fun k => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hF_eC : F = fun x => ∑' k : ℕ, (((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) *
          Real.exp (-(k : ℝ) / N)) * eC ((k : ℝ) * x) := by
        ext x; dsimp only [F]; refine tsum_congr fun k => ?_; unfold eC; congr 2; push_cast; ring
      rw [hF_eC]
      refine continuous_tsum
        (fun k => continuous_const.mul (continuous_eC.comp (continuous_const.mul continuous_id)))
        hnorm_vm (fun k x => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_eC, mul_one]
    have hwu_cont : Continuous wu :=
      continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
    have hsb_cont : ∀ b : ℕ, Continuous (sb b) := fun b =>
      continuous_const_div_mul _ (q.totient : ℂ) hwu_cont (by exact_mod_cast hphi_pos.ne') hwu_ne
    let K_max : ℝ → ℝ := fun u =>
      (Finset.range q).sup' (Finset.nonempty_range_iff.mpr hqpos.ne')
        (fun b => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)
    have hK_max_cont : Continuous K_max := by
      have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
          Continuous (fun u : ℝ => s.sup' hs (fun b => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
        | @insert a t ha ih =>
          intro hs
          by_cases ht : t.Nonempty
          · have heq : (fun u : ℝ => (insert a t).sup' hs (fun b => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)) =
                fun u => max (‖K ((a : ℝ) / (q : ℝ) + u)‖ ^ 2)
                  (t.sup' ht (fun b => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)) := by
              ext u; exact Finset.sup'_insert ht _
            rw [heq]
            exact ((hK_cont.comp (continuous_const.add continuous_id)).norm.pow 2).max (ih ht)
          · rw [Finset.not_nonempty_iff_eq_empty] at ht
            subst ht
            have heq : (fun u : ℝ => (insert a ∅ : Finset ℕ).sup' hs (fun b => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)) =
                fun u => ‖K ((a : ℝ) / (q : ℝ) + u)‖ ^ 2 := by
              ext u; simp
            rw [heq]
            exact (hK_cont.comp (continuous_const.add continuous_id)).norm.pow 2
      exact hsup (Finset.range q) (Finset.nonempty_range_iff.mpr hqpos.ne')
    have hK_max_nn : ∀ u, 0 ≤ K_max u := fun u =>
      le_trans (sq_nonneg (‖K ((0 : ℝ) / (q : ℝ) + u)‖)) (Finset.le_sup' (f := fun b : ℕ => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)
        (Finset.mem_range.mpr hqpos))
    have hK_max_cap : ∀ u, K_max u ≤ (1 / (1 / h)) ^ 2 := by
      intro u
      rw [one_div_one_div]
      refine Finset.sup'_le _ _ fun b _ => ?_
      have h1 : ‖K ((b : ℝ) / (q : ℝ) + u)‖ ≤ h := by
        dsimp only [K]
        calc
          ‖∑ t ∈ TS', eC ((if sgn then (t : ℝ) else -(t : ℝ)) * ((b : ℝ) / (q : ℝ) + u))‖
            ≤ ∑ t ∈ TS', ‖eC ((if sgn then (t : ℝ) else -(t : ℝ)) * ((b : ℝ) / (q : ℝ) + u))‖ :=
              norm_sum_le _ _
          _ = (TS'.card : ℝ) := by simp_rw [norm_eC]; rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ h := hTS'_card
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hK_max_decay : ∀ u, u ≠ 0 → |u| ≤ R → K_max u ≤ 1 / (4 * u ^ 2) := by
      intro u hu0 huR
      refine Finset.sup'_le _ _ fun b _ => ?_
      have h1 : ‖K ((b : ℝ) / (q : ℝ) + u)‖ ≤ 1 / (2 * |u|) := by
        dsimp only [K]
        rw [hTS'_eq]
        have hsgn_eq : ∀ t : ℕ, (if sgn then (t : ℝ) else -(t : ℝ)) * ((b : ℝ) / (q : ℝ) + u) =
            (if sgn then (1 : ℝ) else -1) * (t : ℝ) * ((b : ℝ) / (q : ℝ) + u) := by
          intro t; cases sgn <;> simp <;> ring
        simp_rw [hsgn_eq]
        exact norm_kernel_coprime_le hq1 (by cases sgn <;> simp) hu0 huR
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : (1 / (2 * |u|)) ^ 2 = 1 / (4 * u ^ 2) := by
        rw [div_pow, one_pow, mul_pow, sq_abs]; ring
      linarith
    have hgrid_int : (∫ x in (0 : ℝ)..1, ‖D x * K x‖ ^ 2) ≤
        (4 * Cgrid + 1000000) * (q : ℝ) * N * h * L ^ 2 := by
      rw [hper_eq]
      have hpt_le : ∀ b ∈ Finset.range q, ∀ u ∈ Set.uIcc (-R) R,
          ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2 ≤
          2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u +
          2 * (400 * (q : ℝ)) ^ 2 * K_max u := by
        intro b hb u hu
        rw [Set.uIcc_of_le (by linarith)] at hu
        have hu_abs : |u| ≤ R := abs_le.mpr ⟨hu.1, hu.2⟩
        have hK_le : ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2 ≤ K_max u :=
          Finset.le_sup' (f := fun b : ℕ => ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2) hb
        have hMs : ‖Mq ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ≤ 400 * (q : ℝ) := by
          have hsb_eC : sb b u = (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              eC ((a : ℝ) * (b : ℝ) / (q : ℝ))) / ((q.totient : ℂ) * wu u) := by
            dsimp only [sb]; congr 1; refine Finset.sum_congr rfl fun a _ => ?_
            unfold eC; congr 1; push_cast; ring
          rw [hsb_eC]
          exact norm_M_sub_s_le hN hq1 hq_le_N2 hu_abs
        have hD_sq : ‖D ((b : ℝ) / (q : ℝ) + u)‖ ^ 2 ≤
            2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 + 2 * (400 * (q : ℝ)) ^ 2 := by
          rw [hD_eq_FM]
          have htri : ‖F ((b : ℝ) / (q : ℝ) + u) - Mq ((b : ℝ) / (q : ℝ) + u)‖ ≤
              ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ + ‖Mq ((b : ℝ) / (q : ℝ) + u) - sb b u‖ := by
            have heq : F ((b : ℝ) / (q : ℝ) + u) - Mq ((b : ℝ) / (q : ℝ) + u) =
                (F ((b : ℝ) / (q : ℝ) + u) - sb b u) - (Mq ((b : ℝ) / (q : ℝ) + u) - sb b u) := by ring
            rw [heq]; exact norm_sub_le _ _
          have htri2 : ‖F ((b : ℝ) / (q : ℝ) + u) - Mq ((b : ℝ) / (q : ℝ) + u)‖ ≤
              ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ + 400 * (q : ℝ) := by linarith
          nlinarith [sq_nonneg (‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ - 400 * (q : ℝ)),
            norm_nonneg (F ((b : ℝ) / (q : ℝ) + u) - Mq ((b : ℝ) / (q : ℝ) + u))]
        rw [norm_mul, mul_pow]
        calc
          ‖D ((b : ℝ) / (q : ℝ) + u)‖ ^ 2 * ‖K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2
            ≤ (2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 + 2 * (400 * (q : ℝ)) ^ 2) * K_max u :=
              mul_le_mul hD_sq hK_le (sq_nonneg _) (by positivity)
          _ = 2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u +
              2 * (400 * (q : ℝ)) ^ 2 * K_max u := by ring
      have hsum_int_le :
          (∑ b ∈ Finset.range q, ∫ u in (-R)..R, ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2) ≤
          2 * (∫ u in (-R)..R, (∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2) * K_max u) +
          2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (∫ u in (-R)..R, 1 * K_max u) := by
        have h1 : ∀ b ∈ Finset.range q,
            (∫ u in (-R)..R, ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2) ≤
            (∫ u in (-R)..R, 2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u) +
            (∫ u in (-R)..R, 2 * (400 * (q : ℝ)) ^ 2 * K_max u) := by
          intro b hb
          have hcL : Continuous (fun u => ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2) :=
            ((hD_cont.comp (continuous_const.add continuous_id)).mul
              (hK_cont.comp (continuous_const.add continuous_id))).norm.pow 2
          have hcR1 : Continuous (fun u => 2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u) :=
            (continuous_const.mul (((hF_cont.comp (continuous_const.add continuous_id)).sub (hsb_cont b)).norm.pow 2)).mul hK_max_cont
          have hcR2 : Continuous (fun u => 2 * (400 * (q : ℝ)) ^ 2 * K_max u) :=
            continuous_const.mul hK_max_cont
          rw [← intervalIntegral.integral_add (hcR1.intervalIntegrable _ _) (hcR2.intervalIntegrable _ _)]
          refine intervalIntegral.integral_mono_on (by linarith)
            (hcL.intervalIntegrable _ _) ((hcR1.add hcR2).intervalIntegrable _ _) fun u hu =>
            hpt_le b hb u (by rwa [Set.uIcc_of_le (by linarith)])
        calc
          (∑ b ∈ Finset.range q, ∫ u in (-R)..R, ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)
            ≤ ∑ b ∈ Finset.range q,
                ((∫ u in (-R)..R, 2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u) +
                  (∫ u in (-R)..R, 2 * (400 * (q : ℝ)) ^ 2 * K_max u)) :=
              Finset.sum_le_sum h1
          _ = (∑ b ∈ Finset.range q, ∫ u in (-R)..R, 2 * ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2 * K_max u) +
              (∑ _b ∈ Finset.range q, ∫ u in (-R)..R, 2 * (400 * (q : ℝ)) ^ 2 * K_max u) :=
              Finset.sum_add_distrib
          _ = 2 * (∫ u in (-R)..R, (∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2) * K_max u) +
              2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (∫ u in (-R)..R, 1 * K_max u) := by
              congr 1
              · rw [← intervalIntegral_finset_sum_aux]
                · rw [← intervalIntegral.integral_const_mul]
                  congr 1; ext u; rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => by ring
                · intro b _
                  exact ((continuous_const.mul (((hF_cont.comp (continuous_const.add continuous_id)).sub (hsb_cont b)).norm.pow 2)).mul hK_max_cont).intervalIntegrable _ _
              · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  intervalIntegral.integral_const_mul]
                simp_rw [one_mul]; ring
      have hterm1 : (∫ u in (-R)..R, (∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2) * K_max u) ≤
          2 * (Cgrid * (q : ℝ) * N * L ^ 2) / (1 / h) := by
        refine dyadic_shell_integral_le ?_ hK_max_cont
          (fun u => Finset.sum_nonneg fun _ _ => sq_nonneg _) hK_max_nn
          hR0 hR1 (by positivity) (by positivity) hK_max_cap hK_max_decay ?_
        · exact continuous_sum_aux (Finset.range q)
            (fun b u => ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2)
            (fun b _ => ((hF_cont.comp (continuous_const.add continuous_id)).sub (hsb_cont b)).norm.pow 2)
        · intro ξ hξ0 hξ2
          have h := hgrid_main N hN q hq1 hq_le_N ξ hξ0 hξ2
          dsimp only at h
          linarith [show Cgrid * (q : ℝ) * N * ξ * L ^ 2 = Cgrid * (q : ℝ) * N * L ^ 2 * ξ by ring]
      have hterm2 : (∫ u in (-R)..R, (1 : ℝ) * K_max u) ≤ 2 * (2 : ℝ) / (1 / h) := by
        refine dyadic_shell_integral_le continuous_const hK_max_cont
          (fun _ => zero_le_one) hK_max_nn
          hR0 hR1 (by positivity) (by norm_num) hK_max_cap hK_max_decay ?_
        intro ξ _ _
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith
      have h1_simp : 2 * (Cgrid * (q : ℝ) * N * L ^ 2) / (1 / h) = 2 * Cgrid * (q : ℝ) * N * h * L ^ 2 := by
        field_simp [hh0.ne']
      have h2_simp : 2 * (2 : ℝ) / (1 / h) = 4 * h := by
        rw [div_div_eq_mul_div, div_one]; ring
      rw [h1_simp] at hterm1
      rw [h2_simp] at hterm2
      have h4q2 : 4 * (q : ℝ) ^ 2 ≤ N * L ^ 2 := by
        have : (q : ℝ) ^ 2 ≤ N := hq2_le_h.trans (by linarith)
        nlinarith [show (4 : ℝ) ≤ L ^ 2 by nlinarith]
      have hterm2_tot : 2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (4 * h) ≤ 1000000 * (q : ℝ) * N * h * L ^ 2 := by
        have heq : 2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (4 * h) =
            320000 * (q : ℝ) * h * (4 * (q : ℝ) ^ 2) := by ring
        rw [heq]
        have h1 : 320000 * (q : ℝ) * h * (4 * (q : ℝ) ^ 2) ≤ 320000 * (q : ℝ) * h * (N * L ^ 2) :=
          mul_le_mul_of_nonneg_left h4q2 (by positivity)
        have hpos : 0 ≤ (q : ℝ) * N * h * L ^ 2 := by positivity
        linarith [show 320000 * (q : ℝ) * h * (N * L ^ 2) = 320000 * ((q : ℝ) * N * h * L ^ 2) by ring]
      have hterm2_mul : 2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (∫ u in (-R)..R, 1 * K_max u) ≤
          2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (4 * h) :=
        mul_le_mul_of_nonneg_left hterm2 (by positivity)
      have hR_neg : -1 / (2 * (q : ℝ)) = -R := by dsimp only [R]; ring
      have hR_pos : 1 / (2 * (q : ℝ)) = R := rfl
      simp_rw [hR_neg, hR_pos]
      calc
        (∑ b ∈ Finset.range q, ∫ u in (-R)..R, ‖D ((b : ℝ) / (q : ℝ) + u) * K ((b : ℝ) / (q : ℝ) + u)‖ ^ 2)
          ≤ 2 * (∫ u in (-R)..R, (∑ b ∈ Finset.range q, ‖F ((b : ℝ) / (q : ℝ) + u) - sb b u‖ ^ 2) * K_max u) +
            2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (∫ u in (-R)..R, 1 * K_max u) := hsum_int_le
        _ ≤ 2 * (2 * Cgrid * (q : ℝ) * N * h * L ^ 2) +
            2 * (q : ℝ) * (400 * (q : ℝ)) ^ 2 * (4 * h) :=
            (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num)) hterm2_mul)
        _ ≤ 2 * (2 * Cgrid * (q : ℝ) * N * h * L ^ 2) + 1000000 * (q : ℝ) * N * h * L ^ 2 :=
            (add_le_add le_rfl hterm2_tot)
        _ = (4 * Cgrid + 1000000) * (q : ℝ) * N * h * L ^ 2 := by ring
    have hsmooth_l2 :
        ∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 ≤
        (4 * Cgrid + 1000000) * (q : ℝ) * N * h * L ^ 2 := hbessel.trans hgrid_int
    -- Step A2: Remove exponential weight e^{-(n∓t)/N}
    have hunweighted_l2 :
        ∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t)) ^ 2 ≤
        (2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) * N * h * L ^ 2 := by
      have hterm_n : ∀ n ∈ NS,
          (∑ t ∈ TS', g (if sgn then n - t else n + t)) ^ 2 ≤
          2 * Real.exp 4 * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
              Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 +
          128 * h ^ 4 * L ^ 2 / N ^ 2 := by
        intro n hn
        have hn_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hn_le : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn_Icc.2).trans (Nat.floor_le (by linarith))
        have hexp_inv : Real.exp ((n : ℝ) / N) ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          rw [div_le_iff₀ hN0]; linarith
        have hdiff_sum : |∑ t ∈ TS', g (if sgn then n - t else n + t) *
            (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))| ≤ 8 * h ^ 2 * L / N := by
          calc
            _ ≤ ∑ t ∈ TS', |g (if sgn then n - t else n + t)| *
                  |1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)| := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun t _ => ?_))
                rw [abs_mul]
            _ ≤ ∑ _t ∈ TS', (8 * h * L / N) := by
                refine Finset.sum_le_sum fun t ht => ?_
                have ht_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
                have ht_le_h : (t : ℝ) ≤ h := (Nat.cast_le.mpr ht_Icc.2).trans (Nat.floor_le hh0.le)
                have hnt_le : ((if sgn then n - t else n + t : ℕ) : ℝ) ≤ 3 * N := by
                  cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
                  · push_cast; linarith
                  · have : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
                    linarith
                have hgk : |g (if sgn then n - t else n + t)| ≤ 2 * L := by
                  have hvm_nn : 0 ≤ (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) :=
                    ArithmeticFunction.vonMangoldt_nonneg
                  have hvm_L : (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) ≤ L := by
                    by_cases hm0 : (if sgn then n - t else n + t) = 0
                    · rw [hm0]; simp; linarith
                    · exact (ArithmeticFunction.vonMangoldt_le_log).trans
                        (Real.log_le_log (by exact_mod_cast (show 0 < (if sgn then n - t else n + t) by omega)) hnt_le)
                  have h2_le : ((q : ℝ) / (q.totient : ℝ)) *
                      (if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) ≤ L := by
                    by_cases hc : Nat.Coprime (if sgn then n - t else n + t) q
                    · rw [if_pos hc, mul_one]; exact hratio_le_q.trans hq_le_L
                    · rw [if_neg hc, mul_zero]; linarith
                  have h2_nn : 0 ≤ ((q : ℝ) / (q.totient : ℝ)) *
                      (if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) := by
                    split_ifs <;> positivity
                  rw [abs_le]; dsimp only [g]; constructor <;> linarith
                have hexp_diff : |1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)| ≤ 4 * h / N := by
                  set y : ℝ := (if sgn then (t : ℝ) else -(t : ℝ)) / N
                  have hy_abs : |y| ≤ h / N := by
                    dsimp only [y]
                    rw [abs_div, abs_of_pos hN0]
                    cases sgn <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)] <;>
                      exact div_le_div_of_nonneg_right ht_le_h hN0.le
                  have hy_le1 : |y| ≤ 1 := hy_abs.trans ((div_le_one hN0).mpr (by linarith))
                  have h1 : |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
                    have hC := norm_exp_sub_one_le_mul_exp (y : ℂ)
                    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
                      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hC
                    exact hC
                  have he1 : Real.exp |y| ≤ 4 :=
                    (Real.exp_le_exp.mpr hy_le1).trans (by linarith [Real.exp_one_lt_d9])
                  rw [abs_sub_comm]
                  calc
                    |Real.exp y - 1| ≤ |y| * Real.exp |y| := h1
                    _ ≤ (h / N) * 4 := mul_le_mul hy_abs he1 (Real.exp_pos _).le (by positivity)
                    _ = 4 * h / N := by ring
                calc
                  _ ≤ (2 * L) * (4 * h / N) := mul_le_mul hgk hexp_diff (abs_nonneg _) (by positivity)
                  _ = 8 * h * L / N := by ring
            _ = (TS'.card : ℝ) * (8 * h * L / N) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ h * (8 * h * L / N) := by gcongr
            _ = 8 * h ^ 2 * L / N := by ring
        have hdecomp : (∑ t ∈ TS', g (if sgn then n - t else n + t)) =
            Real.exp ((n : ℝ) / N) * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
                Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) +
            (∑ t ∈ TS', g (if sgn then n - t else n + t) *
                (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht_le_n : t ≤ n := by
            have ht_le : t ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
            have hfl : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
            omega
          have hexp_eq : Real.exp ((n : ℝ) / N) * Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N) =
              Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N) := by
            rw [← Real.exp_add]; congr 1
            cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · push_cast; ring
            · rw [Nat.cast_sub ht_le_n]; ring
          calc
            g (if sgn then n - t else n + t)
              = g (if sgn then n - t else n + t) * Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N) +
                g (if sgn then n - t else n + t) * (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)) := by ring
            _ = Real.exp ((n : ℝ) / N) * (g (if sgn then n - t else n + t) *
                  Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) +
                g (if sgn then n - t else n + t) * (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N)) := by
              rw [← hexp_eq]; ring
        rw [hdecomp]
        have hsq_exp : (Real.exp ((n : ℝ) / N)) ^ 2 ≤ Real.exp 4 := by
          have h1 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_inv 2
          have h2 : Real.exp 2 ^ 2 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
          linarith
        have hsq_diff : (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))) ^ 2 ≤
            64 * h ^ 4 * L ^ 2 / N ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hdiff_sum 2
          rw [sq_abs] at h1
          linarith [show (8 * h ^ 2 * L / N) ^ 2 = 64 * h ^ 4 * L ^ 2 / N ^ 2 by ring]
        set A := Real.exp ((n : ℝ) / N) * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N))
        set B := ∑ t ∈ TS', g (if sgn then n - t else n + t) *
            (1 - Real.exp ((if sgn then (t : ℝ) else -(t : ℝ)) / N))
        have hAB : (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by nlinarith [sq_nonneg (A - B)]
        have hA2 : A ^ 2 ≤ Real.exp 4 * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 := by
          dsimp only [A]; rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hsq_exp (sq_nonneg _)
        have hmul2 : 2 * (Real.exp 4 * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2) =
            2 * Real.exp 4 * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
            Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 := by ring
        have hmulB : 2 * (64 * h ^ 4 * L ^ 2 / N ^ 2) = 128 * h ^ 4 * L ^ 2 / N ^ 2 := by ring
        linarith
      have hh3_le_N2 : h ^ 3 ≤ N ^ 2 := by
        have h1 : h ^ 2 ≤ N := by
          have := pow_le_pow_left₀ hh0.le hh_hi 2
          rwa [Real.sq_sqrt hN0.le] at this
        have h2 : h ≤ N := by linarith
        nlinarith [sq_nonneg h]
      have htail_le : (2 * N) * (128 * h ^ 4 * L ^ 2 / N ^ 2) ≤ 256 * (q : ℝ) * N * h * L ^ 2 := by
        have h1 : (2 * N) * (128 * h ^ 4 * L ^ 2 / N ^ 2) = 256 * h * L ^ 2 * (h ^ 3 / N) := by
          field_simp [hN0.ne']; ring
        rw [h1]
        have h2 : h ^ 3 / N ≤ N := by rw [div_le_iff₀ hN0]; nlinarith
        have h3 : 256 * h * L ^ 2 * (h ^ 3 / N) ≤ 256 * h * L ^ 2 * N := by gcongr
        have h4 : 256 * h * L ^ 2 * N ≤ 256 * (q : ℝ) * N * h * L ^ 2 := by
          have hnn : 0 ≤ 256 * N * h * L ^ 2 := by positivity
          nlinarith
        linarith
      calc
        ∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t)) ^ 2
          ≤ ∑ n ∈ NS, (2 * Real.exp 4 * (∑ t ∈ TS', g (if sgn then n - t else n + t) *
                Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2 +
              128 * h ^ 4 * L ^ 2 / N ^ 2) := Finset.sum_le_sum hterm_n
        _ = 2 * Real.exp 4 * (∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t) *
                Real.exp (-(((if sgn then n - t else n + t : ℕ) : ℝ)) / N)) ^ 2) +
            (NS.card : ℝ) * (128 * h ^ 4 * L ^ 2 / N ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * Real.exp 4 * ((4 * Cgrid + 1000000) * (q : ℝ) * N * h * L ^ 2) +
            (2 * N) * (128 * h ^ 4 * L ^ 2 / N ^ 2) := by gcongr
        _ ≤ 2 * Real.exp 4 * ((4 * Cgrid + 1000000) * (q : ℝ) * N * h * L ^ 2) +
            256 * (q : ℝ) * N * h * L ^ 2 := by linarith
        _ = (2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) * N * h * L ^ 2 := by ring
    -- Step A3: Prime power removal ∑_{n ∈ NS} ((q/φ(q)) * ∑_{t ∈ TS'} (Λ(n∓t) - w(n∓t)))^2 ≤ 24 * q^3 * N * h * L^2
    have hpp_l2 :
        ∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) *
          (∑ t ∈ TS', ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
            w (if sgn then n - t else n + t)))) ^ 2 ≤
        32 * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
      let dpp : ℕ → ℝ := fun m => (ArithmeticFunction.vonMangoldt m : ℝ) - w m
      have hdpp_le : ∀ m : ℕ, (m : ℝ) ≤ 3 * N →
          (dpp m) ^ 2 ≤ if ¬ Nat.Prime m ∧ IsPrimePow m then L ^ 2 else 0 := by
        intro m hm
        by_cases hp : Nat.Prime m
        · have heq : dpp m = 0 := by
            dsimp only [dpp, w]
            rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
          rw [heq, zero_pow two_ne_zero]; split_ifs <;> positivity
        · by_cases hpp : IsPrimePow m
          · rw [if_pos ⟨hp, hpp⟩]
            have hw0 : w m = 0 := by dsimp only [w]; rw [if_neg hp]
            have hdm : dpp m = (ArithmeticFunction.vonMangoldt m : ℝ) := by dsimp only [dpp]; rw [hw0, sub_zero]
            rw [hdm]
            have hnn : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
            have hm0 : 0 < m := hpp.pos
            have hleL : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ L :=
              (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log (by exact_mod_cast hm0) hm)
            exact pow_le_pow_left₀ hnn hleL 2
          · have heq : dpp m = 0 := by
              dsimp only [dpp, w]
              rw [if_neg hp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp, sub_self]
            rw [heq, zero_pow two_ne_zero]; split_ifs <;> positivity
      have hcs_n : ∀ n ∈ NS,
          (∑ t ∈ TS', dpp (if sgn then n - t else n + t)) ^ 2 ≤
          h * ∑ t ∈ TS', (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
              IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) := by
        intro n hn
        have hcs := sq_sum_le_card_mul_sum_sq (s := TS') (f := fun t => dpp (if sgn then n - t else n + t))
        have hsum_le : ∑ t ∈ TS', (dpp (if sgn then n - t else n + t)) ^ 2 ≤
            ∑ t ∈ TS', (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
              IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) := by
          refine Finset.sum_le_sum fun t ht => hdpp_le _ ?_
          have hn2N : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans (Nat.floor_le (by linarith))
          have ht_h : (t : ℝ) ≤ h := (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2).trans (Nat.floor_le hh0.le)
          cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · push_cast; linarith
          · have : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
            linarith
        have hnn : 0 ≤ ∑ t ∈ TS', (dpp (if sgn then n - t else n + t)) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc
          (∑ t ∈ TS', dpp (if sgn then n - t else n + t)) ^ 2
            ≤ (TS'.card : ℝ) * ∑ t ∈ TS', (dpp (if sgn then n - t else n + t)) ^ 2 := hcs
          _ ≤ h * ∑ t ∈ TS', (dpp (if sgn then n - t else n + t)) ^ 2 :=
              mul_le_mul_of_nonneg_right hTS'_card hnn
          _ ≤ h * ∑ t ∈ TS', (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) :=
              mul_le_mul_of_nonneg_left hsum_le hh0.le
      have hinner_t : ∀ t ∈ TS',
          (∑ n ∈ NS, if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
              IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) ≤
          32 * Real.sqrt N * L ^ 2 := by
        intro t ht
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : ((NS.filter (fun n => ¬ Nat.Prime (if sgn then n - t else n + t) ∧
            IsPrimePow (if sgn then n - t else n + t))).card : ℝ) ≤ 32 * Real.sqrt N := by
          have hinj : (NS.filter (fun n => ¬ Nat.Prime (if sgn then n - t else n + t) ∧
              IsPrimePow (if sgn then n - t else n + t))).card ≤
              ((Finset.Icc 1 (Nat.floor (3 * N))).filter (fun m => ¬ Nat.Prime m ∧ IsPrimePow m)).card := by
            refine Finset.card_le_card_of_injOn (fun n => if sgn then n - t else n + t) ?_ ?_
            · intro n hn
              simp only [NS, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
              have ht_le : t ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
              have hfl_h : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
              have hn2N : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn.1.1.2).trans (Nat.floor_le (by linarith))
              have ht_h : (t : ℝ) ≤ h := (Nat.cast_le.mpr ht_le).trans (Nat.floor_le hh0.le)
              refine ⟨⟨?_, Nat.le_floor ?_⟩, hn.2⟩
              · cases sgn <;> simp <;> omega
              · cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte]
                · push_cast; linarith
                · have : ((n - t : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
                  linarith
            · intro n1 hn1 n2 hn2 heq
              simp only [NS, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
              have ht_le : t ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
              have hfl_h : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
              cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> omega
          have h1 := (Nat.cast_le.mpr hinj).trans (card_proper_prime_powers_le (Nat.floor (3 * N)))
          have h2 : Real.sqrt ((Nat.floor (3 * N) : ℕ) : ℝ) ≤ 2 * Real.sqrt N := by
            have hfl : ((Nat.floor (3 * N) : ℕ) : ℝ) ≤ 3 * N := Nat.floor_le (by linarith)
            have h3 : Real.sqrt (3 * N) ≤ 2 * Real.sqrt N := by
              rw [Real.sqrt_mul (by norm_num)]
              have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              nlinarith [Real.sqrt_nonneg N]
            exact (Real.sqrt_le_sqrt hfl).trans h3
          linarith
        exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg L)
      have hratio_sq : ((q : ℝ) / (q.totient : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
        nlinarith [div_nonneg (show (0 : ℝ) ≤ q by positivity) (show (0 : ℝ) ≤ q.totient by positivity)]
      have hh_sqrt : h * Real.sqrt N ≤ N := by
        have := mul_le_mul_of_nonneg_right hh_hi (Real.sqrt_nonneg N)
        rwa [Real.mul_self_sqrt hN0.le] at this
      calc
        ∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', dpp (if sgn then n - t else n + t))) ^ 2
          = ((q : ℝ) / (q.totient : ℝ)) ^ 2 * ∑ n ∈ NS, (∑ t ∈ TS', dpp (if sgn then n - t else n + t)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (q : ℝ) ^ 2 * (h * ∑ n ∈ NS, ∑ t ∈ TS',
              if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) := by
            have hsum_n : ∑ n ∈ NS, (∑ t ∈ TS', dpp (if sgn then n - t else n + t)) ^ 2 ≤
                h * ∑ n ∈ NS, ∑ t ∈ TS',
                  if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                    IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hcs_n
            exact mul_le_mul hratio_sq hsum_n (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (q : ℝ) ^ 2 * h * ∑ t ∈ TS', ∑ n ∈ NS,
              if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0 := by
            rw [Finset.sum_comm, mul_assoc]
        _ ≤ (q : ℝ) ^ 2 * h * ((TS'.card : ℝ) * (32 * Real.sqrt N * L ^ 2)) := by
            have h1 : ∑ t ∈ TS', ∑ n ∈ NS,
                (if ¬ Nat.Prime (if sgn then n - t else n + t) ∧
                  IsPrimePow (if sgn then n - t else n + t) then L ^ 2 else 0) ≤
                ∑ _t ∈ TS', (32 * Real.sqrt N * L ^ 2) := Finset.sum_le_sum hinner_t
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (q : ℝ) ^ 2 * h * (h * (32 * Real.sqrt N * L ^ 2)) := by gcongr
        _ = 32 * (q : ℝ) ^ 2 * h * (h * Real.sqrt N) * L ^ 2 := by ring
        _ ≤ 32 * (q : ℝ) ^ 2 * h * N * L ^ 2 := by gcongr
        _ ≤ 32 * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
            have hq23 : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith
            have hnn : 0 ≤ 32 * N * h * L ^ 2 := by positivity
            nlinarith
    -- Step A4: Coprime count vs (hi - lo) * SV z n
    have hcop_l2 :
        ∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
          (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
          (hi - lo) * SV z n) ^ 2 ≤
        32 * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
      have hterm : ∀ n ∈ NS,
          (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
            (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
            (hi - lo) * SV z n) ^ 2 ≤ 16 * (q : ℝ) ^ 6 := by
        intro n hn
        have hn_lo : Nat.floor N + 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
        have hfl_h : Nat.floor h ≤ Nat.floor N := Nat.floor_mono (by linarith)
        have hx2n : x2 < n := by omega
        rw [hTS'_eq]
        have h1 := coprime_count_vs_SV hz hx12 hx2n hlen_eq sgn
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        linarith [show (4 * (q : ℝ) ^ 3) ^ 2 = 16 * (q : ℝ) ^ 6 by ring]
      have hq3_le : (q : ℝ) ^ 3 ≤ h * L ^ 2 := by
        have hqL2 : (q : ℝ) ≤ L ^ 2 := by nlinarith
        calc
          (q : ℝ) ^ 3 = (q : ℝ) ^ 2 * (q : ℝ) := by ring
          _ ≤ h * L ^ 2 := mul_le_mul hq2_le_h hqL2 (by positivity) hh0.le
      calc
        _ ≤ ∑ _n ∈ NS, (16 * (q : ℝ) ^ 6) := Finset.sum_le_sum hterm
        _ = (NS.card : ℝ) * (16 * (q : ℝ) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * N) * (16 * (q : ℝ) ^ 6) := by gcongr
        _ = 32 * (q : ℝ) ^ 3 * N * (q : ℝ) ^ 3 := by ring
        _ ≤ 32 * (q : ℝ) ^ 3 * N * (h * L ^ 2) := by gcongr
        _ = 32 * (q : ℝ) ^ 3 * N * h * L ^ 2 := by ring
    -- Final triangle inequality combining Step A2, Step A3, Step A4!
    have hsplit_n : ∀ n ∈ NS,
        (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2 ≤
        3 * (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', g (if sgn then n - t else n + t))) ^ 2 +
        3 * (((q : ℝ) / (q.totient : ℝ)) *
          (∑ t ∈ TS', ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
            w (if sgn then n - t else n + t)))) ^ 2 +
        3 * (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
          (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
          (hi - lo) * SV z n) ^ 2 := by
      intro n _
      set u1 := ((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', g (if sgn then n - t else n + t))
      set u2 := ((q : ℝ) / (q.totient : ℝ)) *
          (∑ t ∈ TS', ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
            w (if sgn then n - t else n + t)))
      set u3 := ((q : ℝ) / (q.totient : ℝ)) ^ 2 *
          (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
          (hi - lo) * SV z n
      have hident : ((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', w (if sgn then n - t else n + t)) -
          (hi - lo) * SV z n = u1 - u2 + u3 := by
        have hu1 : u1 = ((q : ℝ) / (q.totient : ℝ)) *
            ((∑ t ∈ TS', (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ)) -
             ((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0)) := by
          dsimp only [u1, g]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hu2 : u2 = ((q : ℝ) / (q.totient : ℝ)) *
            ((∑ t ∈ TS', (ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ)) -
             (∑ t ∈ TS', w (if sgn then n - t else n + t))) := by
          dsimp only [u2]; rw [Finset.sum_sub_distrib]
        rw [hu1, hu2]
        have hring : ∀ r sW sL sC sM : ℝ,
            r * sW - sM = r * (sL - r * sC) - r * (sL - sW) + (r ^ 2 * sC - sM) := by
          intros; ring
        exact hring _ _ _ _ _
      rw [hident]
      exact sq_sub_add_le_three u1 u2 u3
    have hratio_sq : ((q : ℝ) / (q.totient : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 := by
      nlinarith [div_nonneg (show (0 : ℝ) ≤ q by positivity) (show (0 : ℝ) ≤ q.totient by positivity)]
    have hu1_sum :
        ∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', g (if sgn then n - t else n + t))) ^ 2 ≤
        (2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
      calc
        _ = ((q : ℝ) / (q.totient : ℝ)) ^ 2 * ∑ n ∈ NS, (∑ t ∈ TS', g (if sgn then n - t else n + t)) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (q : ℝ) ^ 2 * ((2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) * N * h * L ^ 2) :=
            mul_le_mul hratio_sq hunweighted_l2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) ^ 3 * N * h * L ^ 2 := by ring
    calc
      ∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) *
          (∑ t ∈ TS', w (if sgn then n - t else n + t)) - (hi - lo) * SV z n) ^ 2
        ≤ ∑ n ∈ NS, (3 * (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', g (if sgn then n - t else n + t))) ^ 2 +
            3 * (((q : ℝ) / (q.totient : ℝ)) *
              (∑ t ∈ TS', ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
                w (if sgn then n - t else n + t)))) ^ 2 +
            3 * (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
              (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
              (hi - lo) * SV z n) ^ 2) := Finset.sum_le_sum hsplit_n
      _ = 3 * (∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) * (∑ t ∈ TS', g (if sgn then n - t else n + t))) ^ 2) +
          3 * (∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) *
            (∑ t ∈ TS', ((ArithmeticFunction.vonMangoldt (if sgn then n - t else n + t) : ℝ) -
              w (if sgn then n - t else n + t)))) ^ 2) +
          3 * (∑ n ∈ NS, (((q : ℝ) / (q.totient : ℝ)) ^ 2 *
            (∑ t ∈ TS', if Nat.Coprime (if sgn then n - t else n + t) q then (1 : ℝ) else 0) -
            (hi - lo) * SV z n) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 3 * ((2 * Real.exp 4 * (4 * Cgrid + 1000000) + 256) * (q : ℝ) ^ 3 * N * h * L ^ 2) +
          3 * (32 * (q : ℝ) ^ 3 * N * h * L ^ 2) +
          3 * (32 * (q : ℝ) ^ 3 * N * h * L ^ 2) :=
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hu1_sum (by norm_num))
            (mul_le_mul_of_nonneg_left hpp_l2 (by norm_num)))
            (mul_le_mul_of_nonneg_left hcop_l2 (by norm_num)))
      _ = (6 * Real.exp 4 * (4 * Cgrid + 1000000) + 960) * (q : ℝ) ^ 3 * N * h * L ^ 2 := by ring
      _ ≤ C_tot * (q : ℝ) ^ 3 * N * h * L ^ 2 := by
          have hC_le : 6 * Real.exp 4 * (4 * Cgrid + 1000000) + 960 ≤ C_tot := by
            dsimp only [C_tot]; linarith
          have hnn : 0 ≤ (q : ℝ) ^ 3 * N * h * L ^ 2 := by positivity
          calc
            (6 * Real.exp 4 * (4 * Cgrid + 1000000) + 960) * (q : ℝ) ^ 3 * N * h * L ^ 2
              = (6 * Real.exp 4 * (4 * Cgrid + 1000000) + 960) * ((q : ℝ) ^ 3 * N * h * L ^ 2) := by ring
            _ ≤ C_tot * ((q : ℝ) ^ 3 * N * h * L ^ 2) := mul_le_mul_of_nonneg_right hC_le hnn
            _ = C_tot * (q : ℝ) ^ 3 * N * h * L ^ 2 := by ring
  exact ⟨by simpa using hmain_sgn true, by simpa using hmain_sgn false⟩

end

end KcDeviationSmallPrimeGrh
