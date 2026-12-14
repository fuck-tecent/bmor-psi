import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelMajor
import Mathlib.Data.Nat.Log

/-!
# Major-Arc Asymptotic for `vonMangoldt` under GRH

Defines the verbatim hypothesis predicates `GrhProgressionErrorConc` and `HelfgottMinorArcBound`,
and proves `major_arc_vonMangoldt_err` via `GrhProgressionErrorConc`, Abel summation,
and the Ramanujan sum identity `ramanujan_sum_eq_moebius`.
-/

namespace MrtTt2018

open Finset Real Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Verbatim conclusion of `Conjectures.Goldbach.GrhProgressionError` under GRH. -/
def GrhProgressionErrorConc : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

/-- Verbatim first conjunct of `Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum`. -/
def HelfgottMinorArcBound : Prop :=
  ∃ C_min : ℝ, 0 < C_min ∧
    ∀ (x α : ℝ) (a : ℤ) (q : ℕ),
      3 ≤ x → 1 ≤ q → Nat.Coprime (Int.natAbs a) q →
      |α - ((a : ℝ) / (q : ℝ))| ≤ 1 / ((q : ℝ) ^ 2) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))‖ ≤
        C_min * ((Real.log x) ^ 4) *
          (x * ((q : ℝ) ^ (-((1 : ℝ) / 2))) +
           (x ^ ((4 : ℝ) / 5)) +
           (x ^ ((1 : ℝ) / 2)) * ((q : ℝ) ^ ((1 : ℝ) / 2)))

lemma noncoprime_vonMangoldt_sum_le {q N : ℕ} (hq : 1 ≤ q) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n ≤
      (q : ℝ) * Real.log (N : ℝ) := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hcover : ((Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q)).filter
      (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)) := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hn1, hnz⟩
    rcases mem_filter.mp hn1 with ⟨hnI, hncop⟩
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
    rcases hpp with ⟨p, m, hp, hm, rfl⟩
    have hpNat : p.Prime := Nat.prime_iff.mpr hp
    have hpdvd_q : p ∣ q := by
      by_contra hnd
      exact hncop ((hpNat.coprime_iff_not_dvd.mpr hnd).pow_left m)
    have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpNat, hpdvd_q, by omega⟩
    have hmle : m ≤ Nat.log p N := Nat.le_log_of_pow_le hpNat.one_lt (mem_Icc.mp hnI).2
    exact mem_biUnion.mpr ⟨p, hpq, mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm, hmle⟩, rfl⟩⟩
  have hsum_eq :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q)).filter
        (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n := by
    symm; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
  rw [hsum_eq]
  have h1 :
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q)).filter
        (fun n => ArithmeticFunction.vonMangoldt n ≠ 0), ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have h2 :
      ∑ n ∈ q.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)),
        ArithmeticFunction.vonMangoldt n ≤
      ∑ p ∈ q.primeFactors,
        ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m), ArithmeticFunction.vonMangoldt n := by
    generalize q.primeFactors = T
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | insert p s hps ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hps]
      have hu : ∑ n ∈ ((Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)) ∪
          s.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)),
          ArithmeticFunction.vonMangoldt n ≤
          (∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m), ArithmeticFunction.vonMangoldt n) +
          ∑ n ∈ s.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)),
            ArithmeticFunction.vonMangoldt n := by
        have h := Finset.sum_union_inter (s₁ := (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m))
          (s₂ := s.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)))
          (f := fun n => ArithmeticFunction.vonMangoldt n)
        have hnn : 0 ≤ ∑ n ∈ ((Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)) ∩
            s.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m)),
            ArithmeticFunction.vonMangoldt n :=
          Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
        linarith
      linarith
  have h3 : ∀ p ∈ q.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun m => p ^ m), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hinj : Set.InjOn (fun m => p ^ m) (Finset.Icc 1 (Nat.log p N) : Set ℕ) :=
      fun _ _ _ _ h => Nat.pow_right_injective hpp.two_le h
    rw [Finset.sum_image hinj]
    have hval : ∀ m ∈ Finset.Icc 1 (Nat.log p N),
        ArithmeticFunction.vonMangoldt (p ^ m) = Real.log (p : ℝ) := fun m hm => by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by have := (mem_Icc.mp hm).1; omega),
        ArithmeticFunction.vonMangoldt_apply_prime hpp]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    have hlog := Real.log_le_log (by exact_mod_cast pow_pos hpp.pos (Nat.log p N))
      (show ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) by exact_mod_cast hpow)
    rwa [Nat.cast_pow, Real.log_pow] at hlog
  have hqcard : q.primeFactors.card ≤ q := by
    have hsub : q.primeFactors ⊆ Finset.Icc 1 q := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
    have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
  calc _ ≤ ∑ _p ∈ q.primeFactors, Real.log (N : ℝ) := (h1.trans h2).trans (Finset.sum_le_sum h3)
    _ = (q.primeFactors.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ (q : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hqcard) hlogN_nn

/-- Major-arc asymptotic for `vonMangoldt` derived from `GrhProgressionErrorConc` + Abel summation. -/
lemma major_arc_vonMangoldt_err {C_grh : ℝ} (hCpos : 0 < C_grh)
    (hGRH : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {N q : ℕ} {a : ℤ} (hN : 16 ≤ N) (hq : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q) (α : ℝ) :
    let β := α - (a : ℝ) / (q : ℝ)
    ‖(∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
      (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      (q : ℝ) * Real.log (N : ℝ) +
      (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * (C_grh + 2) *
        Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 := by
  dsimp only
  set β := α - (a : ℝ) / (q : ℝ)
  have hsplit :
      ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hnoncop :
      ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
      (q : ℝ) * Real.log (N : ℝ) := by
    calc _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
            ‖((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ := norm_sum_le _ _
      _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q), ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ (q : ℝ) * Real.log (N : ℝ) := noncoprime_vonMangoldt_sum_le hq (by omega)
  have hfiber :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r % q),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (β * (n : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.range q).filter (fun r => Nat.Coprime r q))
      (g := fun n => n % q)
      (fun n hn => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n (by omega)), by
        have hc : Nat.gcd n q = 1 := (mem_filter.mp hn).2
        show Nat.gcd (n % q) q = 1
        rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hc⟩)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrq : r < q := mem_range.mp (mem_filter.mp hr).1
    have hrmod : r % q = r := Nat.mod_eq_of_lt hrq
    have hfilt : ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n q)).filter (fun n => n % q = r) =
        (Finset.Icc 1 N).filter (fun n => n % q = r % q) := by
      ext n; simp only [mem_filter, hrmod]
      constructor
      · rintro ⟨⟨hnI, _⟩, hnr⟩; exact ⟨hnI, hnr⟩
      · rintro ⟨hnI, hnr⟩
        have hc : Nat.Coprime n q := by
          have hrc : Nat.gcd r q = 1 := (mem_filter.mp hr).2
          show Nat.gcd n q = 1
          rw [Nat.gcd_comm, Nat.gcd_rec, hnr]; exact hrc
        exact ⟨⟨hnI, hc⟩, hnr⟩
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnr : n % q = r := by rw [← hrmod]; exact (mem_filter.mp hn).2
    have hphase : ee (α * (n : ℝ)) = ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) * ee (β * (n : ℝ)) := by
      have hdm : (q : ℝ) * ((n / q : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by
        rw [← hnr]; exact_mod_cast Nat.div_add_mod n q
      have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      have harg : α * (n : ℝ) = ((a : ℝ) * (r : ℝ)) / (q : ℝ) + β * (n : ℝ) + ((a * ((n / q : ℕ) : ℤ) : ℤ) : ℝ) := by
        dsimp only [β]
        rw [Int.cast_mul, Int.cast_natCast]
        have : (a : ℝ) / (q : ℝ) * (n : ℝ) = (a : ℝ) * (r : ℝ) / (q : ℝ) + (a : ℝ) * ((n / q : ℕ) : ℝ) := by
          rw [← hdm]; field_simp [hqR]; ring
        linarith
      rw [harg, ee_add, ee_add, ee_int, mul_one]
    rw [hphase]; ring
  set E_prog : ℝ := (C_grh + 2) * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2
  have hlog2qN : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ 2 * (q : ℝ) * (N : ℝ) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have := exp_one_le_four; nlinarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hE_nn : 0 ≤ E_prog := by dsimp only [E_prog]; positivity
  have hclass_err : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r % q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (β * (n : ℝ))) -
        (((Nat.totient q : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      (1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog := by
    intro r hr
    have hrcop : Nat.Coprime r q := (mem_filter.mp hr).2
    let A : ℕ → ℂ := fun X =>
      ((Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
        (fun k => ArithmeticFunction.vonMangoldt k) : ℝ) : ℂ)
    let B : ℕ → ℂ := fun X => (((X : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)
    have hA0 : A 0 = 0 := by
      dsimp only [A]; rw [Finset.range_one]
      have h0 : Finset.sum (({0} : Finset ℕ).filter (fun k => k % q = r % q))
          (fun k => ArithmeticFunction.vonMangoldt k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have : k = 0 := mem_singleton.mp (mem_filter.mp hk).1
          subst this; exact ArithmeticFunction.map_zero
      rw [h0]; simp
    have hB0 : B 0 = 0 := by simp [B]
    have hAB : ∀ X ∈ Finset.Icc 1 N, ‖A X - B X‖ ≤ E_prog := by
      intro X hX; rcases mem_Icc.mp hX with ⟨hX1, hXN⟩
      have hnorm : ‖A X - B X‖ = |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = r % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| := by
        dsimp only [A, B]; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      rcases Nat.lt_or_ge X 2 with hXlt | hX2
      · have hXeq : X = 1 := by omega
        subst hXeq
        have hsum0 : Finset.sum ((Finset.range 2).filter (fun k => k % q = r % q))
            (fun k => ArithmeticFunction.vonMangoldt k) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk2 : k < 2 := mem_range.mp (mem_filter.mp hk).1
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · exact ArithmeticFunction.map_zero
          · have : k = 1 := by omega
            subst this; exact ArithmeticFunction.vonMangoldt_apply_one
        rw [hsum0, zero_sub, abs_neg, Nat.cast_one, abs_of_nonneg (by positivity)]
        have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
          exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
        have hinv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := div_le_one_of_le₀ hφ1 (by positivity)
        have hsqN : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]; exact_mod_cast (by omega : 1 ≤ N)
        have hlog2 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 := one_le_pow₀ hlog2qN
        dsimp only [E_prog]
        have : (1 : ℝ) * 1 * 1 ≤ (C_grh + 2) * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 := by
          gcongr; linarith
        linarith
      · have h1 := hGRH q r X (by omega) hrcop hX2
        have hsq : Real.sqrt (X : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hXN)
        have hlog : Real.log (2 * (q : ℝ) * (X : ℝ)) ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) := by
          refine Real.log_le_log (by positivity) ?_
          have : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXN
          nlinarith
        have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (X : ℝ)) :=
          Real.log_nonneg (by
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            have hX1' : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
            nlinarith)
        have hlogsq : (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog 2
        refine h1.trans ?_; dsimp only [E_prog]; gcongr; linarith
    have habel := norm_abel_sum_exp_sub_le N β A B hA0 hB0 E_prog hE_nn hAB
    have hdiff_eq :
        ∑ n ∈ Finset.Icc 1 N, ((A n - A (n - 1)) - (B n - B (n - 1))) * ee (β * (n : ℝ)) =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r % q),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (β * (n : ℝ))) -
          (((Nat.totient q : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have hAn : A n - A (n - 1) = if n % q = r % q then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0 := by
        dsimp only [A]
        have hrg : Finset.range (n + 1) = insert n (Finset.range (n - 1 + 1)) := by
          rw [Nat.sub_add_cancel hn1, Finset.range_add_one]
        rw [hrg, Finset.filter_insert]
        by_cases hmod : n % q = r % q
        · simp only [hmod, ↓reduceIte]
          rw [Finset.sum_insert (by simp only [mem_filter, mem_range]; omega)]
          push_cast; ring
        · simp only [hmod, ↓reduceIte, sub_self]
      have hBn : B n - B (n - 1) = ((Nat.totient q : ℝ) : ℂ)⁻¹ := by
        dsimp only [B]; rw [← Complex.ofReal_sub, ← Complex.ofReal_inv]; congr 1
        rw [Nat.cast_sub hn1, Nat.cast_one]; ring
      rw [hAn, hBn]; split_ifs <;> ring
    rwa [← hdiff_eq]
  have hmain_rew :
      (∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r % q),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (β * (n : ℝ))) -
      (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) *
          ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r % q),
              ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (β * (n : ℝ))) -
           (((Nat.totient q : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))) := by
    rw [← ramanujan_sum_eq_moebius hq hcop, div_eq_mul_inv, mul_assoc, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hcop_err :
      ‖(∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
        (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog := by
    rw [hfiber, hmain_rew]
    have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card ≤ q :=
      (Finset.card_filter_le _ _).trans (by simp)
    calc _ ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖ee (((a : ℝ) * (r : ℝ)) / (q : ℝ)) * _‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ((1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_ee, one_mul]; exact hclass_err r hr
      _ = (((Finset.range q).filter (fun r => Nat.Coprime r q)).card : ℝ) *
            ((1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog) := by simp
      _ ≤ (q : ℝ) * ((1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog := by ring
  rw [hsplit]
  have hrew : ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ)))) -
      (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
      ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
        (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n q),
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ee (α * (n : ℝ))) := by ring
  rw [hrew]
  calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (q : ℝ) * (1 + 2 * Real.pi * (N : ℝ) * |β|) * E_prog + (q : ℝ) * Real.log (N : ℝ) := by linarith
    _ = _ := by dsimp only [E_prog]; ring

end

end MrtTt2018
