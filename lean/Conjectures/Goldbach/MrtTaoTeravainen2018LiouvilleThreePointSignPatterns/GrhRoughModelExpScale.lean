import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelU3
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelMajorSieve
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Minor-Arc Rough Model Bound and Exponential-Sum Scale Thresholds

Defines `arcQ1`, proves the minor-arc Brun upper bound `minor_arc_lambdaQ_upper_err`,
and establishes the quantitative scale threshold `expSum_scale_threshold`.
-/

namespace MrtTt2018

open Finset Real Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- Major/minor arc threshold `Q₁(N) = ⌊exp((1/10) * (log N)^(1/10))⌋₊`. -/
def arcQ1 (N : ℕ) : ℕ :=
  ⌊Real.exp ((1 / 10 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 10 : ℝ))⌋₊

lemma minor_arc_lambdaQ_upper_err {N q : ℕ} {a : ℤ} {α : ℝ}
    (hN : 16 ≤ N) (hDN : sieveD N ≤ N) (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    let Q := roughQ N
    let D := sieveD N
    let S := (Finset.Icc 1 Q).filter Nat.Prime
    let k := brunK Q D
    let M : ℝ := ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ))
    ‖∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))‖ ≤
      M * (4 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (q : ℝ) +
        (4 * (q : ℝ) + 8 * (D : ℝ)) * (1 + Real.log (q : ℝ))) := by
  dsimp only
  set Q := roughQ N; set D := sieveD N; set S := (Finset.Icc 1 Q).filter Nat.Prime
  set P := ∏ p ∈ S, p; set k := brunK Q D
  set M : ℝ := ((P : ℕ) : ℝ) / (Nat.totient P : ℝ)
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hSp : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hSQ : ∀ p ∈ S, p.Prime ∧ p ≤ Q := fun _ hp => ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hMnn : 0 ≤ M := by positivity
  let Dset := P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * k)
  have hDsub : Dset ⊆ Finset.Icc 1 D := fun d hd => by
    have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp),
      (dvd_prod_primes_le_pow hSQ hdP).trans ((Nat.pow_le_pow_right (by omega) (mem_filter.mp hd).2).trans
        (pow_two_mul_brunK_le hQ2 hD1))⟩
  have hswap :
      ∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)) =
      (M : ℂ) * ∑ d ∈ Dset, ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ)) := by
    have h1 : ∀ n ∈ Finset.Icc 1 N,
        ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)) =
        (M : ℂ) * ∑ d ∈ Dset, if d ∣ n then ((μ d : ℤ) : ℂ) * ee (α * (n : ℝ)) else 0 := by
      intro n _; unfold sieveTypeI
      rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]; congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdP : d ∣ ∏ p ∈ S, p := (Nat.mem_divisors.mp hd).1
      unfold brunWtUpper
      by_cases h1' : d ∣ n <;> by_cases h2' : d.primeFactors.card ≤ 2 * k <;> simp [hdP, h1', h2']
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg ((M : ℂ) * ·) (Finset.sum_congr rfl fun d hd => ?_)
    have hd1 : 1 ≤ d := (mem_Icc.mp (hDsub hd)).1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine congrArg (((μ d : ℤ) : ℂ) * ·) ?_
    symm
    refine Finset.sum_bij (fun m _ => d * m) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h) ?_ ?_
    · intro m hm; rcases mem_Icc.mp hm with ⟨hm1, hmd⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans hm1 (Nat.le_mul_of_pos_left m (by omega)),
        (Nat.mul_le_mul_left d hmd).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d m⟩
    · intro n hn; rcases mem_filter.mp hn with ⟨hnI, m, rfl⟩; rcases mem_Icc.mp hnI with ⟨hn1, hnN⟩
      exact ⟨m, mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn1; omega,
        (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by rw [mul_comm]; exact hnN)⟩, rfl⟩
    · intro m _; congr 1; push_cast; ring
  rw [hswap, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMnn]
  refine mul_le_mul_of_nonneg_left ?_ hMnn
  have hterm : ∀ d ∈ Dset,
      ‖((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ ≤
        ‖∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ := fun d _ => by
    rw [norm_mul]
    have hmu1 : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      by_cases hsq : Squarefree d
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
    exact (mul_le_mul_of_nonneg_right hmu1 (norm_nonneg _)).trans (by rw [one_mul])
  calc _ ≤ ∑ d ∈ Dset, ‖((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Dset, ‖∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ := Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Finset.Icc 1 D, ‖∑ m ∈ Finset.Icc 1 (N / d), ee (((d : ℝ) * α) * (m : ℝ))‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ => norm_nonneg _
    _ ≤ _ := sum_geom_Icc_minor_le (by omega) hD1 hDN hq hcop hα

set_option maxHeartbeats 800000 in
lemma expSum_scale_threshold :
    ∃ N₁ : ℕ, 16 ≤ N₁ ∧ ∀ N : ℕ, N₁ ≤ N →
      let Q := roughQ N
      let D := sieveD N
      let Q₁ := arcQ1 N
      let L := Real.log (N : ℝ)
      let k := brunK Q D
      2 ≤ Q₁ ∧ Q₁ ≤ Q ∧ 1 ≤ N / Q₁ ∧ D ≤ N ∧
      1 ≤ k ∧
      (∀ q : ℕ, 1 ≤ q → q ≤ Q₁ → q.primeFactors.card ≤ k) ∧
      (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ (Q₁ : ℝ) ∧
      (1 / 2 : ℝ) * ((N : ℝ) / (Q₁ : ℝ)) ≤ ((N / Q₁ : ℕ) : ℝ) ∧
      8 * (Q₁ : ℝ) * (D : ℝ) ≤ (N : ℝ) ∧
      Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 *
        Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
      ((Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) *
          (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2) / (N : ℝ) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
      (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) *
        ((D : ℝ) * ((Q₁ : ℝ) + 8 * Real.pi * (Q₁ : ℝ) + 1) / (N : ℝ)) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
      L ^ 4 * (2 * ((Q₁ : ℝ) ^ (-(1 / 2 : ℝ))) + (N : ℝ) ^ (-(1 / 5 : ℝ))) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) ∧
      (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) *
        (8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ)) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
  obtain ⟨N₀, hN₀16, hscale⟩ := brunK_roughQ_sieveD_ge
  obtain ⟨L₁, _, h1⟩ := rpow_le_eps_mul_rpow (a := 1 / 10) (b := 1) (ε := 1 / 100) (by norm_num) (by norm_num)
  obtain ⟨L₂, _, h2⟩ := rpow_le_eps_mul_rpow (a := 1 / 10) (b := 9 / 10) (ε := 1 / 100000) (by norm_num) (by norm_num)
  obtain ⟨L₃, _, h3⟩ := rpow_le_eps_mul_rpow (a := 1 / 20) (b := 1 / 10) (ε := 1 / 20000) (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max (max L₁ L₂) L₃) ((10 : ℝ) ^ (40 : ℕ))
  let N₁ : ℕ := max N₀ (⌈Real.exp L₀⌉₊)
  refine ⟨N₁, le_trans hN₀16 (le_max_left _ _), fun N hN => ?_⟩
  dsimp only
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans hN₀16 hNN₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hbk_ge, hbk1, hsum_le, _⟩ := hscale N hNN₀
  set Q := roughQ N; set D := sieveD N; set Q₁ := arcQ1 N; set L := Real.log (N : ℝ); set k := brunK Q D
  have hLN : L₀ ≤ L := by
    have : Real.exp L₀ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hLbig : ((10 : ℝ) ^ (40 : ℕ)) ≤ L := (le_max_right _ _).trans hLN
  have hLbig12 : (1000000000000 : ℝ) ≤ L := (by norm_num : (1000000000000 : ℝ) ≤ (10 : ℝ) ^ (40 : ℕ)).trans hLbig
  have hLp : 0 < L := by linarith
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN16
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hLL₁ : L₁ ≤ L := (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hLN
  have hLL₂ : L₂ ≤ L := (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))).trans hLN
  have hLL₃ : L₃ ≤ L := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hLN
  have hc1 : L ^ (1 / 10 : ℝ) ≤ (1 / 100 : ℝ) * L := by simpa [Real.rpow_one] using h1 L hLL₁
  have hc2 := h2 L hLL₂
  have hc3 := h3 L hLL₃
  have hL10_big : (10000 : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have : (10000 : ℝ) = ((10 : ℝ) ^ (40 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this]; exact Real.rpow_le_rpow (by positivity) hLbig (by norm_num)
  have hL10_le_910 : L ^ (1 / 10 : ℝ) ≤ L ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hQ₁_ge_exp : (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) ≤ (Q₁ : ℝ) := by
    have hlt : Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) < (Q₁ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2' : (2 : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) :=
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  have hQ₁_le_exp : (Q₁ : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := Nat.floor_le (Real.exp_pos _).le
  have hQ₁2 : 2 ≤ Q₁ := by
    unfold Q₁ arcQ1; refine Nat.le_floor ?_
    exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr (by linarith))
  have hQ₁Q : Q₁ ≤ Q := Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  have hQ₁_le_N : (Q₁ : ℝ) ≤ Real.exp ((1 / 1000 : ℝ) * L) :=
    hQ₁_le_exp.trans (Real.exp_le_exp.mpr (by linarith))
  have hD_le_N : (D : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * L) := by
    have h1' : (D : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
    rwa [Real.rpow_def_of_pos hNpos, mul_comm L] at h1'
  have hD_le_N_nat : D ≤ N := by
    have : (D : ℝ) ≤ (N : ℝ) := hD_le_N.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hNpos))
    exact_mod_cast this
  have h8Q₁D : 8 * (Q₁ : ℝ) * (D : ℝ) ≤ (N : ℝ) := by
    have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    calc 8 * (Q₁ : ℝ) * (D : ℝ) ≤ Real.exp 8 * Real.exp ((1 / 1000 : ℝ) * L) * Real.exp ((1 / 100 : ℝ) * L) := by gcongr
      _ = Real.exp (8 + (1 / 1000 : ℝ) * L + (1 / 100 : ℝ) * L) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log hNpos
  have hNQ₁_ge : (1 / 2 : ℝ) * ((N : ℝ) / (Q₁ : ℝ)) ≤ ((N / Q₁ : ℕ) : ℝ) := by
    have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
    have hdm : (Q₁ : ℝ) * ((N / Q₁ : ℕ) : ℝ) + ((N % Q₁ : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N Q₁
    have hrem : ((N % Q₁ : ℕ) : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (Nat.mod_lt N (by omega)).le
    have h2Q₁ : 2 * (Q₁ : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      nlinarith
    have h1' : (N : ℝ) / (Q₁ : ℝ) - 1 ≤ ((N / Q₁ : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hQ₁pos]; linarith
    have h2' : (2 : ℝ) ≤ (N : ℝ) / (Q₁ : ℝ) := (le_div_iff₀ hQ₁pos).mpr (by linarith)
    linarith
  have hNQ₁_1 : 1 ≤ N / Q₁ := by
    have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
    have h2Q₁ : 2 * (Q₁ : ℝ) ≤ (N : ℝ) := by
      have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      nlinarith
    have : (1 : ℝ) ≤ ((N / Q₁ : ℕ) : ℝ) := by
      have := (le_div_iff₀ hQ₁pos).mpr h2Q₁; linarith
    exact_mod_cast this
  have hωq : ∀ q : ℕ, 1 ≤ q → q ≤ Q₁ → q.primeFactors.card ≤ k := by
    intro q hq1 hqQ₁
    have h2pow : 2 ^ q.primeFactors.card ≤ q := by
      have h1' : ∏ _p ∈ q.primeFactors, 2 ≤ ∏ p ∈ q.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      have h2' : ∏ p ∈ q.primeFactors, p ≤ q :=
        Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      simpa using h1'.trans h2'
    have hlog2 : (q.primeFactors.card : ℝ) * (1 / 2 : ℝ) ≤ Real.log (q : ℝ) := by
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        linarith [Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
      have hl : Real.log ((2 ^ q.primeFactors.card : ℕ) : ℝ) ≤ Real.log (q : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast h2pow)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hl
      nlinarith [Nat.cast_nonneg (α := ℝ) q.primeFactors.card]
    have hlq : Real.log (q : ℝ) ≤ (1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
      have := Real.log_le_log (by exact_mod_cast (by omega : 0 < q))
        ((show (q : ℝ) ≤ (Q₁ : ℝ) by exact_mod_cast hqQ₁).trans hQ₁_le_exp)
      rwa [Real.log_exp] at this
    have : (q.primeFactors.card : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  -- Helpful reusable log-power bound: `L ≤ Real.exp ((1/200) * L^(1/10))`? No! `L` is bigger than `exp(L^(1/10))`?
  -- WAIT: `log L ≤ 20 * L^(1/20) ≤ (1/1000) * L^(1/10)`! So `L^6 = exp(6 log L) ≤ exp((6/1000) * L^(1/10))`!
  have hlogL_le : Real.log L ≤ (1 / 1000 : ℝ) * L ^ (1 / 10 : ℝ) := by
    have := Real.log_le_rpow_div hLp.le (show (0 : ℝ) < 1 / 20 by norm_num)
    linarith
  have hL_pow_exp : ∀ m : ℕ, m ≤ 6 → L ^ m ≤ Real.exp ((6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ)) := fun m hm => by
    have hlog : Real.log (L ^ m) ≤ (6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ) := by
      rw [Real.log_pow]
      have hmR : (m : ℝ) ≤ 6 := by exact_mod_cast hm
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      nlinarith
    calc L ^ m = Real.exp (Real.log (L ^ m)) := (Real.exp_log (pow_pos hLp m)).symm
      _ ≤ Real.exp ((6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr hlog
  have hlQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlQle : Real.log (Q : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (Nat.floor_le (Real.exp_pos _).le)
    rwa [Real.log_exp] at this
  have hMQ_le_L3 : Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 ≤ Real.exp 8 * L ^ 3 := by
    have hlQ_le_L : Real.log (Q : ℝ) ≤ L := hlQle.trans (by linarith)
    gcongr
  have hL3_expL : L ^ 3 ≤ Real.exp ((1 / 10 : ℝ) * L) := by
    have h1' := hL_pow_exp 3 (by omega)
    exact h1'.trans (Real.exp_le_exp.mpr (by linarith))
  have htail_brun :
      Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 *
        Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) ≤
      Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hMexp : Real.exp 8 * (Real.log (Q : ℝ)) ^ 3 = Real.exp (8 + 3 * Real.log (Real.log (Q : ℝ))) := by
      rw [Real.exp_add]; congr 1
      rw [show (3 : ℝ) * Real.log (Real.log (Q : ℝ)) = Real.log ((Real.log (Q : ℝ)) ^ (3 : ℕ)) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hlQpos 3)]
    -- Note: `hsum_le` gave `exp(1) * (...) + 8 + 3 * log log Q ≤ (1/400) * L^(9/10)`, and `k ≥ (1/400) * L^(9/10)`!
    -- Wait: `(1/400) - (1/400) = 0`, we need STRICT margin on `k`! Use `hllQ ≤ L^(1/10)` directly!
    have hllQ : Real.log (Real.log (Q : ℝ)) ≤ L ^ (1 / 10 : ℝ) := by
      have h1' := Real.log_le_log hlQpos hlQle; rw [Real.log_rpow hLp] at h1'
      linarith
    have hterm1 : Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) ≤ 4 * (6 + 3 * L ^ (1 / 10 : ℝ)) :=
      (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le).trans
        (mul_le_mul_of_nonneg_right exp_one_le_four (by positivity))
    have hL910_big : (100000 : ℝ) ≤ L ^ (9 / 10 : ℝ) := by
      have h1' := Real.rpow_le_rpow (by norm_num) hLbig12 (show (0 : ℝ) ≤ 9 / 10 by norm_num)
      have h2' : (100000 : ℝ) ≤ (1000000000000 : ℝ) ^ (9 / 10 : ℝ) := by
        have : (100000 : ℝ) ≤ (1000000000000 : ℝ) ^ (1 / 2 : ℝ) := by
          have : (1000000 : ℝ) = (1000000000000 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        exact this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
      linarith
    rw [hMexp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hmaj_grh :
      ((Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) *
          (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2) / (N : ℝ) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hlog_bnd : Real.log (2 * (Q₁ : ℝ) * (N : ℝ)) ≤ 3 * L := by
      have h1' : 2 * (Q₁ : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := by
        have hQ₁N : (Q₁ : ℝ) ≤ (N : ℝ) := hQ₁_le_N.trans ((Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hNpos))
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
        have hNnn : 0 ≤ (N : ℝ) := hNpos.le
        calc 2 * (Q₁ : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) := by gcongr
          _ = (N : ℝ) ^ (3 : ℕ) := by ring
      have h2' := Real.log_le_log (by positivity) h1'
      rw [Real.log_pow] at h2'; push_cast at h2'; exact h2'
    have hlog_nn : 0 ≤ Real.log (2 * (Q₁ : ℝ) * (N : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1' : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₁)
      have h2' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    have hsqN : Real.sqrt (N : ℝ) / (N : ℝ) = Real.exp (-(1 / 2 : ℝ) * L) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hNpos,
        show (N : ℝ) = Real.exp L from (Real.exp_log hNpos).symm, Real.log_exp, ← Real.exp_sub]
      congr 1; ring
    have hnum : (Q₁ : ℝ) * L + (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) *
        (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2 ≤
        400 * (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by
      have hQ₁1 : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₁)
      have hsqN1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hNpos.le]; exact_mod_cast (by omega : 1 ≤ N)
      have hlogsq : (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2 ≤ 9 * L ^ 2 := by
        calc _ ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_bnd 2
          _ = 9 * L ^ 2 := by ring
      have hQ1sq : (Q₁ : ℝ) ≤ (Q₁ : ℝ) ^ 2 := by nlinarith
      have hLsq : L ≤ L ^ 2 := by nlinarith
      have hterm1 : (Q₁ : ℝ) * L ≤ (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by
        calc (Q₁ : ℝ) * L = (Q₁ : ℝ) * L * 1 := by ring
          _ ≤ (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by gcongr
      have hterm2 : (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) *
          (Real.log (2 * (Q₁ : ℝ) * (N : ℝ))) ^ 2 ≤ 399 * (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by
        have ha : (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) ≤ 33 * (Q₁ : ℝ) ^ 2 := by nlinarith
        have hb : (Q₁ : ℝ) * (1 + 8 * Real.pi * (Q₁ : ℝ)) * Real.sqrt (N : ℝ) ≤ 33 * (Q₁ : ℝ) ^ 2 * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg _)
        have hc := mul_le_mul hb hlogsq (sq_nonneg _) (by positivity)
        have h33 : 33 * (Q₁ : ℝ) ^ 2 * Real.sqrt (N : ℝ) * (9 * L ^ 2) = 297 * (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by ring
        have hnn : 0 ≤ (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ) := by positivity
        linarith
      linarith
    have h400 : (400 : ℝ) ≤ Real.exp 400 := by linarith [Real.add_one_le_exp (400 : ℝ)]
    have hL2 : L ^ 2 ≤ Real.exp ((1 / 10 : ℝ) * L) :=
      (hL_pow_exp 2 (by omega)).trans (Real.exp_le_exp.mpr (by linarith))
    have hQ₁sq : (Q₁ : ℝ) ^ 2 ≤ Real.exp ((2 / 1000 : ℝ) * L) := by
      calc (Q₁ : ℝ) ^ 2 ≤ (Real.exp ((1 / 1000 : ℝ) * L)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ₁_le_N 2
        _ = Real.exp ((2 / 1000 : ℝ) * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc _ ≤ (400 * (Q₁ : ℝ) ^ 2 * L ^ 2 * Real.sqrt (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right hnum hNpos.le
      _ = 400 * (Q₁ : ℝ) ^ 2 * L ^ 2 * (Real.sqrt (N : ℝ) / (N : ℝ)) := by ring
      _ ≤ Real.exp 400 * Real.exp ((2 / 1000 : ℝ) * L) * Real.exp ((1 / 10 : ℝ) * L) * Real.exp (-(1 / 2 : ℝ) * L) := by
          rw [hsqN]; gcongr
      _ = Real.exp (400 + (2 / 1000 : ℝ) * L + (1 / 10 : ℝ) * L + -(1 / 2 : ℝ) * L) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hmaj_lamQ :
      (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) *
        ((D : ℝ) * ((Q₁ : ℝ) + 8 * Real.pi * (Q₁ : ℝ) + 1) / (N : ℝ)) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hQ₁1 : (1 : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₁)
    have h40 : (Q₁ : ℝ) + 8 * Real.pi * (Q₁ : ℝ) + 1 ≤ 40 * (Q₁ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hpi4 (show 0 ≤ (Q₁ : ℝ) by positivity)
      linarith
    have h40e : (40 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
    have h1N : (1 : ℝ) / (N : ℝ) = Real.exp (-L) := by
      rw [show (N : ℝ) = Real.exp L from (Real.exp_log hNpos).symm, one_div, Real.exp_neg]
    have hp1 : (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) * ((D : ℝ) * ((Q₁ : ℝ) + 8 * Real.pi * (Q₁ : ℝ) + 1) / (N : ℝ)) ≤
        (Real.exp 8 * L ^ 3) * ((D : ℝ) * (40 * (Q₁ : ℝ)) / (N : ℝ)) :=
      mul_le_mul hMQ_le_L3 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h40 (Nat.cast_nonneg D)) hNpos.le)
        (by positivity) (by positivity)
    have hp2 : (Real.exp 8 * L ^ 3) * ((D : ℝ) * (40 * (Q₁ : ℝ)) / (N : ℝ)) =
        (Real.exp 8 * 40) * (L ^ 3 * (D : ℝ)) * ((Q₁ : ℝ) * ((1 : ℝ) / (N : ℝ))) := by ring
    have hp3 : (Real.exp 8 * 40) * (L ^ 3 * (D : ℝ)) * ((Q₁ : ℝ) * ((1 : ℝ) / (N : ℝ))) ≤
        (Real.exp 8 * Real.exp 40) * (Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((1 / 100 : ℝ) * L)) *
        (Real.exp ((1 / 1000 : ℝ) * L) * Real.exp (-L)) := by
      rw [h1N]
      refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h40e (Real.exp_pos 8).le)
        (mul_le_mul hL3_expL hD_le_N (Nat.cast_nonneg D) (Real.exp_pos _).le) (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hQ₁_le_N (Real.exp_pos _).le) (by positivity) (by positivity)
    have hp4 : (Real.exp 8 * Real.exp 40) * (Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((1 / 100 : ℝ) * L)) *
        (Real.exp ((1 / 1000 : ℝ) * L) * Real.exp (-L)) =
        Real.exp (8 + 40 + (1 / 10 : ℝ) * L + (1 / 100 : ℝ) * L + (1 / 1000 : ℝ) * L + -L) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    exact (hp1.trans_eq hp2).trans (hp3.trans_eq hp4 |>.trans (Real.exp_le_exp.mpr (by linarith)))
  have hmin_vM :
      L ^ 4 * (2 * ((Q₁ : ℝ) ^ (-(1 / 2 : ℝ))) + (N : ℝ) ^ (-(1 / 5 : ℝ))) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
    have hQ₁_pow : (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      have h1' : (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ))) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hQ₁pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hQ₁_ge_exp (by norm_num))
      have h2' : ((1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ))) ^ (-(1 / 2 : ℝ)) =
          ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2; ring
      have h3' : (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
        rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [h2'] at h1'
      exact h1'.trans (mul_le_mul_of_nonneg_right h3' (Real.exp_pos _).le)
    have hN15 : (N : ℝ) ^ (-(1 / 5 : ℝ)) ≤ Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      rw [Real.rpow_def_of_pos hNpos]
      exact Real.exp_le_exp.mpr (by linarith)
    have h5e : (5 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
    have hL4 := hL_pow_exp 4 (by omega)
    calc L ^ 4 * (2 * (Q₁ : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ) ^ (-(1 / 5 : ℝ)))
        ≤ L ^ 4 * (5 * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 5 * L ^ 4 * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
      _ ≤ Real.exp 5 * Real.exp ((6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ)) *
            Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by gcongr
      _ = Real.exp (5 + (6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ) + -(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  have hmin_lamQ :
      (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) *
        (8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ)) ≤
        Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hQ₁pos : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast (by omega : 0 < Q₁)
    have h1L : 1 + L ≤ 2 * L := by linarith
    have hinvQ₁ : (1 : ℝ) / (Q₁ : ℝ) ≤ 2 * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      rw [div_le_iff₀ hQ₁pos, mul_comm, ← div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)))]
      have heq : 1 / (2 * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ))) =
          (1 / 2 : ℝ) * Real.exp ((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        rw [show -(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ) = -((1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) by ring, Real.exp_neg]
        field_simp
      rw [heq]; exact hQ₁_ge_exp
    have hterm1 : 8 * (1 + L) / (Q₁ : ℝ) ≤ 32 * L * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      calc 8 * (1 + L) / (Q₁ : ℝ) = 8 * (1 + L) * ((1 : ℝ) / (Q₁ : ℝ)) := by ring
        _ ≤ 8 * (2 * L) * (2 * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ))) := by gcongr
        _ = 32 * L * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
    have hterm2 : 8 * (D : ℝ) * (1 + L) / (N : ℝ) ≤ 16 * L * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
      have hDN : (D : ℝ) / (N : ℝ) ≤ Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
        have h1N : (1 : ℝ) / (N : ℝ) = Real.exp (-L) := by
          rw [show (N : ℝ) = Real.exp L from (Real.exp_log hNpos).symm, one_div, Real.exp_neg]
        calc (D : ℝ) / (N : ℝ) = (D : ℝ) * ((1 : ℝ) / (N : ℝ)) := by ring
          _ ≤ Real.exp ((1 / 100 : ℝ) * L) * Real.exp (-L) := by rw [h1N]; gcongr
          _ = Real.exp ((1 / 100 : ℝ) * L + -L) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      calc 8 * (D : ℝ) * (1 + L) / (N : ℝ) = 8 * (1 + L) * ((D : ℝ) / (N : ℝ)) := by ring
        _ ≤ 8 * (2 * L) * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by gcongr
        _ = 16 * L * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
    have h48e : (48 : ℝ) ≤ Real.exp 48 := by linarith [Real.add_one_le_exp (48 : ℝ)]
    have hL4 := hL_pow_exp 4 (by omega)
    calc (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) * (8 * (1 + L) / (Q₁ : ℝ) + 8 * (D : ℝ) * (1 + L) / (N : ℝ))
        ≤ (Real.exp 8 * L ^ 3) * (48 * L * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ))) :=
          mul_le_mul hMQ_le_L3 (by linarith) (by positivity) (by positivity)
      _ = Real.exp 8 * 48 * L ^ 4 * Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by ring
      _ ≤ Real.exp 8 * Real.exp 48 * Real.exp ((6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ)) *
            Real.exp (-(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by gcongr
      _ = Real.exp (8 + 48 + (6 / 1000 : ℝ) * L ^ (1 / 10 : ℝ) + -(1 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 800 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hQ₁2, hQ₁Q, hNQ₁_1, hD_le_N_nat, hbk1, hωq, hQ₁_ge_exp, hNQ₁_ge, h8Q₁D,
    htail_brun, hmaj_grh, hmaj_lamQ, hmin_vM, hmin_lamQ⟩


end

end MrtTt2018
