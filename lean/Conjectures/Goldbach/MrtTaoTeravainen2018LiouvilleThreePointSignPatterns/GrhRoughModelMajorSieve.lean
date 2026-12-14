import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelMajorLambda

/-!
# Major-Arc Asymptotic for the Brun Upper Approximant of `lambdaQ`

Proves `major_arc_lambdaQ_err`: on major arcs `q ≤ Q`, `2 q D |β| ≤ 1/2`, the Brun upper
Type I approximant of `lambdaQ` has the exact same main term `(μ(q)/φ(q)) * ∑_{n=1}^N e(β n)`
as `vonMangoldt`, up to a Type I error and Chernoff divisor tail.
-/

namespace MrtTt2018

open Finset Real Complex
open scoped ArithmeticFunction.Moebius

noncomputable section

private lemma card_primeFactors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    (a * b).primeFactors.card = a.primeFactors.card + b.primeFactors.card := by
  rw [Nat.primeFactors_mul ha hb, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
  have hd : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h1) (Nat.dvd_of_mem_primeFactors h2)
  rw [hcop.gcd_eq_one] at hd
  exact (Nat.prime_of_mem_primeFactors h1).not_dvd_one hd

set_option maxHeartbeats 800000 in
/-- Major-arc asymptotic for the Brun upper approximant of `lambdaQ`, matching `(μ(q)/φ(q)) ∑ e(β n)`. -/
lemma major_arc_lambdaQ_err {N q : ℕ} {a : ℤ} (hN : 16 ≤ N)
    (hq : 1 ≤ q) (hqQ : q ≤ roughQ N) (hcop : Nat.Coprime a.natAbs q)
    (hωq : q.primeFactors.card ≤ brunK (roughQ N) (sieveD N))
    {α : ℝ} (hβ_small : 2 * (q : ℝ) * (sieveD N : ℝ) * |α - (a : ℝ) / (q : ℝ)| ≤ 1 / 2) :
    let Q := roughQ N
    let D := sieveD N
    let S := (Finset.Icc 1 Q).filter Nat.Prime
    let k := brunK Q D
    let β := α - (a : ℝ) / (q : ℝ)
    let M : ℝ := ((primorial Q : ℝ) / (Nat.totient (primorial Q) : ℝ))
    ‖(∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ))) -
      (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      M * ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) +
        (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) := by
  dsimp only
  set Q := roughQ N; set D := sieveD N; set S := (Finset.Icc 1 Q).filter Nat.Prime
  set P := ∏ p ∈ S, p; set k := brunK Q D; set β := α - (a : ℝ) / (q : ℝ)
  set M : ℝ := ((P : ℕ) : ℝ) / (Nat.totient P : ℝ)
  have hQ2 : 2 ≤ Q := roughQ_ge_two hN
  have hD1 : 1 ≤ D := sieveD_ge_one (by omega)
  have hSp : ∀ p ∈ S, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hSQ : ∀ p ∈ S, p.Prime ∧ p ≤ Q := fun _ hp => ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hMnn : 0 ≤ M := by positivity
  have hpow : Q ^ (2 * k) ≤ D := pow_two_mul_brunK_le hQ2 hD1
  let Dset := P.divisors.filter (fun d => d.primeFactors.card ≤ 2 * k)
  have hDset_le : ∀ d ∈ Dset, 1 ≤ d ∧ d ≤ D := fun d hd => by
    have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    exact ⟨Nat.pos_of_dvd_of_pos hdP (prod_primes_pos hSp),
      (dvd_prod_primes_le_pow hSQ hdP).trans ((Nat.pow_le_pow_right (by omega) (mem_filter.mp hd).2).trans hpow)⟩
  have hDset_card : (Dset.card : ℝ) ≤ (D : ℝ) := by
    have hsub : Dset ⊆ Finset.Icc 1 D := fun d hd => mem_Icc.mpr (hDset_le d hd)
    have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; exact_mod_cast (by omega : Dset.card ≤ D)
  have hswap :
      ∑ n ∈ Finset.Icc 1 N, ((sieveTypeI S (brunWtUpper S k) n : ℝ) : ℂ) * ee (α * (n : ℝ)) =
      (M : ℂ) * ∑ d ∈ Dset, ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)) := by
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
    have hd1 : 1 ≤ d := (hDset_le d hd).1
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
  rw [hswap, ← Finset.sum_filter_add_sum_filter_not Dset (fun d => q ∣ d)]
  have hnot_dvd :
      ‖(M : ℂ) * ∑ d ∈ Dset.filter (fun d => ¬ q ∣ d),
        ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))‖ ≤
      M * ((D : ℝ) * (q : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMnn]
    refine mul_le_mul_of_nonneg_left ?_ hMnn
    have hterm : ∀ d ∈ Dset.filter (fun d => ¬ q ∣ d),
        ‖((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))‖ ≤ (q : ℝ) := by
      intro d hd
      have hnd : ¬ q ∣ d := (mem_filter.mp hd).2
      have hdD : d ≤ D := (hDset_le d (mem_filter.mp hd).1).2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hmu1 : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        by_cases hsq : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
      set r := round ((d : ℝ) * α)
      have hsep : 1 / (2 * (q : ℝ)) ≤ |(d : ℝ) * α - (r : ℝ)| := by
        have hne : a * (d : ℤ) - r * (q : ℤ) ≠ 0 := by
          intro h0
          have hqd : (q : ℤ) ∣ a * (d : ℤ) := ⟨r, by linarith⟩
          have hcopZ : IsCoprime (q : ℤ) a := by
            rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm, Int.gcd, Int.natAbs_natCast]; exact hcop.gcd_eq_one
          exact hnd (Int.natCast_dvd_natCast.mp (hcopZ.dvd_of_dvd_mul_left hqd))
        have h1 : (1 : ℝ) ≤ |((a * (d : ℤ) - r * (q : ℤ) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have h2 : (1 : ℝ) / (q : ℝ) ≤ |(d : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ)| := by
          have heq : (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ) = ((a * (d : ℤ) - r * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) := by
            push_cast; field_simp [hqpos.ne']
          rw [heq, abs_div, abs_of_pos hqpos]; exact div_le_div_of_nonneg_right h1 hqpos.le
        have h3 : |(d : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
          rw [abs_mul, Nat.abs_cast, le_div_iff₀ (by positivity)]
          have hdR : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdD
          have hmul : (d : ℝ) * |β| * (2 * (q : ℝ)) ≤ (D : ℝ) * |β| * (2 * (q : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdR (abs_nonneg β)) (by positivity)
          linarith
        have h4 : |(d : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ)| ≤ |(d : ℝ) * α - (r : ℝ)| + |(d : ℝ) * β| := by
          have : (d : ℝ) * ((a : ℝ) / (q : ℝ)) - (r : ℝ) = ((d : ℝ) * α - (r : ℝ)) - (d : ℝ) * β := by dsimp only [β]; ring
          rw [this]; exact abs_sub _ _
        have h5 : (1 : ℝ) / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by field_simp
        linarith
      have hgeom := geom_sum_bound 1 (N / d) ((d : ℝ) * α)
      have hg_le : ‖∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))‖ ≤ (q : ℝ) := by
        have hmul : (q : ℝ)⁻¹ ≤ 2 * |(d : ℝ) * α - (r : ℝ)| := by
          have : 2 * (1 / (2 * (q : ℝ))) = (q : ℝ)⁻¹ := by field_simp
          linarith
        have hnn := norm_nonneg (∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)))
        have : ‖∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))‖ * (q : ℝ)⁻¹ ≤ 1 :=
          (mul_le_mul_of_nonneg_left hmul hnn).trans hgeom
        rwa [← div_eq_mul_inv, div_le_iff₀ hqpos, one_mul] at this
      rw [norm_mul]
      exact (mul_le_mul hmu1 hg_le (norm_nonneg _) (by norm_num)).trans (by rw [one_mul])
    have hc : ((Dset.filter (fun d => ¬ q ∣ d)).card : ℝ) ≤ (D : ℝ) :=
      (by exact_mod_cast Finset.card_filter_le Dset _ : _ ≤ (Dset.card : ℝ)).trans hDset_card
    calc _ ≤ ∑ d ∈ Dset.filter (fun d => ¬ q ∣ d), ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _d ∈ Dset.filter (fun d => ¬ q ∣ d), (q : ℝ) := Finset.sum_le_sum hterm
      _ = ((Dset.filter (fun d => ¬ q ∣ d)).card : ℝ) * (q : ℝ) := by simp
      _ ≤ (D : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg q)
  have hdvd_err :
      ‖(M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
          ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))) -
        (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
      M * ((D : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) +
        (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) := by
    by_cases hsq_q : Squarefree q
    · have hphase_eq : ∀ d ∈ Dset.filter (fun d => q ∣ d), ∀ m : ℕ,
          ee ((m : ℝ) * ((d : ℝ) * α)) = ee (β * (d : ℝ) * (m : ℝ)) := by
        intro d hd m; rcases (mem_filter.mp hd).2 with ⟨t, rfl⟩
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        have harg : (m : ℝ) * (((q * t : ℕ) : ℝ) * α) = β * ((q * t : ℕ) : ℝ) * (m : ℝ) + ((a * (t : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
          dsimp only [β]; push_cast; field_simp [hqR]; ring
        rw [harg, ee_add, ee_int, mul_one]
      have hstep_err :
          ‖(M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
              ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))) -
            (M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
              ((μ d : ℤ) : ℂ) * (((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))))‖ ≤
          M * ((D : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMnn]
        refine mul_le_mul_of_nonneg_left ?_ hMnn
        have hc : ((Dset.filter (fun d => q ∣ d)).card : ℝ) ≤ (D : ℝ) :=
          (by exact_mod_cast Finset.card_filter_le Dset _ : _ ≤ (Dset.card : ℝ)).trans hDset_card
        calc _ ≤ ∑ d ∈ Dset.filter (fun d => q ∣ d),
                ‖((μ d : ℤ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / d), ee (β * (d : ℝ) * (m : ℝ)) -
                  ((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ := by
              refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d hd => ?_))
              rw [Finset.sum_congr rfl fun m _ => hphase_eq d hd m, ← mul_sub]
          _ ≤ ∑ _d ∈ Dset.filter (fun d => q ∣ d), (2 * Real.pi * (N : ℝ) * |β| + 1) := by
              refine Finset.sum_le_sum fun d hd => ?_
              rw [norm_mul]
              have hmu1 : ‖((μ d : ℤ) : ℂ)‖ ≤ 1 := by
                rw [Complex.norm_intCast]
                by_cases hsq : Squarefree d
                · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
                · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
              exact (mul_le_mul hmu1 (norm_step_exp_sum_sub_le (hDset_le d (mem_filter.mp hd).1).1 β)
                (norm_nonneg _) (by norm_num)).trans (by rw [one_mul])
          _ = ((Dset.filter (fun d => q ∣ d)).card : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) := mul_le_mul_of_nonneg_right hc (by positivity)
      let S' := S.filter (fun p => ¬ p ∣ q)
      have hS'p : ∀ p ∈ S', p.Prime := fun p hp => hSp p (mem_filter.mp hp).1
      let P' := ∏ p ∈ S', p
      have hP_split : P = q * P' := by
        have hdisj : Disjoint q.primeFactors S' := Finset.disjoint_left.mpr fun p h1 h2 =>
          (mem_filter.mp h2).2 (Nat.dvd_of_mem_primeFactors h1)
        have hunion : S = q.primeFactors ∪ S' := by
          ext p; simp only [S', mem_union, mem_filter]
          constructor
          · intro hpS
            by_cases hpd : p ∣ q
            · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hSp p hpS, hpd, by omega⟩)
            · exact Or.inr ⟨hpS, hpd⟩
          · rintro (hpq | ⟨hpS, _⟩)
            · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpq).pos,
                (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpq)).trans hqQ⟩,
                Nat.prime_of_mem_primeFactors hpq⟩
            · exact hpS
        dsimp only [P, P']; rw [hunion, Finset.prod_union hdisj, Nat.prod_primeFactors_of_squarefree hsq_q]
      have hcop_qP' : Nat.Coprime q P' := by
        have h1 : q = ∏ p ∈ q.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq_q).symm
        rw [h1]; refine Nat.Coprime.prod_left fun p hp => ?_
        exact coprime_prod_primes hS'p (Nat.prime_of_mem_primeFactors hp)
          (fun hm => (mem_filter.mp hm).2 (Nat.dvd_of_mem_primeFactors hp))
      have hfull_coeff :
          M * (∑ d' ∈ P'.divisors, (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)) =
            (μ q : ℝ) / (Nat.totient q : ℝ) := by
        have hterm : ∀ d' ∈ P'.divisors, (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ) =
            ((μ q : ℝ) / (q : ℝ)) * ((μ d' : ℝ) / (d' : ℝ)) := by
          intro d' hd'
          have hcop_d' : Nat.Coprime q d' := hcop_qP'.coprime_dvd_right (Nat.mem_divisors.mp hd').1
          rw [ArithmeticFunction.isMultiplicative_moebius.2 hcop_d']
          push_cast; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_divisors_moebius_div hS'p]
        have hMsplit : M = ((q : ℝ) / (Nat.totient q : ℝ)) * (∏ p ∈ S', (1 - (p : ℝ)⁻¹)⁻¹) := by
          dsimp only [M]; rw [hP_split, Nat.totient_mul hcop_qP']
          have h2 := prod_primes_div_totient_eq hS'p
          push_cast; rw [mul_div_mul_comm]; congr 1
        rw [hMsplit]
        have hprod_cancel : (∏ p ∈ S', (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S', (1 - (p : ℝ)⁻¹)) = 1 := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun p hp => inv_mul_cancel₀ ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS'p p hp).two_le
          linarith [inv_anti₀ (show (0 : ℝ) < 2 by norm_num) hp2]
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        calc ((q : ℝ) / (Nat.totient q : ℝ)) * (∏ p ∈ S', (1 - (p : ℝ)⁻¹)⁻¹) *
              (((μ q : ℝ) / (q : ℝ)) * ∏ p ∈ S', (1 - (p : ℝ)⁻¹))
            = ((q : ℝ) / (Nat.totient q : ℝ)) * ((μ q : ℝ) / (q : ℝ)) *
              ((∏ p ∈ S', (1 - (p : ℝ)⁻¹)⁻¹) * (∏ p ∈ S', (1 - (p : ℝ)⁻¹))) := by ring
          _ = ((q : ℝ) / (Nat.totient q : ℝ)) * ((μ q : ℝ) / (q : ℝ)) * 1 := by rw [hprod_cancel]
          _ = (μ q : ℝ) / (Nat.totient q : ℝ) := by field_simp [hqR]
      have hbij_q :
          ∑ d ∈ Dset.filter (fun d => q ∣ d), (μ d : ℝ) / (d : ℝ) =
          ∑ d' ∈ P'.divisors.filter (fun d' => q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
            (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ) := by
        symm
        refine Finset.sum_bij (fun d' _ => q * d') ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (by omega) h) ?_ (fun _ _ => rfl)
        · intro d' hd'
          rcases mem_filter.mp hd' with ⟨hd'div, hcard⟩
          have hd'P' : d' ∣ P' := (Nat.mem_divisors.mp hd'div).1
          have hd'0 : d' ≠ 0 := (Nat.pos_of_dvd_of_pos hd'P' (prod_primes_pos hS'p)).ne'
          have hpf := card_primeFactors_mul_coprime (by omega : q ≠ 0) hd'0 (hcop_qP'.coprime_dvd_right hd'P')
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, prod_primes_ne_zero hSp⟩, by omega⟩, dvd_mul_right q d'⟩
          rw [hP_split]; exact mul_dvd_mul_left q hd'P'
        · intro d hd
          rcases mem_filter.mp hd with ⟨hdDset, d', rfl⟩
          rcases mem_filter.mp hdDset with ⟨hddiv, hcard⟩
          have hdP : q * d' ∣ q * P' := by rw [← hP_split]; exact (Nat.mem_divisors.mp hddiv).1
          have hd'P' : d' ∣ P' := (Nat.mul_dvd_mul_iff_left (by omega : 0 < q)).mp hdP
          have hd'0 : d' ≠ 0 := (Nat.pos_of_dvd_of_pos hd'P' (prod_primes_pos hS'p)).ne'
          have hpf := card_primeFactors_mul_coprime (by omega : q ≠ 0) hd'0 (hcop_qP'.coprime_dvd_right hd'P')
          exact ⟨d', mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd'P', prod_primes_ne_zero hS'p⟩, by omega⟩, rfl⟩
      have hcoeff_err :
          |M * (∑ d ∈ Dset.filter (fun d => q ∣ d), (μ d : ℝ) / (d : ℝ)) - (μ q : ℝ) / (Nat.totient q : ℝ)| ≤
            M * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) := by
        rw [← hfull_coeff, ← mul_sub, abs_mul, abs_of_nonneg hMnn, hbij_q]
        refine mul_le_mul_of_nonneg_left ?_ hMnn
        have hsub :
            (∑ d' ∈ P'.divisors.filter (fun d' => q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
              (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)) -
            (∑ d' ∈ P'.divisors, (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)) =
            -(∑ d' ∈ P'.divisors.filter (fun d' => ¬ q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
              (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)) := by
          have := Finset.sum_filter_add_sum_filter_not P'.divisors
            (fun d' => q.primeFactors.card + d'.primeFactors.card ≤ 2 * k)
            (fun d' => (μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ))
          linarith
        rw [hsub, abs_neg]
        have hterm_le : ∀ d' ∈ P'.divisors.filter (fun d' => ¬ q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
            |(μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)| ≤ (d' : ℝ)⁻¹ := by
          intro d' hd'
          have hmu1 : |(μ (q * d') : ℝ)| ≤ 1 := by
            by_cases hsq : Squarefree (q * d')
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
          rw [abs_div, Nat.abs_cast, Nat.cast_mul]
          have hd'pos : (0 : ℝ) < (d' : ℝ) := by
            exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd').1).1 (prod_primes_pos hS'p)
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          calc |(μ (q * d') : ℝ)| / ((q : ℝ) * (d' : ℝ)) ≤ 1 / ((q : ℝ) * (d' : ℝ)) :=
                div_le_div_of_nonneg_right hmu1 (by positivity)
            _ ≤ 1 / (d' : ℝ) := div_le_div_of_nonneg_left (by norm_num) hd'pos (by nlinarith)
            _ = (d' : ℝ)⁻¹ := one_div _
        have hsubk : P'.divisors.filter (fun d' => ¬ q.primeFactors.card + d'.primeFactors.card ≤ 2 * k) ⊆
            P'.divisors.filter (fun d' => k ≤ d'.primeFactors.card) := fun d' hd' =>
          mem_filter.mpr ⟨(mem_filter.mp hd').1, by have := (mem_filter.mp hd').2; omega⟩
        have hS'inv : ∑ p ∈ S', (p : ℝ)⁻¹ ≤ 6 + 3 * Real.log (Real.log (Q : ℝ)) :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans
            (sum_inv_prime_le Q hQ2)
        calc _ ≤ ∑ d' ∈ P'.divisors.filter (fun d' => ¬ q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
                |(μ (q * d') : ℝ) / ((q * d' : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d' ∈ P'.divisors.filter (fun d' => ¬ q.primeFactors.card + d'.primeFactors.card ≤ 2 * k),
                (d' : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
          _ ≤ ∑ d' ∈ P'.divisors.filter (fun d' => k ≤ d'.primeFactors.card), (d' : ℝ)⁻¹ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubk fun _ _ _ => by positivity
          _ ≤ Real.exp (Real.exp 1 * (∑ p ∈ S', (p : ℝ)⁻¹) - (k : ℝ)) := sum_divisors_omega_ge_le hS'p k
          _ ≤ Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hS'inv (Real.exp_pos 1).le])
      have hmain_err :
          ‖(M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
              ((μ d : ℤ) : ℂ) * (((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))) -
            (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))‖ ≤
          M * ((N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) := by
        have hrew :
            (M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
              ((μ d : ℤ) : ℂ) * (((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))) -
            (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
            (((M * (∑ d ∈ Dset.filter (fun d => q ∣ d), (μ d : ℝ) / (d : ℝ)) -
              (μ q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) := by
          have hcast_sum : (∑ d ∈ Dset.filter (fun d => q ∣ d), ((μ d : ℤ) : ℂ) * ((d : ℝ) : ℂ)⁻¹) =
              ((∑ d ∈ Dset.filter (fun d => q ∣ d), (μ d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by
            push_cast; exact Finset.sum_congr rfl fun d _ => by simp [div_eq_mul_inv]
          have hmul_in : ∑ d ∈ Dset.filter (fun d => q ∣ d),
              ((μ d : ℤ) : ℂ) * (((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
              (∑ d ∈ Dset.filter (fun d => q ∣ d), ((μ d : ℤ) : ℂ) * ((d : ℝ) : ℂ)⁻¹) *
                (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
          rw [hmul_in, hcast_sum]; push_cast; ring
        rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hsumN : ‖∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))‖ ≤ (N : ℝ) :=
          (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n _ => le_of_eq (norm_ee _)).trans (by simp)
        calc _ ≤ (M * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) * (N : ℝ) :=
              mul_le_mul hcoeff_err hsumN (norm_nonneg _) (by positivity)
          _ = M * ((N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) := by ring
      have htri := norm_sub_le_norm_sub_add_norm_sub
        ((M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
          ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))))
        ((M : ℂ) * (∑ d ∈ Dset.filter (fun d => q ∣ d),
          ((μ d : ℤ) : ℂ) * (((d : ℝ) : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))))
        ((((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))))
      linarith
    · have hempty : Dset.filter (fun d => q ∣ d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        have hdP : d ∣ P := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
        exact hsq_q ((prod_primes_squarefree hSp).squarefree_of_dvd ((mem_filter.mp hd).2.trans hdP))
      rw [hempty, Finset.sum_empty, mul_zero,
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq_q]
      simp only [Int.cast_zero, zero_div, zero_mul, sub_zero, norm_zero]
      positivity
  rw [mul_add]
  have hrew : ((M : ℂ) * ∑ d ∈ Dset.filter (fun d => q ∣ d),
        ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)) +
      (M : ℂ) * ∑ d ∈ Dset.filter (fun d => ¬ q ∣ d),
        ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α))) -
      (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ))) =
      ((M : ℂ) * ∑ d ∈ Dset.filter (fun d => q ∣ d),
          ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)) -
        (((μ q : ℤ) : ℂ) / ((Nat.totient q : ℝ) : ℂ)) * (∑ n ∈ Finset.Icc 1 N, ee (β * (n : ℝ)))) +
      (M : ℂ) * ∑ d ∈ Dset.filter (fun d => ¬ q ∣ d),
        ((μ d : ℤ) : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), ee ((m : ℝ) * ((d : ℝ) * α)) := by ring
  rw [hrew]
  change ‖_‖ ≤ M * ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) +
    (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ)))
  have hsum_alg : M * ((D : ℝ) * (2 * Real.pi * (N : ℝ) * |β| + 1) +
      (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) +
      M * ((D : ℝ) * (q : ℝ)) =
      M * ((D : ℝ) * ((q : ℝ) + 2 * Real.pi * (N : ℝ) * |β| + 1) +
      (N : ℝ) * Real.exp (Real.exp 1 * (6 + 3 * Real.log (Real.log (Q : ℝ))) - (k : ℝ))) := by ring
  calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ := by linarith

end

end MrtTt2018
