import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum
import Conjectures.Goldbach.MontgomeryVaughan1975MinorArcParsevalL2Bound
import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.WeightL2DivisorBound

open Finset BigOperators MeasureTheory

namespace AkenoGap

/-!
Prime exponential sum `S_theta`, Dirichlet kernels `V_S` / `V_F`, discrete Abel summation,
major-arc approximation via GRH (`GrhProgHyp`), minor-arc uniform bound via Helfgott/Vaughan,
singular integral bounds, and shifted Bessel/Parseval inequalities on `Ioc Δ (Δ + 1)`.
-/

noncomputable def S_theta (N : ℕ) (α : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 N, (thetaPrime q : ℂ) * ee ((q : ℝ) * α)

noncomputable def V_S (N : ℕ) (β : ℝ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 N, ee ((q : ℝ) * β)

noncomputable def V_F (M : ℕ) (β : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc M (2 * M), ee ((m : ℝ) * β)

lemma S_theta_continuous (N : ℕ) : Continuous (S_theta N) := by
  unfold S_theta
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (ee_continuous.comp (continuous_const.mul continuous_id))

lemma V_S_continuous (N : ℕ) : Continuous (V_S N) := by
  unfold V_S
  exact continuous_finsetSum _ fun _ _ => ee_continuous.comp (continuous_const.mul continuous_id)

lemma V_F_continuous (M : ℕ) : Continuous (V_F M) := by
  unfold V_F
  exact continuous_finsetSum _ fun _ _ => ee_continuous.comp (continuous_const.mul continuous_id)

/-! ### Elementary phase bounds, discrete Abel summation, and Dirichlet kernel bounds -/

lemma norm_ee_sub_one_eq (β : ℝ) :
    ‖ee β - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
  have h1 : ee β - 1 = ee (β / 2) * (ee (β / 2) - ee (-(β / 2))) := by
    rw [mul_sub, ← ee_add, ← ee_add, show β / 2 + β / 2 = β by ring,
        show β / 2 + -(β / 2) = 0 by ring, ee_zero]
  have h2 : ee (β / 2) - ee (-(β / 2)) = (2 * Real.sin (Real.pi * β) : ℝ) * Complex.I := by
    unfold ee
    have ha : (((2 * Real.pi * (β / 2) : ℝ) : ℂ) * Complex.I) = ((Real.pi * β : ℝ) : ℂ) * Complex.I := by
      congr 1; push_cast; ring
    have hb : (((2 * Real.pi * (-(β / 2)) : ℝ) : ℂ) * Complex.I) = -(((Real.pi * β : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [ha, hb, Complex.exp_mul_I, Complex.exp_neg, Complex.exp_mul_I]
    set z : ℂ := ((Real.pi * β : ℝ) : ℂ)
    have hinv : (Complex.cos z + Complex.sin z * Complex.I)⁻¹ =
        Complex.cos z - Complex.sin z * Complex.I := by
      have hsq : (Complex.cos z + Complex.sin z * Complex.I) *
          (Complex.cos z - Complex.sin z * Complex.I) = 1 := by
        calc _ = Complex.cos z ^ 2 + Complex.sin z ^ 2 := by
                ring_nf; rw [Complex.I_sq]; ring
          _ = 1 := Complex.cos_sq_add_sin_sq z
      exact inv_eq_of_mul_eq_one_right hsq
    rw [hinv]
    have hsin : Complex.sin z = (Real.sin (Real.pi * β) : ℂ) := (Complex.ofReal_sin (Real.pi * β)).symm
    rw [hsin]; push_cast; ring
  rw [h1, norm_mul, norm_ee, one_mul, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

lemma norm_ee_sub_one_le (β : ℝ) : ‖ee β - 1‖ ≤ 2 * Real.pi * |β| := by
  rw [norm_ee_sub_one_eq]
  have h := Real.abs_sin_le_abs (x := Real.pi * β)
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

lemma norm_ee_sub_one_ge {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖ee β - 1‖ := by
  rw [norm_ee_sub_one_eq]
  have h0 : 0 ≤ Real.pi * |β| := mul_nonneg Real.pi_pos.le (abs_nonneg β)
  have h1 : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin h0 h1
  have hsin : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
    by_cases h : 0 ≤ β
    · have hβ_le : β ≤ 1 / 2 := by rwa [abs_of_nonneg h] at hβ
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]))]
    · push Not at h
      have hneg_le : -β ≤ 1 / 2 := by rwa [abs_of_neg h] at hβ
      rw [abs_of_neg h]
      have harg : Real.pi * β = -(Real.pi * (-β)) := by ring
      rw [harg, Real.sin_neg, abs_neg]
      have hpos : 0 ≤ Real.pi * (-β) := by nlinarith [Real.pi_pos]
      have hle : Real.pi * (-β) ≤ Real.pi := by nlinarith [Real.pi_pos]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hpos hle)]
  rw [hsin]
  have hcan : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp [Real.pi_ne_zero]
  linarith

lemma norm_sum_ee_Icc_le (a b : ℕ) {β : ℝ} (hβ0 : β ≠ 0) (hβhalf : |β| ≤ 1 / 2) :
    ‖∑ k ∈ Finset.Icc a b, ee ((k : ℝ) * β)‖ ≤ 1 / (2 * |β|) := by
  by_cases hab : a ≤ b
  · have htel : (ee β - 1) * (∑ k ∈ Finset.Icc a b, ee ((k : ℝ) * β)) =
        ee (((b + 1 : ℕ) : ℝ) * β) - ee ((a : ℝ) * β) := by
      rw [Finset.mul_sum]
      have hpt : ∀ k : ℕ, (ee β - 1) * ee ((k : ℝ) * β) =
          ee (((k + 1 : ℕ) : ℝ) * β) - ee ((k : ℝ) * β) := fun k => by
        rw [sub_mul, one_mul, ← ee_add]
        congr 2; push_cast; ring
      rw [Finset.sum_congr rfl fun k _ => hpt k]
      -- Induction on b >= a
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hset : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        have hnm : m + 1 ∉ Finset.Icc a m := by simp
        rw [hset, Finset.sum_insert hnm, ih]; ring
    have hnorm_lhs : ‖ee β - 1‖ * ‖∑ k ∈ Finset.Icc a b, ee ((k : ℝ) * β)‖ ≤ 2 := by
      rw [← norm_mul, htel]
      exact (norm_sub_le _ _).trans (by rw [norm_ee, norm_ee]; norm_num)
    have hge := norm_ee_sub_one_ge hβhalf
    have hpos : 0 < |β| := abs_pos.mpr hβ0
    have hmul : (4 * |β|) * ‖∑ k ∈ Finset.Icc a b, ee ((k : ℝ) * β)‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hge (norm_nonneg _)).trans hnorm_lhs
    rw [le_div_iff₀ (by positivity)]
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma norm_V_S_le_card (N : ℕ) (β : ℝ) : ‖V_S N β‖ ≤ (N : ℝ) := by
  unfold V_S
  calc ‖∑ q ∈ Finset.Icc 1 N, ee ((q : ℝ) * β)‖
      ≤ ∑ q ∈ Finset.Icc 1 N, ‖ee ((q : ℝ) * β)‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp [norm_ee]

lemma norm_V_F_le_card (M : ℕ) (β : ℝ) : ‖V_F M β‖ ≤ (M : ℝ) + 1 := by
  unfold V_F
  calc ‖∑ m ∈ Finset.Icc M (2 * M), ee ((m : ℝ) * β)‖
      ≤ ∑ m ∈ Finset.Icc M (2 * M), ‖ee ((m : ℝ) * β)‖ := norm_sum_le _ _
    _ = ((Finset.Icc M (2 * M)).card : ℝ) := by simp [norm_ee]
    _ = (M : ℝ) + 1 := by
        rw [Nat.card_Icc]
        have hsub : 2 * M + 1 - M = M + 1 := by omega
        rw [hsub]; push_cast; ring

/-- Discrete Abel summation on `Icc a b`. -/
lemma abel_sum_Icc (a b : ℕ) (hab : a ≤ b) (c : ℕ → ℂ) (β : ℝ) :
    (∑ k ∈ Finset.Icc a b, c k * ee ((k : ℝ) * β)) =
      (∑ k ∈ Finset.Icc a b, c k) * ee ((b : ℝ) * β) +
      ∑ t ∈ Finset.Ico a b, (∑ k ∈ Finset.Icc a t, c k) * (ee ((t : ℝ) * β) - ee (((t + 1 : ℕ) : ℝ) * β)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnm1 : m + 1 ∉ Finset.Icc a m := by simp
    have hnm2 : m ∉ Finset.Ico a m := by simp
    rw [hIcc, Finset.sum_insert hnm1, ih, hIco, Finset.sum_insert hnm2, Finset.sum_insert hnm1]
    ring

/-- Uniform Abel summation bound: if all initial sums on `Icc a t` have norm `≤ E`, then
`‖∑_{k ∈ Icc a b} c(k) e(k β)‖ ≤ (1 + 2π (b - a) |β|) * E`. -/
lemma norm_sum_mul_ee_le {a b : ℕ} (hab : a ≤ b) {c : ℕ → ℂ} {β E : ℝ} (hE : 0 ≤ E)
    (hpref : ∀ t ∈ Finset.Icc a b, ‖∑ k ∈ Finset.Icc a t, c k‖ ≤ E) :
    ‖∑ k ∈ Finset.Icc a b, c k * ee ((k : ℝ) * β)‖ ≤
      (1 + 2 * Real.pi * ((b - a : ℕ) : ℝ) * |β|) * E := by
  rw [abel_sum_Icc a b hab c β]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(∑ k ∈ Finset.Icc a b, c k) * ee ((b : ℝ) * β)‖ ≤ E := by
    rw [norm_mul, norm_ee, mul_one]
    exact hpref b (mem_Icc.mpr ⟨hab, le_rfl⟩)
  have h2 : ‖∑ t ∈ Finset.Ico a b, (∑ k ∈ Finset.Icc a t, c k) * (ee ((t : ℝ) * β) - ee (((t + 1 : ℕ) : ℝ) * β))‖ ≤
      2 * Real.pi * ((b - a : ℕ) : ℝ) * |β| * E := by
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ t ∈ Finset.Ico a b,
        ‖(∑ k ∈ Finset.Icc a t, c k) * (ee ((t : ℝ) * β) - ee (((t + 1 : ℕ) : ℝ) * β))‖ ≤
          E * (2 * Real.pi * |β|) := by
      intro t ht
      have htI := mem_Ico.mp ht
      rw [norm_mul]
      have hdiff : ee ((t : ℝ) * β) - ee (((t + 1 : ℕ) : ℝ) * β) = -(ee ((t : ℝ) * β) * (ee β - 1)) := by
        rw [mul_sub, mul_one, ← ee_add]; congr 1; congr 1; congr 1; push_cast; ring
      have hnd : ‖ee ((t : ℝ) * β) - ee (((t + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
        rw [hdiff, norm_neg, norm_mul, norm_ee, one_mul]
        exact norm_ee_sub_one_le β
      exact mul_le_mul (hpref t (mem_Icc.mpr ⟨htI.1, htI.2.le⟩)) hnd (norm_nonneg _) hE
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
  linarith

/-! ### General Ramanujan sum at coprime numerator `c_r(a) = μ(r)` -/

private lemma sumPrimitive_eq_moebius (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k; simp
    have : NeZero k := ⟨hk⟩
    have hk' := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / k)
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ Polynomial.nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (Polynomial.mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros; rfl
    rw [← hall]
    by_cases h : k = 1
    · subst k; simp
    · rw [hz.geom_sum_eq_zero (by omega)]; simp [h]
  have hμ : F = (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
    calc F = (F * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) := by
            rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
      _ = _ := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

lemma ramanujan_sum_coprime_range (r a : ℕ) (hr : 1 ≤ r) (ha : Nat.Coprime a r) :
    (∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r), ee (((c : ℝ) * (a : ℝ)) / (r : ℝ))) =
      ((ArithmeticFunction.moebius r : ℝ) : ℂ) := by
  classical
  have : NeZero r := ⟨by omega⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((a : ℂ) / (r : ℂ))
  have hz : IsPrimitiveRoot (Complex.exp θ) r :=
    Complex.isPrimitiveRoot_exp_of_coprime a r (by omega) ha
  have hcast : ((ArithmeticFunction.moebius r : ℝ) : ℂ) = (ArithmeticFunction.moebius r : ℂ) := by simp
  rw [hcast, ← sumPrimitive_eq_moebius r]
  refine Finset.sum_bij (fun i _ => Complex.exp θ ^ i) ?_ ?_ ?_ ?_
  · intro i hi
    exact (mem_primitiveRoots hr).mpr (hz.pow_of_coprime i (mem_filter.mp hi).2)
  · intro i hi j hj
    exact hz.pow_inj (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
  · intro x hx
    obtain ⟨i, hi, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hr).mp hx)
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hc⟩, he⟩
  · intro i _
    rw [← Complex.exp_nat_mul]
    unfold ee θ
    congr 1; push_cast; ring

/-! ### Major-arc approximation for `S_theta` via `GrhProgHyp` -/

/-- Non-coprime prime-power sum bound: `∑_{k ≤ t, ¬ Coprime k r} Λ(k) ≤ 2 * r * (log (2 t))^2`. -/
private lemma sum_vonMangoldt_not_coprime_le {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (∑ k ∈ (Finset.Icc 1 t).filter (fun k => ¬ Nat.Coprime k r), ArithmeticFunction.vonMangoldt k) ≤
      2 * (r : ℝ) * (Real.log (2 * (t : ℝ))) ^ 2 := by
  have hpt : ∀ k ∈ (Finset.Icc 1 t).filter (fun k => ¬ Nat.Coprime k r),
      ArithmeticFunction.vonMangoldt k ≤
        ∑ p ∈ r.primeFactors, if p ∣ k ∧ IsPrimePow k then ArithmeticFunction.vonMangoldt k else 0 := by
    intro k hk
    by_cases hpp : IsPrimePow k
    · have hnc := (mem_filter.mp hk).2
      have hg_ne1 : Nat.gcd k r ≠ 1 := fun h => hnc (Nat.coprime_iff_gcd_eq_one.mpr h)
      set p := (Nat.gcd k r).minFac
      have hp : p.Prime := Nat.minFac_prime hg_ne1
      have hpg : p ∣ Nat.gcd k r := Nat.minFac_dvd _
      have hp_mem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩
      have hle := Finset.single_le_sum
        (f := fun q => if q ∣ k ∧ IsPrimePow k then ArithmeticFunction.vonMangoldt k else 0)
        (fun _ _ => by split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl) hp_mem
      simpa [hpg.trans (Nat.gcd_dvd_left _ _), hpp] using hle
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | exact le_rfl
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  have hlog2t_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (t : ℝ)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h2 : (2 : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (show 2 ≤ 2 * t by omega)
    have h3 := Real.log_le_log (by norm_num) h2
    linarith
  have hper_p : ∀ p ∈ r.primeFactors,
      (∑ k ∈ (Finset.Icc 1 t).filter (fun k => ¬ Nat.Coprime k r),
        if p ∣ k ∧ IsPrimePow k then ArithmeticFunction.vonMangoldt k else 0) ≤
        2 * (Real.log (2 * (t : ℝ))) ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [← Finset.sum_filter]
    set S := ((Finset.Icc 1 t).filter (fun k => ¬ Nat.Coprime k r)).filter (fun k => p ∣ k ∧ IsPrimePow k)
    have hS_sub : S ⊆ (Finset.Icc 1 (Nat.log 2 t + 1)).image (fun e => p ^ e) := by
      intro k hk
      have hk1 := mem_filter.mp hk
      have hkI := mem_Icc.mp (mem_filter.mp hk1.1).1
      obtain ⟨q, e, hqp, he, rfl⟩ := hk1.2.2
      have hq_nat : q.Prime := Nat.prime_iff.mpr hqp
      have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpp hq_nat).mp (hpp.dvd_of_dvd_pow hk1.2.1)
      subst hpq
      have h2e : 2 ^ e ≤ t := (Nat.pow_le_pow_left hpp.two_le e).trans hkI.2
      have he_le : e ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by omega) h2e
      exact mem_image.mpr ⟨e, mem_Icc.mpr ⟨he, by omega⟩, rfl⟩
    have hcard : S.card ≤ Nat.log 2 t + 1 :=
      (Finset.card_le_card hS_sub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega))
    have hsum_le : (∑ k ∈ S, ArithmeticFunction.vonMangoldt k) ≤ (S.card : ℝ) * Real.log (2 * (t : ℝ)) := by
      calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
          ≤ ∑ _k ∈ S, Real.log (2 * (t : ℝ)) := by
            refine Finset.sum_le_sum fun k hk => ArithmeticFunction.vonMangoldt_le_log.trans ?_
            have hkI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1
            exact Real.log_le_log (by exact_mod_cast hkI.1) (by exact_mod_cast (show k ≤ 2 * t by omega))
        _ = (S.card : ℝ) * Real.log (2 * (t : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlog2_le : ((Nat.log 2 t + 1 : ℕ) : ℝ) ≤ 2 * Real.log (2 * (t : ℝ)) := by
      have h2pow : (2 : ℝ) ^ (Nat.log 2 t) ≤ (t : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 : (Nat.log 2 t : ℝ) * Real.log 2 ≤ Real.log (t : ℝ) := by
        have := Real.log_le_log (by positivity) h2pow
        rwa [Real.log_pow] at this
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hlogt : Real.log (t : ℝ) + Real.log 2 = Real.log (2 * (t : ℝ)) := by
        rw [Real.log_mul (by norm_num) (by exact_mod_cast (show t ≠ 0 by omega))]; ring
      push_cast; nlinarith
    have hcardR : (S.card : ℝ) ≤ 2 * Real.log (2 * (t : ℝ)) :=
      (by exact_mod_cast hcard : (S.card : ℝ) ≤ ((Nat.log 2 t + 1 : ℕ) : ℝ)).trans hlog2_le
    refine hsum_le.trans ?_
    have hm := mul_le_mul_of_nonneg_right hcardR (by linarith : 0 ≤ Real.log (2 * (t : ℝ)))
    linarith [show 2 * Real.log (2 * (t : ℝ)) * Real.log (2 * (t : ℝ)) = 2 * (Real.log (2 * (t : ℝ))) ^ 2 by ring]
  have hpf_le : r.primeFactors.card ≤ r := by
    have hsub : r.primeFactors ⊆ Finset.Icc 1 r := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  refine (Finset.sum_le_sum hper_p).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hleR : (r.primeFactors.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpf_le
  nlinarith [sq_nonneg (Real.log (2 * (t : ℝ)))]

set_option maxHeartbeats 600000 in
/-- Major-arc approximation for `S_theta N (a/r + β)` under `GrhProgHyp`. -/
lemma S_theta_major_approx {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {N r a : ℕ} (hN : 4 ≤ N) (hr : 1 ≤ r) (ha : Nat.Coprime a r) (β : ℝ) :
    ‖S_theta N ((a : ℝ) / (r : ℝ) + β) -
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * V_S N β‖ ≤
      (1 + 2 * Real.pi * (N : ℝ) * |β|) *
        ((C_grh + 12) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2) := by
  let c : ℕ → ℂ := fun q =>
    (thetaPrime q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)) -
      (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ)
  have hdiff_eq : S_theta N ((a : ℝ) / (r : ℝ) + β) -
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * V_S N β =
      ∑ q ∈ Finset.Icc 1 N, c q * ee ((q : ℝ) * β) := by
    unfold S_theta V_S
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [c]
    rw [sub_mul, mul_assoc, ← ee_add]
    congr 2; congr 1; ring
  rw [hdiff_eq]
  set E : ℝ := (C_grh + 12) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (r : ℝ) * (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ 2 * (r : ℝ) * (N : ℝ) := by
      have h8 : (8 : ℝ) ≤ 2 * (r : ℝ) * (N : ℝ) := by
        have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        nlinarith
      linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg N)]
    exact_mod_cast hN
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  have hpref : ∀ t ∈ Finset.Icc 1 N, ‖∑ q ∈ Finset.Icc 1 t, c q‖ ≤ E := by
    intro t ht
    have htI := mem_Icc.mp ht
    have ht_leN : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htI.2
    have hlog2t_le : Real.log (2 * (t : ℝ)) ≤ Real.log (2 * (r : ℝ) * (N : ℝ)) := by
      refine Real.log_le_log (by exact_mod_cast (show 0 < 2 * t by omega)) ?_
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    have hsum_c : (∑ q ∈ Finset.Icc 1 t, c q) =
        (∑ q ∈ Finset.Icc 1 t, (thetaPrime q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
          (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ) := by
      dsimp only [c]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [hsum_c]
    by_cases ht1 : t = 1
    · subst ht1
      have hth1 : thetaPrime 1 = 0 := by simp [thetaPrime, Nat.not_prime_one]
      simp only [Finset.Icc_self, Finset.sum_singleton, hth1, Complex.ofReal_zero, zero_mul, zero_sub,
        norm_neg, Nat.cast_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
      have hmu : |(ArithmeticFunction.moebius r : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r)
      have hphi1 : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr
      have h1 : |(ArithmeticFunction.moebius r : ℝ)| / |(r.totient : ℝ)| ≤ 1 := by
        rw [abs_of_pos (by linarith : (0 : ℝ) < (r.totient : ℝ)), div_le_one (by linarith)]
        linarith
      have hE_ge1 : 1 ≤ E := by
        dsimp only [E]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hL2 : 1 ≤ (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := one_le_pow₀ hlog_ge1
        have hp1 : (1 : ℝ) ≤ (C_grh + 12) * (r : ℝ) := by nlinarith
        have hp2 : (1 : ℝ) ≤ (C_grh + 12) * (r : ℝ) * Real.sqrt (N : ℝ) := by nlinarith
        nlinarith
      exact h1.trans hE_ge1
    · have ht2 : 2 ≤ t := by omega
      -- Step 1: Compare `thetaPrime` with `vonMangoldt`
      have hdiff_psi : ‖(∑ q ∈ Finset.Icc 1 t, (thetaPrime q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
            (∑ q ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)))‖ ≤
          6 * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hpt : ∀ q ∈ Finset.Icc 1 t,
            ‖(thetaPrime q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)) -
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))‖ =
            ArithmeticFunction.vonMangoldt q - thetaPrime q := by
          intro q _
          rw [← sub_mul, norm_mul, norm_ee, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have hle : thetaPrime q ≤ ArithmeticFunction.vonMangoldt q := by
            unfold thetaPrime; split_ifs with hp
            · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
            · exact ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
        have hth_eq : (∑ q ∈ Finset.Icc 1 t, thetaPrime q) =
            ∑ p ∈ (Finset.Icc 1 t).filter Nat.Prime, Real.log (p : ℝ) := by
          unfold thetaPrime; rw [Finset.sum_filter]
        rw [hth_eq]
        have hexp := (Conjectures.Goldbach.ExplicitPsiSubTheta (t : ℝ) (by exact_mod_cast ht2)).2
        dsimp only at hexp
        rw [Nat.floor_natCast] at hexp
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
        have ht13 : (t : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (t : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ t by omega)) (by norm_num)
        have hlogt_le : Real.log (t : ℝ) ≤ Real.log (2 * (r : ℝ) * (N : ℝ)) :=
          (Real.log_le_log ht_pos (by linarith)).trans hlog2t_le
        have hsq_le : Real.sqrt (t : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt ht_leN
        have hL2 : Real.log (2 * (r : ℝ) * (N : ℝ)) ≤ (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by nlinarith
        have hL1 : 1 ≤ (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := one_le_pow₀ hlog_ge1
        have h1 : Real.log 4 * Real.sqrt (t : ℝ) ≤ 4 * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
          have : Real.log 4 * Real.sqrt (t : ℝ) ≤ 4 * Real.sqrt (N : ℝ) :=
            mul_le_mul hlog4 hsq_le (Real.sqrt_nonneg _) (by norm_num)
          nlinarith [Real.sqrt_nonneg (N : ℝ)]
        have h2 : 2 * (t : ℝ) ^ (1 / 3 : ℝ) * Real.log (t : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
          have hm1 : (t : ℝ) ^ (1 / 3 : ℝ) * Real.log (t : ℝ) ≤ Real.sqrt (N : ℝ) * Real.log (2 * (r : ℝ) * (N : ℝ)) :=
            mul_le_mul (ht13.trans hsq_le) hlogt_le (Real.log_natCast_nonneg t) (Real.sqrt_nonneg _)
          nlinarith [Real.sqrt_nonneg (N : ℝ)]
        linarith
      -- Step 2: Evaluate `∑_{q ∈ Icc 1 t} Λ(q) ee(q a / r)` via `GrhProgHyp`
      have hmain_L : ‖(∑ q ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
            (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ)‖ ≤
          (C_grh + 4) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
        -- Split into coprime and non-coprime to `r`
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t) (fun q => Nat.Coprime q r)
          (fun q => (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)))
        rw [← hsplit]
        have hnc_bd : ‖∑ q ∈ (Finset.Icc 1 t).filter (fun q => ¬ Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))‖ ≤
            2 * (r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
          refine (norm_sum_le _ _).trans ?_
          have hpt : ∀ q ∈ (Finset.Icc 1 t).filter (fun q => ¬ Nat.Coprime q r),
              ‖(ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))‖ =
              ArithmeticFunction.vonMangoldt q := fun q _ => by
            rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          rw [Finset.sum_congr rfl hpt]
          refine (sum_vonMangoldt_not_coprime_le hr htI.1).trans ?_
          have hsq := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * t by omega))) hlog2t_le 2
          exact mul_le_mul_of_nonneg_left hsq (by positivity)
        -- Group coprime sum by `c = q % r ∈ (range r).filter (·.Coprime r)`
        have hcop_eq : (∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) =
            ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
              ((∑ q ∈ (Finset.range (t + 1)).filter (fun k => k % r = c % r), ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
                ee (((c : ℝ) * (a : ℝ)) / (r : ℝ)) := by
          have hfib : (∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q r),
                (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) =
              ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
                ∑ q ∈ ((Finset.Icc 1 t).filter (fun q => Nat.Coprime q r)).filter (fun q => q % r = c),
                  (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)) := by
            symm
            refine Finset.sum_fiberwise_of_maps_to (fun q hq => ?_) _
            have hqc : Nat.Coprime q r := (mem_filter.mp hq).2
            refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt q hr), ?_⟩
            rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq q r).gcd_eq]
            exact hqc.gcd_eq_one
          rw [hfib]
          refine Finset.sum_congr rfl fun c hc => ?_
          have hc_lt : c < r := mem_range.mp (mem_filter.mp hc).1
          have hc_cop : Nat.Coprime c r := (mem_filter.mp hc).2
          have hphase : ∀ q ∈ ((Finset.Icc 1 t).filter (fun q => Nat.Coprime q r)).filter (fun q => q % r = c),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)) =
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((c : ℝ) * (a : ℝ)) / (r : ℝ)) := by
            intro q hq
            have hqr : q % r = c := (mem_filter.mp hq).2
            congr 1
            have hq_eq : q = r * (q / r) + c := by
              have := Nat.div_add_mod q r; omega
            have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            have harg : ((q : ℝ) * (a : ℝ)) / (r : ℝ) =
                ((c : ℝ) * (a : ℝ)) / (r : ℝ) + (((q / r) * a : ℕ) : ℝ) := by
              conv_lhs => rw [hq_eq]
              push_cast; field_simp [hr0]; ring
            rw [harg]
            exact ee_add_int _ (((q / r) * a : ℕ) : ℤ)
          rw [Finset.sum_congr rfl hphase, ← Finset.sum_mul, Complex.ofReal_sum]
          congr 1
          have hsub : ((Finset.Icc 1 t).filter (fun q => Nat.Coprime q r)).filter (fun q => q % r = c) ⊆
              (Finset.range (t + 1)).filter (fun k => k % r = c % r) := by
            intro q hq
            have hq1 := mem_filter.mp hq
            have hqI := mem_Icc.mp (mem_filter.mp hq1.1).1
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [hq1.2, Nat.mod_eq_of_lt hc_lt]⟩
          refine Finset.sum_subset hsub fun q hq hnq => ?_
          have hq_r := mem_filter.mp hq
          have hq_mod : q % r = c := by have h := hq_r.2; rwa [Nat.mod_eq_of_lt hc_lt] at h
          have hq_cop : Nat.Coprime q r := by
            rw [Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq q r).symm.gcd_eq, hq_mod]
            exact hc_cop.gcd_eq_one
          have hq0 : q = 0 := by
            by_contra hne
            have hlt : q < t + 1 := mem_range.mp hq_r.1
            exact hnq (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hq_cop⟩, hq_mod⟩)
          simp [hq0]
        have hmain_eq : (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ) =
            ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
              Complex.ofReal ((t : ℝ) / (r.totient : ℝ)) * ee (((c : ℝ) * (a : ℝ)) / (r : ℝ)) := by
          rw [← Finset.mul_sum, ramanujan_sum_coprime_range r a hr ha]
          push_cast; ring
        have hcop_diff : ‖(∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
            (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ)‖ ≤
            C_grh * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
          rw [hcop_eq, hmain_eq, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hper_c : ∀ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
              ‖((∑ q ∈ (Finset.range (t + 1)).filter (fun k => k % r = c % r), ArithmeticFunction.vonMangoldt q : ℝ) : ℂ) *
                  ee (((c : ℝ) * (a : ℝ)) / (r : ℝ)) -
                Complex.ofReal ((t : ℝ) / (r.totient : ℝ)) * ee (((c : ℝ) * (a : ℝ)) / (r : ℝ))‖ ≤
                C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
            intro c hc
            rw [← sub_mul, norm_mul, norm_ee, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have h1 := hgrh r c t hr (mem_filter.mp hc).2 ht2
            have hsq : Real.sqrt (t : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt ht_leN
            have hlg : Real.log (2 * (r : ℝ) * (t : ℝ)) ≤ Real.log (2 * (r : ℝ) * (N : ℝ)) :=
              Real.log_le_log (by positivity) (by nlinarith)
            have hlg_nn : 0 ≤ Real.log (2 * (r : ℝ) * (t : ℝ)) := by
              refine Real.log_nonneg ?_
              have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
              have ht1' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htI.1
              nlinarith
            have hlg2 := pow_le_pow_left₀ hlg_nn hlg 2
            exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_grh.le) hlg2 (sq_nonneg _) (by positivity))
          refine (Finset.sum_le_sum hper_c).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.range r).filter (fun c => Nat.Coprime c r)).card : ℝ) ≤ (r : ℝ) := by
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
          have hnn : 0 ≤ C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by positivity
          have hm := mul_le_mul_of_nonneg_right hcard hnn
          linarith [show (r : ℝ) * (C_grh * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2) =
            C_grh * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 by ring]
        have hre : ((∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) +
            ∑ q ∈ (Finset.Icc 1 t).filter (fun q => ¬ Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
            (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ) =
            ((∑ q ∈ (Finset.Icc 1 t).filter (fun q => Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ))) -
            (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ)) +
            ∑ q ∈ (Finset.Icc 1 t).filter (fun q => ¬ Nat.Coprime q r),
              (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)) := by ring
        rw [hre]
        have htri2 := (norm_add_le _ _).trans (add_le_add hcop_diff hnc_bd)
        have hnn2 : 0 ≤ (r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by positivity
        have h2le : 2 * (r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 ≤
            4 * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
          have hm := mul_le_mul_of_nonneg_right hsqrt_ge2 hnn2
          linarith [show 2 * ((r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2) =
              2 * (r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 by ring,
            show Real.sqrt (N : ℝ) * ((r : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2) =
              (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 by ring]
        have hsum_eq : C_grh * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 +
            4 * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 =
            (C_grh + 4) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by ring
        linarith
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (∑ q ∈ Finset.Icc 1 t, (thetaPrime q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)))
        (∑ q ∈ Finset.Icc 1 t, (ArithmeticFunction.vonMangoldt q : ℂ) * ee (((q : ℝ) * (a : ℝ)) / (r : ℝ)))
        ((((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * (t : ℂ))
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hnn : 0 ≤ Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by positivity
      have h6r : 6 * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 ≤
          8 * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_right hr1 hnn
        linarith [show (r : ℝ) * (Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2) =
            (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 by ring]
      dsimp only [E]
      have hsum_eq : 8 * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 +
          (C_grh + 4) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 =
          (C_grh + 12) * (r : ℝ) * Real.sqrt (N : ℝ) * (Real.log (2 * (r : ℝ) * (N : ℝ))) ^ 2 := by ring
      linarith
  have hba : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
  have hab := norm_sum_mul_ee_le (a := 1) (b := N) (by omega) (β := β) hE_nn hpref
  refine hab.trans (mul_le_mul_of_nonneg_right ?_ hE_nn)
  have hpi_nn : 0 ≤ 2 * Real.pi * |β| := by positivity
  nlinarith [hba, hpi_nn]

/-! ### Minor-arc uniform bound for `S_theta` via `Helfgott2013MinorArcPrimeExponentialSum` -/

/-- Major arc centered at `a / r` with half-width `Q / (r * N)`. -/
noncomputable def majorArc (N Q r a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (r : ℝ) - (Q : ℝ) / ((r : ℝ) * (N : ℝ)))
          ((a : ℝ) / (r : ℝ) + (Q : ℝ) / ((r : ℝ) * (N : ℝ)))

lemma mem_majorArc_iff {N Q r a : ℕ} {α : ℝ} :
    α ∈ majorArc N Q r a ↔ |α - (a : ℝ) / (r : ℝ)| ≤ (Q : ℝ) / ((r : ℝ) * (N : ℝ)) := by
  unfold majorArc
  rw [Set.mem_Icc, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Any point in `Ioc (Q/N) (1 + Q/N)` outside all major arcs `majorArc N Q r a` (`1 ≤ r ≤ Q`,
`1 ≤ a ≤ r`, `(a,r)=1`) satisfies the minor-arc hypothesis of `MVMinor.approx`. -/
lemma minor_hyp_of_not_major {N Q : ℕ} {α : ℝ} (hQ : 1 ≤ Q) (hQN : 2 * Q * Q < N)
    (hα : α ∈ Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)))
    (hnot : ∀ r ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
      α ∉ majorArc N Q r a) :
    ∀ (q : ℕ) (a : ℤ), 1 ≤ q → q ≤ Q → a.natAbs.Coprime q →
      (Q : ℝ) / ((q : ℝ) * (N : ℝ)) < |α - (a : ℝ) / (q : ℝ)| := by
  intro q a hq1 hqQ hcop
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by nlinarith)
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQN_r : 2 * (Q : ℝ) * (Q : ℝ) < (N : ℝ) := by exact_mod_cast hQN
  have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
  by_cases ha_lo : a ≤ 0
  · have ha_le0 : (a : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha_lo) hq_pos.le
    have hdiff : (Q : ℝ) / (N : ℝ) < α - (a : ℝ) / (q : ℝ) := by linarith [hα.1]
    have hq_div : (Q : ℝ) / ((q : ℝ) * (N : ℝ)) ≤ (Q : ℝ) / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hN_pos]
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hQNp : 0 < (Q : ℝ) * (N : ℝ) := mul_pos hQ_pos hN_pos
      nlinarith [hq1r, hQNp]
    have habs : α - (a : ℝ) / (q : ℝ) ≤ |α - (a : ℝ) / (q : ℝ)| := le_abs_self _
    linarith
  · by_cases ha_hi : (q : ℤ) < a
    · have ha_ge : (1 : ℝ) + 1 / (q : ℝ) ≤ (a : ℝ) / (q : ℝ) := by
        rw [one_add_div hq_pos.ne']
        refine div_le_div_of_nonneg_right ?_ hq_pos.le
        have : (q : ℤ) + 1 ≤ a := ha_hi
        exact_mod_cast this
      have hgap : (Q : ℝ) / ((q : ℝ) * (N : ℝ)) < (a : ℝ) / (q : ℝ) - α := by
        have h1 : (Q : ℝ) / (N : ℝ) + (Q : ℝ) / ((q : ℝ) * (N : ℝ)) < 1 / (q : ℝ) := by
          have h2 : ((Q : ℝ) * (q : ℝ) + (Q : ℝ)) / ((q : ℝ) * (N : ℝ)) < 1 / (q : ℝ) := by
            rw [div_lt_div_iff₀ (by positivity) hq_pos]
            have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
            have hbound : (Q : ℝ) * (q : ℝ) + (Q : ℝ) ≤ 2 * (Q : ℝ) * (Q : ℝ) := by nlinarith
            nlinarith [hq_pos, hQN_r, hbound]
          have heq : (Q : ℝ) / (N : ℝ) + (Q : ℝ) / ((q : ℝ) * (N : ℝ)) =
              ((Q : ℝ) * (q : ℝ) + (Q : ℝ)) / ((q : ℝ) * (N : ℝ)) := by
            field_simp [hq_pos.ne', hN_pos.ne']
          linarith
        linarith [hα.2, ha_ge, h1]
      have habs : (a : ℝ) / (q : ℝ) - α ≤ |α - (a : ℝ) / (q : ℝ)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    · -- `1 ≤ a ≤ q`
      push Not at ha_lo ha_hi
      set an := a.toNat
      have han_eq : (an : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have han_natAbs : an = a.natAbs := by omega
      have han_mem : an ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q) :=
        mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, han_natAbs ▸ hcop⟩
      have hnm := hnot q (mem_Icc.mpr ⟨hq1, hqQ⟩) an han_mem
      rw [mem_majorArc_iff] at hnm
      have hcast : (an : ℝ) = (a : ℝ) := by exact_mod_cast han_eq
      rw [hcast] at hnm
      exact lt_of_not_ge hnm

/-- Uniform minor-arc bound for `S_theta N α` saving `(log N)^B` for any `B > 0`. -/
lemma S_theta_minor_bound (B : ℝ) (hB : 0 < B) :
    ∃ C_min : ℝ, 0 < C_min ∧ ∃ N0 : ℕ, 100 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N →
      let Q := Nat.floor ((Real.log (N : ℝ)) ^ (2 * B + 10)) + 1
      1 ≤ Q ∧ 2 * Q * Q < N ∧
      ∀ α ∈ Set.Ioc ((Q : ℝ) / (N : ℝ)) (1 + (Q : ℝ) / (N : ℝ)),
        (∀ r ∈ Finset.Icc 1 Q, ∀ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          α ∉ majorArc N Q r a) →
        ‖S_theta N α‖ ≤ C_min * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
  obtain ⟨C_arc, hC_arc, harc⟩ := Conjectures.Goldbach.Helfgott2013MinorArcPrimeExponentialSum.2 B hB
  -- Choose N0 so `(log N)^(4B + 20) * 8 < N` and `(log N)^(B + 2) ≤ √N`
  have ho1 := (isLittleO_log_rpow_rpow_atTop (4 * B + 20) (show (0 : ℝ) < 1 / 2 by norm_num)).bound (by norm_num : (0 : ℝ) < 1 / 16)
  have ho2 := (isLittleO_log_rpow_rpow_atTop (B + 2) (show (0 : ℝ) < 1 / 2 by norm_num)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨U1, hU1⟩ := Filter.eventually_atTop.mp ho1
  obtain ⟨U2, hU2⟩ := Filter.eventually_atTop.mp ho2
  obtain ⟨N1, hN1⟩ := exists_nat_gt (max (max U1 U2) 100)
  refine ⟨C_arc + 10, by positivity, max N1 100, le_max_right _ _, fun N hN => ?_⟩
  have hN100 : 100 ≤ N := le_trans (le_max_right _ _) hN
  have hN_gt : max (max U1 U2) 100 < (N : ℝ) := lt_of_lt_of_le hN1 (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9, (show (100 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN100)]
    exact (Real.le_log_iff_exp_le hN_pos).mpr this
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  set Q := Nat.floor ((Real.log (N : ℝ)) ^ (2 * B + 10)) + 1
  have hQ1 : 1 ≤ Q := by omega
  have hQ_ge : (Real.log (N : ℝ)) ^ (2 * B + 10) ≤ (Q : ℝ) := by
    dsimp only [Q]; push_cast; linarith [Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ (2 * B + 10))]
  have hQ_le : (Q : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (2 * B + 10) := by
    have hfl : (Nat.floor ((Real.log (N : ℝ)) ^ (2 * B + 10)) : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * B + 10) :=
      Nat.floor_le (by positivity)
    have h1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (2 * B + 10) := Real.one_le_rpow hlog_ge1 (by linarith)
    dsimp only [Q]; push_cast; linarith
  have h2QQ : 2 * Q * Q < N := by
    have hb1 := hU1 (N : ℝ) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_gt.le)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg hN_pos.le _)] at hb1
    have hQ2 : ((2 * Q * Q : ℕ) : ℝ) ≤ 8 * (Real.log (N : ℝ)) ^ (4 * B + 20) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (2 * B + 10)) 2,
          ← Real.rpow_mul hlog_pos.le] at hsq
      have hexp : (2 * B + 10) * ((2 : ℕ) : ℝ) = 4 * B + 20 := by push_cast; ring
      rw [hexp] at hsq
      push_cast; nlinarith
    have hN12 : (N : ℝ) ^ (1 / 2 : ℝ) < (N : ℝ) := by
      have hN1_lt : (1 : ℝ) < (N : ℝ) := by
        have hN100r : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
        linarith
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hN1_lt (by norm_num : (1 / 2 : ℝ) < 1)
    have hlt : ((2 * Q * Q : ℕ) : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast hlt
  refine ⟨hQ1, h2QQ, fun α hα hnot => ?_⟩
  have hmin := minor_hyp_of_not_major hQ1 h2QQ hα hnot
  obtain ⟨a, q, hQq, hq_le, hcop, happ⟩ := MVMinor.approx N Q α hQ1 (by nlinarith) hmin
  have hlow : (Real.log (N : ℝ)) ^ (2 * B + 10) ≤ (q : ℝ) := hQ_ge.trans (by exact_mod_cast hQq.le)
  have hhigh : (q : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * B + 10) :=
    hq_le.trans (div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hlog_pos _) hQ_ge)
  have hL_bd := harc N α a q (by omega) (by omega) hcop hlow hhigh happ
  -- Compare `S_theta N α` with the von Mangoldt exponential sum
  have hS_eq : (∑ n ∈ Finset.Icc 1 N,
        ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((α * (n : ℝ)) : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold ee; congr 2; push_cast; ring
  rw [hS_eq] at hL_bd
  have hdiff : ‖S_theta N α - ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)‖ ≤
      10 * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by
    unfold S_theta
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        ‖(thetaPrime n : ℂ) * ee ((n : ℝ) * α) - (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)‖ =
        ArithmeticFunction.vonMangoldt n - thetaPrime n := fun n _ => by
      rw [← sub_mul, norm_mul, norm_ee, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hle : thetaPrime n ≤ ArithmeticFunction.vonMangoldt n := by
        unfold thetaPrime; split_ifs with hp
        · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        · exact ArithmeticFunction.vonMangoldt_nonneg
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
    have hth_eq : (∑ q ∈ Finset.Icc 1 N, thetaPrime q) = ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
      unfold thetaPrime; rw [Finset.sum_filter]
    rw [hth_eq]
    have hexp := (Conjectures.Goldbach.ExplicitPsiSubTheta (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega))).2
    dsimp only at hexp
    rw [Nat.floor_natCast] at hexp
    have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hN13 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)
    have hsub_le : (∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n) -
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤
        6 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have h1 : Real.log 4 * Real.sqrt (N : ℝ) ≤ 4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hL2 : 1 ≤ (Real.log (N : ℝ)) ^ 2 := one_le_pow₀ hlog_ge1
        have := mul_le_mul_of_nonneg_right hlog4 (Real.sqrt_nonneg (N : ℝ))
        nlinarith [Real.sqrt_nonneg (N : ℝ)]
      have h2 : 2 * (N : ℝ) ^ (1 / 3 : ℝ) * Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        have hL : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
        nlinarith [hN13, Real.sqrt_nonneg (N : ℝ), hlog_pos]
      linarith
    have hb2 := hU2 (N : ℝ) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_gt.le)
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
        abs_of_nonneg (Real.rpow_nonneg hN_pos.le _), one_mul] at hb2
    rw [← Real.sqrt_eq_rpow] at hb2
    have hlog_split : (Real.log (N : ℝ)) ^ (B + 2) = (Real.log (N : ℝ)) ^ B * (Real.log (N : ℝ)) ^ 2 := by
      rw [Real.rpow_add hlog_pos, Real.rpow_two]
    rw [hlog_split] at hb2
    refine hsub_le.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos B)]
    have hmul := mul_le_mul_of_nonneg_left hb2 (Real.sqrt_nonneg (N : ℝ))
    rw [Real.mul_self_sqrt hN_pos.le] at hmul
    nlinarith [hN_pos]
  have htri : ‖S_theta N α‖ ≤ ‖S_theta N α - ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)‖ +
      ‖∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)‖ := by
    have := norm_add_le (S_theta N α - ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α))
      (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α))
    simpa only [sub_add_cancel] using this
  have hsum_div : 10 * (N : ℝ) / (Real.log (N : ℝ)) ^ B + C_arc * (N : ℝ) / (Real.log (N : ℝ)) ^ B =
      (C_arc + 10) * (N : ℝ) / (Real.log (N : ℝ)) ^ B := by ring
  linarith

/-! ### Shifted orthogonality, Bessel, Parseval, and singular integral bounds -/

lemma integral_ee_int_shift (Δ : ℝ) (k : ℤ) :
    ∫ α in Set.Ioc Δ (Δ + 1), ee ((k : ℝ) * α) = if k = 0 then (1 : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith : Δ ≤ Δ + 1)]
  have hper : Function.Periodic (fun α : ℝ => ee ((k : ℝ) * α)) 1 := fun α => by
    dsimp only
    have : (k : ℝ) * (α + 1) = (k : ℝ) * α + (k : ℝ) := by ring
    rw [this, ee_add_int]
  have heq := hper.intervalIntegral_add_eq Δ 0
  rw [zero_add] at heq
  rw [heq]
  by_cases hk : k = 0
  · subst hk; simp [ee_zero]
  · rw [if_neg hk]
    let c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      dsimp only [c]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have h1 : 2 * Real.pi * (k : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkR
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h1) Complex.I_ne_zero
    have hrew : (fun α : ℝ => ee ((k : ℝ) * α)) = fun α : ℝ => Complex.exp (c * (α : ℂ)) := by
      funext α; unfold ee c; congr 1; push_cast; ring
    rw [hrew, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp c = 1 := by
      dsimp only [c]
      have : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hexp1]

lemma parseval_Icc_shift (Δ : ℝ) (a b : ℕ) (c : ℕ → ℂ) :
    (∫ α in Set.Ioc Δ (Δ + 1), ‖∑ n ∈ Finset.Icc a b, c n * ee ((n : ℝ) * α)‖ ^ 2) =
      ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 := by
  let H : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc a b, c n * ee ((n : ℝ) * α)
  have hconj_ee : ∀ x : ℝ, starRingEnd ℂ (ee x) = ee (-x) := fun x => by
    unfold ee; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring
  have hre_eq : ∀ α : ℝ, ‖H α‖ ^ 2 =
      (∑ n ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a b,
        c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re := by
    intro α
    have hmul : ((‖H α‖ ^ 2 : ℝ) : ℂ) = H α * starRingEnd ℂ (H α) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre : ‖H α‖ ^ 2 = (H α * starRingEnd ℂ (H α)).re := by rw [← hmul, Complex.ofReal_re]
    rw [hre]; congr 1; dsimp only [H]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hconj_ee]
    have he : ee ((n : ℝ) * α) * ee (-((m : ℝ) * α)) = ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← ee_add]; congr 1; push_cast; ring
    calc c n * ee ((n : ℝ) * α) * (starRingEnd ℂ (c m) * ee (-((m : ℝ) * α)))
        = c n * starRingEnd ℂ (c m) * (ee ((n : ℝ) * α) * ee (-((m : ℝ) * α))) := by ring
      _ = _ := by rw [he]
  have hint_term : ∀ n m : ℕ,
      IntegrableOn (fun α : ℝ => c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))
        (Set.Ioc Δ (Δ + 1)) volume := fun n m =>
    (continuous_const.mul (ee_continuous.comp (continuous_const.mul continuous_id))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_inner : ∀ n : ℕ, IntegrableOn (fun α : ℝ => ∑ m ∈ Finset.Icc a b,
      c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume :=
    fun n => integrable_finsetSum _ fun m _ => hint_term n m
  have hint_sum : IntegrableOn (fun α : ℝ => ∑ n ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a b,
      c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) (Set.Ioc Δ (Δ + 1)) volume :=
    integrable_finsetSum _ fun n _ => hint_inner n
  calc ∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2
      = ∫ α in Set.Ioc Δ (Δ + 1), (∑ n ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a b,
          c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re :=
        setIntegral_congr_fun measurableSet_Ioc fun α _ => hre_eq α
    _ = (∫ α in Set.Ioc Δ (Δ + 1), ∑ n ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a b,
          c n * starRingEnd ℂ (c m) * ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re :=
        integral_re hint_sum
    _ = (∑ n ∈ Finset.Icc a b, ∑ m ∈ Finset.Icc a b,
          c n * starRingEnd ℂ (c m) * ∫ α in Set.Ioc Δ (Δ + 1), ee ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)).re := by
        congr 1
        rw [integral_finsetSum _ fun n _ => hint_inner n]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_finsetSum _ fun m _ => hint_term n m]
        refine Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ = (∑ n ∈ Finset.Icc a b, ((‖c n‖ ^ 2 : ℝ) : ℂ)).re := by
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.sum_eq_single n]
        · rw [sub_self, integral_ee_int_shift, if_pos rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        · intro m _ hne
          have hsub : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
          rw [integral_ee_int_shift, if_neg hsub, mul_zero]
        · intro h; exact absurd hn h
    _ = ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 := by rw [← Complex.ofReal_sum, Complex.ofReal_re]

lemma bessel_Ioc_shift (Δ : ℝ) (N : ℕ) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioc Δ (Δ + 1)) volume)
    (hg2 : IntegrableOn (fun α => ‖g α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume) :
    (∑ n ∈ Finset.Icc 1 N, ‖∫ α in Set.Ioc Δ (Δ + 1), g α * ee (-(n : ℝ) * α)‖ ^ 2) ≤
      ∫ α in Set.Ioc Δ (Δ + 1), ‖g α‖ ^ 2 := by
  let c : ℕ → ℂ := fun n => ∫ α in Set.Ioc Δ (Δ + 1), g α * ee (-(n : ℝ) * α)
  let H : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, c n * ee ((n : ℝ) * α)
  have hH_cont : Continuous H :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (ee_continuous.comp (continuous_const.mul continuous_id))
  have hH2_int : IntegrableOn (fun α => ‖H α‖ ^ 2) (Set.Ioc Δ (Δ + 1)) volume :=
    ((hH_cont.norm).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hcross_int_c : IntegrableOn (fun α => g α * starRingEnd ℂ (H α)) (Set.Ioc Δ (Δ + 1)) volume := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((Complex.continuous_conj.comp hH_cont).norm.continuousOn) (s := Set.Icc Δ (Δ + 1))
    refine Integrable.mono' (hg.norm.const_mul (max K 0))
      (hg.aestronglyMeasurable.mul (Complex.continuous_conj.comp hH_cont).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [norm_mul, mul_comm]
    have hKα := hK α (Set.Ioc_subset_Icc_self hα)
    simp only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hKα
    exact mul_le_mul_of_nonneg_right (hKα.trans (le_max_left _ _)) (norm_nonneg _)
  have hcross_int : IntegrableOn (fun α => 2 * (g α * starRingEnd ℂ (H α)).re) (Set.Ioc Δ (Δ + 1)) volume :=
    hcross_int_c.re.const_mul 2
  have hdiff_nn : 0 ≤ ∫ α in Set.Ioc Δ (Δ + 1), ‖g α - H α‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => sq_nonneg _
  have hsub_sq : ∀ z w : ℂ, ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * starRingEnd ℂ w).re + ‖w‖ ^ 2 := fun z w => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hexp : ∫ α in Set.Ioc Δ (Δ + 1), ‖g α - H α‖ ^ 2 =
      (∫ α in Set.Ioc Δ (Δ + 1), ‖g α‖ ^ 2) -
      2 * (∫ α in Set.Ioc Δ (Δ + 1), g α * starRingEnd ℂ (H α)).re +
      (∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2) := by
    calc ∫ α in Set.Ioc Δ (Δ + 1), ‖g α - H α‖ ^ 2
        = ∫ α in Set.Ioc Δ (Δ + 1), (‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (H α)).re + ‖H α‖ ^ 2) :=
          setIntegral_congr_fun measurableSet_Ioc fun α _ => hsub_sq _ _
      _ = (∫ α in Set.Ioc Δ (Δ + 1), (‖g α‖ ^ 2 - 2 * (g α * starRingEnd ℂ (H α)).re)) +
            ∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2 :=
          integral_add (hg2.sub hcross_int) hH2_int
      _ = (∫ α in Set.Ioc Δ (Δ + 1), ‖g α‖ ^ 2) -
            (∫ α in Set.Ioc Δ (Δ + 1), 2 * (g α * starRingEnd ℂ (H α)).re) +
            ∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2 := by rw [integral_sub hg2 hcross_int]
      _ = _ := by
        have hre_int : (∫ α in Set.Ioc Δ (Δ + 1), (g α * starRingEnd ℂ (H α)).re) =
            (∫ α in Set.Ioc Δ (Δ + 1), g α * starRingEnd ℂ (H α)).re := integral_re hcross_int_c
        rw [integral_const_mul, hre_int]
  have hcross_val : (∫ α in Set.Ioc Δ (Δ + 1), g α * starRingEnd ℂ (H α)).re = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    have hconj_ee : ∀ x : ℝ, starRingEnd ℂ (ee x) = ee (-x) := fun x => by
      unfold ee; rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring
    have hterm_int : ∀ n : ℕ, IntegrableOn (fun α : ℝ => starRingEnd ℂ (c n) * (g α * ee (-(n : ℝ) * α)))
        (Set.Ioc Δ (Δ + 1)) volume := fun n => by
      refine Integrable.mono' (hg.norm.const_mul ‖c n‖)
        ((continuous_const.aestronglyMeasurable).mul (hg.aestronglyMeasurable.mul
          (ee_continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
      rw [norm_mul, norm_mul, RCLike.norm_conj, norm_ee, mul_one]
    have hrew : ∀ α : ℝ, g α * starRingEnd ℂ (H α) =
        ∑ n ∈ Finset.Icc 1 N, starRingEnd ℂ (c n) * (g α * ee (-(n : ℝ) * α)) := fun α => by
      dsimp only [H]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, hconj_ee]; have : -((n : ℝ) * α) = -(n : ℝ) * α := by ring
      rw [this]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc fun α _ => hrew α,
        integral_finsetSum _ fun n _ => hterm_int n]
    have hsum : (∑ n ∈ Finset.Icc 1 N, ∫ α in Set.Ioc Δ (Δ + 1), starRingEnd ℂ (c n) * (g α * ee (-(n : ℝ) * α))) =
        ∑ n ∈ Finset.Icc 1 N, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_const_mul]; change starRingEnd ℂ (c n) * c n = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hH_val : ∫ α in Set.Ioc Δ (Δ + 1), ‖H α‖ ^ 2 = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 :=
    parseval_Icc_shift Δ 1 N c
  linarith

/-- Exact singular integral on `Ioc (-1/2) (1/2)`: equals `M + 1` whenever `2*M ≤ n < 4*M`, `N = 7*M`. -/
lemma singular_integral_full {M n : ℕ} (hn1 : 2 * M ≤ n) (hn2 : n < 4 * M) :
    (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) =
      ((M + 1 : ℕ) : ℂ) := by
  have hrew : (fun β : ℝ => V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) =
      fun β : ℝ => ∑ m ∈ Finset.Icc M (2 * M), ∑ q ∈ Finset.Icc 1 (7 * M),
        ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * β) := by
    funext β; unfold V_F V_S
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← ee_add, ← ee_add]; congr 1; push_cast; ring
  have hIoc_eq : Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) = Set.Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    congr 1; norm_num
  have hint_t : ∀ m q : ℕ, IntegrableOn (fun β : ℝ => ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * β))
      (Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) volume := fun m q =>
    (ee_continuous.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [hrew, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun q _ => hint_t m q]
  have hinner : ∀ m ∈ Finset.Icc M (2 * M),
      (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), ∑ q ∈ Finset.Icc 1 (7 * M),
        ee ((((m : ℤ) + (q : ℤ) - (2 * n : ℤ) : ℤ) : ℝ) * β)) = 1 := by
    intro m hm
    have hmI := mem_Icc.mp hm
    rw [integral_finsetSum _ fun q _ => hint_t m q]
    have hq_mem : 2 * n - m ∈ Finset.Icc 1 (7 * M) := mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single (2 * n - m)]
    · rw [hIoc_eq, integral_ee_int_shift]
      have hz : (m : ℤ) + ((2 * n - m : ℕ) : ℤ) - (2 * n : ℤ) = 0 := by omega
      simp [hz]
    · intro q hq hne
      rw [hIoc_eq, integral_ee_int_shift]
      have hnz : (m : ℤ) + (q : ℤ) - (2 * n : ℤ) ≠ 0 := by omega
      simp [hnz]
    · intro h; exact absurd hq_mem h
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  congr 1; omega

/-- Truncated singular integral approximation on `Icc (-δ) δ` (`δ = Q / (r * N) ≤ 1/2`). -/
lemma singular_integral_approx {M Q r n : ℕ} (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hr : 1 ≤ r)
    (hδ : (Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)) ≤ 1 / 2)
    (hn1 : 2 * M ≤ n) (hn2 : n < 4 * M) :
    ‖(∫ β in Set.Icc (-((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ)))) ((Q : ℝ) / ((r : ℝ) * ((7 * M : ℕ) : ℝ))),
        V_F M β * V_S (7 * M) β * ee (-((2 * n : ℕ) : ℝ) * β)) - ((M + 1 : ℕ) : ℂ)‖ ≤
      (r : ℝ) * ((7 * M : ℕ) : ℝ) / (2 * (Q : ℝ)) := by
  set N := 7 * M
  set δ : ℝ := (Q : ℝ) / ((r : ℝ) * (N : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ, N]; positivity
  let f : ℝ → ℂ := fun β => V_F M β * V_S N β * ee (-((2 * n : ℕ) : ℝ) * β)
  have hf_cont : Continuous f :=
    ((V_F_continuous M).mul (V_S_continuous N)).mul (ee_continuous.comp (continuous_const.mul continuous_id))
  rw [← singular_integral_full hn1 hn2]
  have hIcc_Ioc : (∫ β in Set.Icc (-δ) δ, f β) = ∫ β in Set.Ioc (-δ) δ, f β := integral_Icc_eq_integral_Ioc
  rw [hIcc_Ioc]
  -- Split `Ioc (-1/2) (1/2) = Ioc (-1/2) (-δ) ∪ Ioc (-δ) δ ∪ Ioc δ (1/2)`
  have hsplit1 : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), f β) =
      (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), f β) +
      (∫ β in Set.Ioc (-δ) δ, f β) +
      (∫ β in Set.Ioc δ (1 / 2), f β) := by
    have h1 : Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) = Set.Ioc (-(1 / 2 : ℝ)) δ ∪ Set.Ioc δ (1 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hδ).symm
    have h2 : Set.Ioc (-(1 / 2 : ℝ)) δ = Set.Ioc (-(1 / 2 : ℝ)) (-δ) ∪ Set.Ioc (-δ) δ :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hi : ∀ a b : ℝ, IntegrableOn f (Set.Ioc a b) volume := fun a b =>
      hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [h1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _),
        h2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _)]
  rw [hsplit1]
  have hsub : (∫ β in Set.Ioc (-δ) δ, f β) -
      ((∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), f β) + (∫ β in Set.Ioc (-δ) δ, f β) + (∫ β in Set.Ioc δ (1 / 2), f β)) =
      -((∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), f β) + (∫ β in Set.Ioc δ (1 / 2), f β)) := by ring
  rw [hsub, norm_neg]
  have htail_pt : ∀ β : ℝ, δ ≤ |β| → |β| ≤ 1 / 2 → ‖f β‖ ≤ 1 / (4 * β ^ 2) := fun β hlo hhi => by
    dsimp only [f]
    have hβ0 : β ≠ 0 := by intro h0; subst h0; simp at hlo; linarith
    rw [norm_mul, norm_mul, norm_ee, mul_one]
    have h1 := norm_sum_ee_Icc_le M (2 * M) hβ0 hhi
    have h2 := norm_sum_ee_Icc_le 1 N hβ0 hhi
    have hm := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    exact hm.trans_eq (by rw [div_mul_div_comm, one_mul, show (2 * |β|) * (2 * |β|) = 4 * |β| ^ 2 by ring, sq_abs])
  have hint_inv : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ β in Set.Ioc a b, (1 : ℝ) / (4 * β ^ 2)) ≤ 1 / (4 * a) := by
    intro a b ha hab
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(1 / (4 * t))) (1 / (4 * x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => (4 * t)⁻¹) (-(4 : ℝ) / (4 * x) ^ 2) x := by
        have hlin : HasDerivAt (fun t : ℝ => 4 * t) 4 x := by simpa using (hasDerivAt_id' x).const_mul 4
        exact hlin.inv (mul_ne_zero (by norm_num) hx0)
      have hfun : (fun t : ℝ => -(1 / (4 * t))) = -(fun t : ℝ => (4 * t)⁻¹) := by
        funext t; simp only [Pi.neg_apply, one_div]
      have hval : (1 : ℝ) / (4 * x ^ 2) = -(-(4 : ℝ) / (4 * x) ^ 2) := by
        field_simp [hx0]
      rw [hfun, hval]
      exact h1.neg
    have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (4 * x ^ 2)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      change (4 : ℝ) * x ^ 2 ≠ 0; positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    have : 0 ≤ 1 / (4 * b) := by positivity
    linarith
  have hright : ‖∫ β in Set.Ioc δ (1 / 2), f β‖ ≤ 1 / (4 * δ) := by
    have hc : ContinuousOn (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (Set.Icc δ (1 / 2)) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hδ_pos hx.1
      change (4 : ℝ) * x ^ 2 ≠ 0; positivity
    have hi : IntegrableOn (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (Set.Ioc δ (1 / 2)) volume :=
      hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine (norm_integral_le_of_norm_le hi ?_).trans (hint_inv δ (1 / 2) hδ_pos hδ)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
    have hβ_pos : 0 < β := lt_of_lt_of_le hδ_pos hβ.1.le
    exact htail_pt β (by rw [abs_of_pos hβ_pos]; exact hβ.1.le) (by rw [abs_of_pos hβ_pos]; exact hβ.2)
  have hleft : ‖∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), f β‖ ≤ 1 / (4 * δ) := by
    have hc : ContinuousOn (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (Set.Icc (-(1 / 2 : ℝ)) (-δ)) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2)) fun x hx => ?_
      have hx0 : x ≠ 0 := ne_of_lt (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hδ_pos))
      change (4 : ℝ) * x ^ 2 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0)
    have hi : IntegrableOn (fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (Set.Ioc (-(1 / 2 : ℝ)) (-δ)) volume :=
      hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h1 : ‖∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), f β‖ ≤ ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), (1 : ℝ) / (4 * β ^ 2) := by
      refine norm_integral_le_of_norm_le hi ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
      have hβ_neg : β < 0 := lt_of_le_of_lt hβ.2 (neg_lt_zero.mpr hδ_pos)
      exact htail_pt β (by rw [abs_of_neg hβ_neg]; linarith [hβ.2]) (by rw [abs_of_neg hβ_neg]; linarith [hβ.1])
    have h2 : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-δ), (1 : ℝ) / (4 * β ^ 2)) =
        ∫ β in Set.Ioc δ (1 / 2), (1 : ℝ) / (4 * β ^ 2) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -(1 / 2 : ℝ) ≤ -δ),
          ← intervalIntegral.integral_of_le hδ]
      have := intervalIntegral.integral_comp_neg (f := fun β : ℝ => (1 : ℝ) / (4 * β ^ 2)) (a := δ) (b := 1 / 2)
      simpa only [neg_sq] using this.symm
    exact h1.trans (h2 ▸ hint_inv δ (1 / 2) hδ_pos hδ)
  refine (norm_add_le _ _).trans ?_
  have hsum : 1 / (4 * δ) + 1 / (4 * δ) = (r : ℝ) * (N : ℝ) / (2 * (Q : ℝ)) := by
    dsimp only [δ]; field_simp [hδ_pos.ne', (show (Q : ℝ) ≠ 0 by positivity)]; ring
  linarith

/-- Fourth-moment kernel integral bound on `Icc (-1/2) (1/2)`: `≤ 400 * M^3`. -/
lemma integral_VF_VS_sq_le {M : ℕ} (hM : 2 ≤ M) :
    (∫ β in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ‖V_F M β‖ ^ 2 * ‖V_S (7 * M) β‖ ^ 2) ≤
      400 * (M : ℝ) ^ 3 := by
  set N := 7 * M
  set η : ℝ := 1 / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hη_pos : 0 < η := div_pos zero_lt_one hM_pos
  have hη_le : η ≤ 1 / 2 := by
    dsimp only [η]; rw [div_le_div_iff₀ hM_pos (by norm_num)]
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  let g : ℝ → ℝ := fun β => ‖V_F M β‖ ^ 2 * ‖V_S N β‖ ^ 2
  have hg_cont : Continuous g := ((V_F_continuous M).norm.pow 2).mul ((V_S_continuous N).norm.pow 2)
  have hi : ∀ a b : ℝ, IntegrableOn g (Set.Ioc a b) volume := fun a b =>
    hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [integral_Icc_eq_integral_Ioc]
  have hsplit : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (1 / 2), g β) =
      (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-η), g β) +
      (∫ β in Set.Ioc (-η) η, g β) +
      (∫ β in Set.Ioc η (1 / 2), g β) := by
    have h1 : Set.Ioc (-(1 / 2 : ℝ)) (1 / 2) = Set.Ioc (-(1 / 2 : ℝ)) η ∪ Set.Ioc η (1 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) hη_le).symm
    have h2 : Set.Ioc (-(1 / 2 : ℝ)) η = Set.Ioc (-(1 / 2 : ℝ)) (-η) ∪ Set.Ioc (-η) η :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    rw [h1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _),
        h2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi _ _) (hi _ _)]
  rw [hsplit]
  -- Center `Ioc (-η) η`: `g β ≤ (2 M)^2 * (7 M)^2 = 196 M^4`, width `2 / M` -> `≤ 392 M^3`
  have hcenter : (∫ β in Set.Ioc (-η) η, g β) ≤ 392 * (M : ℝ) ^ 3 := by
    have hpt : ∀ β : ℝ, g β ≤ 196 * (M : ℝ) ^ 4 := fun β => by
      dsimp only [g]
      have h1 : ‖V_F M β‖ ≤ 2 * (M : ℝ) := (norm_V_F_le_card M β).trans (by linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM])
      have h2 : ‖V_S N β‖ ≤ 7 * (M : ℝ) := (norm_V_S_le_card N β).trans_eq (by dsimp only [N]; push_cast; ring)
      have hs1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hs2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hm := mul_le_mul hs1 hs2 (sq_nonneg _) (by positivity)
      linarith [show (2 * (M : ℝ)) ^ 2 * (7 * (M : ℝ)) ^ 2 = 196 * (M : ℝ) ^ 4 by ring]
    have hle := setIntegral_mono_on (hi (-η) η) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun β _ => hpt β
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith : -η ≤ η)] at hle
    have hcalc : (η - -η) * (196 * (M : ℝ) ^ 4) = 392 * (M : ℝ) ^ 3 := by
      dsimp only [η]; field_simp [hM_pos.ne']; ring
    linarith
  -- Tails: `g β ≤ 1 / (16 β^4)`, integral `≤ 1 / (48 η^3) = M^3 / 48` each!
  have htail_int : ∀ a b : ℝ, 0 < a → a ≤ b →
      (∫ β in Set.Ioc a b, (1 : ℝ) / (16 * β ^ 4)) ≤ 1 / (48 * a ^ 3) := by
    intro a b ha hab
    rw [← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => -(1 / (48 * t ^ 3))) (1 / (16 * x ^ 4)) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      have hp : HasDerivAt (fun t : ℝ => 48 * t ^ 3) (48 * (3 * x ^ 2)) x := by
        simpa using (hasDerivAt_pow 3 x).const_mul 48
      have h1 := hp.inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0))
      have hfun : (fun t : ℝ => -(1 / (48 * t ^ 3))) = -(fun t : ℝ => (48 * t ^ 3)⁻¹) := by
        funext t; simp only [Pi.neg_apply, one_div]
      have hval : (1 : ℝ) / (16 * x ^ 4) = -(-(48 * (3 * x ^ 2)) / (48 * x ^ 3) ^ 2) := by
        field_simp [hx0]; ring
      rw [hfun, hval]
      exact h1.neg
    have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / (16 * x ^ 4)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4)) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
      change (16 : ℝ) * x ^ 4 ≠ 0; positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    have : 0 ≤ 1 / (48 * b ^ 3) := by positivity
    linarith
  have hpt_tail : ∀ β : ℝ, η ≤ |β| → |β| ≤ 1 / 2 → g β ≤ 1 / (16 * β ^ 4) := fun β hlo hhi => by
    dsimp only [g]
    have hβ0 : β ≠ 0 := by intro h0; subst h0; simp at hlo; linarith
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_ee_Icc_le M (2 * M) hβ0 hhi) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_ee_Icc_le 1 N hβ0 hhi) 2
    have hm := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    exact hm.trans_eq (by rw [div_pow, one_pow, mul_pow, sq_abs, div_mul_div_comm]; ring)
  have hright : (∫ β in Set.Ioc η (1 / 2), g β) ≤ (M : ℝ) ^ 3 := by
    have hc4 : ContinuousOn (fun β : ℝ => (1 : ℝ) / (16 * β ^ 4)) (Set.Icc η (1 / 2)) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4)) fun x hx => ?_
      have hx_pos : 0 < x := lt_of_lt_of_le hη_pos hx.1
      change (16 : ℝ) * x ^ 4 ≠ 0; positivity
    have hi4 : IntegrableOn (fun β : ℝ => (1 : ℝ) / (16 * β ^ 4)) (Set.Ioc η (1 / 2)) volume :=
      hc4.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hi η (1 / 2)) hi4 measurableSet_Ioc fun β hβ => by
      have hβp : 0 < β := lt_of_lt_of_le hη_pos hβ.1.le
      exact hpt_tail β (by rw [abs_of_pos hβp]; exact hβ.1.le) (by rw [abs_of_pos hβp]; exact hβ.2)
    have h1 := hle.trans (htail_int η (1 / 2) hη_pos hη_le)
    have h2 : 1 / (48 * η ^ 3) = (M : ℝ) ^ 3 / 48 := by dsimp only [η]; field_simp [hM_pos.ne']
    linarith [pow_nonneg hM_pos.le 3]
  have hleft : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-η), g β) ≤ (M : ℝ) ^ 3 := by
    have hc4 : ContinuousOn (fun β : ℝ => (1 : ℝ) / (16 * β ^ 4)) (Set.Icc (-(1 / 2 : ℝ)) (-η)) := by
      refine continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 4)) fun x hx => ?_
      have hx0 : x ≠ 0 := ne_of_lt (lt_of_le_of_lt hx.2 (neg_lt_zero.mpr hη_pos))
      change (16 : ℝ) * x ^ 4 ≠ 0; exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hx0)
    have hi4 : IntegrableOn (fun β : ℝ => (1 : ℝ) / (16 * β ^ 4)) (Set.Ioc (-(1 / 2 : ℝ)) (-η)) volume :=
      hc4.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hle := setIntegral_mono_on (hi (-(1 / 2 : ℝ)) (-η)) hi4 measurableSet_Ioc fun β hβ => by
      have hβn : β < 0 := lt_of_le_of_lt hβ.2 (neg_lt_zero.mpr hη_pos)
      exact hpt_tail β (by rw [abs_of_neg hβn]; linarith [hβ.2]) (by rw [abs_of_neg hβn]; linarith [hβ.1])
    have hsym : (∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-η), (1 : ℝ) / (16 * β ^ 4)) =
        ∫ β in Set.Ioc η (1 / 2), (1 : ℝ) / (16 * β ^ 4) := by
      rw [← intervalIntegral.integral_of_le (by linarith : -(1 / 2 : ℝ) ≤ -η),
          ← intervalIntegral.integral_of_le hη_le]
      have := intervalIntegral.integral_comp_neg (f := fun β : ℝ => (1 : ℝ) / (16 * β ^ 4)) (a := η) (b := 1 / 2)
      have hpow4 : ∀ x : ℝ, (-x) ^ 4 = x ^ 4 := fun x => by ring
      simpa only [hpow4] using this.symm
    have h1 := hle.trans (hsym ▸ htail_int η (1 / 2) hη_pos hη_le)
    have h2 : 1 / (48 * η ^ 3) = (M : ℝ) ^ 3 / 48 := by dsimp only [η]; field_simp [hM_pos.ne']
    linarith [pow_nonneg hM_pos.le 3]
  linarith [pow_nonneg hM_pos.le 3]

end AkenoGap

