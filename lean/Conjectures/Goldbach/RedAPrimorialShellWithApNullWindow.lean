import Mathlib
import Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap
import Conjectures.Goldbach.NearDoubleCapExactApNullWindow
import Conjectures.Goldbach.RedAPrimorialShellApNullWeightStability

namespace RedAPrimorialShellAux

lemma majorArc_measurable (N Q : ℕ) :
    let Sset : Set ℝ := {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a : ℝ) / q| ≤ 1 * (Q : ℝ) / ((q : ℝ) * N)}
    MeasurableSet Sset := by
  intro Sset
  let r : ℕ → ℝ := fun q => (Q : ℝ) / ((q : ℝ) * (N : ℝ))
  let I : ℕ → ℕ → Set ℝ := fun q a => Set.Icc ((a : ℝ) / q - r q) ((a : ℝ) / q + r q)
  have hSset_eq :
      Sset = ⋃ q ∈ Finset.Icc 1 Q,
        ⋃ a ∈ (Finset.range (q + 1)).filter (fun a => a.Coprime q), I q a := by
    ext t
    simp only [Sset, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_range, I, Set.mem_Icc, r, one_mul]
    constructor
    · rintro ⟨q, a, hq1, hqQ, haq, hcop, habs⟩
      refine ⟨q, ⟨hq1, hqQ⟩, a, ⟨Nat.lt_succ_of_le haq, hcop⟩, ?_⟩
      rw [abs_sub_le_iff] at habs
      constructor <;> linarith
    · rintro ⟨q, ⟨hq1, hqQ⟩, a, ⟨haq, hcop⟩, hlo, hhi⟩
      refine ⟨q, a, hq1, hqQ, Nat.lt_succ_iff.mp haq, hcop, ?_⟩
      rw [abs_sub_le_iff]
      constructor <;> linarith
  rw [hSset_eq]
  exact Finset.measurableSet_biUnion _ fun q _ =>
    Finset.measurableSet_biUnion _ fun a _ => measurableSet_Icc

lemma intervalIntegrable_indicator_of_continuous {u : ℝ → ℂ} (hu : Continuous u)
    {t : Set ℝ} (ht : MeasurableSet t) :
    IntervalIntegrable (t.indicator u) MeasureTheory.volume (0 : ℝ) 1 := by
  have hle : (0 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  have hbase : MeasureTheory.IntegrableOn u (Set.Ioc (0 : ℝ) 1) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp (hu.intervalIntegrable 0 1)
  exact hbase.indicator ht

lemma continuous_exp_phase (c : ℝ) :
    Continuous (fun t : ℝ => Complex.exp ((2 * Real.pi * (c * t) : ℝ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).mul continuous_const)

lemma continuous_trig_sum (N : ℕ) (f : ℕ → ℝ) :
    Continuous (fun t : ℝ =>
      ∑ k ∈ Finset.range (N + 1),
        (f k : ℂ) * Complex.exp ((2 * Real.pi * ((k : ℝ) * t) : ℝ) * Complex.I)) := by
  classical
  induction (Finset.range (N + 1)) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (continuous_const.mul (continuous_exp_phase (a : ℝ))).add ih

lemma two_mul_pow28_le_two_pow : ∀ k : ℕ, 300 ≤ k → 2 * k ^ 28 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 : 300 ^ 28 ≤ (2 ^ 9) ^ 28 := Nat.pow_le_pow_left (by norm_num : 300 ≤ 2 ^ 9) 28
    have h2 : (2 ^ 9) ^ 28 = 2 ^ 252 := by rw [← pow_mul]
    have h3 : 2 * 2 ^ 252 = 2 ^ 253 := by ring
    have h4 : 2 ^ 253 ≤ 2 ^ 300 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by norm_num : 253 ≤ 300)
    calc
      2 * 300 ^ 28 ≤ 2 * (2 ^ 9) ^ 28 := Nat.mul_le_mul_left 2 h1
      _ = 2 * 2 ^ 252 := by rw [h2]
      _ = 2 ^ 253 := h3
      _ ≤ 2 ^ 300 := h4
  | succ k hk ih =>
    have hstep : 300 * (k + 1) ≤ 301 * k := by omega
    have hpow : (300 * (k + 1)) ^ 28 ≤ (301 * k) ^ 28 := Nat.pow_le_pow_left hstep 28
    have h301 : 301 ^ 28 ≤ 2 * 300 ^ 28 := by norm_num
    have h1 : 300 ^ 28 * (k + 1) ^ 28 ≤ 300 ^ 28 * (2 * k ^ 28) := by
      calc
        300 ^ 28 * (k + 1) ^ 28 = (300 * (k + 1)) ^ 28 := by ring
        _ ≤ (301 * k) ^ 28 := hpow
        _ = 301 ^ 28 * k ^ 28 := by ring
        _ ≤ (2 * 300 ^ 28) * k ^ 28 := Nat.mul_le_mul_right (k ^ 28) h301
        _ = 300 ^ 28 * (2 * k ^ 28) := by ring
    have h2 : (k + 1) ^ 28 ≤ 2 * k ^ 28 :=
      Nat.le_of_mul_le_mul_left h1 (by positivity)
    calc
      2 * (k + 1) ^ 28 ≤ 2 * (2 * k ^ 28) := Nat.mul_le_mul_left 2 h2
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

lemma Q0_le_Q1 (N : ℕ) (hN : 2 ^ 300 ≤ N) :
    (Nat.log 2 (N + 2)) ^ 2 ≤ ⌊(N : ℝ) ^ (1 / 14 : ℝ)⌋₊ := by
  set k : ℕ := Nat.log 2 (N + 2)
  have hk300 : 300 ≤ k := by
    have h1 : Nat.log 2 (2 ^ 300) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
    have h2 : Nat.log 2 (2 ^ 300) = 300 := Nat.log_pow (by norm_num : 1 < 2) 300
    omega
  have h2k_le : 2 ^ k ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
  have hk28_le : 2 * k ^ 28 ≤ 2 ^ k := two_mul_pow28_le_two_pow k hk300
  have hk28_le_N : (k ^ 2) ^ 14 ≤ N := by
    have heq : (k ^ 2) ^ 14 = k ^ 28 := by ring
    have hk_ge_2 : 2 ≤ k ^ 28 := by
      have : 2 ≤ k := by omega
      calc
        2 ≤ k := this
        _ = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 28 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hreal : ((k ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 14 : ℝ) := by
    have hcast : (((k ^ 2) ^ 14 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk28_le_N
    rw [Nat.cast_pow] at hcast
    have hpow : (((k ^ 2 : ℕ) : ℝ) ^ (14 : ℕ)) ^ (1 / 14 : ℝ) = ((k ^ 2 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hcast (by norm_num)
  exact (Nat.le_floor_iff (Real.rpow_nonneg hN_nonneg _)).mpr hreal

end RedAPrimorialShellAux

theorem Conjectures.Goldbach.RedAPrimorialShellWithApNullWindow : (by
  classical
  exact
    let w := fun k : ℕ => if k.Prime then Real.log k else 0
    let e := fun x : ℝ => Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)
    let S := fun (n : ℕ) (t : ℝ) => ∑ k ∈ Finset.range (n+1), (w k : ℂ) * e (k*t)
    let A := fun (n Q : ℕ) (r : ℕ → ℕ → ℝ) => {t : ℝ | ∃ q a : ℕ,
      1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t - (a:ℝ)/q| ≤ r q a * Q / ((q:ℝ)*n)}

    let F := fun (N : ℕ) (Z : ℕ → ℝ) (t : ℝ) =>
      ∑ k ∈ Finset.range (N+1), (Z k : ℂ) * e (k*t)
    let C₂ : ℝ := ∏' p : ℕ, if p.Prime ∧ 2<p then 1-1/((p : ℝ)-1)^2 else 1
    let ss := fun N : ℕ => 2*C₂ * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
    ∃ c : ℝ, 0<c ∧ ∃ y₀ : ℕ, 2≤y₀ ∧ ∀ y≥y₀,
      let N := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p
      let H := ⌊Real.rpow (N : ℝ) (1/10 : ℝ)⌋₊
      let wOdd := fun n : ℕ => if 3≤n ∧ n≤N then w n else 0
      let Q₀ := (Nat.log 2 (N+2))^2
      let Q₁ := ⌊(N : ℝ)^(1/14 : ℝ)⌋₊
      let shell := A N Q₁ (fun _ _ => 1) \ A N Q₀ (fun _ _ => 1)
      ∃ Z : ℕ → ℝ,
        (∀ n, 0≤Z n ∧ Z n≤3*wOdd n) ∧
        (∀ p q : ℕ, Even (p+q) → N≤p+q+H → p+q≤N+H → Z p*Z q=0) ∧
        (∀ d : ℕ, 1≤d → d≤H → ∀ r : ℕ, r<d → r.Coprime d →
          (∑ n ∈ (Finset.range (N+1)).filter (fun n => n % d = r), Z n) =
            ∑ n ∈ (Finset.range (N+1)).filter (fun n => n % d = r), wOdd n) ∧
        c*(N : ℝ)*ss N ≤
          (intervalIntegral (shell.indicator (fun t => F N Z t ^ 2 * e (-(N : ℝ)*t)))
            (0 : ℝ) 1 MeasureTheory.volume).re) := by
  classical
  intro w e S A F C₂ ss hGRH
  have hGap := Conjectures.Goldbach.RedTeamACirclePrimorialCutoffGap
  obtain ⟨⟨_, _, C_ss, _, N_ss, hss_ge⟩, hCutoff⟩ := hGap
  obtain ⟨c₁, hc₁, Y₁, hY₁, hShellGap⟩ := hCutoff 2 (le_rfl)
  obtain ⟨C_nd, hC_nd, X₀, hX₀, hND⟩ := Conjectures.Goldbach.NearDoubleCapExactApNullWindow hGRH
  obtain ⟨K_stab, hK_stab, N_stab, hStab⟩ :=
    Conjectures.Goldbach.RedAPrimorialShellApNullWeightStability (C_nd + 1) (by positivity)
  let K_err : ℕ := Nat.ceil (2 * K_stab / c₁) + 1
  let N_req : ℕ := max (max X₀ (max N_ss N_stab)) (max (2 ^ 300) (K_err ^ 4))
  obtain ⟨p_big, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes N_req
  let y₀ : ℕ := max Y₁ (max 2 p_big)
  refine ⟨c₁ / 2, by positivity, y₀, le_trans (le_max_left 2 p_big) (le_max_right Y₁ _), ?_⟩
  intro y hy
  let N : ℕ := ∏ p ∈ (Finset.Icc 2 y).filter Nat.Prime, p
  let H : ℕ := ⌊Real.rpow (N : ℝ) (1 / 10 : ℝ)⌋₊
  let wOdd : ℕ → ℝ := fun n => if 3 ≤ n ∧ n ≤ N then w n else 0
  let Q₀ : ℕ := (Nat.log 2 (N + 2)) ^ 2
  let Q₁ : ℕ := ⌊(N : ℝ) ^ (1 / 14 : ℝ)⌋₊
  let shell : Set ℝ := A N Q₁ (fun _ _ => 1) \ A N Q₀ (fun _ _ => 1)
  have hy_Y1 : Y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy_2 : 2 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy_p : p_big ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have h2_mem : 2 ∈ (Finset.Icc 2 y).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hy_2⟩, Nat.prime_two⟩
  have hN_even : Even N :=
    even_iff_two_dvd.mpr (Finset.dvd_prod_of_mem (fun p : ℕ => p) h2_mem)
  have hp_mem : p_big ∈ (Finset.Icc 2 y).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp_prime.two_le, hy_p⟩, hp_prime⟩
  have hN_ge_req : N_req ≤ N := by
    have h1 : p_big ≤ N := by
      have hpos : ∀ q ∈ (Finset.Icc 2 y).filter Nat.Prime, 1 ≤ q := fun q hq =>
        (Finset.mem_filter.mp hq).2.one_le
      have hdvd : p_big ∣ N := Finset.dvd_prod_of_mem (fun p : ℕ => p) hp_mem
      have hN_pos_nat : 0 < N := by
        have h := Finset.one_le_prod hpos
        omega
      exact Nat.le_of_dvd hN_pos_nat hdvd
    exact le_trans hp_ge h1
  have hN_X0 : X₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge_req
  have hN_ss : N_ss ≤ N :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN_ge_req
  have hN_stab : N_stab ≤ N :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hN_ge_req
  have hN_2_300 : 2 ^ 300 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge_req
  have hN_Kerr : K_err ^ 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge_req
  have hN_ge_1024 : 2 ^ 10 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by norm_num : 10 ≤ 300)) hN_2_300
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_1024
    linarith
  have hN_ge_3 : (3 : ℝ) ≤ (N : ℝ) := by
    have : (1024 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_1024
    linarith
  have hH_ge_2 : 2 ≤ H := by
    have hcast : ((2 ^ 10 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_1024
    rw [Nat.cast_pow] at hcast
    have h2r : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2r] at hcast
    have hpow : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) = (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h2_le_rpow : (2 : ℝ) ≤ Real.rpow (N : ℝ) (1 / 10 : ℝ) := by
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hcast (by norm_num)
    exact (Nat.le_floor_iff (Real.rpow_nonneg hN_pos.le _)).mpr h2_le_rpow
  have hsqrtH_ge_1 : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt hH1
  have h1_div_sqrtH : 1 / Real.sqrt (H : ℝ) ≤ (1 : ℝ) := by
    rw [div_le_one (by linarith : (0 : ℝ) < Real.sqrt (H : ℝ))]
    exact hsqrtH_ge_1
  obtain ⟨Z, hZ_bd, hZ_null, hZ_ap, hZ_four⟩ :=
    hND N hN_X0 N (by omega) le_rfl hN_even (1 : ℝ) h1_div_sqrtH le_rfl
  let wND : ℕ → ℝ := fun n => if 3 ≤ n ∧ n ≤ N ∧ n.Prime then Real.log (n : ℝ) else 0
  have hwND_eq : ∀ n : ℕ, wND n = wOdd n := by
    intro n
    dsimp only [wND, wOdd, w]
    split_ifs <;> first | rfl | tauto
  have hZ_bd' : ∀ n : ℕ, 0 ≤ Z n ∧ Z n ≤ 3 * wOdd n := by
    intro n
    obtain ⟨h0, h1⟩ := hZ_bd n
    refine ⟨h0, ?_⟩
    have h2 : (2 + 1 : ℝ) * wND n = 3 * wOdd n := by
      rw [hwND_eq n]
      ring
    linarith
  have hZ_ap' : ∀ d : ℕ, 1 ≤ d → d ≤ H → ∀ r : ℕ, r < d → r.Coprime d →
      (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = r), Z n) =
        ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = r), wOdd n := by
    intro d hd1 hdH r hrd hcop
    have h := hZ_ap d hd1 hdH r hrd hcop
    have hsum_eq :
        (∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = r), wND n) =
          ∑ n ∈ (Finset.range (N + 1)).filter (fun n => n % d = r), wOdd n :=
      Finset.sum_congr rfl fun n _ => hwND_eq n
    exact h.trans hsum_eq
  have hZ_le_3w : ∀ k : ℕ, 0 ≤ Z k ∧ Z k ≤ 3 * w k := by
    intro k
    obtain ⟨h0, h1⟩ := hZ_bd' k
    refine ⟨h0, le_trans h1 ?_⟩
    have hw_nn : 0 ≤ w k := by
      dsimp only [w]
      split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    have hwOdd_le : wOdd k ≤ w k := by
      dsimp only [wOdd]
      split_ifs
      · exact le_rfl
      · exact hw_nn
    linarith
  have hF_eq_Fnd : ∀ (f : ℕ → ℝ) (t : ℝ),
      F N f t = ∑ n ∈ Finset.range (N + 1),
        (f n : ℂ) * Complex.exp (((2 * Real.pi * t * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro f t
    dsimp only [F, e]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2
    congr 1
    exact congrArg Complex.ofReal (by ring : 2 * Real.pi * ((n : ℝ) * t) = 2 * Real.pi * t * (n : ℝ))
  have hSF_wOdd : ∀ t : ℝ, ‖S N t - F N wOdd t‖ ≤ 1 := by
    intro t
    have hdiff_sum : S N t - F N wOdd t =
        ∑ k ∈ Finset.range (N + 1), ((w k - wOdd k : ℝ) : ℂ) * e ((k : ℝ) * t) := by
      dsimp only [S, F]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.ofReal_sub]
      ring
    have h2_in : 2 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : S N t - F N wOdd t = ((Real.log 2 : ℝ) : ℂ) * e ((2 : ℕ) * t) := by
      rw [hdiff_sum]
      rw [Finset.sum_eq_single 2]
      · have hw2 : w 2 = Real.log 2 := by
          dsimp only [w]
          split_ifs with hp
          · norm_num
          · exact (hp Nat.prime_two).elim
        have hwOdd2 : wOdd 2 = 0 := by
          dsimp only [wOdd]
          split_ifs with hk
          · omega
          · rfl
        rw [hw2, hwOdd2, sub_zero]
      · intro k hk hne2
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hzero : w k - wOdd k = 0 := by
          dsimp only [wOdd, w]
          split_ifs with hp hk3
          · exact sub_self _
          · exfalso
            have h2le : 2 ≤ k := hp.two_le
            exact hk3 ⟨by omega, hkN⟩
          · exact sub_self _
          · exact sub_self _
        rw [hzero, Complex.ofReal_zero, zero_mul]
      · intro hnot
        exact (hnot h2_in).elim
    rw [hsingle, norm_mul, Complex.norm_real]
    have he1 : ‖e ((2 : ℕ) * t)‖ = 1 := by
      dsimp only [e]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [he1, mul_one, Real.norm_eq_abs]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [abs_of_pos hlog2_pos]
    have hlog2_le : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlogN_ge_1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp_lt : Real.exp 1 < (N : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    have hlt : 1 < Real.log (N : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) hexp_lt
    linarith
  have hN1120_ge_1 : (1 : ℝ) ≤ (N : ℝ) ^ (11 / 20 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hsqrtNH_le : Real.sqrt ((N : ℝ) * (H : ℝ) / 1) ≤ (N : ℝ) ^ (11 / 20 : ℝ) := by
    have hH_le : (H : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    have hmul : (N : ℝ) * (H : ℝ) / 1 ≤ (N : ℝ) ^ (11 / 10 : ℝ) := by
      calc
        (N : ℝ) * (H : ℝ) / 1 = (N : ℝ) * (H : ℝ) := by ring
        _ ≤ (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hH_le hN_pos.le
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) + 1 / 10) := (Real.rpow_add hN_pos 1 (1 / 10)).symm
        _ = (N : ℝ) ^ (11 / 10 : ℝ) := by norm_num
    calc
      Real.sqrt ((N : ℝ) * (H : ℝ) / 1) ≤ Real.sqrt ((N : ℝ) ^ (11 / 10 : ℝ)) :=
        Real.sqrt_le_sqrt hmul
      _ = ((N : ℝ) ^ (11 / 10 : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (N : ℝ) ^ (11 / 20 : ℝ) := by
        rw [← Real.rpow_mul hN_pos.le]
        norm_num
  have hSF_diff : ∀ t : ℝ,
      ‖S N t - F N Z t‖ ≤ (C_nd + 1) * (N : ℝ) ^ (11 / 20 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
    intro t
    have htri : ‖S N t - F N Z t‖ ≤ ‖S N t - F N wOdd t‖ + ‖F N wOdd t - F N Z t‖ := by
      have heq : S N t - F N Z t = (S N t - F N wOdd t) + (F N wOdd t - F N Z t) := by ring
      rw [heq]
      exact norm_add_le _ _
    have hnd_t : ‖F N wOdd t - F N Z t‖ ≤
        C_nd * Real.sqrt ((N : ℝ) * (H : ℝ) / 1) * (Real.log (N : ℝ)) ^ 4 := by
      have h := hZ_four t
      rw [norm_sub_rev]
      have h1 : F N Z t = ∑ n ∈ Finset.range (N + 1),
          (Z n : ℂ) * Complex.exp (((2 * Real.pi * t * (n : ℝ) : ℝ) : ℂ) * Complex.I) :=
        hF_eq_Fnd Z t
      have h2 : F N wOdd t = ∑ n ∈ Finset.range (N + 1),
          (wND n : ℂ) * Complex.exp (((2 * Real.pi * t * (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [hF_eq_Fnd wOdd t]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hwND_eq n]
      rw [h1, h2]
      exact h
    have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (11 / 20 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
      have hlog4 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 4 := one_le_pow₀ hlogN_ge_1
      have h := mul_le_mul hN1120_ge_1 hlog4 (by norm_num) (by positivity)
      linarith
    have hterm2 : C_nd * Real.sqrt ((N : ℝ) * (H : ℝ) / 1) * (Real.log (N : ℝ)) ^ 4 ≤
        C_nd * (N : ℝ) ^ (11 / 20 : ℝ) * (Real.log (N : ℝ)) ^ 4 := by
      have h1 := mul_le_mul_of_nonneg_left hsqrtNH_le hC_nd.le
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsum1 := hSF_wOdd t
    linarith
  have hstab_bound := hStab N hN_stab Z hZ_le_3w hSF_diff
  have hQ0_le_Q1 : Q₀ ≤ Q₁ := RedAPrimorialShellAux.Q0_le_Q1 N hN_2_300
  have hA_sub : A N Q₀ (fun _ _ => 1) ⊆ A N Q₁ (fun _ _ => 1) := by
    intro t ht
    rcases ht with ⟨q, a, hq1, hqQ0, haq, hcop, habs⟩
    refine ⟨q, a, hq1, le_trans hqQ0 hQ0_le_Q1, haq, hcop, le_trans habs ?_⟩
    have hQ_real : (Q₀ : ℝ) ≤ (Q₁ : ℝ) := Nat.cast_le.mpr hQ0_le_Q1
    have hden_pos : (0 : ℝ) ≤ (q : ℝ) * (N : ℝ) := by positivity
    exact div_le_div_of_nonneg_right (by linarith) hden_pos
  have hA1_meas : MeasurableSet (A N Q₁ (fun _ _ => 1)) := RedAPrimorialShellAux.majorArc_measurable N Q₁
  have hA0_meas : MeasurableSet (A N Q₀ (fun _ _ => 1)) := RedAPrimorialShellAux.majorArc_measurable N Q₀
  have hshell_meas : MeasurableSet shell := hA1_meas.diff hA0_meas
  let gS : ℝ → ℂ := fun t => S N t ^ 2 * e (-(N : ℝ) * t)
  let gF : ℝ → ℂ := fun t => F N Z t ^ 2 * e (-(N : ℝ) * t)
  have hgS_cont : Continuous gS :=
    ((RedAPrimorialShellAux.continuous_trig_sum N w).pow 2).mul
      (RedAPrimorialShellAux.continuous_exp_phase (-(N : ℝ)))
  have hgF_cont : Continuous gF :=
    ((RedAPrimorialShellAux.continuous_trig_sum N Z).pow 2).mul
      (RedAPrimorialShellAux.continuous_exp_phase (-(N : ℝ)))
  have hIntA1 : IntervalIntegrable ((A N Q₁ (fun _ _ => 1)).indicator gS) MeasureTheory.volume (0 : ℝ) 1 :=
    RedAPrimorialShellAux.intervalIntegrable_indicator_of_continuous hgS_cont hA1_meas
  have hIntA0 : IntervalIntegrable ((A N Q₀ (fun _ _ => 1)).indicator gS) MeasureTheory.volume (0 : ℝ) 1 :=
    RedAPrimorialShellAux.intervalIntegrable_indicator_of_continuous hgS_cont hA0_meas
  have hIntShellS : IntervalIntegrable (shell.indicator gS) MeasureTheory.volume (0 : ℝ) 1 :=
    RedAPrimorialShellAux.intervalIntegrable_indicator_of_continuous hgS_cont hshell_meas
  have hIntShellF : IntervalIntegrable (shell.indicator gF) MeasureTheory.volume (0 : ℝ) 1 :=
    RedAPrimorialShellAux.intervalIntegrable_indicator_of_continuous hgF_cont hshell_meas
  have hshell_eq_sub :
      (intervalIntegral (shell.indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re =
        (intervalIntegral ((A N Q₁ (fun _ _ => 1)).indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re -
        (intervalIntegral ((A N Q₀ (fun _ _ => 1)).indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re := by
    have hfun : shell.indicator gS =
        fun t => (A N Q₁ (fun _ _ => 1)).indicator gS t - (A N Q₀ (fun _ _ => 1)).indicator gS t := by
      ext t
      by_cases h1 : t ∈ A N Q₁ (fun _ _ => 1)
      · by_cases h0 : t ∈ A N Q₀ (fun _ _ => 1)
        · have hnot : t ∉ shell := fun hs => hs.2 h0
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem h1, Set.indicator_of_mem h0, sub_self]
        · have hmem : t ∈ shell := ⟨h1, h0⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h1, Set.indicator_of_notMem h0, sub_zero]
      · have h0 : t ∉ A N Q₀ (fun _ _ => 1) := fun h => h1 (hA_sub h)
        have hnot : t ∉ shell := fun hs => h1 hs.1
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem h1, Set.indicator_of_notMem h0, sub_self]
    rw [hfun, intervalIntegral.integral_sub hIntA1 hIntA0, Complex.sub_re]
  have hshell_S_ge : c₁ * (N : ℝ) * ss N ≤
      (intervalIntegral (shell.indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re := by
    rw [hshell_eq_sub]
    exact hShellGap y hy_Y1
  have hdiff_int :
      (intervalIntegral (shell.indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re -
        (intervalIntegral (shell.indicator gF) (0 : ℝ) 1 MeasureTheory.volume).re ≤
        K_stab * (N : ℝ) ^ (3 / 4 : ℝ) := by
    have hfun : (fun t => shell.indicator gS t - shell.indicator gF t) =
        shell.indicator (fun t => (S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ) * t)) := by
      ext t
      by_cases ht : t ∈ shell
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        dsimp only [gS, gF]
        ring
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, sub_self]
    have heq :
        intervalIntegral (shell.indicator gS) (0 : ℝ) 1 MeasureTheory.volume -
          intervalIntegral (shell.indicator gF) (0 : ℝ) 1 MeasureTheory.volume =
        intervalIntegral (shell.indicator (fun t => (S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ) * t)))
          (0 : ℝ) 1 MeasureTheory.volume := by
      rw [← intervalIntegral.integral_sub hIntShellS hIntShellF, hfun]
    have hre :
        (intervalIntegral (shell.indicator gS) (0 : ℝ) 1 MeasureTheory.volume).re -
          (intervalIntegral (shell.indicator gF) (0 : ℝ) 1 MeasureTheory.volume).re =
        (intervalIntegral (shell.indicator (fun t => (S N t ^ 2 - F N Z t ^ 2) * e (-(N : ℝ) * t)))
          (0 : ℝ) 1 MeasureTheory.volume).re := by
      rw [← Complex.sub_re, heq]
    rw [hre]
    exact le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)) hstab_bound
  have hss_ge_1 : (1 : ℝ) ≤ ss N := (hss_ge N hN_ss hN_even).1
  have hKerr_le : K_stab * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (c₁ / 2) * (N : ℝ) * ss N := by
    have hceil : 2 * K_stab / c₁ ≤ (K_err : ℝ) := by
      have h1 : 2 * K_stab / c₁ ≤ (Nat.ceil (2 * K_stab / c₁) : ℝ) := Nat.le_ceil _
      have h2 : (K_err : ℝ) = (Nat.ceil (2 * K_stab / c₁) : ℝ) + 1 := by
        simp only [K_err, Nat.cast_add, Nat.cast_one]
      linarith
    have hK_le_N14 : (K_err : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hcast : ((K_err ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_Kerr
      rw [Nat.cast_pow] at hcast
      have hpow : ((K_err : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (K_err : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hcast (by norm_num)
    have h1 : 2 * K_stab / c₁ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := le_trans hceil hK_le_N14
    have h2 : K_stab ≤ (c₁ / 2) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hc₁.le
      rw [div_mul_cancel₀ (2 * K_stab) hc₁.ne'] at hmul
      linarith
    have h3 : K_stab * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (c₁ / 2) * (N : ℝ) := by
      calc
        K_stab * (N : ℝ) ^ (3 / 4 : ℝ)
          ≤ ((c₁ / 2) * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (c₁ / 2) * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
        _ = (c₁ / 2) * (N : ℝ) ^ ((1 / 4 : ℝ) + 3 / 4) := by
            rw [← Real.rpow_add hN_pos]
        _ = (c₁ / 2) * (N : ℝ) := by
            have hsum : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num
            rw [hsum, Real.rpow_one]
    have h4 : (c₁ / 2) * (N : ℝ) ≤ (c₁ / 2) * (N : ℝ) * ss N := by
      have hmul := mul_le_mul_of_nonneg_left hss_ge_1 (by positivity : (0 : ℝ) ≤ (c₁ / 2) * (N : ℝ))
      linarith
    exact le_trans h3 h4
  refine ⟨Z, hZ_bd', hZ_null, hZ_ap', ?_⟩
  change c₁ / 2 * (N : ℝ) * ss N ≤
    (intervalIntegral (shell.indicator gF) (0 : ℝ) 1 MeasureTheory.volume).re
  linarith
