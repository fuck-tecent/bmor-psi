import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Inner


theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l B₀ B : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ s.divisors.filter (fun m => B₀ < m ∧ m ≤ B),
          ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
            (((I.filter (fun r => r.Coprime D ∧ r % d = b % d)).card : ℝ) -
              ((I.card : ℝ) * (D.totient : ℝ)) / ((D : ℝ) * (d : ℝ)))) / (s : ℝ)
    (∃ K : ℝ, 0 < K ∧ ∀ X : ℕ,
      |∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius n : ℝ)| ≤ K * (X : ℝ)^(53/100 : ℝ)) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let B₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
        let B := ⌊min ((N : ℝ)^(1/5000 : ℝ))
          ((N : ℝ)^(3/50000 : ℝ) * (R : ℝ)^(2/5 : ℝ))⌋₊
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) B₀ B I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/40000 : ℝ))) := by
  dsimp only
  rintro ⟨K_M, hKM, hM⟩
  set δ : ℝ := 1 / 1000000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨C_div, hCdiv, hDiv⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow δ hδ
  obtain ⟨C_E, hCE, hEuler⟩ := AlpogeAquilaCutoffGap.euler_prod_le_const_rpow δ hδ
  obtain ⟨N₁, hN₁⟩ := AlpogeAquilaCutoffGap.exists_nat_rpow_ge ((100 : ℝ) ^ 42) (58/100 : ℝ)
    (by positivity) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := AlpogeAquilaCutoffGap.exists_nat_rpow_ge (4 : ℝ) (1/10000 : ℝ)
    (by norm_num) (by norm_num)
  set C : ℝ := 28 * K_M * C_E * C_div ^ 9 * (1 / δ) ^ 4 * (4 : ℝ) ^ (47/100 : ℝ)
  refine ⟨C, by positivity, max 4 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N hN _ a h V W R ha hh hha _ haL hhL _ _ _ hR _
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 3 ≤ N)
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hL42_le_N : (Real.log (N : ℝ)) ^ 42 ≤ (N : ℝ) := by
    have hlog := AlpogeAquilaCutoffGap.log_le_inv_mul_rpow (1/100 : ℝ) (by norm_num) hN1
    have h100 : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ (1/100 : ℝ) := by
      have : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
      rwa [this] at hlog
    have hpow : (Real.log (N : ℝ)) ^ 42 ≤ (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := by
      calc (Real.log (N : ℝ)) ^ 42
          ≤ (100 * (N : ℝ) ^ (1/100 : ℝ)) ^ 42 := pow_le_pow_left₀ (by linarith) h100 42
        _ = (100 : ℝ) ^ 42 * ((N : ℝ) ^ (1/100 : ℝ)) ^ 42 := mul_pow _ _ 42
        _ = (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := by
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have h58 := hN₁ N hN_N1
    calc (Real.log (N : ℝ)) ^ 42
        ≤ (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := hpow
      _ ≤ (N : ℝ) ^ (58/100 : ℝ) * (N : ℝ) ^ (42/100 : ℝ) :=
          mul_le_mul_of_nonneg_right h58 (by positivity)
      _ = (N : ℝ) := by
          rw [← Real.rpow_add hNpos]
          norm_num
  have ha_le_N : a ≤ N := by
    have : (a : ℝ) ≤ (N : ℝ) := le_trans haL hL42_le_N
    exact_mod_cast this
  have hh_le_N : h ≤ N := by
    have h15 : (Real.log (N : ℝ)) ^ 15 ≤ (Real.log (N : ℝ)) ^ 42 :=
      pow_le_pow_right₀ hL1 (by norm_num)
    have : (h : ℝ) ≤ (N : ℝ) := le_trans hhL (le_trans h15 hL42_le_N)
    exact_mod_cast this
  set U := ⌊(N : ℝ) ^ (1/100 : ℝ)⌋₊
  set M := ⌊(N : ℝ) ^ (11/20 : ℝ)⌋₊
  set J := ⌊(N : ℝ) ^ (1/2000 : ℝ)⌋₊
  set K := ⌊(N : ℝ) ^ (1/250 : ℝ)⌋₊
  set G := ⌊(N : ℝ) ^ (1/10000 : ℝ)⌋₊
  set H := ⌊(N : ℝ) ^ (1/10 : ℝ)⌋₊
  set B₀ := ⌊(N : ℝ) ^ (1/20000 : ℝ)⌋₊
  set B := ⌊min ((N : ℝ) ^ (1/5000 : ℝ)) ((N : ℝ) ^ (3/50000 : ℝ) * (R : ℝ) ^ (2/5 : ℝ))⌋₊
  by_cases hB_empty : B ≤ B₀
  · have hzero : (∑ q ∈ (Finset.Icc 1 ((N - 1) / (a * R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ) ^ (49/100 : ℝ) < (q : ℝ)),
        ∑ t ∈ ((Finset.Icc 1 ((N - 1) / (a * R))).filter (fun q : ℕ =>
            q.Coprime N ∧ (N : ℝ) ^ (49/100 : ℝ) < (q : ℝ))).filter
            (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
          ∑ v ∈ q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
            ∑ z ∈ t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
              ∑ x ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                  x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
                ∑ y ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                    x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
                    K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                    (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
                    (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
                  (∑ d ∈ (q / v).divisors.filter (fun d =>
                      U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                        (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
                    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)) *
                  (∑ d ∈ (t / z).divisors.filter (fun d =>
                      U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                        (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
                    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)) *
                  ((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
                  ((ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) *
                  ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
                      (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
                      (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
                    ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
                      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                        (((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                            M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).filter
                            (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                          ((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                            M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).card : ℝ) *
                            ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
                    (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))) = 0 := by
      refine Finset.sum_eq_zero (fun q _ => Finset.sum_eq_zero (fun t _ =>
        Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun z _ =>
          Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))))))
      have hemp : ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        have := (Finset.mem_filter.mp hm).2
        omega
      rw [hemp]
      simp
    rw [hzero, abs_zero]
    positivity
  have hB0_lt_B : B₀ < B := by omega
  have hB1 : 1 ≤ B := by omega
  have hN10000 : (4 : ℝ) ≤ (N : ℝ) ^ (1/10000 : ℝ) := hN₂ N hN_N2
  have hG1 : 1 ≤ G := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ (1/10000 : ℝ) := by linarith
    exact Nat.le_floor this
  have hG_le : (G : ℝ) ≤ (N : ℝ) ^ (1/10000 : ℝ) := Nat.floor_le (by positivity)
  have hB_le_pow : (B : ℝ) ≤ (N : ℝ) ^ (1/5000 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (min_le_left _ _)
  have hB_le_R : (B : ℝ) ≤ (N : ℝ) ^ (3/50000 : ℝ) * (R : ℝ) ^ (2/5 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (min_le_right _ _)
  have hBG_le_pow : ((B * G : ℕ) : ℝ) ≤ (N : ℝ) ^ (3/10000 : ℝ) := by
    push_cast
    calc (B : ℝ) * (G : ℝ) ≤ (N : ℝ) ^ (1/5000 : ℝ) * (N : ℝ) ^ (1/10000 : ℝ) :=
          mul_le_mul hB_le_pow hG_le (by positivity) (by positivity)
      _ = (N : ℝ) ^ (3/10000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hBG_le_N : B * G ≤ N := by
    have h1 : ((B * G : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((B * G : ℕ) : ℝ) ≤ (N : ℝ) ^ (3/10000 : ℝ) := hBG_le_pow
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hJ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1/2000 : ℝ) ≤ (J : ℝ) := by
    have hlt : (N : ℝ) ^ (1/2000 : ℝ) - 1 < (J : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (1/2000 : ℝ))
      linarith
    have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1/2000 : ℝ) := by
      calc (2 : ℝ) ≤ (4 : ℝ) := by norm_num
        _ ≤ (N : ℝ) ^ (1/10000 : ℝ) := hN10000
        _ ≤ (N : ℝ) ^ (1/2000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    linarith
  have h2BG_le_J : 2 * (B * G) ≤ J := by
    have hN2000 : (4 : ℝ) * (N : ℝ) ^ (3/10000 : ℝ) ≤ (N : ℝ) ^ (1/2000 : ℝ) := by
      have h2 : (4 : ℝ) ≤ (N : ℝ) ^ (2/10000 : ℝ) :=
        le_trans hN10000 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      calc (4 : ℝ) * (N : ℝ) ^ (3/10000 : ℝ)
          ≤ (N : ℝ) ^ (2/10000 : ℝ) * (N : ℝ) ^ (3/10000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (N : ℝ) ^ (1/2000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hreal : ((2 * (B * G) : ℕ) : ℝ) ≤ (J : ℝ) := by
      push_cast
      have : (B : ℝ) * (G : ℝ) ≤ (N : ℝ) ^ (3/10000 : ℝ) := by exact_mod_cast hBG_le_pow
      linarith
    exact_mod_cast hreal
  set Q : Finset ℕ := (Finset.Icc 1 ((N - 1) / (a * R))).filter (fun q : ℕ =>
    q.Coprime N ∧ (N : ℝ) ^ (49/100 : ℝ) < (q : ℝ))
  have hQ_card : (Q.card : ℝ) ≤ (N : ℝ) / (R : ℝ) := by
    have h1 : Q.card ≤ (N - 1) / (a * R) := by
      calc Q.card ≤ (Finset.Icc 1 ((N - 1) / (a * R))).card := Finset.card_filter_le _ _
        _ = (N - 1) / (a * R) := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
    have h2 : ((N - 1) / (a * R)) * R ≤ N := by
      calc ((N - 1) / (a * R)) * R ≤ ((N - 1) / (a * R)) * (a * R) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left R ha)
        _ ≤ N - 1 := Nat.div_mul_le_self (N - 1) (a * R)
        _ ≤ N := Nat.sub_le N 1
    rw [le_div_iff₀ (by exact_mod_cast hR : (0 : ℝ) < (R : ℝ))]
    exact_mod_cast le_trans (Nat.mul_le_mul_right R h1) h2
  have hQ_mem : ∀ q ∈ Q, 1 ≤ q ∧ q ≤ N := by
    intro q hq
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    refine ⟨hIcc.1, le_trans hIcc.2 ?_⟩
    exact le_trans (Nat.div_le_self _ _) (Nat.sub_le N 1)
  set innerBound : ℝ :=
    C_div * (N : ℝ) ^ δ * (B : ℝ) *
      (C_div * (N : ℝ) ^ δ) *
      (C_div * ((N : ℝ) ^ 2) ^ δ) * (C_div * (N : ℝ) ^ δ) *
      (C_div * (N : ℝ) ^ δ) * (2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2) *
      (2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2) *
      (7 * K_M * C_E * (((N : ℝ) ^ 5) ^ δ) *
        ((4 : ℝ) ^ (47/100 : ℝ) * (B : ℝ) ^ (47/100 : ℝ) * (N : ℝ) ^ (-(188/1000000 : ℝ))))
  have hstep_inner : ∀ q ∈ Q,
      ∀ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
      ∀ v ∈ q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
      ∀ z ∈ t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
      let I := (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
        M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)
      |∑ x ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
        ∑ y ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          (∑ d ∈ (q / v).divisors.filter (fun d =>
              U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)) *
          (∑ d ∈ (t / z).divisors.filter (fun d =>
              U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)) *
          ((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
          ((ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) *
          ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
              (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
              (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((I.filter (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((I.card : ℝ) * ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))| ≤
        (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound := by
    intro q hq t ht v hv z hz
    dsimp only
    have ⟨hq1, hqN⟩ := hQ_mem q hq
    have ⟨ht1, htN⟩ := hQ_mem t (Finset.mem_filter.mp ht).1
    have hqt_ne : q ≠ t := by
      have hht := (Finset.mem_filter.mp ht).2.2
      omega
    obtain ⟨L_I, U_I, hI_eq⟩ := AlpogeAquilaCutoffGap.interval_I_is_Ico R M q v t z a N
      (by omega) ha hq1 ht1
    have hI_cl : (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
        M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N) = Finset.Ico L_I U_I := by
      convert hI_eq using 1
    set Av := ∑ d ∈ (q / v).divisors.filter (fun d =>
        U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
          (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)
    set Az := ∑ d ∈ (t / z).divisors.filter (fun d =>
        U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
          (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)
    have hAv : |Av| ≤ C_div * (N : ℝ) ^ δ := by
      have hv_dvd : v ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hv).1
      have hv_pos : 1 ≤ v := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hv).1
      have hqv1 : 1 ≤ q / v := Nat.div_pos (Nat.le_of_dvd hq1 hv_dvd) hv_pos
      have hqvN : q / v ≤ N := le_trans (Nat.div_le_self q v) hqN
      calc |Av| ≤ ∑ d ∈ (q / v).divisors.filter (fun d =>
              U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
            |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (q / v).divisors.filter (fun d =>
              U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun d _ => ?_)
            rw [abs_mul]
            have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have h2 : |(ArithmeticFunction.moebius ((q / v) / d) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (q / v) / d)
            calc |(ArithmeticFunction.moebius d : ℝ)| * |(ArithmeticFunction.moebius ((q / v) / d) : ℝ)|
                ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := mul_one 1
        _ ≤ ((q / v).divisors.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ ≤ C_div * ((q / v : ℕ) : ℝ) ^ δ := hDiv (q / v) hqv1
        _ ≤ C_div * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqvN) (le_of_lt hδ))
              (le_of_lt hCdiv)
    have hAz : |Az| ≤ C_div * (N : ℝ) ^ δ := by
      have hz_dvd : z ∣ t := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hz).1
      have hz_pos : 1 ≤ z := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hz).1
      have htz1 : 1 ≤ t / z := Nat.div_pos (Nat.le_of_dvd ht1 hz_dvd) hz_pos
      have htzN : t / z ≤ N := le_trans (Nat.div_le_self t z) htN
      calc |Az| ≤ ∑ d ∈ (t / z).divisors.filter (fun d =>
              U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
            |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (t / z).divisors.filter (fun d =>
              U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun d _ => ?_)
            rw [abs_mul]
            have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have h2 : |(ArithmeticFunction.moebius ((t / z) / d) : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (t / z) / d)
            calc |(ArithmeticFunction.moebius d : ℝ)| * |(ArithmeticFunction.moebius ((t / z) / d) : ℝ)|
                ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
              _ = 1 := mul_one 1
        _ ≤ ((t / z).divisors.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast Finset.card_filter_le _ _
        _ ≤ C_div * ((t / z : ℕ) : ℝ) ^ δ := hDiv (t / z) htz1
        _ ≤ C_div * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htzN) (le_of_lt hδ))
              (le_of_lt hCdiv)
    have hpull : (∑ x ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
        ∑ y ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
          Av * Az *
          ((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
          ((ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) *
          ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
              (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
              (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                    M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).filter
                    (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                    M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).card : ℝ) *
                    ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))) =
        (Av * Az) *
        ∑ x ∈ (AlpogeAquilaCutoffGap.S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
          ∑ y ∈ (AlpogeAquilaCutoffGap.S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
            AlpogeAquilaCutoffGap.w_fn x * AlpogeAquilaCutoffGap.w_fn y *
              AlpogeAquilaCutoffGap.F_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B₀ B (Finset.Ico L_I U_I) := by
      have hS_q : (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2) =
          (AlpogeAquilaCutoffGap.S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2) := by
        ext x; simp only [AlpogeAquilaCutoffGap.S_fn, Finset.mem_filter]
      rw [hS_q]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      have hS_t : (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) =
          (AlpogeAquilaCutoffGap.S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) := by
        ext y; simp only [AlpogeAquilaCutoffGap.S_fn, Finset.mem_filter]
      rw [hS_t]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      have hFeq : ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
              (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
              (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                    M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).filter
                    (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                    M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).card : ℝ) *
                    ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ)) =
          AlpogeAquilaCutoffGap.F_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B₀ B (Finset.Ico L_I U_I) := by
        unfold AlpogeAquilaCutoffGap.F_fn
        dsimp only
        rw [hI_cl]
      rw [hFeq]
      unfold AlpogeAquilaCutoffGap.w_fn
      ring
    rw [hpull, abs_mul, abs_mul]
    have hxy := AlpogeAquilaCutoffGap.inner_xy_sum_bound hKM hCE hCdiv hδ hM hEuler hDiv
      N a h q t J K G R B₀ B L_I U_I (by omega) ha hh hha hq1 ht1 hqt_ne hG1 hR hB0_lt_B h2BG_le_J
    have hxy_le : ((max q t - min q t).divisors.card : ℝ) * (B : ℝ) *
        (C_div * (B : ℝ) ^ δ) *
        ((h * N).divisors.card : ℝ) * (C_div * (B : ℝ) ^ δ) *
        (C_div * ((B * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        (2 * (Real.log (N : ℝ)) ^ 2) *
        (7 * K_M * C_E * (((B * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * ((B * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) ≤ innerBound := by
      have hqt_pos : 1 ≤ max q t - min q t := by
        rcases lt_or_gt_of_ne hqt_ne with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]; omega
        · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]; omega
      have hqt_le_N : max q t - min q t ≤ N := by
        have : max q t ≤ N := max_le hqN htN
        omega
      have hd_qt : ((max q t - min q t).divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
        le_trans (hDiv _ hqt_pos)
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqt_le_N) (le_of_lt hδ))
            (le_of_lt hCdiv))
      have hB_le_N : (B : ℝ) ≤ (N : ℝ) := by
        calc (B : ℝ) ≤ ((B * G : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right B hG1
          _ ≤ (N : ℝ) := by exact_mod_cast hBG_le_N
      have hd_B : C_div * (B : ℝ) ^ δ ≤ C_div * (N : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hB_le_N (le_of_lt hδ)) (le_of_lt hCdiv)
      have hd_hN : ((h * N).divisors.card : ℝ) ≤ C_div * ((N : ℝ) ^ 2) ^ δ := by
        have hhN_nat : h * N ≤ N * N := Nat.mul_le_mul_right N hh_le_N
        have hhN_le : ((h * N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
          have h1 : ((h * N : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast hhN_nat
          rw [sq]
          exact_mod_cast hhN_nat
        exact le_trans (hDiv (h * N) (Nat.mul_pos hh (by omega)))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhN_le (le_of_lt hδ)) (le_of_lt hCdiv))
      have hd_BG : C_div * ((B * G : ℕ) : ℝ) ^ δ ≤ C_div * (N : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBG_le_N) (le_of_lt hδ)) (le_of_lt hCdiv)
      have hlog_le : 2 * (Real.log (N : ℝ)) ^ 2 ≤ 2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2 := by
        have hl := AlpogeAquilaCutoffGap.log_le_inv_mul_rpow δ hδ hN1
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hl 2) (by norm_num)
      have hP5_le : (((B * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ ≤ ((N : ℝ) ^ 5) ^ δ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hδ)
        have h1 : (B * G : ℕ) * (a * q * N) * N ≤ N * (N * N * N) * N := by
          refine Nat.mul_le_mul_right N (Nat.mul_le_mul hBG_le_N ?_)
          exact Nat.mul_le_mul_right N (Nat.mul_le_mul ha_le_N hqN)
        have h2 : N * (N * N * N) * N = N ^ 5 := by ring
        rw [h2] at h1
        exact_mod_cast h1
      have hJ_rpow : ((J : ℝ) / (2 * ((B * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) ≤
          (4 : ℝ) ^ (47/100 : ℝ) * (B : ℝ) ^ (47/100 : ℝ) * (N : ℝ) ^ (-(188/1000000 : ℝ)) := by
        have hbase : (N : ℝ) ^ (4/10000 : ℝ) / (4 * (B : ℝ)) ≤ (J : ℝ) / (2 * ((B * G : ℕ) : ℝ)) := by
          have hBG_pos : (0 : ℝ) < 2 * ((B * G : ℕ) : ℝ) := by positivity
          have h4B_pos : (0 : ℝ) < 4 * (B : ℝ) := by positivity
          rw [div_le_div_iff₀ h4B_pos hBG_pos]
          push_cast
          have hmul : (N : ℝ) ^ (4/10000 : ℝ) * (N : ℝ) ^ (1/10000 : ℝ) = (N : ℝ) ^ (1/2000 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          calc (N : ℝ) ^ (4/10000 : ℝ) * (2 * ((B : ℝ) * (G : ℝ)))
              ≤ (N : ℝ) ^ (4/10000 : ℝ) * (2 * ((B : ℝ) * (N : ℝ) ^ (1/10000 : ℝ))) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_le (by positivity)) (by norm_num))
                  (by positivity)
            _ = 2 * (B : ℝ) * ((N : ℝ) ^ (4/10000 : ℝ) * (N : ℝ) ^ (1/10000 : ℝ)) := by ring
            _ = (1 / 2 * (N : ℝ) ^ (1/2000 : ℝ)) * (4 * (B : ℝ)) := by rw [hmul]; ring
            _ ≤ (J : ℝ) * (4 * (B : ℝ)) := mul_le_mul_of_nonneg_right hJ_ge_half (by positivity)
        have h1 : ((J : ℝ) / (2 * ((B * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) ≤
            ((N : ℝ) ^ (4/10000 : ℝ) / (4 * (B : ℝ))) ^ (-(47/100 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
        refine le_trans h1 (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity),
            inv_div, Real.mul_rpow (by norm_num) (by positivity),
            div_eq_mul_inv, ← Real.rpow_neg (by positivity),
            ← Real.rpow_mul (by positivity)]
        norm_num
      dsimp only [innerBound]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine mul_le_mul ?_ hlog_le (by positivity) (by positivity)
        refine mul_le_mul ?_ hlog_le (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_BG (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_B (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_hN (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_B (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hd_qt (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hP5_le (by positivity)) hJ_rpow (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul hAv hAz (abs_nonneg _) (by positivity))
      (le_trans hxy hxy_le) (abs_nonneg _) (by positivity)
  have htotal : |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
        ∑ v ∈ q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
        ∑ z ∈ t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
          let I := (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
            M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)
          ∑ x ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
              x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
            ∑ y ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
                K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
                (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
              (∑ d ∈ (q / v).divisors.filter (fun d =>
                  U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                    (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
                (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)) *
              (∑ d ∈ (t / z).divisors.filter (fun d =>
                  U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                    (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
                (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)) *
              ((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
              ((ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) *
              ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
                  (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
                  (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
                ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
                  ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                    (((I.filter (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                      ((I.card : ℝ) * ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
                (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))| ≤
      ((N : ℝ) / (R : ℝ)) * ((N : ℝ) / (R : ℝ)) *
        (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ q ∈ Q, |∑ t ∈ Q.filter _, _|
        ≤ ∑ q ∈ Q, ((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          have ⟨hq1, hqN⟩ := hQ_mem q hq
          have hv_card : ((q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) ≤
              C_div * (N : ℝ) ^ δ := by
            calc ((q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ)
                ≤ (q.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
              _ ≤ C_div * (q : ℝ) ^ δ := hDiv q hq1
              _ ≤ C_div * (N : ℝ) ^ δ :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqN) (le_of_lt hδ))
                    (le_of_lt hCdiv)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)), |∑ v ∈ _, _|
              ≤ ∑ _t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
                  (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                have ⟨ht1, htN⟩ := hQ_mem t (Finset.mem_filter.mp ht).1
                have hz_card : ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) ≤
                    C_div * (N : ℝ) ^ δ := by
                  calc ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ)
                      ≤ (t.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
                    _ ≤ C_div * (t : ℝ) ^ δ := hDiv t ht1
                    _ ≤ C_div * (N : ℝ) ^ δ :=
                        mul_le_mul_of_nonneg_left
                          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htN) (le_of_lt hδ))
                          (le_of_lt hCdiv)
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                calc ∑ v ∈ q.divisors.filter _, |∑ z ∈ _, _|
                    ≤ ∑ _v ∈ q.divisors.filter _,
                        ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) *
                          ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound) := by
                      refine Finset.sum_le_sum (fun v hv => ?_)
                      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                      calc ∑ z ∈ t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
                              |∑ x ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                                  x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
                                ∑ y ∈ (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
                                    x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
                                    K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
                                    (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
                                    (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
                                  (∑ d ∈ (q / v).divisors.filter (fun d =>
                                      U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
                                        (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
                                    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)) *
                                  (∑ d ∈ (t / z).divisors.filter (fun d =>
                                      U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
                                        (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
                                    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)) *
                                  ((ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2) *
                                  ((ArithmeticFunction.moebius y.1 : ℝ) * ArithmeticFunction.vonMangoldt y.2) *
                                  ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
                                      (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
                                      (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
                                    ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m => B₀ < m ∧ m ≤ B),
                                      ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                                        (((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                                            M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).filter
                                            (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                                          ((((Finset.Ico R (2 * R)).filter (fun r : ℕ =>
                                            M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)).card : ℝ) *
                                            ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
                                    (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))|
                          ≤ ∑ _z ∈ t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N),
                              (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound :=
                            Finset.sum_le_sum (fun z hz => hstep_inner q hq t ht v hv z hz)
                        _ = ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) *
                              ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound) := by
                            rw [Finset.sum_const, nsmul_eq_mul]
                  _ = ((q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) *
                        ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) *
                        ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound) := by
                      rw [Finset.sum_const, nsmul_eq_mul]; ring
                  _ ≤ (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) *
                        ((C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul hv_card hz_card (by positivity) (by positivity))
                        (by positivity)
                  _ = (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by ring
            _ = ((Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q))).card : ℝ) *
                  ((C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N : ℝ) / (R : ℝ)) * ((C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact le_trans (by exact_mod_cast Finset.card_filter_le _ _) hQ_card
            _ = ((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by ring
      _ = (Q.card : ℝ) * (((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (R : ℝ)) * (((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) :=
          mul_le_mul_of_nonneg_right hQ_card (by positivity)
      _ = ((N : ℝ) / (R : ℝ)) * ((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by ring
  refine le_trans htotal ?_
  have hBR : (B : ℝ) * (B : ℝ) ^ (47/100 : ℝ) / (R : ℝ) ≤ (N : ℝ) ^ (441/5000000 : ℝ) := by
    have hB_pow : (B : ℝ) * (B : ℝ) ^ (47/100 : ℝ) = (B : ℝ) ^ (147/100 : ℝ) := by
      conv_lhs => lhs; rw [← Real.rpow_one (B : ℝ)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (B : ℝ))]
      norm_num
    rw [hB_pow]
    have h1 : (B : ℝ) ^ (147/100 : ℝ) ≤ (N : ℝ) ^ (441/5000000 : ℝ) * (R : ℝ) ^ (294/500 : ℝ) := by
      calc (B : ℝ) ^ (147/100 : ℝ)
          ≤ ((N : ℝ) ^ (3/50000 : ℝ) * (R : ℝ) ^ (2/5 : ℝ)) ^ (147/100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hB_le_R (by norm_num)
        _ = ((N : ℝ) ^ (3/50000 : ℝ)) ^ (147/100 : ℝ) * ((R : ℝ) ^ (2/5 : ℝ)) ^ (147/100 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (N : ℝ) ^ (441/5000000 : ℝ) * (R : ℝ) ^ (294/500 : ℝ) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
            norm_num
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hR_le : (R : ℝ) ^ (294/500 : ℝ) ≤ (R : ℝ) := by
      calc (R : ℝ) ^ (294/500 : ℝ) ≤ (R : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
        _ = (R : ℝ) := Real.rpow_one _
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (R : ℝ))]
    calc (B : ℝ) ^ (147/100 : ℝ)
        ≤ (N : ℝ) ^ (441/5000000 : ℝ) * (R : ℝ) ^ (294/500 : ℝ) := h1
      _ ≤ (N : ℝ) ^ (441/5000000 : ℝ) * (R : ℝ) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
  have hpow2 : ((N : ℝ) ^ 2) ^ δ = (N : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  have hpow5 : ((N : ℝ) ^ 5) ^ δ = (N : ℝ) ^ (5 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  have hN_collect : ((N : ℝ) / (R : ℝ)) * ((N : ℝ) / (R : ℝ)) *
        (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound =
      C * ((N : ℝ) ^ 2 / (R : ℝ)) * ((B : ℝ) * (B : ℝ) ^ (47/100 : ℝ) / (R : ℝ)) *
        ((N : ℝ) ^ (-(188/1000000 : ℝ)) * (N : ℝ) ^ (19 * δ)) := by
    dsimp only [innerBound, C]
    rw [hpow2, hpow5]
    have h19 : (N : ℝ) ^ (19 * δ) =
        ((N : ℝ) ^ δ) ^ 12 * (N : ℝ) ^ (2 * δ) * (N : ℝ) ^ (5 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1; push_cast; ring
    rw [h19]
    ring
  rw [hN_collect]
  have hexp : (N : ℝ) ^ (441/5000000 : ℝ) * ((N : ℝ) ^ (-(188/1000000 : ℝ)) * (N : ℝ) ^ (19 * δ)) ≤
      (N : ℝ) ^ (-(1/40000 : ℝ)) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [δ]
  calc C * ((N : ℝ) ^ 2 / (R : ℝ)) * ((B : ℝ) * (B : ℝ) ^ (47/100 : ℝ) / (R : ℝ)) *
        ((N : ℝ) ^ (-(188/1000000 : ℝ)) * (N : ℝ) ^ (19 * δ))
      ≤ C * ((N : ℝ) ^ 2 / (R : ℝ)) * (N : ℝ) ^ (441/5000000 : ℝ) *
          ((N : ℝ) ^ (-(188/1000000 : ℝ)) * (N : ℝ) ^ (19 * δ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBR (by positivity)) (by positivity)
    _ = C * ((N : ℝ) ^ 2 / (R : ℝ)) *
          ((N : ℝ) ^ (441/5000000 : ℝ) * ((N : ℝ) ^ (-(188/1000000 : ℝ)) * (N : ℝ) ^ (19 * δ))) := by ring
    _ ≤ C * ((N : ℝ) ^ 2 / (R : ℝ)) * (N : ℝ) ^ (-(1/40000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

