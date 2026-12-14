import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLeftGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLeftGap.Inner

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLeftGap : (by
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
    let F := fun (N a q t D k l B : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ s.divisors.filter (fun m =>
          B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p^m.factorization p ∣ l),
              p^m.factorization p) ≤ ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊),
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
        let B := max ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
          ⌊min ((N : ℝ)^(1/5000 : ℝ))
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
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) B I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/40000 : ℝ))) := by
  dsimp only
  rintro ⟨K_M, hKM, hM⟩
  set δ : ℝ := 1 / 10000000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨C_div, hCdiv, hDiv⟩ := AlpogeAquilaLeftGap.card_divisors_le_const_rpow δ hδ
  obtain ⟨C_E, hCE, hEuler⟩ := AlpogeAquilaLeftGap.euler_prod_le_const_rpow δ hδ
  obtain ⟨N₁, hN₁⟩ := AlpogeAquilaLeftGap.exists_nat_rpow_ge ((100 : ℝ) ^ 42) (58/100 : ℝ)
    (by positivity) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := AlpogeAquilaLeftGap.exists_nat_rpow_ge (4 : ℝ) (1/10000 : ℝ)
    (by norm_num) (by norm_num)
  set C : ℝ := 56 * K_M * C_E * C_div ^ 8 * (1 / δ) ^ 5 * (4 : ℝ) ^ (47/100 : ℝ)
  refine ⟨C, by positivity, max 4 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N hN _ a h V W R ha hh _ _ haL _ _ _ _ hR _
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
    have := Real.log_le_log (Real.exp_pos 1) h3; rwa [Real.log_exp] at this
  have hL42_le_N : (Real.log (N : ℝ)) ^ 42 ≤ (N : ℝ) := by
    have hlog := AlpogeAquilaLeftGap.log_le_inv_mul_rpow (1/100 : ℝ) (by norm_num) hN1
    have h100 : Real.log (N : ℝ) ≤ 100 * (N : ℝ) ^ (1/100 : ℝ) := by
      have : (1 : ℝ) / (1 / 100 : ℝ) = 100 := by norm_num
      rwa [this] at hlog
    have hpow : (Real.log (N : ℝ)) ^ 42 ≤ (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := by
      calc (Real.log (N : ℝ)) ^ 42
          ≤ (100 * (N : ℝ) ^ (1/100 : ℝ)) ^ 42 := pow_le_pow_left₀ (by linarith) h100 42
        _ = (100 : ℝ) ^ 42 * ((N : ℝ) ^ (1/100 : ℝ)) ^ 42 := mul_pow _ _ 42
        _ = (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    calc (Real.log (N : ℝ)) ^ 42
        ≤ (100 : ℝ) ^ 42 * (N : ℝ) ^ (42/100 : ℝ) := hpow
      _ ≤ (N : ℝ) ^ (58/100 : ℝ) * (N : ℝ) ^ (42/100 : ℝ) :=
          mul_le_mul_of_nonneg_right (hN₁ N hN_N1) (by positivity)
      _ = (N : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have ha_le_N : a ≤ N := by exact_mod_cast le_trans haL hL42_le_N
  set U := ⌊(N : ℝ) ^ (1/100 : ℝ)⌋₊
  set M := ⌊(N : ℝ) ^ (11/20 : ℝ)⌋₊
  set J := ⌊(N : ℝ) ^ (1/2000 : ℝ)⌋₊
  set K := ⌊(N : ℝ) ^ (1/250 : ℝ)⌋₊
  set G := ⌊(N : ℝ) ^ (1/10000 : ℝ)⌋₊
  set H := ⌊(N : ℝ) ^ (1/10 : ℝ)⌋₊
  set B_S := ⌊(N : ℝ) ^ (21/200000 : ℝ)⌋₊
  set B := max B_S ⌊min ((N : ℝ) ^ (1/5000 : ℝ)) ((N : ℝ) ^ (3/50000 : ℝ) * (R : ℝ) ^ (2/5 : ℝ))⌋₊
  have hN10000 : (4 : ℝ) ≤ (N : ℝ) ^ (1/10000 : ℝ) := hN₂ N hN_N2
  have hG1 : 1 ≤ G := Nat.le_floor (by linarith)
  have hBS1 : 1 ≤ B_S := by
    have : (4 : ℝ) ≤ (N : ℝ) ^ (21/200000 : ℝ) :=
      le_trans hN10000 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
    exact Nat.le_floor (by linarith)
  have hB1 : 1 ≤ B := le_trans hBS1 (le_max_left _ _)
  have hG_le : (G : ℝ) ≤ (N : ℝ) ^ (1/10000 : ℝ) := Nat.floor_le (by positivity)
  have hBS_le : (B_S : ℝ) ≤ (N : ℝ) ^ (21/200000 : ℝ) := Nat.floor_le (by positivity)
  have hBSG_le_pow : ((B_S * G : ℕ) : ℝ) ≤ (N : ℝ) ^ (41/200000 : ℝ) := by
    push_cast
    calc (B_S : ℝ) * (G : ℝ) ≤ (N : ℝ) ^ (21/200000 : ℝ) * (N : ℝ) ^ (1/10000 : ℝ) :=
          mul_le_mul hBS_le hG_le (by positivity) (by positivity)
      _ = (N : ℝ) ^ (41/200000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hBSG_le_N : B_S * G ≤ N := by
    have h1 : ((B_S * G : ℕ) : ℝ) ≤ (N : ℝ) := by
      calc ((B_S * G : ℕ) : ℝ) ≤ (N : ℝ) ^ (41/200000 : ℝ) := hBSG_le_pow
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast h1
  have hJ_ge_half : (1 / 2 : ℝ) * (N : ℝ) ^ (1/2000 : ℝ) ≤ (J : ℝ) := by
    have hlt : (N : ℝ) ^ (1/2000 : ℝ) - 1 < (J : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) ^ (1/2000 : ℝ)); linarith
    have hge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1/2000 : ℝ) :=
      le_trans (by norm_num : (2 : ℝ) ≤ 4)
        (le_trans hN10000 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)))
    linarith
  have h2BSG_le_J : 2 * (B_S * G) ≤ J := by
    have hN2000 : (4 : ℝ) * (N : ℝ) ^ (41/200000 : ℝ) ≤ (N : ℝ) ^ (1/2000 : ℝ) := by
      have h2 : (4 : ℝ) ≤ (N : ℝ) ^ (59/200000 : ℝ) :=
        le_trans hN10000 (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
      calc (4 : ℝ) * (N : ℝ) ^ (41/200000 : ℝ)
          ≤ (N : ℝ) ^ (59/200000 : ℝ) * (N : ℝ) ^ (41/200000 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (N : ℝ) ^ (1/2000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hreal : ((2 * (B_S * G) : ℕ) : ℝ) ≤ (J : ℝ) := by
      push_cast
      have : (B_S : ℝ) * (G : ℝ) ≤ (N : ℝ) ^ (41/200000 : ℝ) := by exact_mod_cast hBSG_le_pow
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
    exact ⟨hIcc.1, le_trans hIcc.2 (le_trans (Nat.div_le_self _ _) (Nat.sub_le N 1))⟩
  set innerBound : ℝ :=
    C_div * (N : ℝ) ^ δ * (N : ℝ) ^ (21/200000 : ℝ) *
      (C_div * (N : ℝ) ^ δ) *
      (R : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * ((1 / δ) * (N : ℝ) ^ δ)) *
      (C_div * (N : ℝ) ^ δ) * (2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2) *
      (2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2) *
      (7 * K_M * C_E * (((N : ℝ) ^ 5) ^ δ) *
        ((4 : ℝ) ^ (47/100 : ℝ) * (N : ℝ) ^ (-(2773/20000000 : ℝ))))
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
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m =>
              B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ y.1 * y.2),
                  p ^ m.factorization p) ≤ B_S),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((I.filter (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((I.card : ℝ) * ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))| ≤
        (C_div * (N : ℝ) ^ δ) * (C_div * (N : ℝ) ^ δ) * innerBound := by
    intro q hq t ht v hv z hz
    dsimp only
    have ⟨hq1, hqN⟩ := hQ_mem q hq
    have ⟨ht1, htN⟩ := hQ_mem t (Finset.mem_filter.mp ht).1
    have hqt_ne : q ≠ t := by have := (Finset.mem_filter.mp ht).2.2; omega
    set I_cur : Finset ℕ := (Finset.Ico R (2 * R)).filter (fun r : ℕ =>
      M < (q / v) * r ∧ M < (t / z) * r ∧ a * r * q < N ∧ a * r * t < N)
    have hI_lt : ∀ r ∈ I_cur, a * r * t < N := fun r hr => (Finset.mem_filter.mp hr).2.2.2.2
    have hI_card : (I_cur.card : ℝ) ≤ (R : ℝ) := by
      have h1 : I_cur.card ≤ (Finset.Ico R (2 * R)).card := Finset.card_filter_le _ _
      have h2 : (Finset.Ico R (2 * R)).card = R := by rw [Nat.card_Ico]; omega
      exact_mod_cast h2 ▸ h1
    set Av := ∑ d ∈ (q / v).divisors.filter (fun d =>
        U < d ∧ U < (q / v) / d ∧ d.Coprime h ∧ ((q / v) / d).Coprime h ∧
          (N : ℝ) ^ (47/100 : ℝ) < ((v * d : ℕ) : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)
    set Az := ∑ d ∈ (t / z).divisors.filter (fun d =>
        U < d ∧ U < (t / z) / d ∧ d.Coprime h ∧ ((t / z) / d).Coprime h ∧
          (N : ℝ) ^ (47/100 : ℝ) < ((z * d : ℕ) : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)
    have hAv : |Av| ≤ C_div * (N : ℝ) ^ δ := by
      have hqv1 : 1 ≤ q / v := Nat.div_pos (Nat.le_of_dvd hq1 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hv).1))
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hv).1)
      have hqvN : q / v ≤ N := le_trans (Nat.div_le_self q v) hqN
      calc |Av| ≤ ∑ d ∈ (q / v).divisors.filter _,
            |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q / v) / d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (q / v).divisors.filter _, (1 : ℝ) := by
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
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_filter_le _ _
        _ ≤ C_div * ((q / v : ℕ) : ℝ) ^ δ := hDiv (q / v) hqv1
        _ ≤ C_div * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqvN) (le_of_lt hδ)) (le_of_lt hCdiv)
    have hAz : |Az| ≤ C_div * (N : ℝ) ^ δ := by
      have htz1 : 1 ≤ t / z := Nat.div_pos (Nat.le_of_dvd ht1 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hz).1))
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hz).1)
      have htzN : t / z ≤ N := le_trans (Nat.div_le_self t z) htN
      calc |Az| ≤ ∑ d ∈ (t / z).divisors.filter _,
            |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((t / z) / d) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ (t / z).divisors.filter _, (1 : ℝ) := by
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
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_filter_le _ _
        _ ≤ C_div * ((t / z : ℕ) : ℝ) ^ δ := hDiv (t / z) htz1
        _ ≤ C_div * (N : ℝ) ^ δ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htzN) (le_of_lt hδ)) (le_of_lt hCdiv)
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
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m =>
              B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ y.1 * y.2),
                  p ^ m.factorization p) ≤ B_S),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((I_cur.filter (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((I_cur.card : ℝ) * ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ))) =
        (Av * Az) *
        ∑ x ∈ (AlpogeAquilaLeftGap.S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2),
          ∑ y ∈ (AlpogeAquilaLeftGap.S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t),
            AlpogeAquilaLeftGap.w_fn x * AlpogeAquilaLeftGap.w_fn y *
              AlpogeAquilaLeftGap.F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I_cur := by
      have hS_q : (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * q * N))).filter (fun x : ℕ × ℕ => K < x.1 * x.2) =
          (AlpogeAquilaLeftGap.S_fn N a q J).filter (fun x : ℕ × ℕ => K < x.1 * x.2) := by
        ext x; simp only [AlpogeAquilaLeftGap.S_fn, Finset.mem_filter]
      rw [hS_q]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      have hS_t : (((Finset.Icc (J + 1) N) ×ˢ (Finset.Icc (J + 1) N)).filter (fun x : ℕ × ℕ =>
            x.1 * x.2 ≤ N ∧ (x.1 * x.2).Coprime (a * t * N))).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) =
          (AlpogeAquilaLeftGap.S_fn N a t J).filter (fun y : ℕ × ℕ =>
            K < y.1 * y.2 ∧ R ≤ G * (x.1 * x.2).lcm (y.1 * y.2) ∧
            (x.1 * x.2).gcd (y.1 * y.2) ≤ G ∧
            (x.1 * x.2).gcd (y.1 * y.2) ∣ max q t - min q t) := by
        ext y; simp only [AlpogeAquilaLeftGap.S_fn, Finset.mem_filter]
      rw [hS_t]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro y _
      have hFeq : ((∑ b ∈ (Finset.range ((x.1 * x.2).lcm (y.1 * y.2))).filter (fun b : ℕ =>
              (a * q * b) % (x.1 * x.2) = N % (x.1 * x.2) ∧
              (a * t * b) % (y.1 * y.2) = N % (y.1 * y.2)),
            ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m =>
              B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ y.1 * y.2),
                  p ^ m.factorization p) ≤ B_S),
              ∑ d ∈ m.divisors, (d : ℝ) * (ArithmeticFunction.moebius (m / d) : ℝ) *
                (((I_cur.filter (fun r => r.Coprime (h * N) ∧ r % d = b % d)).card : ℝ) -
                  ((I_cur.card : ℝ) * ((h * N).totient : ℝ)) / (((h * N : ℕ) : ℝ) * (d : ℝ)))) /
            (((x.1 * x.2).lcm (y.1 * y.2) : ℕ) : ℝ)) =
          AlpogeAquilaLeftGap.F_left_fn N a q t (h * N) (x.1 * x.2) (y.1 * y.2) B B_S I_cur := by
        rfl
      rw [hFeq]
      unfold AlpogeAquilaLeftGap.w_fn
      ring
    rw [hpull, abs_mul, abs_mul]
    have hxy := AlpogeAquilaLeftGap.inner_xy_sum_bound_left hKM hCE hCdiv hδ hM hEuler hDiv
      N a h q t J K G R B B_S I_cur (by omega) ha hq1 ht1 hqt_ne hG1 hR hB1 hBS1 h2BSG_le_J hI_lt
    have hxy_le : ((max q t - min q t).divisors.card : ℝ) * (B_S : ℝ) *
        (C_div * (B_S : ℝ) ^ δ) *
        (I_cur.card : ℝ) * (C_div * (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) *
        (C_div * ((B_S * G : ℕ) : ℝ) ^ δ) * (2 * (Real.log (N : ℝ)) ^ 2) *
        (2 * (Real.log (N : ℝ)) ^ 2) *
        (7 * K_M * C_E * (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ *
          ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ))) ≤ innerBound := by
      have hqt_pos : 1 ≤ max q t - min q t := by
        rcases lt_or_gt_of_ne hqt_ne with hlt | hgt
        · rw [max_eq_right (le_of_lt hlt), min_eq_left (le_of_lt hlt)]; omega
        · rw [max_eq_left (le_of_lt hgt), min_eq_right (le_of_lt hgt)]; omega
      have hqt_le_N : max q t - min q t ≤ N := by have : max q t ≤ N := max_le hqN htN; omega
      have hd_qt : ((max q t - min q t).divisors.card : ℝ) ≤ C_div * (N : ℝ) ^ δ :=
        le_trans (hDiv _ hqt_pos) (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqt_le_N) (le_of_lt hδ)) (le_of_lt hCdiv))
      have hBS_le_N : (B_S : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_mul_of_pos_right B_S hG1) hBSG_le_N
      have hd_BS : C_div * (B_S : ℝ) ^ δ ≤ C_div * (N : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hBS_le_N (le_of_lt hδ)) (le_of_lt hCdiv)
      have hd_BG : C_div * ((B_S * G : ℕ) : ℝ) ^ δ ≤ C_div * (N : ℝ) ^ δ :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hBSG_le_N) (le_of_lt hδ)) (le_of_lt hCdiv)
      have hlog1_le : 2 * Real.log (N : ℝ) ≤ 2 * ((1 / δ) * (N : ℝ) ^ δ) :=
        mul_le_mul_of_nonneg_left (AlpogeAquilaLeftGap.log_le_inv_mul_rpow δ hδ hN1) (by norm_num)
      have hlog2_le : 2 * (Real.log (N : ℝ)) ^ 2 ≤ 2 * ((1 / δ) * (N : ℝ) ^ δ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith) (AlpogeAquilaLeftGap.log_le_inv_mul_rpow δ hδ hN1) 2) (by norm_num)
      have hP5_le : (((B_S * G : ℕ) * (a * q * N) * N : ℕ) : ℝ) ^ δ ≤ ((N : ℝ) ^ 5) ^ δ := by
        refine Real.rpow_le_rpow (by positivity) ?_ (le_of_lt hδ)
        have h1 : (B_S * G : ℕ) * (a * q * N) * N ≤ N * (N * N * N) * N :=
          Nat.mul_le_mul_right N (Nat.mul_le_mul hBSG_le_N (Nat.mul_le_mul_right N (Nat.mul_le_mul ha_le_N hqN)))
        have h2 : N * (N * N * N) * N = N ^ 5 := by ring
        rw [h2] at h1; exact_mod_cast h1
      have hJ_rpow : ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) ≤
          (4 : ℝ) ^ (47/100 : ℝ) * (N : ℝ) ^ (-(2773/20000000 : ℝ)) := by
        have hbase : (N : ℝ) ^ (59/200000 : ℝ) / 4 ≤ (J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ)) := by
          have hBG_pos : (0 : ℝ) < 2 * ((B_S * G : ℕ) : ℝ) := by positivity
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hBG_pos]
          have hmul : (N : ℝ) ^ (59/200000 : ℝ) * (N : ℝ) ^ (41/200000 : ℝ) = (N : ℝ) ^ (1/2000 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
          calc (N : ℝ) ^ (59/200000 : ℝ) * (2 * ((B_S * G : ℕ) : ℝ))
              ≤ (N : ℝ) ^ (59/200000 : ℝ) * (2 * (N : ℝ) ^ (41/200000 : ℝ)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBSG_le_pow (by norm_num)) (by positivity)
            _ = (1 / 2 * ((N : ℝ) ^ (59/200000 : ℝ) * (N : ℝ) ^ (41/200000 : ℝ))) * 4 := by ring
            _ = (1 / 2 * (N : ℝ) ^ (1/2000 : ℝ)) * 4 := by rw [hmul]
            _ ≤ (J : ℝ) * 4 := mul_le_mul_of_nonneg_right hJ_ge_half (by norm_num)
        have h1 : ((J : ℝ) / (2 * ((B_S * G : ℕ) : ℝ))) ^ (-(47/100 : ℝ)) ≤
            ((N : ℝ) ^ (59/200000 : ℝ) / 4) ^ (-(47/100 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hbase (by norm_num))
        refine le_trans h1 (le_of_eq ?_)
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by norm_num),
            inv_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity)]
        norm_num
      dsimp only [innerBound]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine mul_le_mul ?_ hlog2_le (by positivity) (by positivity)
        refine mul_le_mul ?_ hlog2_le (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_BG (by positivity) (by positivity)
        refine mul_le_mul ?_ hlog1_le (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul ?_ hI_card (by positivity) (by positivity)
        refine mul_le_mul ?_ hd_BS (by positivity) (by positivity)
        exact mul_le_mul hd_qt hBS_le (by positivity) (by positivity)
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
                ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m =>
                  B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ y.1 * y.2),
                      p ^ m.factorization p) ≤ B_S),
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
              C_div * (N : ℝ) ^ δ :=
            le_trans (by exact_mod_cast Finset.card_filter_le _ _)
              (le_trans (hDiv q hq1) (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqN) (le_of_lt hδ)) (le_of_lt hCdiv)))
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          calc ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)), |∑ v ∈ _, _|
              ≤ ∑ _t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q + H < t ∨ t + H < q)),
                  (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by
                refine Finset.sum_le_sum (fun t ht => ?_)
                have ⟨ht1, htN⟩ := hQ_mem t (Finset.mem_filter.mp ht).1
                have hz_card : ((t.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)).card : ℝ) ≤
                    C_div * (N : ℝ) ^ δ :=
                  le_trans (by exact_mod_cast Finset.card_filter_le _ _)
                    (le_trans (hDiv t ht1) (mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast htN) (le_of_lt hδ)) (le_of_lt hCdiv)))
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
                                    ∑ m ∈ ((x.1 * x.2).lcm (y.1 * y.2)).divisors.filter (fun m =>
                                      B < m ∧ (∏ p ∈ m.primeFactors.filter (fun p => ¬ p ^ m.factorization p ∣ y.1 * y.2),
                                          p ^ m.factorization p) ≤ B_S),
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
                  ((C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((N : ℝ) / (R : ℝ)) * ((C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) :=
                mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_filter_le _ _) hQ_card)
                  (by positivity)
            _ = ((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by ring
      _ = (Q.card : ℝ) * (((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (R : ℝ)) * (((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound) :=
          mul_le_mul_of_nonneg_right hQ_card (by positivity)
      _ = ((N : ℝ) / (R : ℝ)) * ((N : ℝ) / (R : ℝ)) * (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound := by ring
  refine le_trans htotal ?_
  have hpow5 : ((N : ℝ) ^ 5) ^ δ = (N : ℝ) ^ (5 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
  have hRpos : (R : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hR
  have hN_collect : ((N : ℝ) / (R : ℝ)) * ((N : ℝ) / (R : ℝ)) *
        (C_div * (N : ℝ) ^ δ) ^ 4 * innerBound =
      C * ((N : ℝ) ^ 2 / (R : ℝ)) *
        ((N : ℝ) ^ (21/200000 : ℝ) * (N : ℝ) ^ (-(2773/20000000 : ℝ)) * (N : ℝ) ^ (18 * δ)) := by
    dsimp only [innerBound, C]
    rw [hpow5]
    have h18 : (N : ℝ) ^ (18 * δ) = ((N : ℝ) ^ δ) ^ 13 * (N : ℝ) ^ (5 * δ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add hNpos]
      congr 1; push_cast; ring
    rw [h18]
    field_simp [hRpos]
    ring
  rw [hN_collect]
  have hexp : (N : ℝ) ^ (21/200000 : ℝ) * (N : ℝ) ^ (-(2773/20000000 : ℝ)) * (N : ℝ) ^ (18 * δ) ≤
      (N : ℝ) ^ (-(1/40000 : ℝ)) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    norm_num [δ]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)
