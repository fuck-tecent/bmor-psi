import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMainPart3
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset Filter
open scoped BigOperators Classical
noncomputable section
def h5TripleDivisorMain_l1LogExp (k : ℕ) : ℕ := 2 ^ (4 * k) + 2 ^ 8 + 10




lemma h5TripleDivisorMain_l1_err_conv4_to_logA (a : ℤ) (k_tot : ℕ) {A c₂ C_f_exp C_E : ℝ}
    (hA : 0 < A) (hc₂ : 0 < c₂) (hCf_exp : 0 ≤ C_f_exp) (hCE : 0 < C_E) :
    let P_log : ℕ := h5TripleDivisorMain_l1LogExp k_tot
    let E_pow : ℝ := 2 * A + 2 * (P_log : ℝ) + C_f_exp + 20
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q R N₁ N₂ N₃ M : ℝ), x₀ ≤ x →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → Q * R < x ^ ((11 : ℝ) / 21) →
        (1 : ℝ) / 2 ≤ M → 1 ≤ N₁ → 1 ≤ N₂ → 1 ≤ N₃ → N₁ * N₂ * N₃ * M ≤ c₂ * x →
        ∀ (M_fin I₁ I₂ I₃ : Finset ℕ) (α w₁ w₂ w₃ : ℕ → ℂ)
          {B_α B₁ B₂ B₃ : ℝ} {k_α k₁ k₂ k₃ : ℕ},
          M_fin ⊆ Finset.Icc 1 ⌊2 * M⌋₊ →
          I₁ ⊆ Finset.Icc 1 ⌊2 * N₁⌋₊ → I₂ ⊆ Finset.Icc 1 ⌊2 * N₂⌋₊ → I₃ ⊆ Finset.Icc 1 ⌊2 * N₃⌋₊ →
          0 ≤ B_α → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ →
          B_α * B₁ * B₂ * B₃ ≤ (Real.log x + 1) ^ C_f_exp →
          k_α + k₁ + k₂ + k₃ + 3 ≤ k_tot →
          (∀ m ∈ M_fin, ‖α m‖ ≤ B_α * (m.divisors.card : ℝ) ^ k_α) →
          (∀ n₁ ∈ I₁, ‖w₁ n₁‖ ≤ B₁ * (n₁.divisors.card : ℝ) ^ k₁) →
          (∀ n₂ ∈ I₂, ‖w₂ n₂‖ ≤ B₂ * (n₂.divisors.card : ℝ) ^ k₂) →
          (∀ n₃ ∈ I₃, ‖w₃ n₃‖ ≤ B₃ * (n₃.divisors.card : ℝ) ^ k₃) →
          (∑ m ∈ M_fin, ‖α m‖) * (∑ n₁ ∈ I₁, ‖w₁ n₁‖) * (∑ n₂ ∈ I₂, ‖w₂ n₂‖) * (∑ n₃ ∈ I₃, ‖w₃ n₃‖) ≤
            C_E * x / (Real.log x + 1) ^ E_pow →
          (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
            ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
              ‖∑ m ∈ M_fin, α m * ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
                  w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
            x / (Real.log x) ^ A := by
  intro P_log E_pow
  have hP_ge : 2 ^ (4 * k_tot) + 2 ^ 8 ≤ P_log := by dsimp only [P_log]; unfold h5TripleDivisorMain_l1LogExp; omega
  have hE_def : E_pow = 2 * A + 2 * (P_log : ℝ) + C_f_exp + 20 := rfl
  generalize P_log = P at hP_ge hE_def ⊢
  generalize E_pow = E at hE_def ⊢
  let K_big : ℝ := (12 * ((a.natAbs.divisors.card : ℝ) ^ k_tot + 1)) +
    (6 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P) + (64 * C_E) + 100
  have hKbig_pos : 0 < K_big := by
    dsimp only [K_big]
    have h1 : 0 ≤ 12 * ((a.natAbs.divisors.card : ℝ) ^ k_tot + 1) :=
      mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
    have h2 : 0 ≤ 6 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg zero_le_two _)
    linarith only [h1, h2, hCE]
  obtain ⟨x_1, hx_1, hlog1⟩ := eventually_log_add_one_rpow_le (C_f_exp + A + 2) (by linarith only [hA, hCf_exp]) (η := (1 : ℝ) / 10) (by norm_num)
  obtain ⟨x_2, hx_2⟩ := eventually_atTop.mp
    (((Real.tendsto_log_atTop.eventually_ge_atTop (max (16 * c₂ + (a.natAbs : ℝ) + 10) (3 * K_big + 10))).and
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).eventually_ge_atTop (3 * K_big + 10))).and
     (eventually_ge_atTop (max 16 ((a.natAbs : ℝ) + 16 * c₂ + 10))))
  refine ⟨max x_1 x_2, hx_1.trans (le_max_left _ _), ?_⟩
  intro x Q R N₁ N₂ N₃ M hx hQ hR hQR_hi hM hN1 hN2 hN3 hprod
    M_fin I₁ I₂ I₃ α w₁ w₂ w₃ B_α B₁ B₂ B₃ k_α k₁ k₂ k₃ hMsub hI1sub hI2sub hI3sub
    hBα hB1 hB2 hB3 hBprod hktot hα hw1 hw2 hw3 hl1
  obtain ⟨⟨hlog_big, hrpow_big⟩, hx_big⟩ := hx_2 x ((le_max_right x_1 x_2).trans hx)
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx_big
  have hx_pos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogx_ge2 : 2 ≤ Real.log x := by
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg a.natAbs
    have : (10 : ℝ) ≤ Real.log x := (show (10 : ℝ) ≤ 16 * c₂ + (a.natAbs : ℝ) + 10 by linarith only [hc₂, ha_nn]).trans
      ((le_max_left _ _).trans hlog_big)
    linarith only [this]
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith only [hlogx_ge2]
  let X : ℕ := ⌊16 * c₂ * x⌋₊ + 1
  have hX1 : 1 ≤ X := by dsimp only [X]; omega
  have hprod_in (m : ℕ) (hm : m ∈ M_fin) (n₁ : ℕ) (hn1 : n₁ ∈ I₁) (n₂ : ℕ) (hn2 : n₂ ∈ I₂) (n₃ : ℕ) (hn3 : n₃ ∈ I₃) :
      1 ≤ m * n₁ * n₂ * n₃ ∧ m * n₁ * n₂ * n₃ ≤ X := by
    obtain ⟨hm1, hm2⟩ := mem_Icc.mp (hMsub hm)
    obtain ⟨h11, h12⟩ := mem_Icc.mp (hI1sub hn1)
    obtain ⟨h21, h22⟩ := mem_Icc.mp (hI2sub hn2)
    obtain ⟨h31, h32⟩ := mem_Icc.mp (hI3sub hn3)
    refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm1 h11) h21) h31, ?_⟩
    have hmR : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr hm2).trans (Nat.floor_le (by linarith only [hM]))
    have h1R : (n₁ : ℝ) ≤ 2 * N₁ := (Nat.cast_le.mpr h12).trans (Nat.floor_le (by linarith only [hN1]))
    have h2R : (n₂ : ℝ) ≤ 2 * N₂ := (Nat.cast_le.mpr h22).trans (Nat.floor_le (by linarith only [hN2]))
    have h3R : (n₃ : ℝ) ≤ 2 * N₃ := (Nat.cast_le.mpr h32).trans (Nat.floor_le (by linarith only [hN3]))
    have hmulR : ((m * n₁ * n₂ * n₃ : ℕ) : ℝ) ≤ 16 * c₂ * x := by
      push_cast
      have h12' := mul_le_mul hmR h1R (Nat.cast_nonneg _) (by linarith only [hM])
      have h123' := mul_le_mul h12' h2R (Nat.cast_nonneg _) (mul_nonneg (by linarith only [hM]) (by linarith only [hN1]))
      have h1234' := mul_le_mul h123' h3R (Nat.cast_nonneg _)
        (mul_nonneg (mul_nonneg (by linarith only [hM]) (by linarith only [hN1])) (by linarith only [hN2]))
      linarith only [h1234', hprod, (show 2 * M * (2 * N₁) * (2 * N₂) * (2 * N₃) = 16 * (N₁ * N₂ * N₃ * M) by ring)]
    have hfl : m * n₁ * n₂ * n₃ ≤ ⌊16 * c₂ * x⌋₊ := Nat.le_floor hmulR
    dsimp only [X]; omega
  let f := conv4 M_fin I₁ I₂ I₃ α w₁ w₂ w₃
  have hrew :
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ‖∑ m ∈ M_fin, α m * ∑ n₁ ∈ I₁, ∑ n₂ ∈ I₂, ∑ n₃ ∈ I₃,
              w₁ n₁ * w₂ n₂ * w₃ n₃ * apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) =
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q * r) n‖ :=
    sum_congr rfl fun q _ => sum_congr rfl fun r _ => congrArg norm (sum_conv4_apWeightC a (q * r) X M_fin I₁ I₂ I₃ α w₁ w₂ w₃ hprod_in)
  rw [hrew]
  let C_f : ℝ := (Real.log x + 1) ^ C_f_exp
  have hCf_nn : 0 ≤ C_f := Real.rpow_nonneg (by linarith only [hlog_ge1]) _
  let E_1 : ℝ := C_E * x / (Real.log x + 1) ^ E
  have hE1_nn : 0 ≤ E_1 := div_nonneg (mul_nonneg hCE.le hx_pos.le) (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)
  have hf_pt : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ C_f * ((n.divisors.card : ℝ) ^ k_tot) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    have h1 := norm_conv4_le hn1 M_fin I₁ I₂ I₃ α w₁ w₂ w₃ hBα hB1 hB2 hB3 hα hw1 hw2 hw3
    exact h1.trans (mul_le_mul hBprod (pow_le_pow_right₀ htau1 hktot) (pow_nonneg (Nat.cast_nonneg _) _) hCf_nn)
  have hf_l1 : (∑ n ∈ Finset.Icc 1 X, ‖f n‖) ≤ E_1 := (sum_norm_conv4_le X M_fin I₁ I₂ I₃ α w₁ w₂ w₃).trans hl1
  have hap := sum_apWeightC_l1_err_le k_tot a hX1 hQ hR f hCf_nn hE1_nn hf_pt hf_l1

  have hlogA_le : (Real.log x) ^ A ≤ (Real.log x + 1) ^ A :=
    Real.rpow_le_rpow hlogx_pos.le (by linarith only [hlogx_pos]) hA.le
  have hinv_logA : x / (Real.log x + 1) ^ A ≤ x / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlogx_pos A) hlogA_le

  have hMsum_le : ((X + a.natAbs : ℕ) : ℝ) ≤ (16 * c₂ + 2) * x := by
    have hXle : (X : ℝ) ≤ 16 * c₂ * x + 1 := by
      dsimp only [X]; push_cast
      linarith [Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hc₂.le) hx_pos.le)]
    have ha_le : (a.natAbs : ℝ) ≤ x := (by linarith only [hc₂] : (a.natAbs : ℝ) ≤ (a.natAbs : ℝ) + 16 * c₂ + 10).trans
      ((le_max_right 16 _).trans hx_big)
    push_cast; linarith only [hXle, ha_le, hx1]
  have hL_le : Real.log ((X + a.natAbs : ℕ) : ℝ) + 1 ≤ 2 * (Real.log x + 1) := by
    have hMpos : (0 : ℝ) < ((X + a.natAbs : ℕ) : ℝ) := by exact_mod_cast (show 0 < X + a.natAbs by omega)
    have h1 : Real.log ((X + a.natAbs : ℕ) : ℝ) ≤ Real.log ((16 * c₂ + 2) * x) := Real.log_le_log hMpos hMsum_le
    rw [Real.log_mul (by linarith only [hc₂]) hx_pos.ne'] at h1
    have h2 : Real.log (16 * c₂ + 2) ≤ Real.log x := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg a.natAbs
      have : 16 * c₂ + 2 ≤ x := (by linarith only [ha_nn] : 16 * c₂ + 2 ≤ (a.natAbs : ℝ) + 16 * c₂ + 10).trans
        ((le_max_right 16 _).trans hx_big)
      exact Real.log_le_log (by linarith only [hc₂]) this
    linarith only [h1, h2]
  have hKnn1 : 0 ≤ 12 * ((a.natAbs.divisors.card : ℝ) ^ k_tot + 1) :=
    mul_nonneg (by norm_num) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
  have hKnn2 : 0 ≤ 6 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg zero_le_two _)
  have hKnn3 : 0 ≤ 64 * C_E := mul_nonneg (by norm_num) hCE.le

  have hT1 : C_f * ((a.natAbs.divisors.card : ℝ) ^ k_tot) * (4 * Q * R) ≤ (1 / 3) * (x / (Real.log x + 1) ^ A) := by
    have hlog_bd : (Real.log x + 1) ^ (C_f_exp + A + 2) ≤ x ^ ((1 : ℝ) / 10) :=
      hlog1 x ((le_max_left x_1 x_2).trans hx)
    have hCfA : C_f * (Real.log x + 1) ^ A ≤ x ^ ((1 : ℝ) / 10) := by
      dsimp only [C_f]; rw [← Real.rpow_add (by linarith only [hlog_ge1])]
      exact (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_bd
    have hK_x : 3 * (4 * ((a.natAbs.divisors.card : ℝ) ^ k_tot)) ≤ x ^ ((1 : ℝ) / 10) := by
      have : 3 * (4 * ((a.natAbs.divisors.card : ℝ) ^ k_tot)) ≤ 3 * K_big + 10 := by
        dsimp only [K_big]
        have hnn_d : 0 ≤ ((a.natAbs.divisors.card : ℝ) ^ k_tot) := pow_nonneg (Nat.cast_nonneg _) _
        linarith only [hnn_d, hKnn2, hKnn3]
      exact this.trans hrpow_big
    rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) A)]
    have h1 : 3 * (C_f * ((a.natAbs.divisors.card : ℝ) ^ k_tot) * (4 * Q * R) * (Real.log x + 1) ^ A) =
        (3 * (4 * ((a.natAbs.divisors.card : ℝ) ^ k_tot))) * (C_f * (Real.log x + 1) ^ A) * (Q * R) :=
      (fun a b c d e : ℝ => (by ring : 3 * (a * b * (4 * c * d) * e) = (3 * (4 * b)) * (a * e) * (c * d))) _ _ _ _ _
    have h2 : (3 * (4 * ((a.natAbs.divisors.card : ℝ) ^ k_tot))) * (C_f * (Real.log x + 1) ^ A) * (Q * R) ≤
        x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
      mul_le_mul
        (mul_le_mul hK_x hCfA (mul_nonneg hCf_nn (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
          (Real.rpow_nonneg hx_pos.le _))
        hQR_hi.le (mul_nonneg (by linarith only [hQ]) (by linarith only [hR]))
        (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _))
    have h3 : x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) ≤ x := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
    linarith only [h1, h2, h3]

  have hT2 :
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) *
        (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_tot) + 2 ^ 8) ≤
      (1 / 3) * (x / (Real.log x + 1) ^ A) := by
    have hL_nn : 0 ≤ Real.log ((X + a.natAbs : ℕ) : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ ((X + a.natAbs : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ X + a.natAbs by omega)
      linarith only [Real.log_nonneg h1]
    have hLpow : (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_tot) + 2 ^ 8) ≤
        (2 : ℝ) ^ P * (Real.log x + 1) ^ P := by
      have h1 := pow_le_pow_left₀ hL_nn hL_le (2 ^ (4 * k_tot) + 2 ^ 8)
      rw [mul_pow] at h1
      exact h1.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hP_ge) (pow_le_pow_right₀ hlog_ge1 hP_ge)
        (pow_nonneg (by linarith only [hlog_ge1]) _) (pow_nonneg zero_le_two _))
    have hsqrt_prod : Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) ≤
        Real.sqrt (C_E * (16 * c₂ + 2)) * x / (Real.log x + 1) ^ (A + (P : ℝ) + 1) := by
      have hsq : E_1 * C_f * ((X + a.natAbs : ℕ) : ℝ) ≤
          (Real.sqrt (C_E * (16 * c₂ + 2)) * x / (Real.log x + 1) ^ (A + (P : ℝ) + 1)) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCE.le (by linarith only [hc₂]))]
        have hden : ((Real.log x + 1) ^ (A + (P : ℝ) + 1)) ^ 2 = (Real.log x + 1) ^ (2 * A + 2 * (P : ℝ) + 2) := by
          have ht : 0 < Real.log x + 1 := by linarith only [hlog_ge1]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]; congr 1; push_cast
          exact (fun a p : ℝ => (by ring : (a + p + 1) * 2 = 2 * a + 2 * p + 2)) A (P : ℝ)
        rw [hden]
        have h1 : E_1 * C_f * ((X + a.natAbs : ℕ) : ℝ) ≤
            (C_E * x / (Real.log x + 1) ^ E) * (Real.log x + 1) ^ C_f_exp * ((16 * c₂ + 2) * x) :=
          mul_le_mul_of_nonneg_left hMsum_le (mul_nonneg hE1_nn hCf_nn)
        have h2 : (C_E * x / (Real.log x + 1) ^ E) * (Real.log x + 1) ^ C_f_exp * ((16 * c₂ + 2) * x) =
            C_E * (16 * c₂ + 2) * x ^ 2 / (Real.log x + 1) ^ (E - C_f_exp) := by
          rw [Real.rpow_sub (by linarith only [hlog_ge1])]
          exact (fun ce xx c16 pe pc (hpe : pe ≠ 0) (hpc : pc ≠ 0) => by field_simp [hpe, hpc])
            C_E x (16 * c₂ + 2) ((Real.log x + 1) ^ E) ((Real.log x + 1) ^ C_f_exp)
            (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
            (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
        refine (h1.trans_eq h2).trans ?_
        exact div_le_div_of_nonneg_left
          (mul_nonneg (mul_nonneg hCE.le (by linarith only [hc₂])) (sq_nonneg x))
          (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)
          (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith only [hE_def, hA, hCf_exp]))
      rw [← Real.sqrt_mul hE1_nn, ← Real.sqrt_mul (mul_nonneg hE1_nn hCf_nn)]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx_pos.le)
        (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)))
    have hK2 : 6 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P ≤ Real.log x + 1 := by
      have : 6 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P ≤ 3 * K_big + 10 := by
        dsimp only [K_big]; linarith only [hKnn1, hKnn2, hKnn3]
      exact this.trans (((le_max_right _ _).trans hlog_big).trans (by linarith))
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_prod zero_le_two) hLpow
      (pow_nonneg hL_nn _)
      (mul_nonneg zero_le_two (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hx_pos.le)
        (Real.rpow_nonneg (by linarith only [hlog_ge1]) _)))
    have hrew2 : 2 * (Real.sqrt (C_E * (16 * c₂ + 2)) * x / (Real.log x + 1) ^ (A + (P : ℝ) + 1)) *
        ((2 : ℝ) ^ P * (Real.log x + 1) ^ P) =
        (2 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P / (Real.log x + 1)) * (x / (Real.log x + 1) ^ A) := by
      have hsplit : (Real.log x + 1) ^ (A + (P : ℝ) + 1) =
          (Real.log x + 1) ^ A * (Real.log x + 1) ^ P * (Real.log x + 1) := by
        rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_add (by linarith only [hlog_ge1]),
          Real.rpow_one, Real.rpow_natCast]
      rw [hsplit]
      exact (fun s xx tw pA pP p1 (hpA : pA ≠ 0) (hpP : pP ≠ 0) (hp1 : p1 ≠ 0) => by field_simp [hpA, hpP, hp1])
        (Real.sqrt (C_E * (16 * c₂ + 2))) x ((2 : ℝ) ^ P) ((Real.log x + 1) ^ A) ((Real.log x + 1) ^ P)
        (Real.log x + 1) (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
        (pow_pos (by linarith only [hlog_ge1]) _).ne' (by linarith only [hlog_ge1])
    have h1' :
        2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) *
          (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_tot) + 2 ^ 8) ≤
        2 * (Real.sqrt (C_E * (16 * c₂ + 2)) * x / (Real.log x + 1) ^ (A + (P : ℝ) + 1)) *
          ((2 : ℝ) ^ P * (Real.log x + 1) ^ P) := by
      simpa only [mul_assoc] using h1
    refine (h1'.trans_eq hrew2).trans ?_
    have hfrac : 2 * Real.sqrt (C_E * (16 * c₂ + 2)) * (2 : ℝ) ^ P / (Real.log x + 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by linarith only [hlog_ge1])]; linarith only [hK2]
    exact mul_le_mul_of_nonneg_right hfrac (div_nonneg hx_pos.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))

  have hT3 :
      4 * (Real.log (2 * Q) + 1) ^ 2 * (Real.log (2 * R) + 1) ^ 2 * E_1 ≤ (1 / 3) * (x / (Real.log x + 1) ^ A) := by
    have hQR_x : Q * R ≤ x := hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
    have h2Q_le : 2 * Q ≤ 4 * x := by
      have h1 := mul_le_mul_of_nonneg_left hR (by linarith only [hQ] : 0 ≤ Q)
      linarith only [h1, hQR_x]
    have h2R_le : 2 * R ≤ 4 * x := by
      have h1 := mul_le_mul_of_nonneg_right hQ (by linarith only [hR] : 0 ≤ R)
      linarith only [h1, hQR_x]
    have hlog4x : Real.log (4 * x) + 1 ≤ 2 * (Real.log x + 1) := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']
      have hlog4 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith only [hx16])
      linarith only [hlog4]
    have hlog2Q : Real.log (2 * Q) + 1 ≤ 2 * (Real.log x + 1) :=
      (show Real.log (2 * Q) + 1 ≤ Real.log (4 * x) + 1 by linarith [Real.log_le_log (by linarith only [hQ]) h2Q_le]).trans hlog4x
    have hlog2R : Real.log (2 * R) + 1 ≤ 2 * (Real.log x + 1) :=
      (show Real.log (2 * R) + 1 ≤ Real.log (4 * x) + 1 by linarith [Real.log_le_log (by linarith only [hR]) h2R_le]).trans hlog4x
    have hlog2Q_nn : 0 ≤ Real.log (2 * Q) + 1 := by linarith [Real.log_nonneg (by linarith only [hQ] : (1 : ℝ) ≤ 2 * Q)]
    have hlog2R_nn : 0 ≤ Real.log (2 * R) + 1 := by linarith [Real.log_nonneg (by linarith only [hR] : (1 : ℝ) ≤ 2 * R)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlog2Q_nn hlog2Q 2) (by norm_num : (0 : ℝ) ≤ 4))
      (pow_le_pow_left₀ hlog2R_nn hlog2R 2) (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))) hE1_nn
    have hrew3 : 4 * (2 * (Real.log x + 1)) ^ 2 * (2 * (Real.log x + 1)) ^ 2 * E_1 =
        (64 * C_E / (Real.log x + 1) ^ (E - A - 4)) * (x / (Real.log x + 1) ^ A) := by
      dsimp only [E_1]
      have hsp : (Real.log x + 1) ^ E = (Real.log x + 1) ^ (E - A - 4) * (Real.log x + 1) ^ A * (Real.log x + 1) ^ (4 : ℕ) := by
        have ht : 0 < Real.log x + 1 := by linarith only [hlog_ge1]
        rw [← Real.rpow_natCast (Real.log x + 1) 4, ← Real.rpow_add ht, ← Real.rpow_add ht]
        congr 1; push_cast
        exact (fun e a : ℝ => (by ring : e = e - a - 4 + a + 4)) E A
      rw [hsp]
      exact (fun t ce xx pe pA (hpe : pe ≠ 0) (hpA : pA ≠ 0) (ht : t ≠ 0) => by field_simp [hpe, hpA, ht]; ring)
        (Real.log x + 1) C_E x ((Real.log x + 1) ^ (E - A - 4)) ((Real.log x + 1) ^ A)
        (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne'
        (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _).ne' (by linarith only [hlog_ge1])
    refine (h1.trans_eq hrew3).trans ?_
    have h64 : 3 * (64 * C_E) ≤ Real.log x + 1 := by
      have : 3 * (64 * C_E) ≤ 3 * K_big + 10 := by dsimp only [K_big]; linarith only [hKnn1, hKnn2, hKnn3]
      exact this.trans (((le_max_right _ _).trans hlog_big).trans (by linarith))
    have hpow1 : Real.log x + 1 ≤ (Real.log x + 1) ^ (E - A - 4) := by
      conv_lhs => rw [← Real.rpow_one (Real.log x + 1)]
      have hP_nn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith only [hE_def, hA, hCf_exp, hP_nn])
    have hfrac : 64 * C_E / (Real.log x + 1) ^ (E - A - 4) ≤ 1 / 3 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)]; linarith only [h64, hpow1]
    exact mul_le_mul_of_nonneg_right hfrac (div_nonneg hx_pos.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
  have hcomb : C_f * ((a.natAbs.divisors.card : ℝ) ^ k_tot) * (4 * Q * R) +
      2 * Real.sqrt E_1 * Real.sqrt C_f * Real.sqrt ((X + a.natAbs : ℕ) : ℝ) *
        (Real.log ((X + a.natAbs : ℕ) : ℝ) + 1) ^ (2 ^ (4 * k_tot) + 2 ^ 8) +
      4 * (Real.log (2 * Q) + 1) ^ 2 * (Real.log (2 * R) + 1) ^ 2 * E_1 ≤
      x / (Real.log x + 1) ^ A := by linarith only [hT1, hT2, hT3]
  exact (hap.trans hcomb).trans hinv_logA



private lemma sum_Icc_trapBump_divisors_eq {L U Y : ℕ} {N_max : ℕ → ℕ} {A B Δ : ℝ}
    (hL1 : 1 ≤ L) (hΔ : 0 < Δ) (hAB : A ≤ B)
    (hLA : (L : ℝ) ≤ A - 3 * Δ) (hBU : B + 3 * Δ ≤ (U : ℝ))
    (hU_le : ∀ d ∈ Finset.Icc 1 Y, U / d ≤ N_max d)
    (lamP : ℕ → ℝ) (hsupp : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ d ≤ Y) (g : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc L U, trapBumpC A B Δ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ)) * g n) =
    ∑ d ∈ Finset.Icc 1 Y, (lamP d : ℂ) *
      ∑ n' ∈ Finset.Icc 1 (N_max d),
        trapBumpC (A / (d : ℝ)) (B / (d : ℝ)) (Δ / (d : ℝ)) (n' : ℝ) * g (d * n') := by
  have hdiv_rew (n : ℕ) (hn : n ∈ Finset.Icc L U) :
      (∑ d ∈ n.divisors, (lamP d : ℂ)) = ∑ d ∈ Finset.Icc 1 Y, if d ∣ n then (lamP d : ℂ) else 0 := by
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    rw [← sum_filter]
    symm
    refine Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) (fun _ _ => rfl)
    · obtain ⟨hdI, hdn⟩ := mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨hdn, hn0⟩
    · obtain ⟨hd_div, hd_not⟩ := mem_sdiff.mp hd
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd_div).1
      by_contra hne
      have hlam : lamP d ≠ 0 := fun h0 => hne (by simp [h0])
      exact hd_not (mem_filter.mpr ⟨mem_Icc.mpr (hsupp d hlam), hdn⟩)
  have hswap :
      (∑ n ∈ Finset.Icc L U, trapBumpC A B Δ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ)) * g n) =
      ∑ d ∈ Finset.Icc 1 Y, (lamP d : ℂ) *
        ∑ n ∈ (Finset.Icc L U).filter (fun n => d ∣ n), trapBumpC A B Δ (n : ℝ) * g n := by
    have h1 :
        (∑ n ∈ Finset.Icc L U, trapBumpC A B Δ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ)) * g n) =
        ∑ n ∈ Finset.Icc L U, ∑ d ∈ Finset.Icc 1 Y,
          if d ∣ n then (lamP d : ℂ) * (trapBumpC A B Δ (n : ℝ) * g n) else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [hdiv_rew n hn, mul_sum, sum_mul]
      refine sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [h1, sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum, sum_filter]
  rw [hswap]
  refine sum_congr rfl fun d hd => ?_
  refine congrArg ((lamP d : ℂ) * ·) ?_
  have hd_pos : 0 < d := by have := (mem_Icc.mp hd).1; omega
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hscale (n' : ℕ) :
      trapBumpC (A / (d : ℝ)) (B / (d : ℝ)) (Δ / (d : ℝ)) (n' : ℝ) =
      trapBumpC A B Δ ((d * n' : ℕ) : ℝ) := by
    rw [Nat.cast_mul, trapBumpC_scale hd_posR hΔ]
  have hrhs_filt :
      (∑ n' ∈ Finset.Icc 1 (N_max d),
        trapBumpC (A / (d : ℝ)) (B / (d : ℝ)) (Δ / (d : ℝ)) (n' : ℝ) * g (d * n')) =
      ∑ n' ∈ (Finset.Icc 1 (N_max d)).filter (fun n' => d * n' ∈ Finset.Icc L U),
        trapBumpC A B Δ ((d * n' : ℕ) : ℝ) * g (d * n') := by
    rw [sum_filter]
    refine sum_congr rfl fun n' _ => ?_
    rw [hscale n']
    by_cases hmem : d * n' ∈ Finset.Icc L U
    · simp only [eq_true hmem, ↓reduceIte]
    · simp only [eq_false hmem, ↓reduceIte]
      have htb0 : trapBump A B Δ ((d * n' : ℕ) : ℝ) = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hmem
        rcases hmem with hlt | hgt
        · exact trapBump_eq_zero_of_le hAB hΔ ((by exact_mod_cast hlt.le : ((d * n' : ℕ) : ℝ) ≤ (L : ℝ)).trans hLA)
        · exact trapBump_eq_zero_of_ge hAB hΔ (hBU.trans (by exact_mod_cast hgt.le))
      unfold trapBumpC; rw [htb0, Complex.ofReal_zero, zero_mul]
  rw [hrhs_filt]
  symm
  refine Finset.sum_bij (fun n' _ => d * n') ?_ ?_ ?_ ?_
  · intro n' hn'
    exact mem_filter.mpr ⟨(mem_filter.mp hn').2, dvd_mul_right d n'⟩
  · intro a₁ _ a₂ _ h; exact Nat.eq_of_mul_eq_mul_left hd_pos h
  · intro n hn
    obtain ⟨hnI, hdn⟩ := mem_filter.mp hn
    obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp hnI
    refine ⟨n / d, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos,
      (Nat.div_le_div_right hnhi).trans (hU_le d hd)⟩, by rw [Nat.mul_div_cancel' hdn]; exact hnI⟩,
      Nat.mul_div_cancel' hdn⟩
  · intro _ _; rfl


private def sqFullLogExp (k : ℕ) : ℕ := 2 ^ (4 * k) + 2 ^ 8 + 4




private lemma smooth_brun_sqfull_partB (a : ℤ) {ε A C_sm C_sq : ℝ}
    (hε : 0 < ε) (hCsq_nn : 0 ≤ C_sq)
    {x Q R N₁ N₂ N₃ M : ℝ}
    (hx16 : 16 ≤ x)
    (hN3 : x ^ ε ≤ N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁)
    (hlog_ge1 : 1 ≤ Real.log x + 1) (hlog_ge2 : 2 ≤ Real.log x + 1)
    (hinv_logA : x / (Real.log x + 1) ^ A ≤ x / (Real.log x) ^ A)
    (hy0_le_x : y0Param x ≤ x ^ (ε / 40))
    (hlog_le1_x : (Real.log x + 1) ^ (6 * (C_sq + 1) + A + 4) ≤ x ^ (ε / 4))
    {L₁ U₁ L₂ U₂ L₃ U₃ : ℕ}
    (hL1 : ⌊N₁⌋₊ ≤ L₁) (hU1 : U₁ ≤ ⌊2 * N₁⌋₊)
    (hL2 : ⌊N₂⌋₊ ≤ L₂) (hU2 : U₂ ≤ ⌊2 * N₂⌋₊)
    (hL3 : ⌊N₃⌋₊ ≤ L₃) (hU3 : U₃ ≤ ⌊2 * N₃⌋₊)
    (hAB1 : (L₁ : ℝ) + 5 * (N₁ / (Real.log x + 1) ^ C_sm) ≤ (U₁ : ℝ) - 5 * (N₁ / (Real.log x + 1) ^ C_sm))
    (hAB2 : (L₂ : ℝ) + 5 * (N₂ / (Real.log x + 1) ^ C_sm) ≤ (U₂ : ℝ) - 5 * (N₂ / (Real.log x + 1) ^ C_sm))
    (hAB3 : (L₃ : ℝ) + 5 * (N₃ / (Real.log x + 1) ^ C_sm) ≤ (U₃ : ℝ) - 5 * (N₃ / (Real.log x + 1) ^ C_sm))
    (α_lo : ℕ → ℂ) (lamP : ℕ → ℝ)
    (hlam_supp : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x)
    (hlam_abs : ∀ d, |lamP d| ≤ 1)
    (hsmooth_x :
      ∀ (q₀ b₁ d₁ d₂ d₃ : ℕ),
        1 ≤ q₀ → (q₀ : ℝ) ≤ (Real.log x + 1) ^ (3 * (C_sq + 1)) → Nat.Coprime q₀ a.natAbs →
        b₁ ∣ q₀ →
        1 ≤ d₁ → (d₁ : ℝ) ≤ y0Param x →
        1 ≤ d₂ → (d₂ : ℝ) ≤ y0Param x →
        1 ≤ d₃ → (d₃ : ℝ) ≤ y0Param x →
        let L_Q : ℕ := ⌊Q⌋₊ + 1
        let U_Q : ℕ := ⌊2 * Q⌋₊
        let L_R : ℕ := ⌊R⌋₊ + 1
        let U_R : ℕ := ⌊2 * R⌋₊
        let b₂ : ℕ := q₀ / b₁
        let L_q1 : ℕ := (L_Q + b₁ - 1) / b₁
        let U_q1 : ℕ := U_Q / b₁
        let L_q2 : ℕ := (L_R + b₂ - 1) / b₂
        let U_q2 : ℕ := U_R / b₂
        let Δ₁ : ℝ := N₁ / (Real.log x + 1) ^ C_sm
        let Δ₂ : ℝ := N₂ / (Real.log x + 1) ^ C_sm
        let Δ₃ : ℝ := N₃ / (Real.log x + 1) ^ C_sm
        let A₁ : ℝ := (L₁ : ℝ) + 5 * Δ₁
        let B₁ : ℝ := (U₁ : ℝ) - 5 * Δ₁
        let A₂ : ℝ := (L₂ : ℝ) + 5 * Δ₂
        let B₂ : ℝ := (U₂ : ℝ) - 5 * Δ₂
        let A₃ : ℝ := (L₃ : ℝ) + 5 * Δ₃
        let B₃ : ℝ := (U₃ : ℝ) - 5 * Δ₃
        (∑ q₁ ∈ Finset.Icc L_q1 U_q1, ∑ q₂ ∈ Finset.Icc L_q2 U_q2,
          if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then
            ‖∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                  ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                    trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                    trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                    trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                      apWeightC a (b₁ * q₁ * (b₂ * q₂)) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')‖
          else 0) ≤ x ^ (1 - ε / 2)) :
    let L_sq : ℕ := ⌊(Real.log x + 1) ^ C_sq⌋₊ + 1
    let Δ₁ : ℝ := N₁ / (Real.log x + 1) ^ C_sm
    let Δ₂ : ℝ := N₂ / (Real.log x + 1) ^ C_sm
    let Δ₃ : ℝ := N₃ / (Real.log x + 1) ^ C_sm
    let A₁ : ℝ := (L₁ : ℝ) + 5 * Δ₁
    let B₁ : ℝ := (U₁ : ℝ) - 5 * Δ₁
    let A₂ : ℝ := (L₂ : ℝ) + 5 * Δ₂
    let B₂ : ℝ := (U₂ : ℝ) - 5 * Δ₂
    let A₃ : ℝ := (L₃ : ℝ) + 5 * Δ₃
    let B₃ : ℝ := (U₃ : ℝ) - 5 * Δ₃
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ r ∈ ((dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)).filter (fun r => sqFullPart (q * r) < L_sq ^ 3),
        ‖∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
            (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
            (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
              apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
      x / (Real.log x) ^ A := by
  intro L_sq Δ₁ Δ₂ Δ₃ A₁ B₁ A₂ B₂ A₃ B₃
  have hx_pos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hN3_ge1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hN3_pos : 0 < N₃ := by linarith only [hN3_ge1]
  have hN2_pos : 0 < N₂ := by linarith only [hN2_ge1]
  have hN1_pos : 0 < N₁ := by linarith only [hN1_ge1]
  have hL1_pos : 1 ≤ L₁ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN1_ge1)).trans hL1
  have hL2_pos : 1 ≤ L₂ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN2_ge1)).trans hL2
  have hL3_pos : 1 ≤ L₃ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN3_ge1)).trans hL3
  have hLsq_pos : 1 ≤ L_sq := by dsimp only [L_sq]; omega
  let Q1F := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  let R1F := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  let inner_qr (q r : ℕ) : ℝ :=
    ‖∑ m ∈ dyadicIoc M, α_lo m *
      ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
        (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
        (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
        (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
          apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖
  let Y : ℕ := ⌊y0Param x⌋₊
  have hsupp_Y : ∀ d, lamP d ≠ 0 → 1 ≤ d ∧ d ≤ Y := fun d hd =>
    ⟨(hlam_supp d hd).1, Nat.le_floor (hlam_supp d hd).2⟩
  have hΔ1_pos : 0 < Δ₁ := div_pos hN1_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) C_sm)
  have hΔ2_pos : 0 < Δ₂ := div_pos hN2_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) C_sm)
  have hΔ3_pos : 0 < Δ₃ := div_pos hN3_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) C_sm)
  have hU_div (N : ℝ) (U : ℕ) (hN_pos : 0 < N) (hU : U ≤ ⌊2 * N⌋₊) (d : ℕ) (hd : d ∈ Finset.Icc 1 Y) :
      U / d ≤ ⌊2 * N / (d : ℝ)⌋₊ + 1 := by
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h1 : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self U d
    have h2 : (U : ℝ) / (d : ℝ) ≤ 2 * N / (d : ℝ) :=
      div_le_div_of_nonneg_right ((Nat.cast_le.mpr hU).trans (Nat.floor_le (by positivity))) hd_posR.le
    have h3 : 2 * N / (d : ℝ) < (⌊2 * N / (d : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlt : ((U / d : ℕ) : ℝ) < ((⌊2 * N / (d : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hlt.le
  let F_d (d₁ d₂ d₃ q r : ℕ) : ℝ :=
    ‖∑ m ∈ dyadicIoc M, α_lo m *
      ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
        ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
          ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
            trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
            trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
            trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
              apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')‖
  have hinner_le (q r : ℕ) :
      inner_qr q r ≤ ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y, F_d d₁ d₂ d₃ q r := by
    have hexp_eq :
        (∑ m ∈ dyadicIoc M, α_lo m *
          ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
            (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
            (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
              apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
        ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
          ((lamP d₁ : ℂ) * (lamP d₂ : ℂ) * (lamP d₃ : ℂ)) *
            (∑ m ∈ dyadicIoc M, α_lo m *
              ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                  ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                    trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                    trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                    trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                      apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')) := by
      have hstep_m (m : ℕ) :
          (∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
            (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
            (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
            (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
              apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
          ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
            ((lamP d₁ : ℂ) * (lamP d₂ : ℂ) * (lamP d₃ : ℂ)) *
              (∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                  ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                    trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                    trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                    trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                      apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')) := by
        have h1 :
            (∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
              (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
              (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
              (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                apWeightC a (q * r) (m * n₁ * n₂ * n₃)) =
            ∑ n₁ ∈ Finset.Icc L₁ U₁, (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
              (∑ n₂ ∈ Finset.Icc L₂ U₂, (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
                (∑ n₃ ∈ Finset.Icc L₃ U₃, (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                  apWeightC a (q * r) (m * n₁ * n₂ * n₃))) := by
          refine sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum (Finset.Icc L₂ U₂)]
          refine sum_congr rfl fun n₂ _ => ?_
          rw [Finset.mul_sum (Finset.Icc L₃ U₃), Finset.mul_sum (Finset.Icc L₃ U₃)]
          refine sum_congr rfl fun n₃ _ => by ring
        rw [h1]
        rw [sum_Icc_trapBump_divisors_eq hL1_pos hΔ1_pos hAB1 (by linarith only [hΔ1_pos]) (by linarith only [hΔ1_pos])
          (hU_div N₁ U₁ hN1_pos hU1) lamP hsupp_Y]
        refine sum_congr rfl fun d₁ _ => ?_
        have h2 :
            (∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
              trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                (∑ n₂ ∈ Finset.Icc L₂ U₂, (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
                  (∑ n₃ ∈ Finset.Icc L₃ U₃, (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                    apWeightC a (q * r) (m * (d₁ * n₁') * n₂ * n₃)))) =
            ∑ d₂ ∈ Finset.Icc 1 Y, (lamP d₂ : ℂ) *
              ∑ d₃ ∈ Finset.Icc 1 Y, (lamP d₃ : ℂ) *
                ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                  ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                    ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                      trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                      trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                      trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                        apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃') := by
          have ha :
              (∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                  (∑ n₂ ∈ Finset.Icc L₂ U₂, (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
                    (∑ n₃ ∈ Finset.Icc L₃ U₃, (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                      apWeightC a (q * r) (m * (d₁ * n₁') * n₂ * n₃)))) =
              ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                ∑ d₂ ∈ Finset.Icc 1 Y, (lamP d₂ : ℂ) *
                  ∑ d₃ ∈ Finset.Icc 1 Y, (lamP d₃ : ℂ) *
                    ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                      ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                        trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                        trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                        trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                          apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃') := by
            refine sum_congr rfl fun n₁' _ => ?_
            rw [sum_Icc_trapBump_divisors_eq hL2_pos hΔ2_pos hAB2 (by linarith only [hΔ2_pos]) (by linarith only [hΔ2_pos])
              (hU_div N₂ U₂ hN2_pos hU2) lamP hsupp_Y]
            rw [mul_sum]
            refine sum_congr rfl fun d₂ _ => ?_
            have hrew_d2 : ∀ (t₁ l₂ s : ℂ), t₁ * (l₂ * s) = l₂ * (t₁ * s) := fun _ _ _ => by ring
            rw [hrew_d2]; refine congrArg ((lamP d₂ : ℂ) * ·) ?_
            rw [mul_sum]
            have h23 :
                (∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                  trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                    (trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                      ∑ n₃ ∈ Finset.Icc L₃ U₃, (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                        apWeightC a (q * r) (m * (d₁ * n₁') * (d₂ * n₂') * n₃))) =
                ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                  ∑ d₃ ∈ Finset.Icc 1 Y, (lamP d₃ : ℂ) *
                    ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                      trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                      trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                      trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                        apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃') := by
              refine sum_congr rfl fun n₂' _ => ?_
              rw [sum_Icc_trapBump_divisors_eq hL3_pos hΔ3_pos hAB3 (by linarith only [hΔ3_pos]) (by linarith only [hΔ3_pos])
                (hU_div N₃ U₃ hN3_pos hU3) lamP hsupp_Y]
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun d₃ _ => ?_
              have hrew_d3 : ∀ (t₁ t₂ l₃ s : ℂ), t₁ * (t₂ * (l₃ * s)) = l₃ * (t₁ * (t₂ * s)) := fun _ _ _ _ => by ring
              rw [hrew_d3]; refine congrArg ((lamP d₃ : ℂ) * ·) ?_
              rw [mul_sum, mul_sum]
              refine sum_congr rfl fun n₃' _ => ?_
              have hnat : m * (d₁ * n₁') * (d₂ * n₂') * (d₃ * n₃') = d₁ * d₂ * d₃ * m * n₁' * n₂' * n₃' := by ring
              rw [hnat]; ring
            rw [h23, sum_comm]
            exact sum_congr rfl fun d₃ _ => (mul_sum _ _ _).symm
          rw [ha, sum_comm]
          refine sum_congr rfl fun d₂ _ => ?_
          rw [← mul_sum]; refine congrArg ((lamP d₂ : ℂ) * ·) ?_
          rw [sum_comm]
          exact sum_congr rfl fun d₃ _ => (mul_sum _ _ _).symm
        rw [h2, mul_sum]
        refine sum_congr rfl fun d₂ _ => ?_
        rw [← mul_assoc, mul_sum]
        exact sum_congr rfl fun d₃ _ => by rw [← mul_assoc]
      calc
        _ = ∑ m ∈ dyadicIoc M, ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
              ((lamP d₁ : ℂ) * (lamP d₂ : ℂ) * (lamP d₃ : ℂ)) *
                (α_lo m * ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                  ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                    ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                      trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                      trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                      trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                        apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')) := by
            refine sum_congr rfl fun m _ => ?_
            rw [hstep_m m, mul_sum]
            refine sum_congr rfl fun d₁ _ => ?_; rw [mul_sum]
            refine sum_congr rfl fun d₂ _ => ?_; rw [mul_sum]
            refine sum_congr rfl fun d₃ _ => by ring
        _ = ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
              ∑ m ∈ dyadicIoc M, ((lamP d₁ : ℂ) * (lamP d₂ : ℂ) * (lamP d₃ : ℂ)) *
                (α_lo m * ∑ n₁' ∈ Finset.Icc 1 (⌊2 * N₁ / (d₁ : ℝ)⌋₊ + 1),
                  ∑ n₂' ∈ Finset.Icc 1 (⌊2 * N₂ / (d₂ : ℝ)⌋₊ + 1),
                    ∑ n₃' ∈ Finset.Icc 1 (⌊2 * N₃ / (d₃ : ℝ)⌋₊ + 1),
                      trapBumpC (A₁ / (d₁ : ℝ)) (B₁ / (d₁ : ℝ)) (Δ₁ / (d₁ : ℝ)) (n₁' : ℝ) *
                      trapBumpC (A₂ / (d₂ : ℝ)) (B₂ / (d₂ : ℝ)) (Δ₂ / (d₂ : ℝ)) (n₂' : ℝ) *
                      trapBumpC (A₃ / (d₃ : ℝ)) (B₃ / (d₃ : ℝ)) (Δ₃ / (d₃ : ℝ)) (n₃' : ℝ) *
                        apWeightC a (q * r) ((d₁ * d₂ * d₃ * m) * n₁' * n₂' * n₃')) := by
            rw [sum_comm]
            refine sum_congr rfl fun d₁ _ => ?_; rw [sum_comm]
            refine sum_congr rfl fun d₂ _ => sum_comm
        _ = _ := by
            refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => sum_congr rfl fun d₃ _ => (mul_sum _ _ _).symm
    dsimp only [inner_qr]
    rw [hexp_eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d₁ _ => (norm_sum_le _ _).trans (sum_le_sum fun d₂ _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun d₃ _ => ?_)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlam_p : |lamP d₁| * |lamP d₂| * |lamP d₃| ≤ 1 := by
      have h12 := mul_le_mul (hlam_abs d₁) (hlam_abs d₂) (abs_nonneg _) zero_le_one
      have h123 := mul_le_mul h12 (hlam_abs d₃) (abs_nonneg _) (by positivity)
      linarith
    exact (mul_le_mul_of_nonneg_right hlam_p (norm_nonneg _)).trans_eq (one_mul _)
  have hswap_qr :
      (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), inner_qr q r) ≤
      ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
        ∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), F_d d₁ d₂ d₃ q r := by
    have h1 :
        (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), inner_qr q r) ≤
        ∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3),
          ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y, F_d d₁ d₂ d₃ q r :=
      sum_le_sum fun q _ => sum_le_sum fun r _ => hinner_le q r
    refine h1.trans_eq ?_
    calc
      _ = ∑ q ∈ Q1F, ∑ d₁ ∈ Finset.Icc 1 Y, ∑ d₂ ∈ Finset.Icc 1 Y, ∑ d₃ ∈ Finset.Icc 1 Y,
            ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), F_d d₁ d₂ d₃ q r := by
          refine sum_congr rfl fun q _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun d₁ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun d₂ _ => sum_comm
      _ = _ := by
          rw [sum_comm]; refine sum_congr rfl fun d₁ _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun d₂ _ => sum_comm
  let Q0_fin := (Finset.Icc 1 (L_sq ^ 3 - 1)).filter (fun q₀ => Nat.Coprime q₀ a.natAbs)
  have hLsq_le : (L_sq : ℝ) ≤ (Real.log x + 1) ^ (C_sq + 1) := by
    have h1 : (L_sq : ℝ) ≤ (Real.log x + 1) ^ C_sq + 1 := by
      have hfl : (⌊(Real.log x + 1) ^ C_sq⌋₊ : ℝ) ≤ (Real.log x + 1) ^ C_sq :=
        Nat.floor_le (Real.rpow_nonneg (by linarith only [hlog_ge1] : (0 : ℝ) ≤ Real.log x + 1) C_sq)
      dsimp only [L_sq]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hfl]
    have h2 : (1 : ℝ) ≤ (Real.log x + 1) ^ C_sq := Real.one_le_rpow hlog_ge1 hCsq_nn
    have h3 : 2 * (Real.log x + 1) ^ C_sq ≤ (Real.log x + 1) ^ (C_sq + 1) := by
      rw [Real.rpow_add (by linarith only [hlog_ge1]), Real.rpow_one]
      nlinarith only [hlog_ge2, h2]
    linarith only [h1, h2, h3]
  have hpiece_bd (d₁ d₂ d₃ : ℕ) (hd1 : d₁ ∈ Finset.Icc 1 Y) (hd2 : d₂ ∈ Finset.Icc 1 Y) (hd3 : d₃ ∈ Finset.Icc 1 Y) :
      (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), F_d d₁ d₂ d₃ q r) ≤
      ((L_sq : ℝ) ^ 6) * x ^ (1 - ε / 2) := by
    have hd1_1 : 1 ≤ d₁ := (mem_Icc.mp hd1).1
    have hd2_1 : 1 ≤ d₂ := (mem_Icc.mp hd2).1
    have hd3_1 : 1 ≤ d₃ := (mem_Icc.mp hd3).1
    have hd1_y : (d₁ : ℝ) ≤ y0Param x := (Nat.cast_le.mpr (mem_Icc.mp hd1).2).trans (Nat.floor_le (by unfold y0Param; positivity))
    have hd2_y : (d₂ : ℝ) ≤ y0Param x := (Nat.cast_le.mpr (mem_Icc.mp hd2).2).trans (Nat.floor_le (by unfold y0Param; positivity))
    have hd3_y : (d₃ : ℝ) ≤ y0Param x := (Nat.cast_le.mpr (mem_Icc.mp hd3).2).trans (Nat.floor_le (by unfold y0Param; positivity))
    have hdyQ : dyadicIoc Q = Finset.Icc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊ := by
      ext q; simp only [dyadicIoc, mem_Ioc, mem_Icc]; omega
    have hdyR : dyadicIoc R = Finset.Icc (⌊R⌋₊ + 1) ⌊2 * R⌋₊ := by
      ext r; simp only [dyadicIoc, mem_Ioc, mem_Icc]; omega
    have hfib :
        (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), F_d d₁ d₂ d₃ q r) =
        ∑ q₀ ∈ Q0_fin,
          ∑ q ∈ (Finset.Icc (⌊Q⌋₊ + 1) ⌊2 * Q⌋₊).filter (fun q => Nat.Coprime q a.natAbs),
            ∑ r ∈ (Finset.Icc (⌊R⌋₊ + 1) ⌊2 * R⌋₊).filter (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀),
              F_d d₁ d₂ d₃ q r := by
      have hinner (q : ℕ) (hq : q ∈ Q1F) :
          (∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), F_d d₁ d₂ d₃ q r) =
          ∑ q₀ ∈ Q0_fin, ∑ r ∈ (Finset.Icc (⌊R⌋₊ + 1) ⌊2 * R⌋₊).filter
            (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀), F_d d₁ d₂ d₃ q r := by
        have hmaps : ∀ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), sqFullPart (q * r) ∈ Q0_fin := by
          intro r hr
          obtain ⟨hrR, hlt⟩ := mem_filter.mp hr
          obtain ⟨hrI, hrcop⟩ := mem_filter.mp hrR
          have hqcop := (mem_filter.mp hq).2
          have hqpos : 0 < q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
          have hrpos : 0 < r := by have := (mem_Ioc.mp hrI).1; omega
          have hsf_pos : 1 ≤ sqFullPart (q * r) := Finset.one_le_prod fun p hp =>
            one_le_pow₀ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_le
          have hsf_dvd : sqFullPart (q * r) ∣ q * r :=
            ⟨sqFreePart (q * r), (sqFullPart_mul_sqFreePart (Nat.mul_ne_zero hqpos.ne' hrpos.ne')).symm⟩
          have hsf_cop : Nat.Coprime (sqFullPart (q * r)) a.natAbs :=
            (hqcop.mul_left hrcop).coprime_dvd_left hsf_dvd
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hsf_pos, by omega⟩, hsf_cop⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine sum_congr rfl fun q₀ hq0 => sum_congr ?_ fun _ _ => rfl
        ext r
        simp only [R1F, hdyR, mem_filter]
        have hq0_lt : q₀ < L_sq ^ 3 := by
          have h1 := (mem_Icc.mp (mem_filter.mp hq0).1).2
          have hL3_pos : 1 ≤ L_sq ^ 3 := one_le_pow₀ hLsq_pos
          omega
        constructor
        · rintro ⟨⟨⟨hrI, hrc⟩, _⟩, rfl⟩; exact ⟨hrI, hrc, rfl⟩
        · rintro ⟨hrI, hrc, heq⟩; exact ⟨⟨⟨hrI, hrc⟩, heq.symm ▸ hq0_lt⟩, heq⟩
      calc
        _ = ∑ q ∈ Q1F, ∑ q₀ ∈ Q0_fin,
              ∑ r ∈ (Finset.Icc (⌊R⌋₊ + 1) ⌊2 * R⌋₊).filter
                (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀), F_d d₁ d₂ d₃ q r :=
            sum_congr rfl hinner
        _ = _ := by rw [sum_comm]; dsimp only [Q1F]; rw [hdyQ]
    rw [hfib]
    calc
      _ ≤ ∑ q₀ ∈ Q0_fin, ∑ b₁ ∈ q₀.divisors, x ^ (1 - ε / 2) := by
          refine sum_le_sum fun q₀ hq0 => ?_
          obtain ⟨hq0_I, hq0_cop⟩ := mem_filter.mp hq0
          obtain ⟨hq0_1, hq0_hi⟩ := mem_Icc.mp hq0_I
          have hq0_r : (q₀ : ℝ) ≤ (Real.log x + 1) ^ (3 * (C_sq + 1)) := by
            have h1 : (q₀ : ℝ) ≤ (L_sq : ℝ) ^ 3 := by
              have : q₀ ≤ L_sq ^ 3 := by omega
              exact_mod_cast this
            have h2 : (L_sq : ℝ) ^ 3 ≤ ((Real.log x + 1) ^ (C_sq + 1)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hLsq_le 3
            rw [← Real.rpow_natCast ((Real.log x + 1) ^ (C_sq + 1)) 3,
              ← Real.rpow_mul (by linarith only [hlog_ge1])] at h2
            exact (h1.trans h2).trans_eq (by congr 1; push_cast; ring)
          refine (sum_sqFull_le_bijection (by omega) (by omega) hq0_1 (F_d d₁ d₂ d₃) (fun _ _ => norm_nonneg _)).trans ?_
          refine sum_le_sum fun b₁ hb1 => ?_
          exact hsmooth_x q₀ b₁ d₁ d₂ d₃ hq0_1 hq0_r hq0_cop (Nat.mem_divisors.mp hb1).1
            hd1_1 hd1_y hd2_1 hd2_y hd3_1 hd3_y
      _ = (∑ q₀ ∈ Q0_fin, (q₀.divisors.card : ℝ)) * x ^ (1 - ε / 2) := by
          simp only [sum_const, nsmul_eq_mul, ← sum_mul]
      _ ≤ ((L_sq : ℝ) ^ 6) * x ^ (1 - ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx_pos.le _)
          have hcard_each (q₀ : ℕ) (hq0 : q₀ ∈ Q0_fin) : (q₀.divisors.card : ℝ) ≤ (L_sq : ℝ) ^ 3 := by
            have hq0_le : q₀ ≤ L_sq ^ 3 := by have := (mem_Icc.mp (mem_filter.mp hq0).1).2; omega
            have hq0_pos : 1 ≤ q₀ := (mem_Icc.mp (mem_filter.mp hq0).1).1
            have hdiv_le : q₀.divisors.card ≤ q₀ := by
              have hsub : q₀.divisors ⊆ Finset.Icc 1 q₀ := fun d hd => by
                obtain ⟨hdq, hq0ne⟩ := Nat.mem_divisors.mp hd
                exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdq hq0_pos, Nat.le_of_dvd hq0_pos hdq⟩
              exact (card_le_card hsub).trans_eq (by simp)
            exact_mod_cast hdiv_le.trans hq0_le
          have hQ0_card : (Q0_fin.card : ℝ) ≤ (L_sq : ℝ) ^ 3 := by
            have h1 : Q0_fin.card ≤ (Finset.Icc 1 (L_sq ^ 3 - 1)).card := card_filter_le _ _
            have h2 : (Finset.Icc 1 (L_sq ^ 3 - 1)).card ≤ L_sq ^ 3 := by simp
            exact_mod_cast h1.trans h2
          calc
            (∑ q₀ ∈ Q0_fin, (q₀.divisors.card : ℝ))
              ≤ ∑ _q₀ ∈ Q0_fin, (L_sq : ℝ) ^ 3 := sum_le_sum hcard_each
            _ = (Q0_fin.card : ℝ) * (L_sq : ℝ) ^ 3 := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (L_sq : ℝ) ^ 3 * (L_sq : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hQ0_card (by positivity)
            _ = (L_sq : ℝ) ^ 6 := by ring
  have hY_le : (Y : ℝ) ≤ x ^ (ε / 40) :=
    (Nat.floor_le (by unfold y0Param; positivity)).trans hy0_le_x
  have hLsq6_A : (L_sq : ℝ) ^ 6 * (Real.log x + 1) ^ A ≤ x ^ (ε / 4) := by
    have h1 : (L_sq : ℝ) ^ 6 ≤ ((Real.log x + 1) ^ (C_sq + 1)) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hLsq_le 6
    rw [← Real.rpow_natCast ((Real.log x + 1) ^ (C_sq + 1)) 6,
      ← Real.rpow_mul (by linarith only [hlog_ge1])] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith only [hlog_ge1] : (0 : ℝ) ≤ Real.log x + 1) A)
    rw [← Real.rpow_add (by linarith only [hlog_ge1])] at h2
    exact h2.trans ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by push_cast; linarith)).trans hlog_le1_x)
  have hB_log :
      (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), inner_qr q r) ≤
      x / (Real.log x + 1) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) A)]
    calc
      _ ≤ (∑ _d₁ ∈ Finset.Icc 1 Y, ∑ _d₂ ∈ Finset.Icc 1 Y, ∑ _d₃ ∈ Finset.Icc 1 Y,
            ((L_sq : ℝ) ^ 6) * x ^ (1 - ε / 2)) * (Real.log x + 1) ^ A :=
          mul_le_mul_of_nonneg_right
            (hswap_qr.trans (sum_le_sum fun d₁ hd1 => sum_le_sum fun d₂ hd2 => sum_le_sum fun d₃ hd3 =>
              hpiece_bd d₁ d₂ d₃ hd1 hd2 hd3)) (Real.rpow_nonneg (by linarith only [hlog_ge1]) A)
      _ = ((Y : ℝ) * (Y : ℝ) * (Y : ℝ)) * ((L_sq : ℝ) ^ 6 * (Real.log x + 1) ^ A) * x ^ (1 - ε / 2) := by
          simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
      _ ≤ (x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40)) * x ^ (ε / 4) * x ^ (1 - ε / 2) := by
          have hY3 : (Y : ℝ) * (Y : ℝ) * (Y : ℝ) ≤ x ^ (ε / 40) * x ^ (ε / 40) * x ^ (ε / 40) :=
            mul_le_mul (mul_le_mul hY_le hY_le (Nat.cast_nonneg _) (Real.rpow_nonneg hx_pos.le _))
              hY_le (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _))
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hY3 hLsq6_A (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) (Real.rpow_nonneg (by linarith only [hlog_ge1]) A))
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _)) (Real.rpow_nonneg hx_pos.le _)))
            (Real.rpow_nonneg hx_pos.le _)
      _ = x ^ (1 - 7 * ε / 40) := by
          simp only [← Real.rpow_add hx_pos]; congr 1; ring
      _ ≤ x := (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])).trans_eq (Real.rpow_one x)
  exact hB_log.trans hinv_logA





lemma h5TripleDivisorMain_smooth_brun_sqfull_main (a : ℤ) (k_tot : ℕ) {ε A c₁ c₂ C_sm D_α : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hA : 0 < A) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hCsm : 0 ≤ C_sm) (hDα : 0 ≤ D_α) (hk6 : 6 ≤ k_tot) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q R N₁ N₂ N₃ M : ℝ), x₀ ≤ x →
        (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R →
        Q ^ 7 * R ^ 9 < x ^ 4 → Q ^ 9 * R < x ^ ((32 : ℝ) / 7) → Q * R < x ^ ((11 : ℝ) / 21) →
        x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
        (1 : ℝ) / 2 ≤ M → c₁ * x ≤ N₁ * N₂ * N₃ * M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
        M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) →
        ∀ (L₁ U₁ L₂ U₂ L₃ U₃ : ℕ),
          ⌊N₁⌋₊ ≤ L₁ → U₁ ≤ ⌊2 * N₁⌋₊ →
          ⌊N₂⌋₊ ≤ L₂ → U₂ ≤ ⌊2 * N₂⌋₊ →
          ⌊N₃⌋₊ ≤ L₃ → U₃ ≤ ⌊2 * N₃⌋₊ →
          let Δ₁ : ℝ := N₁ / (Real.log x + 1) ^ C_sm
          let Δ₂ : ℝ := N₂ / (Real.log x + 1) ^ C_sm
          let Δ₃ : ℝ := N₃ / (Real.log x + 1) ^ C_sm
          let A₁ : ℝ := (L₁ : ℝ) + 5 * Δ₁
          let B₁ : ℝ := (U₁ : ℝ) - 5 * Δ₁
          let A₂ : ℝ := (L₂ : ℝ) + 5 * Δ₂
          let B₂ : ℝ := (U₂ : ℝ) - 5 * Δ₂
          let A₃ : ℝ := (L₃ : ℝ) + 5 * Δ₃
          let B₃ : ℝ := (U₃ : ℝ) - 5 * Δ₃
          A₁ ≤ B₁ → A₂ ≤ B₂ → A₃ ≤ B₃ →
          ∀ (α_lo : ℕ → ℂ) (lamP : ℕ → ℝ),
            (∀ m ∈ dyadicIoc M, ‖α_lo m‖ ≤ (Real.log x + 1) ^ D_α) →
            (∀ d, lamP d ≠ 0 → 1 ≤ d ∧ (d : ℝ) ≤ y0Param x) →
            (∀ d, |lamP d| ≤ 1) →
            (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
                ‖∑ m ∈ dyadicIoc M, α_lo m *
                  ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
                    (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
                    (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
                    (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
                      apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖) ≤
              2 * x / (Real.log x) ^ A := by
  let P_sq : ℕ := sqFullLogExp k_tot
  let C_sq : ℝ := 2 * (A + D_α + (P_sq : ℝ) + 10)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hCsq_nn : 0 ≤ C_sq := by dsimp only [C_sq]; positivity
  obtain ⟨C_sf, hCsf, hsqFull_thm⟩ := sum_apWeightC_sqFull_ge_le k_tot
  obtain ⟨x_sm, hx_sm, hsmooth_bd⟩ := h5TripleDivisorMain_smooth_pair_sum_bound hε hε_le hc₁ hc₁₂ hCsm hDα (by linarith : 0 ≤ C_sq + 1)
  obtain ⟨x_y0, hx_y0, hy0_le⟩ := eventually_y0Param_le_rpow (η := ε / 40) (by linarith)
  obtain ⟨x_l1, hx_l1, hlog_le1⟩ := eventually_log_add_one_rpow_le (6 * (C_sq + 1) + A + 4) (by linarith) (η := ε / 4) (by linarith)
  obtain ⟨x_l2, hx_l2, hlog_le2⟩ := eventually_log_add_one_rpow_le (D_α + A + 4) (by linarith) (η := (1 : ℝ) / 10) (by norm_num)
  let K_sf : ℝ := 8 * C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq + 8 * C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot + 1) + 100
  obtain ⟨x_big, hx_big⟩ := eventually_atTop.mp
    (((Real.tendsto_log_atTop.eventually_ge_atTop (max (4 * (16 * c₂ + 3) + (a.natAbs : ℝ) + 10) (2 * K_sf + 10))).and
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 10)).eventually_ge_atTop (2 * K_sf + 10))).and
     (((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 10)).eventually_ge_atTop (64 : ℝ)).and
      (eventually_ge_atTop (max 16 (4 * (16 * c₂ + 3) + (a.natAbs : ℝ) + 10)))))
  let x₀ : ℝ := max (max (max x_sm x_y0) (max x_l1 x_l2)) x_big
  refine ⟨x₀, ((hx_sm.trans (le_max_left _ _)).trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro x Q R N₁ N₂ N₃ M hx hQ hR hQR_lo hQ7R9 hQ9R hQR_hi hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
    L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3 Δ₁ Δ₂ Δ₃ A₁ B₁ A₂ B₂ A₃ B₃ hAB1 hAB2 hAB3 α_lo lamP hα_lo hlam_supp hlam_abs
  have hx_sm' : x_sm ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_y0' : x_y0 ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_l1' : x_l1 ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_l2' : x_l2 ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_big' : x_big ≤ x := (le_max_right _ _).trans hx
  obtain ⟨⟨hlog_big, hrpow_10⟩, ⟨_hrpow_eps, hx_num⟩⟩ := hx_big x hx_big'
  have hx16 : 16 ≤ x := (le_max_left 16 _).trans hx_num
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith
  have hlog_ge2 : 2 ≤ Real.log x + 1 := by
    have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg a.natAbs
    have : (10 : ℝ) ≤ Real.log x := (show (10 : ℝ) ≤ 4 * (16 * c₂ + 3) + (a.natAbs : ℝ) + 10 by linarith only [hc₂, ha_nn]).trans
      ((le_max_left _ _).trans hlog_big)
    linarith only [this]
  have hlogA_le : (Real.log x) ^ A ≤ (Real.log x + 1) ^ A :=
    Real.rpow_le_rpow hlogx_pos.le (by linarith) hA.le
  have hinv_logA : x / (Real.log x + 1) ^ A ≤ x / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left hx_pos.le (Real.rpow_pos_of_pos hlogx_pos A) hlogA_le

  let L_sq : ℕ := ⌊(Real.log x + 1) ^ C_sq⌋₊ + 1
  have hLsq_pos : 1 ≤ L_sq := by dsimp only [L_sq]; omega
  let Q1F := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  let R1F := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  let inner_qr (q r : ℕ) : ℝ :=
    ‖∑ m ∈ dyadicIoc M, α_lo m *
      ∑ n₁ ∈ Finset.Icc L₁ U₁, ∑ n₂ ∈ Finset.Icc L₂ U₂, ∑ n₃ ∈ Finset.Icc L₃ U₃,
        (trapBumpC A₁ B₁ Δ₁ (n₁ : ℝ) * (∑ d ∈ n₁.divisors, (lamP d : ℂ))) *
        (trapBumpC A₂ B₂ Δ₂ (n₂ : ℝ) * (∑ d ∈ n₂.divisors, (lamP d : ℂ))) *
        (trapBumpC A₃ B₃ Δ₃ (n₃ : ℝ) * (∑ d ∈ n₃.divisors, (lamP d : ℂ))) *
          apWeightC a (q * r) (m * n₁ * n₂ * n₃)‖
  have hsplit_sq :
      (∑ q ∈ Q1F, ∑ r ∈ R1F, inner_qr q r) =
      (∑ q ∈ Q1F, ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs ∧ L_sq ^ 3 ≤ sqFullPart (q * r)),
        inner_qr q r) +
      (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), inner_qr q r) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have hf1 : (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs ∧ L_sq ^ 3 ≤ sqFullPart (q * r)) =
        R1F.filter (fun r => L_sq ^ 3 ≤ sqFullPart (q * r)) := by
      ext r; simp only [R1F, mem_filter]; tauto
    have hf2 : R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3) =
        R1F.filter (fun r => ¬ L_sq ^ 3 ≤ sqFullPart (q * r)) := by
      ext r; simp only [mem_filter, not_le]
    rw [hf1, hf2, sum_filter_add_sum_filter_not]
  have hN3_pos : 0 < N₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN3
  have hN2_pos : 0 < N₂ := lt_of_lt_of_le hN3_pos hN32
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN2_pos hN21
  have hN3_ge1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hL1_pos : 1 ≤ L₁ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN1_ge1)).trans hL1
  have hL2_pos : 1 ≤ L₂ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN2_ge1)).trans hL2
  have hL3_pos : 1 ≤ L₃ := (Nat.le_floor (by rw [Nat.cast_one]; exact hN3_ge1)).trans hL3

  have hpartA :
      (∑ q ∈ Q1F, ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs ∧ L_sq ^ 3 ≤ sqFullPart (q * r)),
        inner_qr q r) ≤ x / (Real.log x) ^ A := by
    let X : ℕ := max ⌊x⌋₊ ⌊16 * c₂ * x⌋₊ + 1
    have hX1 : 1 ≤ X := by dsimp only [X]; omega
    let w₁ (n : ℕ) : ℂ := trapBumpC A₁ B₁ Δ₁ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ))
    let w₂ (n : ℕ) : ℂ := trapBumpC A₂ B₂ Δ₂ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ))
    let w₃ (n : ℕ) : ℂ := trapBumpC A₃ B₃ Δ₃ (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ))
    have hprod_in (m : ℕ) (hm : m ∈ dyadicIoc M) (n₁ : ℕ) (hn1 : n₁ ∈ Finset.Icc L₁ U₁)
        (n₂ : ℕ) (hn2 : n₂ ∈ Finset.Icc L₂ U₂) (n₃ : ℕ) (hn3 : n₃ ∈ Finset.Icc L₃ U₃) :
        1 ≤ m * n₁ * n₂ * n₃ ∧ m * n₁ * n₂ * n₃ ≤ X := by
      have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
      have h11 : 1 ≤ n₁ := hL1_pos.trans (mem_Icc.mp hn1).1
      have h21 : 1 ≤ n₂ := hL2_pos.trans (mem_Icc.mp hn2).1
      have h31 : 1 ≤ n₃ := hL3_pos.trans (mem_Icc.mp hn3).1
      refine ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm1 h11) h21) h31, ?_⟩
      have hmR : (m : ℝ) ≤ 2 * M := (Nat.cast_le.mpr (mem_Ioc.mp hm).2).trans (Nat.floor_le (by positivity))
      have h1R : (n₁ : ℝ) ≤ 2 * N₁ := (Nat.cast_le.mpr ((mem_Icc.mp hn1).2.trans hU1)).trans (Nat.floor_le (by positivity))
      have h2R : (n₂ : ℝ) ≤ 2 * N₂ := (Nat.cast_le.mpr ((mem_Icc.mp hn2).2.trans hU2)).trans (Nat.floor_le (by positivity))
      have h3R : (n₃ : ℝ) ≤ 2 * N₃ := (Nat.cast_le.mpr ((mem_Icc.mp hn3).2.trans hU3)).trans (Nat.floor_le (by positivity))
      have hmulR : ((m * n₁ * n₂ * n₃ : ℕ) : ℝ) ≤ 16 * c₂ * x := by
        push_cast
        have h12' := mul_le_mul hmR h1R (Nat.cast_nonneg _) (by positivity)
        have h123' := mul_le_mul h12' h2R (Nat.cast_nonneg _) (by positivity)
        have h1234' := mul_le_mul h123' h3R (Nat.cast_nonneg _) (by positivity)
        linarith [show 2 * M * (2 * N₁) * (2 * N₂) * (2 * N₃) = 16 * (N₁ * N₂ * N₃ * M) by ring]
      have hfl : m * n₁ * n₂ * n₃ ≤ ⌊16 * c₂ * x⌋₊ := Nat.le_floor hmulR
      have hle_max : ⌊16 * c₂ * x⌋₊ ≤ max ⌊x⌋₊ ⌊16 * c₂ * x⌋₊ := le_max_right _ _
      dsimp only [X]; omega
    let f := conv4 (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_lo w₁ w₂ w₃
    have hrew : ∀ q r, inner_qr q r = ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q * r) n‖ := fun q r =>
      congrArg norm (sum_conv4_apWeightC a (q * r) X _ _ _ _ α_lo w₁ w₂ w₃ hprod_in)
    simp_rw [hrew]
    have hw_bd (A_i B_i Δ_i : ℝ) (hAB_i : A_i ≤ B_i) (hΔ_i : 0 < Δ_i) (n : ℕ) :
        ‖trapBumpC A_i B_i Δ_i (n : ℝ) * (∑ d ∈ n.divisors, (lamP d : ℂ))‖ ≤ 1 * (n.divisors.card : ℝ) ^ 1 := by
      rw [norm_mul, one_mul, pow_one]
      have h1 : ‖trapBumpC A_i B_i Δ_i (n : ℝ)‖ ≤ 1 := h5TripleDivisorMain_norm_trapBumpC_le_one hAB_i hΔ_i _
      have h2 : ‖∑ d ∈ n.divisors, (lamP d : ℂ)‖ ≤ (n.divisors.card : ℝ) := by
        calc ‖∑ d ∈ n.divisors, (lamP d : ℂ)‖ ≤ ∑ d ∈ n.divisors, ‖(lamP d : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlam_abs d
          _ = (n.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hf_pt : ∀ n ∈ Finset.Icc 1 X, ‖f n‖ ≤ (Real.log x + 1) ^ D_α * ((n.divisors.card : ℝ) ^ k_tot) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      have htau1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
      have h1 := norm_conv4_le hn1 (dyadicIoc M) (Finset.Icc L₁ U₁) (Finset.Icc L₂ U₂) (Finset.Icc L₃ U₃) α_lo w₁ w₂ w₃
        (B_α := (Real.log x + 1) ^ D_α) (B₁ := 1) (B₂ := 1) (B₃ := 1)
        (k_α := 0) (k₁ := 1) (k₂ := 1) (k₃ := 1)
        (Real.rpow_nonneg (by linarith only [hlog_ge1]) _) zero_le_one zero_le_one zero_le_one
        (fun m hm => by simpa only [pow_zero, mul_one] using hα_lo m hm)
        (fun n₁ _ => hw_bd A₁ B₁ Δ₁ hAB1 (div_pos hN1_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)) n₁)
        (fun n₂ _ => hw_bd A₂ B₂ Δ₂ hAB2 (div_pos hN2_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)) n₂)
        (fun n₃ _ => hw_bd A₃ B₃ Δ₃ hAB3 (div_pos hN3_pos (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _)) n₃)
      simp only [mul_one, zero_add] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ htau1 (by omega))
        (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
    have hQX : Q * R ≤ (X : ℝ) := by
      have h1 : Q * R ≤ x := hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x))
      have h2 : x ≤ (⌊x⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one x).le
      have h3 : (⌊x⌋₊ : ℝ) + 1 ≤ (X : ℝ) := by
        have hnat : ⌊x⌋₊ + 1 ≤ X := by dsimp only [X]; omega
        exact_mod_cast hnat
      exact h1.trans (h2.trans h3)
    have hsq_app := hsqFull_thm a hX1 hLsq_pos hQ hR hQX f
      (Real.rpow_nonneg (by linarith only [hlog_ge1]) D_α) hf_pt
    have hPsq_def : 2 ^ (4 * k_tot) + 2 ^ 8 + 4 = P_sq := rfl
    rw [hPsq_def] at hsq_app
    have hXa_le : ((X + a.natAbs : ℕ) : ℝ) ≤ (16 * c₂ + 3) * x := by
      have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
      have hfl2 : (⌊16 * c₂ * x⌋₊ : ℝ) ≤ 16 * c₂ * x :=
        Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hc₂.le) hx_pos.le)
      have hmax_le : ((max ⌊x⌋₊ ⌊16 * c₂ * x⌋₊ : ℕ) : ℝ) ≤ (16 * c₂ + 1) * x := by
        rcases le_total ⌊x⌋₊ ⌊16 * c₂ * x⌋₊ with h | h
        · rw [max_eq_right h]; nlinarith only [hfl2, hx_pos]
        · rw [max_eq_left h]; nlinarith only [hfl1, hc₂, hx_pos]
      have ha_le : (a.natAbs : ℝ) ≤ x :=
        (show (a.natAbs : ℝ) ≤ 4 * (16 * c₂ + 3) + (a.natAbs : ℝ) + 10 by linarith only [hc₂]).trans
          ((le_max_right 16 _).trans hx_num)
      have hX_cast : (X : ℝ) ≤ (16 * c₂ + 1) * x + 1 := by
        dsimp only [X]; rw [Nat.cast_add, Nat.cast_one]; linarith only [hmax_le]
      push_cast; linarith only [hX_cast, ha_le, hx1]
    have h4Xa_le : ((4 * (X + a.natAbs) : ℕ) : ℝ) ≤ x ^ 2 := by
      have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg a.natAbs
      have hcoef : 4 * (16 * c₂ + 3) ≤ x :=
        (show 4 * (16 * c₂ + 3) ≤ 4 * (16 * c₂ + 3) + (a.natAbs : ℝ) + 10 by linarith only [ha_nn]).trans
          ((le_max_right 16 _).trans hx_num)
      have h4_eq : ((4 * (X + a.natAbs) : ℕ) : ℝ) = 4 * ((X + a.natAbs : ℕ) : ℝ) := by push_cast; ring
      rw [h4_eq]; nlinarith only [hXa_le, hcoef, hx_pos]
    have hlog4_le : Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1 ≤ 2 * (Real.log x + 1) := by
      have h1 : Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by exact_mod_cast (show 0 < 4 * (X + a.natAbs) by omega)) h4Xa_le
      rw [Real.log_pow, Nat.cast_ofNat] at h1; linarith only [h1]
    have hlog4_nn : 0 ≤ Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1 :=
      by linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * (X + a.natAbs) by omega) : (1 : ℝ) ≤ ((4 * (X + a.natAbs) : ℕ) : ℝ))]

    have hA1 :
        C_sf * (Real.log x + 1) ^ D_α * (((a.natAbs.divisors.card : ℝ) ^ k_tot) * (4 * Q * R)) ≤
        (1 / 2) * (x / (Real.log x + 1) ^ A) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have hK_x : 8 * C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot) ≤ x ^ ((1 : ℝ) / 10) := by
        have h1 : 8 * C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot) ≤ 2 * K_sf + 10 := by
          dsimp only [K_sf]
          have hnn1 : 0 ≤ 8 * C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsf.le) (by linarith)) (pow_nonneg zero_le_two _)
          have hnn2 : 0 ≤ C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot) :=
            mul_nonneg hCsf.le (pow_nonneg (Nat.cast_nonneg _) _)
          linarith only [hCsf, hnn1, hnn2]
        exact h1.trans hrpow_10
      have hDA_x : (Real.log x + 1) ^ D_α * (Real.log x + 1) ^ A ≤ x ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_add (by linarith)]
        exact (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans (hlog_le2 x hx_l2')
      have hprod_le :
          (8 * C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot)) * ((Real.log x + 1) ^ D_α * (Real.log x + 1) ^ A) * (Q * R) ≤
          x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) :=
        mul_le_mul (mul_le_mul hK_x hDA_x (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)) (by positivity))
          hQR_hi.le (by nlinarith only [hQ, hR]) (by positivity)
      have hx_pow : x ^ ((1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) * x ^ ((11 : ℝ) / 21) ≤ x := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one x)
      have hrew_a1 : ∀ c d t q r a1 : ℝ, 2 * (c * d * (t * (4 * q * r)) * a1) = (8 * c * t) * (d * a1) * (q * r) :=
        fun _ _ _ _ _ _ => by ring
      have hle_x := hprod_le.trans hx_pow
      rw [← hrew_a1] at hle_x
      linarith only [hle_x]
    have hA2 :
        C_sf * (Real.log x + 1) ^ D_α *
          (((X + a.natAbs : ℕ) : ℝ) * (Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1) ^ P_sq / Real.sqrt (L_sq : ℝ)) ≤
        (1 / 2) * (x / (Real.log x + 1) ^ A) := by
      have hsqrt_Lsq : (Real.log x + 1) ^ (A + D_α + (P_sq : ℝ) + 10) ≤ Real.sqrt (L_sq : ℝ) := by
        have hLge : (Real.log x + 1) ^ C_sq ≤ (L_sq : ℝ) := by
          dsimp only [L_sq]; push_cast; exact (Nat.lt_floor_add_one _).le
        have hsq_eq : ((Real.log x + 1) ^ (A + D_α + (P_sq : ℝ) + 10)) ^ 2 = (Real.log x + 1) ^ C_sq := by
          have ht : 0 < Real.log x + 1 := by linarith only [hlog_ge1]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht.le]
          dsimp only [C_sq]; congr 1; push_cast
          exact (fun a d p : ℝ => (by ring : (a + d + p + 10) * 2 = 2 * (a + d + p + 10))) A D_α (P_sq : ℝ)
        exact (Real.le_sqrt_of_sq_le (hsq_eq.trans_le hLge))
      have hpow_le : (Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1) ^ P_sq ≤ (2 : ℝ) ^ P_sq * (Real.log x + 1) ^ P_sq := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hlog4_nn hlog4_le P_sq
      have hnum_le :
          ((X + a.natAbs : ℕ) : ℝ) * (Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1) ^ P_sq ≤
          ((16 * c₂ + 3) * x) * ((2 : ℝ) ^ P_sq * (Real.log x + 1) ^ P_sq) :=
        mul_le_mul hXa_le hpow_le (pow_nonneg hlog4_nn _) (mul_nonneg (by linarith only [hc₂]) hx_pos.le)
      have hdiv_le := div_le_div₀ (mul_nonneg (mul_nonneg (by linarith only [hc₂]) hx_pos.le)
        (mul_nonneg (pow_nonneg zero_le_two _) (pow_nonneg (by linarith only [hlog_ge1]) _)))
        hnum_le (Real.rpow_pos_of_pos (by linarith only [hlog_ge1]) _) hsqrt_Lsq
      have h1 := mul_le_mul_of_nonneg_left (a := C_sf * (Real.log x + 1) ^ D_α) hdiv_le
        (mul_nonneg hCsf.le (Real.rpow_nonneg (by linarith only [hlog_ge1]) _))
      have hsplit_pow : (Real.log x + 1) ^ (A + D_α + (P_sq : ℝ) + 10) =
          (Real.log x + 1) ^ A * (Real.log x + 1) ^ D_α * (Real.log x + 1) ^ P_sq * (Real.log x + 1) ^ (10 : ℝ) := by
        rw [Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_natCast]
      have hrew_a2 :
          C_sf * (Real.log x + 1) ^ D_α *
            (((16 * c₂ + 3) * x) * ((2 : ℝ) ^ P_sq * (Real.log x + 1) ^ P_sq) /
              (Real.log x + 1) ^ (A + D_α + (P_sq : ℝ) + 10)) =
          (C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq / (Real.log x + 1) ^ (10 : ℝ)) * (x / (Real.log x + 1) ^ A) := by
        rw [hsplit_pow]
        exact (fun c pd xx c16 tw pp pA p10 (hpa : pA ≠ 0) (hpd : pd ≠ 0) (hpp : pp ≠ 0) (hp10 : p10 ≠ 0) => by
            field_simp [hpa, hpd, hpp, hp10])
          C_sf ((Real.log x + 1) ^ D_α) x (16 * c₂ + 3) ((2 : ℝ) ^ P_sq) ((Real.log x + 1) ^ P_sq)
          ((Real.log x + 1) ^ A) ((Real.log x + 1) ^ (10 : ℝ))
          (Real.rpow_pos_of_pos (by linarith) _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne'
          (pow_pos (by linarith) _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne'
      have hcoef_le : C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq / (Real.log x + 1) ^ (10 : ℝ) ≤ 1 / 2 := by
        have hlog10 : Real.log x + 1 ≤ (Real.log x + 1) ^ (10 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one (Real.log x + 1)]
          exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by norm_num)
        have h2c : 2 * (C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq) ≤ Real.log x + 1 := by
          have h1' : 2 * (C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq) ≤ 2 * K_sf + 10 := by
            dsimp only [K_sf]
            have hnn1 : 0 ≤ C_sf * (16 * c₂ + 3) * (2 : ℝ) ^ P_sq :=
              mul_nonneg (mul_nonneg hCsf.le (by linarith)) (pow_nonneg zero_le_two _)
            have hnn2 : 0 ≤ 8 * C_sf * ((a.natAbs.divisors.card : ℝ) ^ k_tot + 1) :=
              mul_nonneg (mul_nonneg (by norm_num) hCsf.le) (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) zero_le_one)
            linarith only [hnn1, hnn2]
          exact h1'.trans (((le_max_right _ _).trans hlog_big).trans (by linarith))
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        linarith only [h2c, hlog10]
      exact (h1.trans_eq hrew_a2).trans (mul_le_mul_of_nonneg_right hcoef_le
        (div_nonneg hx_pos.le (Real.rpow_nonneg (by linarith) _)))
    have hcomb_A :
        C_sf * (Real.log x + 1) ^ D_α *
          ((((a.natAbs.divisors.card : ℝ) ^ k_tot) * (4 * Q * R)) +
            ((X + a.natAbs : ℕ) : ℝ) * (Real.log ((4 * (X + a.natAbs) : ℕ) : ℝ) + 1) ^ P_sq / Real.sqrt (L_sq : ℝ)) ≤
        x / (Real.log x + 1) ^ A := by
      rw [mul_add]; linarith only [hA1, hA2]
    exact (hsq_app.trans hcomb_A).trans hinv_logA

  have hpartB :
      (∑ q ∈ Q1F, ∑ r ∈ R1F.filter (fun r => sqFullPart (q * r) < L_sq ^ 3), inner_qr q r) ≤
        x / (Real.log x) ^ A :=
    smooth_brun_sqfull_partB a hε hCsq_nn hx16 hN3 hN32 hN21 hlog_ge1 hlog_ge2 hinv_logA
      (hy0_le x hx_y0') (hlog_le1 x hx_l1') hL1 hU1 hL2 hU2 hL3 hU3 hAB1 hAB2 hAB3 α_lo lamP
      hlam_supp hlam_abs (fun q₀ b₁ d₁ d₂ d₃ hq0_1 hq0_r hq0_cop hb1 hd1_1 hd1_y hd2_1 hd2_y hd3_1 hd3_y =>
        hsmooth_bd a x Q R N₁ N₂ N₃ M hx_sm' hQ hR hQR_lo hQ7R9 hQ9R hQR_hi
          hN3 hN32 hN21 hN1 hM hprod_lo hprod_hi hM_ub
          q₀ b₁ d₁ d₂ d₃ hq0_1 hq0_r hq0_cop hb1
          hd1_1 hd1_y hd2_1 hd2_y hd3_1 hd3_y
          L₁ U₁ L₂ U₂ L₃ U₃ hL1 hU1 hL2 hU2 hL3 hU3 hAB1 hAB2 hAB3 α_lo hα_lo)
  rw [hsplit_sq]
  exact (add_le_add hpartA hpartB).trans_eq (by ring)


end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
