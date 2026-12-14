import Conjectures.TwinPrimes.PowerfulModuliMangoldtAndPowerError.Counting
import Conjectures.TwinPrimes.PowerfulModuliMangoldtAndPowerError.Progressions

open Finset Filter TwinPowerfulModuli

/-- The power saving from the modulus cutoff absorbs arbitrary logarithms. -/
private theorem log_saving {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧
      Real.log (2*(n:ℝ))^2 * (Real.log n)^A ≤ 4 * (n:ℝ)^(ε/2) := by
  have h := (isLittleO_log_rpow_rpow_atTop (A+2) (show 0 < ε/2 by linarith)).bound
    (show (0:ℝ) < 1 by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h,(Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_ge_atTop 2] with n hpow hl hn
  change 1 ≤ Real.log (n:ℝ) at hl
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl' : 0 < Real.log (n:ℝ) := by linarith
  have hl₂ : 0 ≤ Real.log (2*(n:ℝ)) := Real.log_nonneg (by linarith)
  have hi : Real.log (2*(n:ℝ)) ≤ 2*Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hn']
  have hpow' : (Real.log n)^(A+2) ≤ (n:ℝ)^(ε/2) := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hl'.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),one_mul] using hpow
  refine ⟨hl,?_⟩
  calc
    _ ≤ (2*Real.log n)^2 * (Real.log n)^A :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl₂ hi _) (Real.rpow_nonneg hl'.le _)
    _ = 4 * (Real.log n)^(A+2) := by rw [Real.rpow_add hl',Real.rpow_two]; ring
    _ ≤ _ := by linarith

theorem Conjectures.TwinPrimes.PowerfulModuliMangoldtAndPowerError : (by
  classical
  exact
    ∀ ε A : ℝ, 0<ε → ε<1 → 0<A → ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, 3≤N₀ ∧ ∀ N≥N₀,
        let S := (Finset.Icc (1 : ℕ) N).filter (fun (q : ℕ) => (q : ℝ)≤(N : ℝ)^(1-ε) ∧
          ∀ p ∈ q.primeFactors, p^2 ∣ q)
        ∀ a : ℕ → ℕ, (∀ q ∈ S, (a q).Coprime q) →
        let I := fun q : ℕ => (Finset.Icc 1 N).filter (fun n => Nat.mod n q = Nat.mod (a q) q)
        (∑ q ∈ S, |(∑ n ∈ I q, ArithmeticFunction.vonMangoldt n) - (N : ℝ)/(q.totient : ℝ)|) ≤
          C*(N : ℝ)/(Real.log (N : ℝ))^A ∧
        (∑ q ∈ S, ∑ n ∈ (I q).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n) ≤
          C*(N : ℝ)^(1-ε/2)*(Real.log (2*(N : ℝ)))^2) := by
  classical
  intro ε A hε _ _
  obtain ⟨B,hB,hcard⟩ := card_bound
  obtain ⟨K,hK,hprog⟩ := progression_bound
  obtain ⟨E,hE,hpowers⟩ := higher_powers_bound
  let C := 4*(B*K) + B*E
  have hC₁ : 4*(B*K) ≤ C := le_add_of_nonneg_right (by positivity)
  have hC₂ : B*E ≤ C := le_add_of_nonneg_left (by positivity)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (log_saving hε A)
  refine ⟨C, by dsimp [C]; positivity, max 3 n₀, le_max_left .., ?_⟩
  intro N hN S a ha I
  have hN₃ : 3 ≤ N := le_trans (le_max_left ..) hN
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨hl,hsave⟩ := hn₀ N ((le_max_right ..).trans hN)
  have hlog : 0 < Real.log (N:ℝ) := by linarith
  have hlog₂ : 1 ≤ Real.log (2*(N:ℝ)) :=
    hl.trans (Real.log_le_log hn (by linarith))
  have hh := hcard N ((N:ℝ)^(1-ε)) (Real.rpow_nonneg hn.le _)
  change (S.card:ℝ) ≤ B * Real.sqrt ((N:ℝ)^(1-ε)) at hh
  have hsqrt : Real.sqrt ((N:ℝ)^(1-ε)) * Real.sqrt N = (N:ℝ)^(1-ε/2) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hn.le,← Real.rpow_add hn]
    congr 1
    ring
  have hcount : (S.card:ℝ) * Real.sqrt N ≤ B * (N:ℝ)^(1-ε/2) := by
    rw [← hsqrt,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg _)
  constructor
  · have hsum := S.sum_le_card_nsmul
      (fun q => |(∑ n ∈ I q, ArithmeticFunction.vonMangoldt n) - (N:ℝ)/q.totient|)
      (K * Real.sqrt N * Real.log (2*(N:ℝ))^2) (by
        intro q hq
        have hr : q ∈ Icc 1 N := by
          simp only [S, mem_filter] at hq
          exact hq.1
        exact hprog N q (a q) hN₃ (mem_Icc.mp hr).1 (mem_Icc.mp hr).2 (ha q hq))
    rw [nsmul_eq_mul] at hsum
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog A)).mpr
    calc
      _ ≤ ((S.card:ℝ) * (K * Real.sqrt N * Real.log (2*(N:ℝ))^2)) * (Real.log N)^A :=
        mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hlog.le _)
      _ = ((S.card:ℝ)*Real.sqrt N)*K * (Real.log (2*(N:ℝ))^2 * (Real.log N)^A) := by ring
      _ ≤ (B*(N:ℝ)^(1-ε/2))*K * (4*(N:ℝ)^(ε/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hcount hK.le) hsave (by positivity) (by positivity)
      _ = 4*(B*K) * ((N:ℝ)^(1-ε/2) * (N:ℝ)^(ε/2)) := by ring
      _ = 4*(B*K) * N := by rw [← Real.rpow_add hn]; ring_nf; rw [Real.rpow_one]
      _ ≤ C*N := mul_le_mul_of_nonneg_right hC₁ hn.le
  · have hsum := S.sum_le_card_nsmul
      (fun q => ∑ n ∈ (I q).filter (fun n => ¬n.Prime), ArithmeticFunction.vonMangoldt n)
      (E * Real.sqrt N) (fun q _ => hpowers N q (a q))
    rw [nsmul_eq_mul] at hsum
    calc
      _ ≤ (S.card:ℝ)*(E * Real.sqrt N) := hsum
      _ = ((S.card:ℝ)*Real.sqrt N)*E := by ring
      _ ≤ (B*(N:ℝ)^(1-ε/2))*E := mul_le_mul_of_nonneg_right hcount hE.le
      _ = B*E * (N:ℝ)^(1-ε/2) := by ring
      _ ≤ C * (N:ℝ)^(1-ε/2) := mul_le_mul_of_nonneg_right hC₂ (Real.rpow_nonneg hn.le _)
      _ ≤ _ := le_mul_of_one_le_right (by dsimp [C]; positivity) (by nlinarith only [hlog₂, sq_nonneg (Real.log (2*(N:ℝ))-1)])
