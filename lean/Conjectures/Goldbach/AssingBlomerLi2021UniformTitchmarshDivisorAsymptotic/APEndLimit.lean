import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APEndCoarse

/-! Passage from the square-root range with integer endpoints to all real parameters. -/
noncomputable section
open Finset Filter
namespace TDAP

def δ : ℝ := 0.0000000001

private theorem large_scale {X : ℝ} {x : ℕ} (hx : 4 ≤ x) (h : X < (x:ℝ) + 1)
    (hp : 0 < X) (hl : 2 ≤ L x) :
    X ^ δ ≤ L x ^ 50 ∧ X ^ (1 + δ) ≤ (x:ℝ) * L x ^ 50 ∧
    X ^ ((1:ℝ)/2 + δ) ≤ Real.sqrt x * L x ^ 500 ∧ X ^ δ ≤ L x ^ 100 := by
  have h4 : (4:ℝ) ≤ x := by exact_mod_cast hx
  have h1 : 1 ≤ L x := by linarith
  have h2 : X ≤ x * (2:ℝ) := by linarith
  have hsq : X ≤ (x:ℝ)^2 := h2.trans (by rw [sq]; gcongr; linarith)
  have he : X ^ δ ≤ L x ^ 2 := by
    rw [l_pow, show (0.0000000001:ℝ) * (↑(2:ℕ)) = (2:ℕ) * δ by norm_num [δ],
      Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow hp.le hsq (by unfold δ; norm_num)
  have hprod : 2 * X ^ δ ≤ L x ^ 3 :=
    (mul_le_mul hl he (by positivity) (by positivity)).trans_eq (pow_succ' (L x) 2).symm
  refine ⟨he.trans (pow_le_pow_right₀ h1 (by decide)), ?_, ?_,
    he.trans (pow_le_pow_right₀ h1 (by decide))⟩
  · rw [Real.rpow_add hp, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left
        (hprod.trans (pow_le_pow_right₀ h1 (by decide))) (by positivity)))
  · rw [Real.rpow_add hp, ← Real.sqrt_eq_rpow]
    have hs : Real.sqrt X ≤ Real.sqrt x * 2 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left
        (hprod.trans (pow_le_pow_right₀ h1 (by decide))) (by positivity)))

private theorem eventual (h : IntegerBound) (A : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (y u v : ℕ) (a : ℤ) (c b : ℕ),
      y ≤ ⌊X⌋₊ → (v:ℝ) ≤ X ^ ((1:ℝ)/2 + δ) →
      a ≠ 0 → (a.natAbs:ℝ) ≤ X ^ (1 + δ) → 1 ≤ c → (c:ℝ) ≤ X ^ δ → b.Coprime c →
      |∑ q ∈ mods a c b u v, original a q y ⌊X⌋₊| ≤ X / Real.log X ^ A := by
  have ht : Tendsto (fun X : ℝ => ⌊X⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hd : 0 < δ := by norm_num [δ]
  filter_upwards [ht.eventually h, ht.eventually_ge_atTop 4, (tendsto_L.comp ht).eventually_ge_atTop 2,
    (isLittleO_log_rpow_rpow_atTop A hd).bound zero_lt_one, eventually_gt_atTop 1]
    with X hX h4 hl hlog h1
  intro y u v a c b hy hv ha hab hc hcX hb
  have hp : 0 < X := zero_lt_one.trans h1
  obtain ⟨ch,ah,vh,hh⟩ := large_scale h4 (Nat.lt_floor_add_one X) hp hl
  have hbasic : Basic ⌊X⌋₊ a c b :=
    ⟨by omega, ha, hab.trans ah, hc, hcX.trans ch, hb⟩
  simp only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg hp.le δ)] at hlog
  apply (hX a c b y u v hbasic hy (hv.trans vh)).trans
  have hlog' : Real.log X ^ A ≤ L ⌊X⌋₊ ^ 100 :=
    (le_abs_self _).trans (hlog.trans hh)
  exact div_le_div₀ hp.le (Nat.floor_le hp.le) (Real.rpow_pos_of_pos (Real.log_pos h1) _) hlog'

theorem settle (h : ProjectedBound) : (letI := Classical.propDecidable;
∃ δ : ℝ, 0 < δ ∧ δ < (1 : ℝ) / 4 ∧
  ∀ A : ℝ, 0 < A →
    ∃ C_abl : ℝ, 0 < C_abl ∧
      ∀ (X Y Q₁ Q₂ : ℝ) (a : ℤ) (c c₀ : ℕ),
        4 ≤ X → 0 ≤ Y → Y < X →
        1 ≤ Q₁ → Q₁ ≤ Q₂ → Q₂ ≤ (X ^ (((1 : ℝ) / 2) + δ)) →
        a ≠ 0 → (Int.natAbs a : ℝ) ≤ (X ^ (1 + δ)) →
        1 ≤ c → (c : ℝ) ≤ (X ^ δ) → Nat.Coprime c₀ c →
        |∑ q ∈ (Finset.Icc ⌊Q₁⌋₊ ⌊Q₂⌋₊).filter
            (fun q : ℕ => 1 ≤ q ∧ Nat.Coprime q (Int.natAbs a) ∧ q % c = c₀ % c),
          ((∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Ioc ⌊Y⌋₊ ⌊X⌋₊).filter
               (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
          C_abl * X / ((Real.log X) ^ A)) := by
  refine ⟨δ, by norm_num [δ], by norm_num [δ], ?_⟩
  intro A hA
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((eventual (integer_of_projected h) A).and
    (eventually_ge_atTop (4:ℝ)))
  have h4 : 4 ≤ K := (hK K le_rfl).2
  have ht : 0 < Real.log K := Real.log_pos (by linarith)
  let B := K * (K * Real.log K) * Real.log K ^ A
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro X Y U V a c b hx _ hy hu hv hvx ha hab hc hcx hbc
  have hp : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hvp : 0 ≤ V := by linarith
  suffices aux : |∑ q ∈ mods a c b ⌊U⌋₊ ⌊V⌋₊, original a q ⌊Y⌋₊ ⌊X⌋₊| ≤
      (B + 1) * X / Real.log X ^ A by
    apply le_trans (le_of_eq _) aux
    refine congrArg abs (sum_congr ?_ ?_)
    · ext q
      simp only [mods, mem_filter]
    · intro q _
      rw [original_eq]
      congr!
  rcases le_total K X with hk|hk
  · exact ((hK X hk).1 _ _ _ a c b (Nat.floor_mono hy.le)
      ((Nat.floor_le hvp).trans hvx) ha hab hc hcx hbc).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le (by linarith)) (by positivity))
  have hv' : V ≤ X := hvx.trans ((Real.rpow_le_rpow_of_exponent_le
    (by linarith : 1 ≤ X) (show (1:ℝ)/2 + δ ≤ 1 by norm_num [δ])).trans_eq (Real.rpow_one _))
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right (coarse (Nat.floor_mono hv')) (by positivity)).trans ?_
  have hxl : (⌊X⌋₊:ℝ) ≤ K := (Nat.floor_le hp.le).trans hk
  have hxp : (0:ℝ) < ⌊X⌋₊ := by
    exact_mod_cast Nat.floor_pos.mpr (show 1 ≤ X by linarith)
  calc
    _ ≤ B := by
      have hy' := Real.log_natCast_nonneg ⌊X⌋₊
      unfold B
      gcongr
    _ ≤ _ := le_trans (by linarith : B ≤ B + 1)
      (le_mul_of_one_le_right (by positivity) (by linarith))

end TDAP
