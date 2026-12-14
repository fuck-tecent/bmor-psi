import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart084

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixGeometry

namespace Wu2008DoubleSieve.HighSix

open Finset Real

open scoped Classical

noncomputable def s : ℝ := 13 / 5

noncomputable def S : ℝ := 179 / 50

noncomputable def alpha : ℝ := 100 / 1327

noncomputable def left : ℝ := 807 / 2654

noncomputable def right : ℝ := 827 / 2654

noncomputable def P (N : ℕ) : Finset ℕ := primeWindow N ((N : ℝ)^left) ((N : ℝ)^right)

noncomputable def R (N : ℕ) (δ : ℝ) (p : ℕ) : ℝ := (N : ℝ)^(1/2-δ)/(p : ℝ)

noncomputable def z (N : ℕ) (δ : ℝ) (p : ℕ) : ℝ := wuLocalCutoff N δ p S

noncomputable def w (N : ℕ) (δ : ℝ) (p : ℕ) : ℝ := wuLocalCutoff N δ p s

theorem parameters : 0 < alpha ∧ alpha < left ∧ left < right ∧
    1 - 1/s - 2/S = 132/2327 ∧ S-S/s = 716/325 ∧ 2 ≤ S-S/s := by
  norm_num [alpha, left, right, s, S]

theorem ratio_bounds {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    1 < R N δ p ∧ R N δ p ≤ (N : ℝ)^(alpha*s) ∧
      (N : ℝ)^(1/2-δ-right) ≤ R N δ p := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  obtain ⟨hpp, _, hpl, hpr⟩ := mem_primeWindow.mp hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hlo : (N : ℝ)^(1/2-δ-right) ≤ R N δ p := by
    apply (le_div_iff₀ hp0).mpr
    calc
      _ ≤ (N : ℝ)^(1/2-δ-right) * (N : ℝ)^right :=
        mul_le_mul_of_nonneg_left hpr.le (by positivity)
      _ = (N : ℝ)^(1/2-δ) := by rw [← rpow_add hN0]; congr 1; ring
  refine ⟨?_, ?_, hlo⟩
  · exact (one_lt_rpow hN1 (by dsimp [right]; linarith)).trans_le hlo
  · apply (div_le_iff₀ hp0).mpr
    calc
      _ ≤ (N : ℝ)^(alpha*s+left) :=
        rpow_le_rpow_of_exponent_le hN1.le (by norm_num [alpha, s, left]; linarith)
      _ = (N : ℝ)^(alpha*s) * (N : ℝ)^left := rpow_add hN0 _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpl (by positivity)

theorem cutoff_geometry {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    1 < z N δ p ∧ z N δ p ≤ w N δ p ∧
      w N δ p ≤ (N : ℝ)^alpha ∧ (N : ℝ)^alpha < (p : ℝ) := by
  have hr := ratio_bounds hN hδ hδhi hp
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  refine ⟨one_lt_rpow hr.1 (by norm_num [S]),
    rpow_le_rpow_of_exponent_le hr.1.le (by norm_num [S, s]), ?_, ?_⟩
  · calc
      w N δ p ≤ ((N : ℝ)^(alpha*s))^(1/s) :=
        rpow_le_rpow (le_of_lt hr.1 |>.trans' zero_le_one) hr.2.1 (by norm_num [s])
      _ = (N : ℝ)^alpha := by
        rw [← rpow_mul hN0]
        congr 1
        norm_num [alpha, s]
  · exact (rpow_lt_rpow_of_exponent_lt hN1 (by norm_num [alpha, left])).trans_le
      (mem_primeWindow.mp hp).2.2.1

theorem inner_lt_outer {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) : q < p := by
  have hg := cutoff_geometry hN hδ hδhi hp
  exact_mod_cast (mem_primeWindow.mp hq).2.2.2.trans_le (hg.2.2.1.trans hg.2.2.2.le)

theorem repeated_zero {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    wuOmegaRepeated N p δ s S = 0 := by
  apply sum_eq_zero
  intro q hq
  obtain ⟨hq, hd⟩ := mem_filter.mp hq
  have hlt := inner_lt_outer hN hδ hδhi hp hq
  have hqp := (mem_primeWindow.mp hq).1
  rcases (Nat.dvd_prime (mem_primeWindow.mp hp).1).mp hd with he | he
  · exact False.elim (hqp.ne_one he)
  · exact False.elim (Nat.ne_of_lt hlt he)

theorem source_pair_count {N p q : ℕ} {v : ℝ} (hq : q.Prime) (hv : v ≤ (q : ℝ)) :
    sourceSieveCount N (p*q) (p*N) v = sourceSieveCount N (p*q) ((p*q)*N) v := by
  have hc : sourceSieveCarrier N (p*q) (p*N) v =
      sourceSieveCarrier N (p*q) ((p*q)*N) v := by
    ext a
    simp only [sourceSieveCarrier, mem_filter]
    rw [show p*q*N = q*(p*N) by ring,
      SingleUpperCounts.sifted_selected_modulus hq hv]
  exact congrArg (fun t : Finset ℕ => (t.card : ℤ)) hc

theorem inner_lower_cutoff {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) :
    (N : ℝ)^(1/25 : ℝ) ≤ z N δ p := by
  have hr := ratio_bounds hN hδ hδhi hp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  calc
    _ ≤ (N : ℝ)^((1/2-δ-right)*(1/S)) :=
      rpow_le_rpow_of_exponent_le hN1 (by norm_num [right, S]; linarith)
    _ = ((N : ℝ)^(1/2-δ-right))^(1/S) :=
      rpow_mul (Nat.cast_nonneg N) _ _
    _ ≤ _ := rpow_le_rpow (by positivity) hr.2.2 (by norm_num [S])

theorem pair_level_geometry {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) :
    (z N δ p)^2 ≤ (N : ℝ)^(1/2-δ)/(p*q : ℕ) ∧
      z N δ p ≤ (wuVariableRosserLevel N δ (p*q) : ℝ) := by
  have hr := ratio_bounds hN hδ hδhi hp
  have hg := cutoff_geometry hN hδ hδhi hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_primeWindow.mp hq).1.pos
  have hR0 : 0 < R N δ p := zero_lt_one.trans hr.1
  have hzq : (z N δ p)^2 * (q : ℝ) ≤ R N δ p := by
    calc
      _ ≤ (z N δ p)^2 * w N δ p :=
        mul_le_mul_of_nonneg_left (mem_primeWindow.mp hq).2.2.2.le (sq_nonneg _)
      _ = (R N δ p)^(2/S+1/s) := by
        change ((R N δ p)^(1/S))^2 * (R N δ p)^(1/s) = _
        rw [pow_two, ← rpow_add hR0, ← rpow_add hR0]
        congr 1
        ring
      _ ≤ (R N δ p)^(1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hr.1.le (by norm_num [S, s])
      _ = _ := rpow_one _
  have hzz : (z N δ p)^2 ≤ (N : ℝ)^(1/2-δ)/(p*q : ℕ) := by
    rw [Nat.cast_mul, ← div_div]
    change (z N δ p)^2 ≤ R N δ p / (q : ℝ)
    exact (le_div_iff₀ hq0).mpr hzq
  refine ⟨hzz, ?_⟩
  have hfloor : (N : ℝ)^(1/2-δ)/(p*q : ℕ) <
      (wuVariableRosserLevel N δ (p*q) : ℝ) := by
    unfold wuVariableRosserLevel
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ)^(1/2-δ)/(p*q : ℕ))
  exact (show z N δ p ≤ (z N δ p)^2 by nlinarith [hg.1]).trans (hzz.trans hfloor.le)

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixFinite

namespace Wu2008DoubleSieve.HighSix

open Finset Real

open scoped Classical

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def O1 (N : ℕ) (δ : ℝ) : ℝ := ∑ p ∈ P N, wuOmega1 N p δ S

noncomputable def O2 (N : ℕ) (δ : ℝ) : ℝ := ∑ p ∈ P N, wuOmega2 N p δ s S

noncomputable def O3 (N : ℕ) (δ : ℝ) : ℝ := ∑ p ∈ P N, wuOmega3 N p δ s S

noncomputable def C6 (N : ℕ) : ℝ := ∑ p ∈ P N, (sieveCount N p N ((N : ℝ)^alpha) : ℝ)

noncomputable def B6 (N : ℕ) (δ : ℝ) : ℝ :=
  boxTheta N ((N : ℝ)^(1/2-δ)) (fun _ : Fin 1 => P N)

noncomputable def J : ℝ := ∫ v in (1-1/s)..(1-1/S), log (S*v-1)/(v*(1-v))

noncomputable def pairMain (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, ∑ q ∈ primeWindow N (z N δ p) (w N δ p),
    (logarithmicIntegral N / (Nat.totient (p*q) : ℝ)) *
      ordinaryRosserMainSum false N (p*q) (wuVariableRosserLevel N δ (p*q)) (z N δ p)

noncomputable def pairRemainder (N : ℕ) (δ : ℝ) : ℝ :=
  ∑ p ∈ P N, ∑ q ∈ primeWindow N (z N δ p) (w N δ p),
    ordinaryRosserRemainder false N (p*q) (wuVariableRosserLevel N δ (p*q)) (z N δ p)

theorem count_finite {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    2*C6 N ≤ O1 N δ - O2 N δ + O3 N δ := by
  have hpoint (p : ℕ) (hp : p ∈ P N) :
      2*(sieveCount N p N ((N : ℝ)^alpha) : ℝ) ≤
        wuOmega1 N p δ S - wuOmega2 N p δ s S + wuOmega3 N p δ s S := by
    have hg := cutoff_geometry hN hδ hδhi hp
    have hf := wu_omega_weighted_finite N p hg.2.1
    rw [repeated_zero hN hδ hδhi hp, add_zero] at hf
    have hm : (sourceSieveCount N p (p*N) ((N : ℝ)^alpha) : ℝ) ≤
        (sourceSieveCount N p (p*N) (w N δ p) : ℝ) := by
      exact_mod_cast sourceSieveCount_antitone N p (p*N) hg.2.2.1
    rw [SingleUpperCounts.source_count (mem_primeWindow.mp hp).1 hg.2.2.2.le] at hm
    exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans hf
  have hf := sum_le_sum hpoint
  simpa only [C6, O1, O2, O3, sum_add_distrib, sum_sub_distrib, ← mul_sum] using hf

theorem omega2_finite_lower {N : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) :
    pairMain N δ + pairRemainder N δ ≤ O2 N δ := by
  unfold pairMain pairRemainder O2 wuOmega2
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hg := pair_level_geometry hN hδ hδhi hp hq
  rw [source_pair_count (N := N) (p := p) (v := wuLocalCutoff N δ p S)
    (mem_primeWindow.mp hq).1 (mem_primeWindow.mp hq).2.2.1]
  exact ordinaryRosser_lower_finite hg.2

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixBV

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem double_AP_expansion (N Q : ℕ) (A B : Finset ℕ) :
    convolutionAPError N Q (Fin.cons B (fun _ : Fin 1 => A)) =
      ∑ p ∈ A, ∑ q ∈ B,
        ∑ r ∈ (Icc 1 (Q/(p*q))).filter (fun r => r.Coprime ((p*q)*N)),
          |primeAPError N (p*q*r) N| := by
  rw [convolutionAPError_eq_support_sum]
  change (∑ d ∈ boxConvolutionSupport (Fin.cons B (fun _ : Fin 1 => A)),
    (convolutionCoeff (Fin.cons B (fun _ : Fin 1 => A)) d : ℝ) *
      ∑ r ∈ (Icc 1 (Q/d)).filter (fun r => r.Coprime (d*N)),
        |primeAPError N (d*r) N|) = _
  rw [boxConvolution_sum_cons]
  exact SingleUpperCounts.single_weighted_sum A _

theorem double_masked_remainder_le (N Q : ℕ) (A B : Finset ℕ)
    (V : ℕ → Finset ℕ) (hV : ∀ p ∈ A, V p ⊆ B)
    (upper : Bool) (D : ℕ → ℕ → ℕ) (cut : ℕ → ℕ → ℝ)
    (hD : ∀ p ∈ A, ∀ q ∈ V p, D p q ≤ Q/(p*q)+1) :
    |∑ p ∈ A, ∑ q ∈ V p, ordinaryRosserRemainder upper N (p*q) (D p q) (cut p q)| ≤
      convolutionAPError N Q (Fin.cons B (fun _ : Fin 1 => A)) := by
  rw [double_AP_expansion]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ V p,
        ∑ r ∈ (Icc 1 (Q/(p*q))).filter (fun r => r.Coprime ((p*q)*N)),
          |primeAPError N (p*q*r) N| := by
      apply sum_le_sum
      intro q hq
      exact ordinaryRosserRemainder_le_AP (cut p q) (hD p hp q hq)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hV p hp)
      (fun q _ _ => sum_nonneg (fun r _ => abs_nonneg _))

theorem double_masked_bv {β δ A : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
      ∀ U V : Finset ℕ,
      (∀ p ∈ U, p.Prime ∧ p.Coprime N ∧ (N : ℝ)^β ≤ (p : ℝ)) →
      (∀ q ∈ V, q.Prime ∧ q.Coprime N ∧ (N : ℝ)^β ≤ (q : ℝ)) →
      ∀ W : ℕ → Finset ℕ, (∀ p ∈ U, W p ⊆ V) →
      ∀ upper : Bool, ∀ D : ℕ → ℕ → ℕ, ∀ cut : ℕ → ℕ → ℝ,
      (∀ p ∈ U, ∀ q ∈ W p, D p q ≤ convolutionModulusCutoff N δ/(p*q)+1) →
      |∑ p ∈ U, ∑ q ∈ W p,
        ordinaryRosserRemainder upper N (p*q) (D p q) (cut p q)| ≤
          C*N/log (N : ℝ)^A := by
  obtain ⟨C, hC, T, hb⟩ := convolution_bombieri_vinogradov 2 hβ hδ hA
  refine ⟨C, hC, T, ?_⟩
  intro N hN U V hU hV W hW upper D cut hD
  apply (double_masked_remainder_le N _ U V W hW upper D cut hD).trans
  apply hb N hN 2 le_rfl (Fin.cons V (fun _ : Fin 1 => U))
  intro j
  exact Fin.cases (fun p hp => hV p hp) (fun _ p hp => hU p hp) j

theorem pair_bv {δ A : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |pairRemainder N δ| ≤ C*N/log (N : ℝ)^A := by
  obtain ⟨C, hC, T, hb⟩ := double_masked_bv (by norm_num : (0 : ℝ) < 1/25) hδ hA
  refine ⟨C, hC, max 4 T, le_max_left _ _, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let V := primeWindow N ((N : ℝ)^(1/25 : ℝ)) ((N : ℝ)^alpha)
  have hp : ∀ p ∈ P N, p.Prime ∧ p.Coprime N ∧ (N : ℝ)^(1/25 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hm := mem_primeWindow.mp hp
    exact ⟨hm.1, hm.2.1,
      (rpow_le_rpow_of_exponent_le hN1 (by norm_num [left])).trans hm.2.2.1⟩
  have hV : ∀ q ∈ V, q.Prime ∧ q.Coprime N ∧ (N : ℝ)^(1/25 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    have hm := mem_primeWindow.mp hq
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  have hsub : ∀ p ∈ P N, primeWindow N (z N δ p) (w N δ p) ⊆ V := by
    intro p hp q hq
    have hm := mem_primeWindow.mp hq
    exact mem_primeWindow.mpr ⟨hm.1, hm.2.1,
      (inner_lower_cutoff hN2 hδ hδhi hp).trans hm.2.2.1,
      hm.2.2.2.trans_le (cutoff_geometry hN2 hδ hδhi hp).2.2.1⟩
  exact hb N (by omega) (P N) V hp hV
    (fun p => primeWindow N (z N δ p) (w N δ p)) hsub false
    (fun p q => wuVariableRosserLevel N δ (p*q)) (fun p _ => z N δ p)
    (fun p _ q _ => (wuVariableRosserLevel_eq_combined N (p*q) δ).le)

theorem pair_remainder_small {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      |pairRemainder N δ| ≤ ε * truncatedSixthMassScale N := by
  obtain ⟨C, hC, T, _, hBV⟩ := pair_bv hδ hδhi (show (0 : ℝ) < 3 by norm_num)
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (C/(ε*wuSingularSeries 1))))
  refine ⟨max 4 (max T M), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_left T M).trans ((le_max_right _ _).trans hN)
  have hNM : M ≤ N := (le_max_right T M).trans ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hseries : wuSingularSeries 1 ≤ wuSingularSeries N :=
    wuSingularSeries_le_of_dvd (by norm_num) (by omega) (one_dvd N)
  have hbudget : C / log (N : ℝ) ≤ ε * wuSingularSeries N := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hC1)).mp (hM N hNM)
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hseries hε.le) hlog.le
    nlinarith
  have hb := hBV N hNT
  have hb' : |pairRemainder N δ| ≤ C * N / log (N : ℝ)^(3 : ℕ) := by
    convert hb using 1
    norm_num
  calc
    _ ≤ C * N / log (N : ℝ)^(3 : ℕ) := hb'
    _ = (C / log (N : ℝ)) * ((N : ℝ)/log (N : ℝ)^(2 : ℕ)) := by ring
    _ ≤ (ε * wuSingularSeries N) * ((N : ℝ)/log (N : ℝ)^(2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by unfold truncatedSixthMassScale; ring

theorem omega2_lower_paid {δ ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      pairMain N δ - ε * truncatedSixthMassScale N ≤ O2 N δ := by
  obtain ⟨T, hT4, hT⟩ := pair_remainder_small hδ hδhi hε
  refine ⟨T, hT4, ?_⟩
  intro N hN
  have hf := omega2_finite_lower (show 2 ≤ N by omega) hδ hδhi
  have hb := (abs_le.mp (hT N hN)).1
  linarith

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixNormalization

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def pairLevel (N : ℕ) (δ : ℝ) (p q : ℕ) : ℝ :=
  (N : ℝ)^(1/2-δ)/(p*q : ℕ)

noncomputable def argument (N : ℕ) (δ : ℝ) (p q : ℕ) : ℝ :=
  log (pairLevel N δ p q) / log (z N δ p)

theorem argument_bounds {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) :
    0 < pairLevel N δ p q ∧ 2 ≤ argument N δ p q ∧ argument N δ p q ≤ 4 := by
  have hg := cutoff_geometry hN hδ hδhi hp
  have hr := ratio_bounds hN hδ hδhi hp
  have hR0 : 0 < R N δ p := zero_lt_one.trans hr.1
  have hlR : 0 < log (R N δ p) := log_pos hr.1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (mem_primeWindow.mp hq).1.pos
  have hlevel : pairLevel N δ p q = R N δ p / (q : ℝ) := by
    unfold pairLevel R
    rw [Nat.cast_mul, div_div]
  have hlz : log (z N δ p) = (1/S)*log (R N δ p) := log_rpow hR0 _
  have hlw : log (w N δ p) = (1/s)*log (R N δ p) := log_rpow hR0 _
  have hlogqlo := log_le_log (zero_lt_one.trans hg.1) (mem_primeWindow.mp hq).2.2.1
  have hlogqhi := log_le_log hq0 (mem_primeWindow.mp hq).2.2.2.le
  rw [hlz] at hlogqlo
  rw [hlw] at hlogqhi
  have hlz0 : 0 < log (z N δ p) := log_pos hg.1
  refine ⟨hlevel ▸ div_pos hR0 hq0, ?_, ?_⟩
  · apply (le_div_iff₀ hlz0).mpr
    rw [hlz, hlevel, log_div hR0.ne' hq0.ne']
    norm_num [S, s] at *
    linarith
  · apply (div_le_iff₀ hlz0).mpr
    rw [hlz, hlevel, log_div hR0.ne' hq0.ne']
    norm_num [S, s] at *
    linarith

theorem modulus_envelope {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) :
    ((p*q)*N : ℕ) ≤ N^3 ∧ (((p*q)*N : ℕ) : ℝ) ≤ (z N δ p)^(75 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpN : p ≤ N := by
    have h := (mem_primeWindow.mp hp).2.2.2.le.trans
      (rpow_le_rpow_of_exponent_le hN1 (show right ≤ 1 by norm_num [right]))
    rw [rpow_one] at h
    exact_mod_cast h
  have hqN : q ≤ N := (inner_lt_outer hN hδ hδhi hp hq).le.trans hpN
  have hnat : (p*q)*N ≤ N^3 := by nlinarith [Nat.mul_le_mul hpN hqN]
  refine ⟨hnat, ?_⟩
  calc
    _ ≤ (N : ℝ)^(3 : ℝ) := by norm_cast
    _ = ((N : ℝ)^(1/25 : ℝ))^(75 : ℝ) := by
      rw [← rpow_mul (Nat.cast_nonneg N)]; norm_num
    _ ≤ _ := rpow_le_rpow (by positivity) (inner_lower_cutoff hN hδ hδhi hp) (by norm_num)

theorem normalized_point_lower {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ p : ℕ, p ∈ P N →
      ∀ q : ℕ, q ∈ primeWindow N (z N δ p) (w N δ p) →
      (log (argument N δ p q - 1)-4*η) *
        (4*wuSingularSeries ((p*q)*N)/log (pairLevel N δ p q)) ≤
      ordinaryRosserMainSum false N (p*q) (wuVariableRosserLevel N δ (p*q)) (z N δ p) := by
  have hρ : 0 < exp eulerMascheroniConstant*η/2 := by positivity
  obtain ⟨Z, hdensity⟩ := ordinaryRosser_lower_density_canonical_local hρ
  obtain ⟨Z1, hZ1⟩ := eventually_atTop.mp
    (eventually_localSieveProduct_relative 75 η (by norm_num) hη)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ)^(1/25 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/25)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hpow.eventually (eventually_ge_atTop (max 2 (max Z Z1))))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he p hp q hq
  have hN2 : 2 ≤ N := by omega
  have hz := (hT N (by omega)).trans (inner_lower_cutoff hN2 hδ hδhi hp)
  have hz2 : 2 ≤ z N δ p := (le_max_left _ _).trans hz
  have hzZ : Z ≤ z N δ p := (le_max_left Z Z1).trans ((le_max_right _ _).trans hz)
  have hzZ1 : Z1 ≤ z N δ p := (le_max_right Z Z1).trans ((le_max_right _ _).trans hz)
  have ha := argument_bounds hN2 hδ hδhi hp hq
  have hM0 : 0 < (p*q)*N := Nat.mul_pos
    (Nat.mul_pos (mem_primeWindow.mp hp).1.pos (mem_primeWindow.mp hq).1.pos) (by omega)
  have hEven : Even ((p*q)*N) := he.mul_left _
  have hlocal := hZ1 (z N δ p) hzZ1 ((p*q)*N) hM0 hEven
    (modulus_envelope hN2 hδ hδhi hp hq).2
  have hlz : 0 < log (z N δ p) := log_pos (by linarith)
  have hll : 0 < log (pairLevel N δ p q) := by
    have h := (le_div_iff₀ hlz).mp ha.2.1
    linarith
  have hnormal : 2*argument N δ p q*wuSingularSeries ((p*q)*N)/
      (exp eulerMascheroniConstant*log (pairLevel N δ p q)) =
      2*exp (-eulerMascheroniConstant)*wuSingularSeries ((p*q)*N)/log (z N δ p) := by
    unfold argument
    rw [exp_neg]
    field_simp
  rw [← hnormal] at hlocal
  have hn := canonical_lower_normalization_budget ha.2.1 ha.2.2
    (wuSingularSeries_pos _ hM0) hll hη.le hη1 hlocal
  exact hn.trans (hdensity N (p*q) he (z N δ p) (pairLevel N δ p q)
    (argument N δ p q) hzZ hz2 ha.1 rfl ha.2.1 ha.2.2)

noncomputable def normalizedMain (N : ℕ) (δ η : ℝ) : ℝ :=
  ∑ p ∈ P N, ∑ q ∈ primeWindow N (z N δ p) (w N δ p),
    (logarithmicIntegral N / (Nat.totient (p*q) : ℝ)) *
      ((log (argument N δ p q-1)-4*η) *
        (4*wuSingularSeries ((p*q)*N)/log (pairLevel N δ p q)))

theorem normalized_main_lower {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      normalizedMain N δ η ≤ pairMain N δ := by
  obtain ⟨T, hT4, hT⟩ := normalized_point_lower hδ hδhi hη hη1
  refine ⟨T, hT4, ?_⟩
  intro N hN he
  apply sum_le_sum
  intro p hp
  apply sum_le_sum
  intro q hq
  apply mul_le_mul_of_nonneg_left (hT N hN he p hp q hq)
  exact div_nonneg (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0
    (by norm_num) (by exact_mod_cast (show 2 ≤ N by omega))) (Nat.cast_nonneg _)

theorem omega2_normalized_paid {δ η ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      normalizedMain N δ η - ε*truncatedSixthMassScale N ≤ O2 N δ := by
  obtain ⟨T1, hT14, hT1⟩ := normalized_main_lower hδ hδhi hη hη1
  obtain ⟨T2, _, hT2⟩ := omega2_lower_paid hδ hδhi hε
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN he
  exact (sub_le_sub_right (hT1 N ((le_max_left _ _).trans hN) he) _).trans
    (hT2 N ((le_max_right _ _).trans hN))

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixPrimePayment

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter Set

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem pair_euler_split {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (he : Even N) (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) :
    wuSingularSeries ((p*q)*N)/(Nat.totient (p*q) : ℝ) =
      wuSingularSeries (p*N)/((Nat.totient p : ℝ)*((q : ℝ)-2)) := by
  obtain ⟨hqp, hqN, _, _⟩ := mem_primeWindow.mp hq
  have hq2 : 2 < q := by
    have h2N : 2 ∣ N := even_iff_two_dvd.mp he
    have hqn : q ≠ 2 := by
      intro h; subst q
      exact (hqp.coprime_iff_not_dvd.mp hqN) h2N
    have := hqp.two_le
    omega
  have hqpnd : ¬q ∣ p := by
    intro hd
    rcases (Nat.dvd_prime (mem_primeWindow.mp hp).1).mp hd with h | h
    · exact hqp.ne_one h
    · exact (Nat.ne_of_lt (inner_lt_outer hN hδ hδhi hp hq)) h
  rw [wu_inserted_arithmetic_weight (by omega) (mem_primeWindow.mp hp).1.pos hqp hq2 hqN,
    ite_eq_right hqpnd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem moving_prime_integral {δ B ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ p ∈ P N,
      ∀ f : ℝ → ℝ, MonotoneOn f (Icc 1 10) →
      (∀ u ∈ Icc (1 : ℝ) 10, |f u| ≤ B) →
      |(∑ q ∈ primeWindow N (z N δ p) (w N δ p),
        f (S*(1-log q/log (R N δ p))) /
          (((q : ℝ)-2)*(1-log q/log (R N δ p)))) -
        ∫ u in (1-1/s)..(1-1/S), f (S*u)/(u*(1-u))| ≤ ε := by
  obtain ⟨Q0, _, hprime⟩ := omega2_source_prime_integral_uniform hB (half_pos hε)
  obtain ⟨T1, hdelete⟩ := primeCoefficient_all_to_coprime_uniform
    (show (0 : ℝ) < 1/25 by norm_num) hB (half_pos hε)
  have hgrow : Tendsto (fun N : ℕ => (N : ℝ)^(1/2-δ-right)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [right] at *; linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp (hgrow.eventually (eventually_ge_atTop Q0))
  refine ⟨max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN p hp f hf hfb
  have hN2 : 2 ≤ N := by omega
  have hr := ratio_bounds hN2 hδ hδhi hp
  have hprime' := hprime (R N δ p) ((hT2 N (by omega)).trans hr.2.2)
    f hf hfb s S (by norm_num [s]) (by norm_num [s,S])
    (by norm_num [S]) (by norm_num [S])
  have hb (q : ℕ) (hq : q ∈ primeWindow 1 (z N δ p) (w N δ p)) :
      |f (S*(1-log q/log (R N δ p)))| ≤ B := by
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (mem_primeWindow.mp hq).1.one_lt
    have ht := buchstab_shifted_parameter hr.1 hq1
      (show 0 < s by norm_num [s]) (show 0 < S by norm_num [S])
      (mem_primeWindow.mp hq).2.2.1 (mem_primeWindow.mp hq).2.2.2
    have hcoord := omega2_coordinate_mem (show 3 ≤ S by norm_num [S])
      (show S ≤ 5 by norm_num [S])
      (show log (R N δ p)/log q-1 ∈ Icc (1 : ℝ) 10 by
        rw [log_div (by linarith [hr.1] : R N δ p ≠ 0)
          (by linarith : (q : ℝ) ≠ 0), sub_div, div_self (log_pos hq1).ne'] at ht
        constructor <;> norm_num [s,S] at ht ⊢ <;> linarith [ht.1,ht.2])
    rw [omega2_prime_coordinate hr.1 hq1] at hcoord
    exact hfb _ hcoord
  have hd := hdelete N (by omega) (R N δ p) (z N δ p) (w N δ p)
    (fun q => f (S*(1-log q/log (R N δ p)))) hr.1
    (inner_lower_cutoff hN2 hδ hδhi hp)
    (rpow_le_rpow_of_exponent_le hr.1.le (show 1/s ≤ (1/2 : ℝ) by norm_num [s])) hb
  change |(∑ q ∈ primeWindow 1 (z N δ p) (w N δ p), _) - _| ≤ ε/2 at hprime'
  have hd' := (abs_sub_comm _ _).trans_le hd
  exact (abs_sub_le _ _ _).trans ((add_le_add hd' hprime').trans (by linarith))

end Wu2008DoubleSieve.HighSix

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.HighSixSignedIntegral

namespace Wu2008DoubleSieve.HighSix

open Finset Real Filter Set

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def clippedLog (η u : ℝ) : ℝ := log (max 2 u-1)-4*η

noncomputable def kernelMass : ℝ := ∫ u in (1-1/s)..(1-1/S), 1/(u*(1-u))

noncomputable def thetaAtom (N : ℕ) (δ : ℝ) (p : ℕ) : ℝ :=
  4*logarithmicIntegral N*wuSingularSeries (p*N)/((Nat.totient p : ℝ)*log (R N δ p))

theorem clippedLog_monotone (η : ℝ) : Monotone (clippedLog η) := by
  intro x y hxy
  apply sub_le_sub_right
  apply log_le_log (by have := le_max_left (2 : ℝ) x; linarith)
  exact sub_le_sub_right (max_le_max_left 2 hxy) 1

theorem clippedLog_bound {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 10) : |clippedLog η u| ≤ 14 := by
  have hm : 1 ≤ max 2 u-1 := by have := le_max_left (2 : ℝ) u; linarith
  have hM : max 2 u ≤ 10 := max_le (by norm_num) hu.2
  have hl0 := log_nonneg hm
  have hl1 := log_le_sub_one_of_pos (by linarith : 0 < max 2 u-1)
  unfold clippedLog
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem integral_domain {u : ℝ} (hu : u ∈ uIcc (1-1/s) (1-1/S)) :
    0 < u ∧ u < 1 ∧ 2 ≤ S*u := by
  have hab : 1-1/s ≤ 1-1/S := by norm_num [s,S]
  rw [uIcc_of_le hab] at hu
  have hmul := mul_le_mul_of_nonneg_left hu.1 (show 0 ≤ S by norm_num [S])
  norm_num [s,S] at hu hmul ⊢
  exact ⟨by linarith [hu.1], by linarith [hu.2], by linarith⟩

theorem kernel_integrable : IntervalIntegrable (fun u : ℝ => 1/(u*(1-u)))
    MeasureTheory.volume (1-1/s) (1-1/S) := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
  intro u hu
  exact mul_ne_zero (integral_domain hu).1.ne' (by change 1-u ≠ 0; linarith [(integral_domain hu).2.1])

theorem log_kernel_integrable : IntervalIntegrable (fun u : ℝ => log (S*u-1)/(u*(1-u)))
    MeasureTheory.volume (1-1/s) (1-1/S) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact (continuousOn_const.mul continuousOn_id).sub continuousOn_const
    · intro u hu; linarith [(integral_domain hu).2.2]
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro u hu
    exact mul_ne_zero (integral_domain hu).1.ne' (by change 1-u ≠ 0; linarith [(integral_domain hu).2.1])

theorem signed_integral (η : ℝ) :
    (∫ u in (1-1/s)..(1-1/S), clippedLog η (S*u)/(u*(1-u))) = J-4*η*kernelMass := by
  have he : (∫ u in (1-1/s)..(1-1/S), clippedLog η (S*u)/(u*(1-u))) =
      ∫ u in (1-1/s)..(1-1/S), log (S*u-1)/(u*(1-u))-4*η*(1/(u*(1-u))) := by
    apply intervalIntegral.integral_congr
    intro u hu
    simp only [clippedLog, max_eq_right (integral_domain hu).2.2]
    ring
  rw [he, intervalIntegral.integral_sub log_kernel_integrable (kernel_integrable.const_mul _),
    intervalIntegral.integral_const_mul]
  rfl

theorem thetaAtom_nonneg {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) : 0 ≤ thetaAtom N δ p := by
  have hli : 0 ≤ logarithmicIntegral N := MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0
    (by norm_num) (by exact_mod_cast hN)
  have hC := wuSingularSeries_pos (p*N)
    (Nat.mul_pos (mem_primeWindow.mp hp).1.pos (by omega))
  have hl := log_pos (ratio_bounds hN hδ hδhi hp).1
  unfold thetaAtom
  positivity

theorem B6_sum (N : ℕ) (δ : ℝ) : B6 N δ = ∑ p ∈ P N, thetaAtom N δ p := by
  unfold B6 boxTheta thetaAtom R
  rw [mul_sum]
  simpa only [mul_div_assoc, boxConvolutionSupport, mul_left_comm] using
    SingleUpperCounts.single_weighted_sum (P N)
      (fun p => 4*logarithmicIntegral N*wuSingularSeries (p*N)/
        ((Nat.totient p : ℝ)*log ((N : ℝ)^(1/2-δ)/(p : ℝ))))

theorem argument_coordinate {N p q : ℕ} {δ : ℝ} (hN : 2 ≤ N)
    (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N) (hq : q.Prime) :
    argument N δ p q = S*(1-log q/log (R N δ p)) := by
  have hr := ratio_bounds hN hδ hδhi hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl := (log_pos hr.1).ne'
  have hs : S ≠ 0 := by norm_num [S]
  have hlev : pairLevel N δ p q = R N δ p / q := by
    unfold pairLevel R; rw [Nat.cast_mul, div_div]
  unfold argument
  change log (pairLevel N δ p q)/log ((R N δ p)^(1/S)) = _
  rw [hlev, log_div (by linarith [hr.1] : R N δ p ≠ 0) hq0.ne',
    log_rpow (by linarith [hr.1] : 0 < R N δ p)]
  field_simp

theorem normalized_atom {N p q : ℕ} {δ η : ℝ} (hN : 2 ≤ N)
    (he : Even N) (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hp : p ∈ P N)
    (hq : q ∈ primeWindow N (z N δ p) (w N δ p)) :
    (logarithmicIntegral N/(Nat.totient (p*q) : ℝ))*
      ((log (argument N δ p q-1)-4*η)*
        (4*wuSingularSeries ((p*q)*N)/log (pairLevel N δ p q))) =
    thetaAtom N δ p *
      (clippedLog η (S*(1-log q/log (R N δ p)))/
        (((q : ℝ)-2)*(1-log q/log (R N δ p)))) := by
  have harg := argument_bounds hN hδ hδhi hp hq
  have hc := argument_coordinate hN hδ hδhi hp (mem_primeWindow.mp hq).1
  have hlev : pairLevel N δ p q = R N δ p / q := by
    unfold pairLevel R; rw [Nat.cast_mul, div_div]
  have hl := reboxing_log_denominator (ratio_bounds hN hδ hδhi hp).1
    (show (0 : ℝ) < q by exact_mod_cast (mem_primeWindow.mp hq).1.pos)
  rw [hlev, hl, hc]
  have heuler := pair_euler_split hN he hδ hδhi hp hq
  have hh : 2 ≤ S*(1-log q/log (R N δ p)) := hc ▸ harg.2.1
  simp only [clippedLog, max_eq_right hh, thetaAtom]
  calc
    _ = 4*logarithmicIntegral N*(wuSingularSeries ((p*q)*N)/(Nat.totient (p*q) : ℝ))*
        (log (S*(1-log q/log (R N δ p))-1)-4*η)/
          (log (R N δ p)*(1-log q/log (R N δ p))) := by ring
    _ = _ := by rw [heuler]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem normalized_integral_relative {δ η ε : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (J-4*η*kernelMass-ε)*B6 N δ ≤ normalizedMain N δ η := by
  obtain ⟨T,hT4,hT⟩ := moving_prime_integral hδ hδhi (show (0 : ℝ) ≤ 14 by norm_num) hε
  refine ⟨T,hT4,?_⟩
  intro N hN he
  have hN2 : 2 ≤ N := by omega
  rw [B6_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  have hi := hT N hN p hp (clippedLog η) ((clippedLog_monotone η).monotoneOn _)
    (fun u hu => clippedLog_bound hη hη1 hu)
  rw [signed_integral] at hi
  have hlo : J-4*η*kernelMass-ε ≤ ∑ q ∈ primeWindow N (z N δ p) (w N δ p),
      clippedLog η (S*(1-log q/log (R N δ p)))/
        (((q : ℝ)-2)*(1-log q/log (R N δ p))) := by linarith [(abs_le.mp hi).1]
  calc
    _ ≤ thetaAtom N δ p * (∑ q ∈ primeWindow N (z N δ p) (w N δ p),
      clippedLog η (S*(1-log q/log (R N δ p)))/
        (((q : ℝ)-2)*(1-log q/log (R N δ p)))) := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hlo (thetaAtom_nonneg hN2 hδ hδhi hp)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      exact (normalized_atom hN2 he hδ hδhi hp hq).symm

end Wu2008DoubleSieve.HighSix

end

section

-- Source: FifthHRaw

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem fifthH_source_to_ordinary {N d : ℕ} {z w : ℝ}
    (hselected : Sifted N d z) (hzw : z ≤ w) :
    sourceSieveCount N d (d * N) w ≤ sieveCount N d N z := by
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro p hp
  obtain ⟨hp, hprime, hd, hs⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp, hprime, hd, ?_⟩
  intro q hq hc hz hdiv
  have hqd : ¬ q ∣ d := hselected q hq hc hz
  have hcop : q.Coprime (d * N) :=
    (hq.coprime_iff_not_dvd.mpr hqd).mul_right hc
  exact hs q hq hcop (hz.trans_le hzw)
    (hdiv.trans (Nat.div_dvd_of_dvd hd))

theorem fifthH_pair_cutoff {N : ℕ} {δ s z Δ : ℝ} {V : Fin 2 → ℝ}
    (hs : 0 < s) (hz : 0 ≤ z)
    (hbudget : z ^ s * (V 0 * V 1) ≤ (N : ℝ) ^ (1 / 2 - δ))
    {t : Fin 2 → ℕ} (ht : t ∈ Fintype.piFinset (convolutionWuWindows N Δ V)) :
    z ≤ wuLocalCutoff N δ (∏ j, t j) s := by
  have h0 := mem_convolutionWuWindows.mp ((Fintype.mem_piFinset.mp ht) 0)
  have h1 := mem_convolutionWuWindows.mp ((Fintype.mem_piFinset.mp ht) 1)
  have ht0 : (0 : ℝ) < t 0 := by exact_mod_cast h0.1.pos
  have ht1 : (0 : ℝ) < t 1 := by exact_mod_cast h1.1.pos
  have hprod : (0 : ℝ) < (∏ j, t j : ℕ) := by
    simp only [Fin.prod_univ_two, Nat.cast_mul]
    exact mul_pos ht0 ht1
  have hle : ((∏ j, t j : ℕ) : ℝ) ≤ V 0 * V 1 := by
    simp only [Fin.prod_univ_two, Nat.cast_mul]
    exact mul_le_mul h0.2.2.2.le h1.2.2.2.le ht1.le (ht0.trans h0.2.2.2).le
  unfold wuLocalCutoff
  simp only [one_div] at hbudget ⊢
  apply (le_rpow_inv_iff_of_pos hz (div_nonneg (rpow_nonneg (Nat.cast_nonneg N) _) hprod.le) hs).2
  apply (le_div_iff₀ hprod).2
  exact (mul_le_mul_of_nonneg_left hle (rpow_nonneg hz s)).trans hbudget

theorem fifthH_pair_raw {δ s ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Δ : ℝ) (V : Fin 2 → ℝ), wuSourceBox 2 δ N 2 Δ V →
      (∀ j, (N : ℝ) ^ truncatedSixthLowerAlpha ≤ V j / Δ) →
      ((N : ℝ) ^ truncatedSixthLowerAlpha) ^ s * (V 0 * V 1) ≤
        (N : ℝ) ^ (1 / 2 - δ) →
      (wuLowerCoefficient s + (wuImprovementLimit false δ s - ε)) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
      ∑ t ∈ Fintype.piFinset (convolutionWuWindows N Δ V),
        (sieveCount N (∏ j, t j) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨M, hM⟩ := wuImprovementLimit_sub_mem false 1 hδ hδhi hs hs10 hε
  refine ⟨max 4 M, le_max_left _ _, ?_⟩
  intro N hN he Δ V hb hz hbudget
  have h := hM N ((le_max_right _ _).trans hN) ((le_max_left _ _).trans hN)
    he 2 Δ V hb
  change (wuLowerCoefficient s + (wuImprovementLimit false δ s - ε)) *
    boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
    wuBoxPhi N δ (convolutionWuWindows N Δ V) s at h
  refine h.trans ?_
  rw [wuBoxPhi_eq_tuple_sum]
  apply sum_le_sum
  intro t ht
  have h0 := mem_convolutionWuWindows.mp ((Fintype.mem_piFinset.mp ht) 0)
  have h1 := mem_convolutionWuWindows.mp ((Fintype.mem_piFinset.mp ht) 1)
  have hselected : Sifted N (∏ j, t j) ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [Fin.prod_univ_two, sifted_mul_iff]
    exact ⟨sifted_prime_of_le h0.1 ((hz 0).trans h0.2.2.1),
      sifted_prime_of_le h1.1 ((hz 1).trans h1.2.2.1)⟩
  exact_mod_cast fifthH_source_to_ordinary hselected
    (fifthH_pair_cutoff (by linarith) (rpow_nonneg (Nat.cast_nonneg N) _) hbudget ht)

end Wu2008DoubleSieve

end

section

-- Source: FifthHCell

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem fifthH_tuple_pair_sum (N : ℕ) (Δ : ℝ) (V : Fin 2 → ℝ) (z : ℝ) :
    (∑ t ∈ Fintype.piFinset (convolutionWuWindows N Δ V),
      (sieveCount N (∏ j, t j) N z : ℝ)) =
    ∑ t ∈ (primeWindow N (V 1 / Δ) (V 1)) ×ˢ
      (primeWindow N (V 0 / Δ) (V 0)), (sieveCount N (t.1 * t.2) N z : ℝ) := by
  apply sum_bij (fun t _ => (t 1, t 0))
  · intro t ht
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mp ht 1, Fintype.mem_piFinset.mp ht 0⟩
  · intro t ht u hu htu
    have h0 : t 0 = u 0 := congrArg Prod.snd htu
    have h1 : t 1 = u 1 := congrArg Prod.fst htu
    funext j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · exact h0
    · exact h1
  · intro t ht
    refine ⟨![t.2, t.1], ?_, by simp⟩
    apply Fintype.mem_piFinset.mpr
    intro j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simpa [convolutionWuWindows] using (mem_product.mp ht).2
    · simpa [convolutionWuWindows] using (mem_product.mp ht).1
  · intro t ht
    simp only [Fin.prod_univ_two, mul_comm]

theorem fifthH_cell_subset {N : ℕ} {Δ : ℝ} {V : Fin 2 → ℝ}
    (hz : ∀ j, (N : ℝ) ^ truncatedSixthLowerAlpha ≤ V j / Δ)
    (hsep : V 1 ≤ V 0 / Δ)
    (hhi : V 0 ≤ (N : ℝ) ^ truncatedSixthLowerBeta) :
    (primeWindow N (V 1 / Δ) (V 1)) ×ˢ
      (primeWindow N (V 0 / Δ) (V 0)) ⊆ fifthPairLabels N := by
  intro t ht
  obtain ⟨hp, hq⟩ := mem_product.mp ht
  have hp' := mem_primeWindow.mp hp
  have hq' := mem_primeWindow.mp hq
  have hpq : (t.1 : ℝ) < t.2 := hp'.2.2.2.trans_le (hsep.trans hq'.2.2.1)
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨?_, ?_⟩, by exact_mod_cast hpq⟩
  · exact mem_primeWindow.mpr ⟨hp'.1, hp'.2.1, (hz 1).trans hp'.2.2.1,
      hpq.trans (hq'.2.2.2.trans_le hhi)⟩
  · exact mem_primeWindow.mpr ⟨hq'.1, hq'.2.1, (hz 0).trans hq'.2.2.1,
      hq'.2.2.2.trans_le hhi⟩

theorem fifthH_original_cell_raw {δ s ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) (hs : 1 ≤ s) (hs10 : s ≤ 10)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (Δ : ℝ) (V : Fin 2 → ℝ), wuSourceBox 2 δ N 2 Δ V →
      (∀ j, (N : ℝ) ^ truncatedSixthLowerAlpha ≤ V j / Δ) →
      V 1 ≤ V 0 / Δ → V 0 ≤ (N : ℝ) ^ truncatedSixthLowerBeta →
      ((N : ℝ) ^ truncatedSixthLowerAlpha) ^ s * (V 0 * V 1) ≤
        (N : ℝ) ^ (1 / 2 - δ) →
      let S := (primeWindow N (V 1 / Δ) (V 1)) ×ˢ
        (primeWindow N (V 0 / Δ) (V 0))
      S ⊆ fifthPairLabels N ∧
      (wuLowerCoefficient s + (wuImprovementLimit false δ s - ε)) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) ≤
        ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
          ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨T, hT4, hT⟩ := fifthH_pair_raw hδ hδhi hs hs10 hε
  refine ⟨T, hT4, ?_⟩
  intro N hN he Δ V hb hz hsep hhi hbudget
  refine ⟨fifthH_cell_subset hz hsep hhi, ?_⟩
  have h := hT N hN he Δ V hb hz hbudget
  rwa [fifthH_tuple_pair_sum] at h

end Wu2008DoubleSieve

end

section

-- Source: BaseHCross

namespace Wu2008DoubleSieve.BaseHGain

open Set MeasureTheory

open scoped Interval

theorem H_extended {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 3 ≤ s) (hsHi : s ≤ 9/2) :
    (9/2-s)^2/10500 ≤ wuImprovementLimit true δ s := by
  let t : ℝ := (s+9/2)/2
  have hst : s ≤ t := by dsimp [t]; linarith
  have ht : t ≤ 9/2 := by dsimp [t]; linarith
  have hab : s-1 ≤ t-1 := by linarith
  have hi := wuImprovementLimit_div_intervalIntegrable false hδ
    (by linarith : δ < 1/2) (by linarith : 1 ≤ s-1) hab
    (by linarith : t-1 ≤ 10)
  have hm : (∫ u in (s-1)..(t-1), (9/2-s)/5250) ≤
      ∫ u in (s-1)..(t-1), wuImprovementLimit false δ u/u := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl : (7/2-u)/750 ≤ wuImprovementLimit false δ u := by
      by_cases he : u < 7/2
      · exact (SecondFunctionalSmallDelta.h_strict hδ hδhi (by linarith [hu.1]) he).le
      · have heq : u = 7/2 := by linarith [hu.2]
        rw [heq]
        norm_num only [sub_self, zero_div]
        exact wuImprovementLimit_nonneg false hδ (by linarith) (by norm_num) (by norm_num)
    apply (le_div_iff₀ hu0).mpr
    have hd : 0 ≤ 9/2-s := by linarith
    have hub : u ≤ 7/2 := by linarith [hu.2]
    have hm := mul_le_mul_of_nonneg_left hub hd
    have hmid : u ≤ (s+9/2)/2-1 := hu.2
    nlinarith only [hl, hm, hmid]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hx := wuImprovementLimit_upper_cross hδ (by linarith : δ ≤ 1/10) (by linarith : 2 ≤ s) hst (by linarith : t ≤ 10)
  have hn := wuImprovementLimit_nonneg true hδ (by linarith : δ < 1/2)
    (by linarith : 1 ≤ t) (by linarith : t ≤ 10)
  dsimp [t] at hm
  nlinarith

theorem h_extended {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 4 ≤ s) (hsHi : s ≤ 11/2) :
    (11/2-s)^3/378000 ≤ wuImprovementLimit false δ s := by
  let t : ℝ := (s+11/2)/2
  have hst : s ≤ t := by dsimp [t]; linarith
  have ht : t ≤ 11/2 := by dsimp [t]; linarith
  have hab : s-1 ≤ t-1 := by linarith
  have hi := wuImprovementLimit_div_intervalIntegrable true hδ
    (by linarith : δ < 1/2) (by linarith : 1 ≤ s-1) hab
    (by linarith : t-1 ≤ 10)
  have hm : (∫ u in (s-1)..(t-1), (11/2-s)^2/189000) ≤
      ∫ u in (s-1)..(t-1), wuImprovementLimit true δ u/u := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const hi
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hl := H_extended hδ hδhi (by linarith [hu.1] : 3 ≤ u)
      (by linarith [hu.2] : u ≤ 9/2)
    have hsq : ((11/2-s)/2)^2 ≤ (9/2-u)^2 := by
      apply pow_le_pow_left₀ (by positivity)
      dsimp [t] at hu
      linarith [hu.2]
    have hm := mul_le_mul_of_nonneg_left (show u ≤ 9/2 by linarith [hu.2])
      (sq_nonneg (11/2-s))
    apply (le_div_iff₀ hu0).mpr
    nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  have hx := wuImprovementLimit_lower_cross hδ (by linarith : δ ≤ 1/10) (by linarith : 2 ≤ s) hst (by linarith : t ≤ 10)
  have hn := wuImprovementLimit_nonneg false hδ (by linarith : δ < 1/2)
    (by linarith : 1 ≤ t) (by linarith : t ≤ 10)
  have he : (t-1-(s-1))*((11/2-s)^2/189000) = (11/2-s)^3/378000 := by
    dsimp [t]
    ring
  rw [he] at hm
  linarith

theorem original_F2_h {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    (11/2-(1/(2*(25/206))))^3/378000 ≤
      wuImprovementLimit false δ ((1/2-δ)/(25/206)) := by
  have hs : (4 : ℝ) ≤ (1/2-δ)/(25/206) := by norm_num; linarith
  have ht : (1/2-δ)/(25/206) ≤ (11/2 : ℝ) := by norm_num; linarith
  have hl := h_extended hδ hδhi hs ht
  have hp : (11/2-(1/(2*(25/206 : ℝ))))^3 ≤
      (11/2-(1/2-δ)/(25/206))^3 := by
    apply pow_le_pow_left₀ (by norm_num)
    norm_num
    linarith
  exact (div_le_div_of_nonneg_right hp (by norm_num)).trans hl

end Wu2008DoubleSieve.BaseHGain

end

section

-- Source: BaseHCount

namespace Wu2008DoubleSieve.BaseHGain

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open BaseLowerCounts

noncomputable def originalGain : ℝ := (11/2-(1/(2*(25/206 : ℝ))))^3/378000

theorem originalGain_pos : 0 < originalGain := by norm_num [originalGain]

theorem original_F2_actual_count {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (sieveCount N 1 N ((N : ℝ)^(25/206 : ℝ)) : ℝ) := by
  by_cases hzero : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε ≤ 0
  · refine ⟨4, le_rfl, ?_⟩
    intro N hN _he
    have hs : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN
    have h := mul_nonpos_of_nonpos_of_nonneg hzero hs
    have hn : (0 : ℝ) ≤ sieveCount N 1 N ((N : ℝ)^(25/206 : ℝ)) := by
      unfold sieveCount
      positivity
    have h' : ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤ 0 := by
      simpa only [mul_div_assoc, mul_assoc] using h
    exact h'.trans hn
  · have htarget : 0 < (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε := lt_of_not_ge hzero
    obtain ⟨δ, η, hδ, hδhi, hη, hs, hs10, hclose⟩ := choose_parameters (κ := (25/206 : ℝ)) (by norm_num) (by norm_num) hε
    have hc : 0 < (1/2 : ℝ)-δ := by linarith
    have hh := original_F2_h hδ hδhi
    change originalGain ≤ wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ)) at hh
    have hg : 8*originalGain ≤ 4*wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))/(1/2-δ) := by
      apply (le_div_iff₀ hc).mpr
      have hp := originalGain_pos
      nlinarith
    have hclose : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε/2 <
        4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
          wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ) := by
      have he : 4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
          wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ) =
          4*(wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))-η)/(1/2-δ)+
          4*wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))/(1/2-δ) := by ring
      rw [he]
      linarith
    let b := wuLowerCoefficient ((1/2-δ)/(25/206 : ℝ))+
      wuImprovementLimit false δ ((1/2-δ)/(25/206 : ℝ))-η
    let B := 4*b/(1/2-δ)
    have hB : 0 < B := by dsimp [B, b]; linarith
    have hb : 0 ≤ b := by
      have h := (lt_div_iff₀ hc).mp hB
      nlinarith
    obtain ⟨T, hT4, hT⟩ := fixed_delta_li_with_h hδ (by linarith) hs hs10 hη
    obtain ⟨M, hM⟩ := exists_nat_ge (4*B/ε)
    refine ⟨max T M, hT4.trans (le_max_left _ _), ?_⟩
    intro N hN he
    have hNT : T ≤ N := (le_max_left _ _).trans hN
    have hN4 : 4 ≤ N := hT4.trans hNT
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast ((le_max_right T M).trans hN)
    have hbudget : 4*B ≤ (N : ℝ)*ε := (div_le_iff₀ hε).mp (hM.trans hMN)
    have hsmall : B*(2/(N : ℝ)) ≤ ε/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hNr).mpr
      nlinarith
    have hcoef : (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε ≤ B*(1-2/(N : ℝ)) := by
      change (8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε/2 < B at hclose
      nlinarith
    have hscale : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN4
    have hmain := mul_le_mul_of_nonneg_right hcoef hscale
    have hmain' : ((8*wuLowerCoefficient (1/(2*(25/206 : ℝ)))+8*originalGain)-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        B*(1-2/(N : ℝ))*wuSingularSeries N*N/log N^(2 : ℕ) := by
      simpa only [mul_div_assoc, mul_assoc] using hmain
    exact hmain'.trans ((normalized_li_lower hN4 hc hb).trans (hT N hNT he))

end Wu2008DoubleSieve.BaseHGain

end

section

-- Source: FeedbackProfiles

namespace ActualNineFeedback

open Real Set MeasureTheory Wu2008DoubleSieve NodeExtension

open scoped Interval BigOperators

noncomputable def profileJ (z : Fin 9 → ℝ) (s S : ℝ) : ℝ :=
  ∫ u in (1 - 1 / s)..(1 - 1 / S),
    gProfile (nineProfile z) (S * u) / (u * (1 - u))

theorem gProfile_continuous (z : Fin 9 → ℝ) :
    ContinuousOn (gProfile (nineProfile z)) (Icc 2 4) := by
  have hi := profile_div_integrable (nineProfile_integrable z)
  have hc : ContinuousOn (fun x : ℝ => ∫ t in x..3, nineProfile z t / t)
      (uIcc 1 3) := intervalIntegral.continuousOn_primitive_interval_left
    ((intervalIntegrable_iff' (by finiteness)).mp hi)
  have hshift : ContinuousOn (fun u : ℝ => u - 1) (Icc 2 4) :=
    continuousOn_id.sub continuousOn_const
  have hcomp : ContinuousOn (fun u => ∫ t in (u - 1)..3, nineProfile z t / t)
      (Icc 2 4) := by
    apply hc.comp hshift
    intro u hu
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
    change 1 ≤ u - 1 ∧ u - 1 ≤ 3
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  unfold gProfile
  exact continuousOn_const.add hcomp

theorem gProfile_expansion (z : Fin 9 → ℝ) {u : ℝ} (hu : u ∈ Icc 2 4) :
    gProfile (nineProfile z) u =
      ∑ k : Fin 9, z k * gProfile (nineProfile (nodeBasis k)) u := by
  unfold gProfile
  rw [aProfile_expansion]
  have he := weighted_profile_expansion z (by linarith [hu.1] : 1 ≤ u - 1)
    (by linarith [hu.2] : u - 1 ≤ 3)
    (reciprocal_continuous (by linarith [hu.1] : 0 < u - 1) (by linarith [hu.2]))
  simp only [mul_one_div] at he
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem J_geometry {s S : ℝ} (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) :
    1 - 1 / s ≤ 1 - 1 / S ∧
    ∀ u ∈ Icc (1 - 1 / s) (1 - 1 / S),
      0 < u ∧ u < 1 ∧ S * u ∈ Icc 2 4 := by
  have hs0 : 0 < s := by linarith
  have hS0 : 0 < S := by linarith
  have hinv : 1 / S ≤ 1 / s := one_div_le_one_div_of_le hs0 hsS
  refine ⟨by linarith, ?_⟩
  intro u hu
  have hinvs : 1 / s ≤ (1 : ℝ) / 2 := one_div_le_one_div_of_le (by norm_num) hs
  have hlo := mul_le_mul_of_nonneg_left hu.1 hS0.le
  have hhi := mul_le_mul_of_nonneg_left hu.2 hS0.le
  have hnorm : S * (1 - 1 / S) = S - 1 := by field_simp
  rw [hnorm] at hhi
  have hnorm2 : S * (1 - 1 / s) = S - S / s := by ring
  rw [hnorm2] at hlo
  exact ⟨by linarith [hu.1], by linarith [hu.2, one_div_pos.mpr hS0],
    hr.trans hlo, by linarith⟩

theorem profileJ_integrable (z : Fin 9 → ℝ) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) :
    IntervalIntegrable (fun u => gProfile (nineProfile z) (S * u) / (u * (1 - u)))
      volume (1 - 1 / s) (1 - 1 / S) := by
  have hg := J_geometry hs hS hS5 hsS hr
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hg.1]
  apply ContinuousOn.div
  · exact (gProfile_continuous z).comp (continuousOn_const.mul continuousOn_id)
      (fun u hu => (hg.2 u hu).2.2)
  · exact continuousOn_id.mul (continuousOn_const.sub continuousOn_id)
  · intro u hu
    change u * (1 - u) ≠ 0
    obtain ⟨hu0, hu1, _⟩ := hg.2 u hu
    exact mul_ne_zero hu0.ne' (sub_pos.mpr hu1).ne'

theorem profileJ_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) : 0 ≤ profileJ z s S := by
  have hg := J_geometry hs hS hS5 hsS hr
  apply intervalIntegral.integral_nonneg hg.1
  intro u hu
  exact div_nonneg ((profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).2.1 _
    (hg.2 u hu).2.2) (mul_nonneg (hg.2 u hu).1.le (by linarith [(hg.2 u hu).2.1]))

theorem profileJ_expansion (z : Fin 9 → ℝ) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) :
    profileJ z s S = ∑ k : Fin 9, z k * profileJ (nodeBasis k) s S := by
  have hg := J_geometry hs hS hS5 hsS hr
  unfold profileJ
  calc
    _ = ∫ u in (1 - 1 / s)..(1 - 1 / S),
        ∑ k : Fin 9, z k *
          (gProfile (nineProfile (nodeBasis k)) (S * u) / (u * (1 - u))) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hg.1] at hu
      dsimp only
      rw [gProfile_expansion z (hg.2 u hu).2.2, Finset.sum_div]
      simp only [mul_div_assoc]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · simp only [intervalIntegral.integral_const_mul]
      · intro k _
        exact (profileJ_integrable (nodeBasis k) hs hS hS5 hsS hr).const_mul _

theorem density_integrable (p : SecondFunctionalParameters) (hp : MotherPair.AnalyticParameters p) :
    Integrable (SecondFunctionalCoupledFeedback.density p) := by
  exact (((MotherPair.feedback_log_integrable hp .gammaFive).add
    (MotherPair.feedback_log_integrable hp .gammaSix)).add
    (MotherPair.feedback_log_integrable hp .gammaSeven)).add
    (MotherPair.feedback_log_integrable hp .gammaEight)

theorem density_profile_integrable (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) (z : Fin 9 → ℝ) :
    IntervalIntegrable (fun v => nineProfile z v * SecondFunctionalCoupledFeedback.density p v)
      volume 1 3 := by
  have hi : Integrable (fun v => nineProfile z v * SecondFunctionalCoupledFeedback.density p v) := by
    have he : (fun v => nineProfile z v * SecondFunctionalCoupledFeedback.density p v) =
        fun v => ∑ k : Fin 9, (Ioc (upperLeft k) (upperNode k)).indicator
          (fun v => z k * SecondFunctionalCoupledFeedback.density p v) v := by
      funext v
      unfold nineProfile
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hv : v ∈ Ioc (upperLeft k) (upperNode k) <;> simp [hv]
    rw [he]
    apply integrable_finsetSum
    intro k _
    exact ((density_integrable p hp).const_mul (z k)).indicator measurableSet_Ioc
  exact hi.intervalIntegrable

noncomputable def densityMoment (p : SecondFunctionalParameters) (z : Fin 9 → ℝ) : ℝ :=
  ∫ v in (1 : ℝ)..3, nineProfile z v * SecondFunctionalCoupledFeedback.density p v

theorem densityMoment_expansion (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) (z : Fin 9 → ℝ) :
    densityMoment p z = ∑ k : Fin 9, z k * densityMoment p (nodeBasis k) := by
  unfold densityMoment
  have he (v : ℝ) : nineProfile z v * SecondFunctionalCoupledFeedback.density p v =
      ∑ k : Fin 9, z k * (nineProfile (nodeBasis k) v * SecondFunctionalCoupledFeedback.density p v) := by
    rw [nineProfile_expansion, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro k _
    exact (density_profile_integrable p hp (nodeBasis k)).const_mul _

theorem profileJ_le_actual {δ s S : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) :
    profileJ (actualNine δ) s S ≤ SecondFunctionalSignedCore.lowerGain δ s S := by
  have hg := J_geometry hs hS hS5 hsS hr
  apply intervalIntegral.integral_mono_on hg.1
    (profileJ_integrable _ hs hS hS5 hsS hr)
    (firstFunctionalGain_limit_intervalIntegrable hd (by linarith) hs hsS hS hS5)
  intro u hu
  exact div_le_div_of_nonneg_right
    ((actual_nine_extension hd hh).2.2.1 _ (hg.2 u hu).2.2)
    (mul_nonneg (hg.2 u hu).1.le (by linarith [(hg.2 u hu).2.1]))

theorem densityMoment_nonneg (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) :
    0 ≤ densityMoment p z := by
  apply intervalIntegral.integral_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  intro v _
  exact mul_nonneg (nineProfile_nonneg hz v)
    (SecondFunctionalCoupledFeedback.density_nonnegative p hp v)

theorem densityMoment_le_actual (p : SecondFunctionalParameters)
    (hp : MotherPair.AnalyticParameters p) {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) :
    densityMoment p (actualNine δ) ≤
      ∫ v in (1 : ℝ)..3, wuImprovementLimit true δ v * SecondFunctionalCoupledFeedback.density p v := by
  have hh' : δ < 1 / 2 := by linarith
  have h5 := MotherPair.feedback_log_actual_integrable hp .gammaFive hd hh'
  have h6 := MotherPair.feedback_log_actual_integrable hp .gammaSix hd hh'
  have h7 := MotherPair.feedback_log_actual_integrable hp .gammaSeven hd hh'
  have h8 := MotherPair.feedback_log_actual_integrable hp .gammaEight hd hh'
  have hi : IntervalIntegrable (fun v => wuImprovementLimit true δ v *
      SecondFunctionalCoupledFeedback.density p v) volume 1 3 := by
    simpa only [SecondFunctionalCoupledFeedback.density, mul_add] using ((h5.add h6).add h7).add h8
  apply intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 3)
    (density_profile_integrable p hp _) hi
  intro v hv
  exact mul_le_mul_of_nonneg_right (nineProfile_le_actual hd hh hv)
    (SecondFunctionalCoupledFeedback.density_nonnegative p hp v)

end ActualNineFeedback

end

section

-- Source: FeedbackSystem

namespace ActualNineFeedback

open Real Set MeasureTheory Wu2008DoubleSieve NodeExtension

open scoped Interval BigOperators

def CoupledGeometry (p : SecondFunctionalParameters) : Prop :=
  MotherPair.AnalyticParameters p ∧ 3 ≤ p.kappa1 ∧
    2 ≤ p.S - p.S / p.s ∧ 2 ≤ p.S - p.S / p.kappa2 ∧ 2 ≤ p.S - p.S / p.kappa3

noncomputable def coupledBase (p : SecondFunctionalParameters) : ℝ :=
  wuUpperCoefficient p.s +
    (fourthRowClassicalJ p.s p.S + fourthRowClassicalJ p.kappa2 p.S +
      fourthRowClassicalJ p.kappa3 p.S -
      (4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
        SecondFunctionalCoupledFeedback.classical p + 2 * coupledCostMass p)) / 5

noncomputable def coupledFeedback (p : SecondFunctionalParameters) (z : Fin 9 → ℝ) : ℝ :=
  (4 * eProfile (nineProfile z) p.S + eProfile (nineProfile z) p.kappa1 +
    profileJ z p.s p.S + profileJ z p.kappa2 p.S + profileJ z p.kappa3 p.S +
    densityMoment p z) / 5

theorem coupled_geometry_bounds {p : SecondFunctionalParameters} (hp : CoupledGeometry p) :
    2 ≤ p.s ∧ p.s ≤ p.S ∧ 2 ≤ p.kappa2 ∧ p.kappa2 ≤ p.S ∧
      2 ≤ p.kappa3 ∧ p.kappa3 ≤ p.S ∧ p.kappa1 ≤ 5 := by
  have hm := hp.1.mother
  have h3 := hm.s_le_kappa3
  have h2 := hm.kappa3_lt_kappa2.le
  have h1 := hm.kappa2_lt_kappa1.le
  have hS := hm.kappa1_le_S
  exact ⟨hp.1.two_lt_s.le, h3.trans (h2.trans (h1.trans hS)),
    hp.1.two_lt_s.le.trans (h3.trans h2), h1.trans hS,
    hp.1.two_lt_s.le.trans h3, h2.trans (h1.trans hS), hS.trans hp.1.S_le_five⟩

theorem coupledLoss_nonneg {p : SecondFunctionalParameters} (hp : CoupledGeometry p) :
    0 ≤ coupledLoss p := by
  have hg := coupled_geometry_bounds hp
  apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 5)
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  apply add_nonneg
  · exact (omega3XIntegralEnvelope_bounds hg.2.2.2.2.1
      (hp.1.mother.kappa3_lt_kappa2.le.trans hp.1.mother.kappa2_lt_kappa1.le)
      (hg.2.2.2.2.2.2.trans (by norm_num))).1
  · exact (SecondFunctionalCoupled.jointSup_bounds p hp.1.mother hp.1.two_lt_s.le).1

theorem coupledFeedback_nonneg {p : SecondFunctionalParameters} (hp : CoupledGeometry p)
    {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) : 0 ≤ coupledFeedback p z := by
  have hg := coupled_geometry_bounds hp
  have he := (profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).2.2
  have h0 := he p.S ⟨hp.1.three_le_S, hp.1.S_le_five⟩
  have h1 := he p.kappa1 ⟨hp.2.1, hg.2.2.2.2.2.2⟩
  have hj0 := profileJ_nonneg hz hg.1 hp.1.three_le_S hp.1.S_le_five hg.2.1 hp.2.2.1
  have hj2 := profileJ_nonneg hz hg.2.2.1 hp.1.three_le_S hp.1.S_le_five hg.2.2.2.1 hp.2.2.2.1
  have hj3 := profileJ_nonneg hz hg.2.2.2.2.1 hp.1.three_le_S hp.1.S_le_five
    hg.2.2.2.2.2.1 hp.2.2.2.2
  have hd := densityMoment_nonneg p hp.1 hz
  unfold coupledFeedback
  linarith

theorem coupledFeedback_expansion {p : SecondFunctionalParameters} (hp : CoupledGeometry p)
    (z : Fin 9 → ℝ) :
    coupledFeedback p z = ∑ k : Fin 9, coupledFeedback p (nodeBasis k) * z k := by
  have hg := coupled_geometry_bounds hp
  unfold coupledFeedback
  rw [eProfile_expansion z hp.1.three_le_S hp.1.S_le_five,
    eProfile_expansion z hp.2.1 hg.2.2.2.2.2.2,
    profileJ_expansion z hg.1 hp.1.three_le_S hp.1.S_le_five hg.2.1 hp.2.2.1,
    profileJ_expansion z hg.2.2.1 hp.1.three_le_S hp.1.S_le_five hg.2.2.2.1 hp.2.2.2.1,
    profileJ_expansion z hg.2.2.2.2.1 hp.1.three_le_S hp.1.S_le_five
      hg.2.2.2.2.2.1 hp.2.2.2.2, densityMoment_expansion p hp.1 z,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem coupled_actual {p : SecondFunctionalParameters} (hp : CoupledGeometry p)
    {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) :
    coupledBase p - deltaLoss δ * coupledLoss p + coupledFeedback p (actualNine δ) ≤
      wuImprovementLimit true δ p.s := by
  have hg := coupled_geometry_bounds hp
  have hh' : δ < 1 / 2 := by linarith
  have he := (actual_nine_extension hd hh).2.2.2
  have h0 := he p.S ⟨hp.1.three_le_S, hp.1.S_le_five⟩
  have h1 := he p.kappa1 ⟨hp.2.1, hg.2.2.2.2.2.2⟩
  have hj0 := profileJ_le_actual hd hh hg.1 hp.1.three_le_S hp.1.S_le_five hg.2.1 hp.2.2.1
  have hj2 := profileJ_le_actual hd hh hg.2.2.1 hp.1.three_le_S hp.1.S_le_five
    hg.2.2.2.1 hp.2.2.2.1
  have hj3 := profileJ_le_actual hd hh hg.2.2.2.2.1 hp.1.three_le_S hp.1.S_le_five
    hg.2.2.2.2.2.1 hp.2.2.2.2
  have hdens := densityMoment_le_actual p hp.1 hd hh
  have hsrc := SecondFunctionalCoupledFeedback.actual_limit p hp.1 hd hh
  have hcost := exact_cost_loss p hh
  unfold SecondFunctionalCoupledFeedback.gain at hsrc
  rw [SecondFunctionalSignedCore.J_split hd hh' hg.1 hg.2.1 hp.1.three_le_S
      hp.1.S_le_five hp.2.2.1,
    SecondFunctionalSignedCore.J_split hd hh' hg.2.2.1 hg.2.2.2.1 hp.1.three_le_S
      hp.1.S_le_five hp.2.2.2.1,
    SecondFunctionalSignedCore.J_split hd hh' hg.2.2.2.2.1 hg.2.2.2.2.2.1 hp.1.three_le_S
      hp.1.S_le_five hp.2.2.2.2] at hsrc
  unfold coupledBase coupledFeedback
  linarith only [hsrc, hcost, h0, h1, hj0, hj2, hj3, hdens]

noncomputable def firstFeedback (z : Fin 9 → ℝ) (s S : ℝ) : ℝ :=
  eProfile (nineProfile z) S + profileJ z s S / 2

theorem firstFeedback_expansion (z : Fin 9 → ℝ) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) :
    firstFeedback z s S = ∑ k : Fin 9, firstFeedback (nodeBasis k) s S * z k := by
  unfold firstFeedback
  rw [eProfile_expansion z hS hS5, profileJ_expansion z hs hS hS5 hsS hr,
    Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem firstFeedback_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k) {s S : ℝ}
    (hs : 2 ≤ s) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hsS : s ≤ S) (hr : 2 ≤ S - S / s) : 0 ≤ firstFeedback z s S := by
  exact add_nonneg ((profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).2.2 S ⟨hS, hS5⟩)
    (div_nonneg (profileJ_nonneg hz hs hS hS5 hsS hr) (by norm_num))

theorem first_actual {δ s S : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10)
    (hs : 2 ≤ s) (hs3 : s ≤ 3) (hS : 3 ≤ S) (hS5 : S ≤ 5)
    (hr : 2 ≤ S - S / s) :
    firstFunctionalGainPsiOne s S - deltaLoss δ * omega3XIntegralEnvelope s S +
      firstFeedback (actualNine δ) s S ≤ wuImprovementLimit true δ s := by
  have hsrc := wuImprovementLimit_firstFunctionalGain_source hd hh hs hs3 hS hS5 hr
  have he := (actual_nine_extension hd hh).2.2.2 S ⟨hS, hS5⟩
  have hj := profileJ_le_actual hd hh hs hS hS5 (hs3.trans hS) hr
  change profileJ (actualNine δ) s S ≤
    ∫ u in (1 - 1 / s)..(1 - 1 / S), wuImprovementLimit false δ (S * u) / (u * (1 - u)) at hj
  unfold deltaLoss firstFeedback
  linarith only [hsrc, he, hj]

noncomputable def coupledRow (i : Fin 4) : SecondFunctionalParameters :=
  SecondFunctionalPositive.parameters i

theorem coupledRow_geometry (i : Fin 4) : CoupledGeometry (coupledRow i) :=
  ⟨SecondFunctionalPositive.parameters_analytic i, SecondFunctionalSignedCore.original_log_domains i⟩

noncomputable def firstNode (i : Fin 5) : ℝ := (26 + (i.val : ℝ)) / 10

noncomputable def firstS : Fin 5 → ℝ := ![358/100, 347/100, 334/100, 319/100, 3]

theorem first_geometry (i : Fin 5) :
    2 ≤ firstNode i ∧ firstNode i ≤ 3 ∧ 3 ≤ firstS i ∧ firstS i ≤ 5 ∧
      2 ≤ firstS i - firstS i / firstNode i := by
  revert i
  simp only [firstNode, firstS, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num

noncomputable def feedback (z : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  if h : i.val < 4 then coupledFeedback (coupledRow ⟨i.val, h⟩) z
  else firstFeedback z (firstNode ⟨i.val - 4, by omega⟩) (firstS ⟨i.val - 4, by omega⟩)

noncomputable def base (i : Fin 9) : ℝ :=
  if h : i.val < 4 then coupledBase (coupledRow ⟨i.val, h⟩)
  else if i.val = 8 then 0 else
    firstFunctionalGainPsiOne (firstNode ⟨i.val - 4, by omega⟩) (firstS ⟨i.val - 4, by omega⟩)

noncomputable def loss (i : Fin 9) : ℝ :=
  if h : i.val < 4 then coupledLoss (coupledRow ⟨i.val, h⟩)
  else if i.val = 8 then 0 else
    omega3XIntegralEnvelope (firstNode ⟨i.val - 4, by omega⟩) (firstS ⟨i.val - 4, by omega⟩)

noncomputable def feedbackMatrix (i k : Fin 9) : ℝ := feedback (nodeBasis k) i

theorem feedback_expansion (z : Fin 9 → ℝ) (i : Fin 9) :
    feedback z i = ∑ k : Fin 9, feedbackMatrix i k * z k := by
  unfold feedbackMatrix feedback
  split_ifs with h
  · exact coupledFeedback_expansion (coupledRow_geometry _) z
  · have hg := first_geometry (⟨i.val - 4, by omega⟩ : Fin 5)
    exact firstFeedback_expansion z hg.1 hg.2.2.1 hg.2.2.2.1 (hg.2.1.trans hg.2.2.1) hg.2.2.2.2

theorem feedbackMatrix_nonneg (i k : Fin 9) : 0 ≤ feedbackMatrix i k := by
  unfold feedbackMatrix feedback
  split_ifs with h
  · exact coupledFeedback_nonneg (coupledRow_geometry _) (nodeBasis_nonneg k)
  · have hg := first_geometry (⟨i.val - 4, by omega⟩ : Fin 5)
    exact firstFeedback_nonneg (nodeBasis_nonneg k) hg.1 hg.2.2.1 hg.2.2.2.1
      (hg.2.1.trans hg.2.2.1) hg.2.2.2.2

theorem loss_nonneg (i : Fin 9) : 0 ≤ loss i := by
  unfold loss
  split_ifs with h he
  · exact coupledLoss_nonneg (coupledRow_geometry _)
  · exact le_rfl
  · have hg := first_geometry (⟨i.val - 4, by omega⟩ : Fin 5)
    exact (omega3XIntegralEnvelope_bounds hg.1 (hg.2.1.trans hg.2.2.1)
      (hg.2.2.2.1.trans (by norm_num))).1

theorem coupledRow_node (i : Fin 4) :
    (coupledRow i).s = upperNode ⟨i.val, by omega⟩ := by
  revert i
  simp only [coupledRow, SecondFunctionalPositive.parameters, Fin.forall_fin_succ,
    Fin.forall_fin_zero, and_true, Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [SecondFunctionalParameters.row1,
    SecondFunctionalParameters.row2, SecondFunctionalParameters.row3,
    SecondFunctionalParameters.row4, upperNode]

theorem actual_feedback {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) (i : Fin 9) :
    base i - deltaLoss δ * loss i + feedback (actualNine δ) i ≤ actualNine δ i := by
  unfold base loss feedback
  split_ifs with h he
  · have hsrc := coupled_actual (coupledRow_geometry ⟨i.val, h⟩) hd hh
    rw [coupledRow_node] at hsrc
    exact hsrc
  · have hi : i = (8 : Fin 9) := Fin.ext he
    subst i
    have hext := (actual_nine_extension hd hh).2.2.2 3 ⟨by norm_num, by norm_num⟩
    convert hext using 1 <;> norm_num [firstFeedback, profileJ, firstNode, firstS, actualNine, upperNode]
  · let j : Fin 5 := ⟨i.val - 4, by omega⟩
    have hg := first_geometry j
    have hsrc := first_actual hd hh hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1 hg.2.2.2.2
    have hn : firstNode j = upperNode i := by
      dsimp [firstNode, upperNode, j]
      rw [Nat.cast_sub (by omega : 4 ≤ i.val)]
      norm_num
      ring
    change _ ≤ wuImprovementLimit true δ (upperNode i)
    rw [← hn]
    exact hsrc

theorem actual_nine_system {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) :
    (∀ i k, 0 ≤ feedbackMatrix i k) ∧ (∀ i, 0 ≤ loss i) ∧
    (∀ i, 0 ≤ actualNine δ i) ∧
    (∀ i, base i - deltaLoss δ * loss i +
      ∑ k : Fin 9, feedbackMatrix i k * actualNine δ k ≤ actualNine δ i) ∧
    (∀ j : Fin 21, (∑ k : Fin 9, transferMatrix j k * actualNine δ k) ≤
      wuImprovementLimit false δ (rNode (j.val + 1))) := by
  refine ⟨feedbackMatrix_nonneg, loss_nonneg, actualNine_nonneg hd hh, ?_, actual_twentyone_matrix hd hh⟩
  intro i
  rw [← feedback_expansion]
  exact actual_feedback hd hh i

end ActualNineFeedback

end

section

-- Source: FiniteIteration

namespace ActualNineFeedback

open Wu2008DoubleSieve NodeExtension

open scoped BigOperators

noncomputable def matrixApply {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (z : Fin n → ℝ) (i : Fin m) : ℝ := ∑ k, M i k * z k

theorem matrixApply_nonneg {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : ∀ i k, 0 ≤ M i k) {z : Fin n → ℝ} (hz : ∀ k, 0 ≤ z k) (i : Fin m) :
    0 ≤ matrixApply M z i :=
  Finset.sum_nonneg (fun k _ => mul_nonneg (hM i k) (hz k))

theorem matrixApply_mono {m n : ℕ} {M : Fin m → Fin n → ℝ}
    (hM : ∀ i k, 0 ≤ M i k) {x y : Fin n → ℝ} (hxy : ∀ k, x k ≤ y k) (i : Fin m) :
    matrixApply M x i ≤ matrixApply M y i :=
  Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hxy k) (hM i k))

theorem matrixApply_sub_mul {m n : ℕ} (M : Fin m → Fin n → ℝ)
    (x y : Fin n → ℝ) (a : ℝ) (i : Fin m) :
    matrixApply M (fun k => x k - a * y k) i =
      matrixApply M x i - a * matrixApply M y i := by
  simp only [matrixApply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def lowerIterate : ℕ → Fin 9 → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => max 0 (base i + matrixApply feedbackMatrix (lowerIterate n) i)

noncomputable def debitIterate : ℕ → Fin 9 → ℝ
  | 0 => fun _ => 0
  | n + 1 => fun i => loss i + matrixApply feedbackMatrix (debitIterate n) i

theorem lowerIterate_nonneg (n : ℕ) (i : Fin 9) : 0 ≤ lowerIterate n i := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem debitIterate_nonneg (n : ℕ) (i : Fin 9) : 0 ≤ debitIterate n i := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (loss_nonneg i)
      (matrixApply_nonneg feedbackMatrix_nonneg ih i)

theorem lowerIterate_step (n : ℕ) : ∀ i, lowerIterate n i ≤ lowerIterate (n + 1) i := by
  induction n with
  | zero => exact lowerIterate_nonneg 1
  | succ n ih =>
    intro i
    exact max_le_max le_rfl (add_le_add_right (matrixApply_mono feedbackMatrix_nonneg ih i) _)

theorem lowerIterate_monotone (i : Fin 9) : Monotone (fun n => lowerIterate n i) :=
  monotone_nat_of_le_succ (fun n => lowerIterate_step n i)

theorem finite_actual_nine {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) (n : ℕ) :
    ∀ i, lowerIterate n i - deltaLoss δ * debitIterate n i ≤ actualNine δ i := by
  have hz := actualNine_nonneg hd hh
  have hl := deltaLoss_nonneg hd hh
  induction n with
  | zero => simpa only [lowerIterate, debitIterate, mul_zero, sub_zero] using hz
  | succ n ih =>
    intro i
    have hm := matrixApply_mono feedbackMatrix_nonneg ih i
    rw [matrixApply_sub_mul] at hm
    have hs := (actual_nine_system hd hh).2.2.2.1 i
    change base i - deltaLoss δ * loss i +
      matrixApply feedbackMatrix (actualNine δ) i ≤ actualNine δ i at hs
    change max 0 (base i + matrixApply feedbackMatrix (lowerIterate n) i) -
      deltaLoss δ * (loss i + matrixApply feedbackMatrix (debitIterate n) i) ≤ _
    by_cases hp : 0 ≤ base i + matrixApply feedbackMatrix (lowerIterate n) i
    · rw [max_eq_right hp]
      nlinarith only [hm, hs]
    · rw [max_eq_left (le_of_not_ge hp)]
      have hn := mul_nonneg hl (debitIterate_nonneg (n + 1) i)
      change 0 ≤ deltaLoss δ * (loss i + matrixApply feedbackMatrix (debitIterate n) i) at hn
      linarith only [hn, hz i]

theorem finite_actual_twentyone {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10)
    (n : ℕ) (j : Fin 21) :
    matrixApply transferMatrix (lowerIterate n) j -
      deltaLoss δ * matrixApply transferMatrix (debitIterate n) j ≤
        wuImprovementLimit false δ (rNode (j.val + 1)) := by
  have hm := matrixApply_mono transferMatrix_nonneg (finite_actual_nine hd hh n) j
  rw [matrixApply_sub_mul] at hm
  exact hm.trans (actual_twentyone_matrix hd hh j)

end ActualNineFeedback

end

section

-- Source: Wu08OriginalPsiRecovery

namespace Wu08OriginalPsiRecovery

open Wu2008DoubleSieve ActualNineFeedback NodeExtension

open SecondFunctionalSignedCore

noncomputable section

def classicalNumerator (p : SecondFunctionalParameters) : ℝ :=
  fourthRowClassicalJ p.s p.S + fourthRowClassicalJ p.kappa3 p.kappa1 -
    2 * fourthRowClassicalL p.S - 2 * fourthRowClassicalL p.kappa1 -
    fourthRowClassicalL p.kappa2

theorem coupledBase_eq_original_logs {p : SecondFunctionalParameters}
    (hp : CoupledGeometry p) :
    coupledBase p = (classicalNumerator p - 2 * coupledCostMass p) / 5 := by
  have hm := hp.1.mother
  have hs3 := hm.s_le_kappa3
  have h32 := hm.kappa3_lt_kappa2.le
  have h21 := hm.kappa2_lt_kappa1.le
  have h1S := hm.kappa1_le_S
  have hclassic := SecondFunctionalClassicalAlgebra.coefficient_eq hp.1.two_lt_s.le
    hp.1.s_le_three hp.2.1 h1S hp.1.S_le_five
    (hp.1.two_lt_s.trans_le (hs3.trans h32)) (h21.trans h1S)
    (hp.1.two_lt_s.trans_le hs3) (h32.trans h21)
  rw [coupledBase, classical_eq_triangles hp.1]
  unfold classicalNumerator
  linarith only [hclassic]

theorem original_logs_actual_lower {p : SecondFunctionalParameters}
    (hp : CoupledGeometry p) {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) :
    classicalNumerator p / 5 -
        2 * coupledCostMass p / (5 * (1 - 2 * δ)) +
      coupledFeedback p (actualNine δ) ≤ wuImprovementLimit true δ p.s := by
  have h := coupled_actual hp hd hh
  rw [coupledBase_eq_original_logs hp] at h
  have he : (classicalNumerator p - 2 * coupledCostMass p) / 5 -
      deltaLoss δ * coupledLoss p = classicalNumerator p / 5 -
        2 * coupledCostMass p / (5 * (1 - 2 * δ)) := by
    unfold deltaLoss coupledLoss
    field_simp [show 1 - 2 * δ ≠ 0 by linarith]
    ring
  rwa [he] at h

theorem original_cost_of_pointwise {p : SecondFunctionalParameters}
    {I K : ℝ}
    (hI : ∀ φ : ℝ, 2 ≤ φ → omega3XIntegral p.kappa3 p.kappa1 φ ≤ I)
    (hK : ∀ φ : ℝ, 2 ≤ φ → SecondFunctionalCoupled.kernel p φ ≤ K) :
    coupledCostMass p ≤ I + K := by
  have hi : omega3XIntegralEnvelope p.kappa3 p.kappa1 ≤ I := by
    apply csSup_le
    · exact ⟨omega3XIntegral p.kappa3 p.kappa1 2, 2,
        (by simp : (2 : ℝ) ∈ Set.Ici 2), rfl⟩
    · rintro _ ⟨φ, hφ, rfl⟩
      exact hI φ hφ
  have hk : SecondFunctionalCoupled.jointSup p ≤ K := by
    apply csSup_le (SecondFunctionalCoupled.values_nonempty p)
    rintro _ ⟨φ, hφ, rfl⟩
    exact hK φ hφ
  exact add_le_add hi hk

end

end Wu08OriginalPsiRecovery

end

section

-- Source: FiniteMargin

namespace ActualNineFeedback

open Wu2008DoubleSieve NodeExtension

open scoped BigOperators

noncomputable def transferredLower (n : ℕ) : Fin 21 → ℝ :=
  matrixApply transferMatrix (lowerIterate n)

noncomputable def transferredDebit (n : ℕ) : Fin 21 → ℝ :=
  matrixApply transferMatrix (debitIterate n)

theorem transferredDebit_nonneg (n : ℕ) (j : Fin 21) : 0 ≤ transferredDebit n j :=
  matrixApply_nonneg transferMatrix_nonneg (debitIterate_nonneg n) j

noncomputable def marginRadius (K μ : ℝ) : ℝ := min (1 / 10) (μ / (2 * (K + μ)))

theorem marginRadius_pos {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ) :
    0 < marginRadius K μ := by
  exact lt_min (by norm_num) (div_pos hμ (by positivity))

theorem deltaLoss_mul_lt_margin {K μ δ : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ)
    (hd : 0 < δ) (hs : δ < marginRadius K μ) : deltaLoss δ * K < μ := by
  have hsmall : δ < 1 / 10 := hs.trans_le (min_le_left _ _)
  have hfrac : δ < μ / (2 * (K + μ)) := hs.trans_le (min_le_right _ _)
  have hden : 0 < 1 - 2 * δ := by linarith
  have hprod := (lt_div_iff₀ (show 0 < 2 * (K + μ) by positivity)).mp hfrac
  unfold deltaLoss
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
  nlinarith only [hprod]

end ActualNineFeedback

end

section

-- Source: FiniteNodeCertificate

namespace ActualNineFeedback

open Wu2008DoubleSieve NodeExtension

noncomputable def originalRow (j : Fin 21) : ℝ × ℝ × ℝ :=
  Wu08Staircase.table.get ⟨j.val, by simpa only [Wu08Staircase.table, List.length_cons,
    List.length_nil] using j.isLt⟩

theorem originalRow_node (j : Fin 21) : (originalRow j).2.1 = rNode (j.val + 1) := by
  revert j
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  norm_num [originalRow, Wu08Staircase.table, rNode]

end ActualNineFeedback

end

section

-- Source: DirectProfile

open Set MeasureTheory QuarterTrim Wu2008DoubleSieve

open scoped Classical BigOperators

namespace DirectFiniteF6

noncomputable section

def row (w : Fin 21 → ℝ) (j : Fin 21) : ℝ × ℝ × ℝ :=
  ((ActualNineFeedback.originalRow j).1, (ActualNineFeedback.originalRow j).2.1, w j)

def rows (w : Fin 21 → ℝ) : List (ℝ × ℝ × ℝ) := (List.finRange 21).map (row w)

def profile (w : Fin 21 → ℝ) : ℝ → ℝ := Wu08Staircase.eval (rows w)

theorem eval_map_sub_mul (L : List (Fin 21)) (w d : Fin 21 → ℝ) (a s : ℝ) :
    Wu08Staircase.eval (L.map (row (fun j => w j - a * d j))) s =
      Wu08Staircase.eval (L.map (row w)) s - a * Wu08Staircase.eval (L.map (row d)) s := by
  induction L with
  | nil => simp [Wu08Staircase.eval]
  | cons j L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval]
    split_ifs <;> first | rfl | exact ih

theorem profile_sub_mul (w d : Fin 21 → ℝ) (a s : ℝ) :
    profile (fun j => w j - a * d j) s = profile w s - a * profile d s :=
  eval_map_sub_mul _ w d a s

theorem eval_map_mono (L : List (Fin 21)) {w z : Fin 21 → ℝ}
    (h : ∀ j, w j ≤ z j) (s : ℝ) :
    Wu08Staircase.eval (L.map (row w)) s ≤ Wu08Staircase.eval (L.map (row z)) s := by
  induction L with
  | nil => exact le_rfl
  | cons j L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval]
    split_ifs <;> first | exact h j | exact ih

theorem profile_mono {w z : Fin 21 → ℝ} (h : ∀ j, w j ≤ z j) (s : ℝ) :
    profile w s ≤ profile z s := eval_map_mono _ h s

theorem eval_map_bounds (L : List (Fin 21)) {w : Fin 21 → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ j, |w j| ≤ K) (s : ℝ) :
    |Wu08Staircase.eval (L.map (row w)) s| ≤ K := by
  induction L with
  | nil => simpa only [List.map_nil, Wu08Staircase.eval, abs_zero] using hK
  | cons j L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval]
    split_ifs <;> first | exact h j | exact ih

def mass (w : Fin 21 → ℝ) : ℝ := ∑ j, |w j|

theorem mass_nonneg (w : Fin 21 → ℝ) : 0 ≤ mass w :=
  Finset.sum_nonneg (fun j _ => abs_nonneg (w j))

theorem profile_abs (w : Fin 21 → ℝ) (s : ℝ) : |profile w s| ≤ mass w :=
  eval_map_bounds _ (mass_nonneg w)
    (fun j => Finset.single_le_sum (fun k _ => abs_nonneg (w k)) (Finset.mem_univ j)) s

theorem profile_zero (s : ℝ) : profile (fun _ => 0) s = 0 := by
  have h := profile_abs (fun _ => 0) s
  have hz : |profile (fun _ => 0) s| = 0 := le_antisymm
    (by simpa only [mass, abs_zero, Finset.sum_const_zero] using h) (abs_nonneg _)
  exact abs_eq_zero.mp hz

theorem profile_nonneg {w : Fin 21 → ℝ} (h : ∀ j, 0 ≤ w j) (s : ℝ) :
    0 ≤ profile w s := by
  simpa only [profile_zero] using profile_mono h s

theorem measurable_profile (w : Fin 21 → ℝ) : Measurable (profile w) :=
  Wu08Staircase.measurable_eval _

theorem row_endpoint (w : Fin 21 → ℝ) {r : ℝ × ℝ × ℝ} (hr : r ∈ rows w) :
    r.2.1 ∈ Icc (2 : ℝ) (41 / 10) := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hr
  exact StaircaseShrink.table_right_endpoints (ActualNineFeedback.originalRow j)
    (List.get_mem Wu08Staircase.table _)

def clipped (n : ℕ) (δ : ℝ) (j : Fin 21) : ℝ :=
  max 0 (ActualNineFeedback.transferredLower n j -
    ActualNineFeedback.deltaLoss δ * ActualNineFeedback.transferredDebit n j)

theorem clipped_nonneg (n : ℕ) (δ : ℝ) (j : Fin 21) : 0 ≤ clipped n δ j :=
  le_max_left _ _

theorem clipped_nodes {δ : ℝ} (hd : 0 < δ) (hh : δ ≤ 1 / 10) (n : ℕ)
    {r : ℝ × ℝ × ℝ} (hr : r ∈ rows (clipped n δ)) :
    r.2.2 ≤ wuImprovementLimit false δ r.2.1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
  have he := row_endpoint (clipped n δ) (List.mem_map.mpr ⟨j, hj, rfl⟩)
  change (ActualNineFeedback.originalRow j).2.1 ∈ Icc 2 (41/10) at he
  rw [ActualNineFeedback.originalRow_node] at he
  change _ ≤ wuImprovementLimit false δ (ActualNineFeedback.originalRow j).2.1
  rw [ActualNineFeedback.originalRow_node]
  apply max_le
  · exact wuImprovementLimit_nonneg false hd (by linarith) (by linarith [he.1]) (by linarith [he.2])
  · exact ActualNineFeedback.finite_actual_twentyone hd hh n j

theorem clipped_profile_lower {δ t x y : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 1000)
    (hd : 0 < δ) (hdt : δ ≤ t / 2) (n : ℕ)
    (hv : (x,y) ∈ StaircaseShrink.domain t) :
    profile (clipped n δ) (u x y) ≤
      wuImprovementLimit false δ (truncatedSixthLowerS δ x y) := by
  have hm : AntitoneOn (wuImprovementLimit false δ) (Icc 2 (41/10)) := by
    apply (wuImprovementLimit_lower_antitone hd (by linarith)).mono
    intro s hs
    exact ⟨hs.1, by linarith [hs.2]⟩
  have hb := StaircaseShrink.source_budgets ht hd hdt hv
  have hsu := hb.2.2.2.2.2.2.2
  have hs : StaircaseShrink.shiftedU δ x y ∈ Icc 2 (41 / 10) :=
    ⟨hb.2.2.2.2.2.2.1, hsu.trans (StaircaseShrink.original_u_upper hv)⟩
  change profile (clipped n δ) (u x y) ≤
    wuImprovementLimit false δ (StaircaseShrink.shiftedU δ x y)
  exact StaircaseShrink.eval_le_of_nodes (rows (clipped n δ)) _ hm
    (fun r hr => ⟨row_endpoint _ hr, clipped_nodes hd (by linarith) n hr⟩) hs hsu
    (wuImprovementLimit_nonneg false hd (by linarith)
      (by linarith [hs.1]) (by linarith [hs.2]))

end

end DirectFiniteF6

end

section

-- Source: DirectIntegral

open Set MeasureTheory QuarterTrim

open scoped Classical

namespace DirectFiniteF6

noncomputable section

def bound (w : Fin 21 → ℝ) : ℝ := mass w / (2 * alpha ^ 2 * beta)

theorem bound_nonneg (w : Fin 21 → ℝ) : 0 ≤ bound w :=
  div_nonneg (mass_nonneg w) (by have := alpha_pos; have := StaircaseShrink.fixed_bounds.1; positivity)

theorem denominator_bounds {x y : ℝ} (h : (x,y) ∈ StaircaseShrink.domain 0) :
    0 < x*y*(1/2-x-y) ∧ 2*alpha^2*beta ≤ x*y*(1/2-x-y) := by
  obtain ⟨ha, _, hc, _, he⟩ := (StaircaseShrink.domain_iff 0 x y).mp h
  have hx : 0 < x := alpha_pos.trans_le ha
  have hy : 0 < y := StaircaseShrink.fixed_bounds.1.trans_le hc
  have hz : 2*alpha ≤ 1/2-x-y := by linarith
  have hxy := mul_le_mul ha hc StaircaseShrink.fixed_bounds.1.le hx.le
  have hm := mul_le_mul hxy hz (by have := alpha_pos; positivity : 0 ≤ 2*alpha) (mul_nonneg hx.le hy.le)
  exact ⟨mul_pos (mul_pos hx hy) (by linarith [alpha_pos]), by nlinarith only [hm]⟩

theorem kernel_abs (w : Fin 21 → ℝ) {x y : ℝ}
    (h : (x,y) ∈ StaircaseShrink.domain 0) : |kernel (profile w) x y| ≤ bound w := by
  obtain ⟨hp, hb⟩ := denominator_bounds h
  change |profile w (u x y) / (x*y*(1/2-x-y))| ≤ _
  rw [abs_div, abs_of_pos hp]
  exact div_le_div₀ (mass_nonneg w) (profile_abs w _) (by have := alpha_pos; have := StaircaseShrink.fixed_bounds.1; positivity) hb

theorem kernel_nonneg {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j) {x y : ℝ}
    (h : (x,y) ∈ StaircaseShrink.domain 0) : 0 ≤ kernel (profile w) x y :=
  div_nonneg (profile_nonneg hw _) (denominator_bounds h).1.le

theorem kernel_mono {w z : Fin 21 → ℝ} (hw : ∀ j, w j ≤ z j) {x y : ℝ}
    (h : (x,y) ∈ StaircaseShrink.domain 0) : kernel (profile w) x y ≤ kernel (profile z) x y :=
  div_le_div_of_nonneg_right (profile_mono hw _) (denominator_bounds h).1.le

theorem measurable_kernel (w : Fin 21 → ℝ) :
    Measurable (fun v : ℝ × ℝ => kernel (profile w) v.1 v.2) := by
  unfold kernel
  apply Measurable.div
  · apply (measurable_profile w).comp
    unfold u
    fun_prop
  · change Measurable (fun v : ℝ × ℝ => v.1 * v.2 * (1 / 2 - v.1 - v.2))
    exact (measurable_fst.mul measurable_snd).mul
      ((measurable_const.sub measurable_fst).sub measurable_snd)

def uniform (w : Fin 21 → ℝ) (t : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ StaircaseShrink.domain t then kernel (profile w) v.1 v.2 else 0

def Gamma (w : Fin 21 → ℝ) (t : ℝ) : ℝ := 4 * ∫ v : ℝ × ℝ, uniform w t v

theorem domain_measurable {t : ℝ} (ht : 0 ≤ t) : MeasurableSet (StaircaseShrink.domain t) := by
  rw [StaircaseActual.domain_eq ht]
  exact (Wu2008DoubleSieve.truncatedSixthMass_regions_measurable t).2

theorem uniform_integrable (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (uniform w t) := by
  have hs := domain_measurable ht
  have hsub : StaircaseShrink.domain t ⊆ Icc alpha beta ×ˢ Icc beta (1/4) := by
    intro v hv
    have h := (StaircaseShrink.domain_iff t v.1 v.2).mp hv
    exact ⟨hv.1, h.2.2.1, by linarith [h.2.2.2.1]⟩
  apply (integrable_indicator_iff hs).mpr
  apply Measure.integrableOn_of_bounded (M := bound w)
    (ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (isCompact_Icc.prod isCompact_Icc).measure_lt_top))
    (measurable_kernel w).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hs] with v hv
  exact (Real.norm_eq_abs _).symm ▸ kernel_abs w (StaircaseShrink.domain_subset ht hv)

theorem uniform_nonneg {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ × ℝ) : 0 ≤ uniform w t v := by
  unfold uniform
  split_ifs with hv
  · exact kernel_nonneg hw (StaircaseShrink.domain_subset ht hv)
  · exact le_rfl

theorem Gamma_nonneg {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Gamma w t :=
  mul_nonneg (by norm_num) (integral_nonneg (uniform_nonneg hw ht))

theorem uniform_mono {w z : Fin 21 → ℝ} (hw : ∀ j, w j ≤ z j)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ × ℝ) : uniform w t v ≤ uniform z t v := by
  unfold uniform
  split_ifs with hv
  · exact kernel_mono hw (StaircaseShrink.domain_subset ht hv)
  · exact le_rfl

theorem Gamma_mono {w z : Fin 21 → ℝ} (hw : ∀ j, w j ≤ z j)
    {t : ℝ} (ht : 0 ≤ t) : Gamma w t ≤ Gamma z t :=
  mul_le_mul_of_nonneg_left (integral_mono (uniform_integrable w ht)
    (uniform_integrable z ht) (uniform_mono hw ht)) (by norm_num)

theorem uniform_sub_mul (w d : Fin 21 → ℝ) (a t : ℝ) (v : ℝ × ℝ) :
    uniform (fun j => w j - a*d j) t v = uniform w t v - a*uniform d t v := by
  unfold uniform
  split_ifs
  · unfold kernel
    rw [profile_sub_mul]
    ring
  · ring

theorem Gamma_sub_mul (w d : Fin 21 → ℝ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Gamma (fun j => w j - a*d j) t = Gamma w t - a*Gamma d t := by
  unfold Gamma
  simp_rw [uniform_sub_mul]
  rw [integral_sub (uniform_integrable w ht) ((uniform_integrable d ht).const_mul a), integral_const_mul]
  ring

def fibre (w : Fin 21 → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in beta..StaircaseShrink.upper t x, kernel (profile w) x y

theorem segment_integrable (w : Fin 21 → ℝ) {x a b : ℝ}
    (hx : x ∈ Icc alpha beta) (ha : beta ≤ a) (hab : a ≤ b)
    (hb : b ≤ StaircaseShrink.upper 0 x) :
    IntervalIntegrable (kernel (profile w) x) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply Measure.integrableOn_of_bounded (M := bound w) measure_Icc_lt_top.ne
    ((measurable_kernel w).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs]
  exact kernel_abs w ⟨hx, ha.trans hy.1, hy.2.trans hb⟩

theorem inner_integrable (w : Fin 21 → ℝ) {t x : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/1000) (hx : x ∈ Icc alpha beta) :
    IntervalIntegrable (kernel (profile w) x) volume beta (StaircaseShrink.upper t x) :=
  segment_integrable w hx le_rfl (StaircaseShrink.upper_ge ht' hx.2) (StaircaseShrink.upper_mono ht)

theorem Gamma_eq_fibres (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) :
    Gamma w t = 4 * ∫ x in alpha..beta, fibre w t x := by
  unfold Gamma
  rw [show (∫ v : ℝ × ℝ, uniform w t v) = ∫ x, ∫ y, uniform w t (x,y) from
    integral_prod _ (uniform_integrable w ht)]
  have hs : Function.support (fun x => ∫ y, uniform w t (x,y)) ⊆ Icc alpha beta := by
    intro x hx
    by_contra hn
    apply hx
    have he : (fun y => uniform w t (x,y)) = 0 := by
      funext y
      have hv : (x,y) ∉ StaircaseShrink.domain t := fun hv => hn hv.1
      simp [uniform, hv]
    change (∫ y, uniform w t (x,y)) = 0
    rw [he]
    simp
  rw [Wu2008DoubleSieve.truncatedSixthMass_integral_eq_interval StaircaseShrink.fixed_bounds.2.1.le hs]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le StaircaseShrink.fixed_bounds.2.1.le] at hx
  have he : (fun y => uniform w t (x,y)) =
      (Icc beta (StaircaseShrink.upper t x)).indicator (kernel (profile w) x) := by
    funext y
    simp only [uniform, StaircaseShrink.domain, mem_ofPred_eq, hx, true_and, indicator]
    split_ifs <;> rfl
  change (∫ y, uniform w t (x,y)) = fibre w t x
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le (StaircaseShrink.upper_ge ht' hx.2)).symm

end

end DirectFiniteF6

end

section

-- Source: DirectLoss

open Set MeasureTheory QuarterTrim StaircaseShrink

open scoped Classical

namespace DirectFiniteF6

noncomputable section

def measurableFibre (w : Fin 21 → ℝ) (t x : ℝ) : ℝ :=
  ∫ y : ℝ, (Ioc beta (upper t x)).indicator (kernel (profile w) x) y

theorem measurable_fibre (w : Fin 21 → ℝ) (t : ℝ) : Measurable (measurableFibre w t) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry Set.indicator
  apply Measurable.ite _ (measurable_kernel w) measurable_const
  have hupper : Measurable (fun v : ℝ × ℝ => upper t v.1) := by
    unfold upper
    exact measurable_const.min (measurable_const.sub measurable_fst)
  have hlo : Measurable (fun _ : ℝ × ℝ => beta) := measurable_const
  exact (measurableSet_lt hlo measurable_snd).inter
    (measurableSet_le measurable_snd hupper)

theorem measurableFibre_eq (w : Fin 21 → ℝ) {t x : ℝ} (ht : t ≤ 1/1000)
    (hx : x ∈ Icc alpha beta) : measurableFibre w t x = fibre w t x := by
  unfold measurableFibre fibre
  rw [intervalIntegral.integral_of_le (upper_ge ht hx.2)]
  exact integral_indicator measurableSet_Ioc

theorem fibre_abs (w : Fin 21 → ℝ) {t x : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000)
    (hx : x ∈ Icc alpha beta) : |fibre w t x| ≤ bound w := by
  have hk : ∀ y ∈ Icc beta (upper t x), |kernel (profile w) x y| ≤ bound w :=
    fun y hy => kernel_abs w (domain_subset ht ⟨hx,hy⟩)
  have hp := intervalIntegral.integral_mono_on (upper_ge ht' hx.2)
    (inner_integrable w ht ht' hx) (intervalIntegrable_const (c := bound w))
    (fun y hy => (le_abs_self _).trans (hk y hy))
  have hn := intervalIntegral.integral_mono_on (upper_ge ht' hx.2)
    (intervalIntegrable_const (c := -bound w)) (inner_integrable w ht ht' hx)
    (fun y hy => (neg_le_neg (hk y hy)).trans (neg_abs_le _))
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hp hn
  have hl : upper t x - beta ≤ 1 := by
    have hu := min_le_left ((1/2-t)/2) (1/2-t-2*alpha-x)
    change upper t x ≤ (1/2-t)/2 at hu
    linarith [fixed_bounds.1]
  have hm := mul_le_mul_of_nonneg_right hl (bound_nonneg w)
  apply abs_le.mpr
  constructor <;> dsimp [fibre] <;> nlinarith only [hp,hn,hm]

theorem outer_integrable (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) :
    IntervalIntegrable (fibre w t) volume alpha beta := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le fixed_bounds.2.1.le).mpr
  have hi : IntegrableOn (measurableFibre w t) (Icc alpha beta) := by
    apply Measure.integrableOn_of_bounded (M := bound w) measure_Icc_lt_top.ne
      (measurable_fibre w t).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, measurableFibre_eq w ht' hx]
    exact fibre_abs w ht ht' hx
  exact hi.congr_fun (fun x hx => measurableFibre_eq w ht' hx) measurableSet_Icc

def strip (w : Fin 21 → ℝ) (t x : ℝ) : ℝ :=
  ∫ y in upper t x..upper 0 x, kernel (profile w) x y

theorem strip_integrable (w : Fin 21 → ℝ) {t x : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/1000) (hx : x ∈ Icc alpha beta) :
    IntervalIntegrable (kernel (profile w) x) volume (upper t x) (upper 0 x) :=
  segment_integrable w hx (upper_ge ht' hx.2) (upper_mono ht) le_rfl

theorem fibre_difference (w : Fin 21 → ℝ) {t x : ℝ} (ht : 0 ≤ t)
    (ht' : t ≤ 1/1000) (hx : x ∈ Icc alpha beta) :
    fibre w 0 x - fibre w t x = strip w t x := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (inner_integrable w ht ht' hx) (strip_integrable w ht ht' hx)
  dsimp [fibre, strip]
  linarith only [h]

theorem strip_bounds {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j) {t x : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/1000) (hx : x ∈ Icc alpha beta) :
    0 ≤ strip w t x ∧ strip w t x ≤ bound w * t := by
  have hdom : ∀ y ∈ Icc (upper t x) (upper 0 x), (x,y) ∈ domain 0 :=
    fun y hy => ⟨hx, (upper_ge ht' hx.2).trans hy.1,hy.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg (upper_mono ht)
      (fun y hy => kernel_nonneg hw (hdom y hy))
  · have hi := intervalIntegral.integral_mono_on (upper_mono ht)
      (strip_integrable w ht ht' hx) (intervalIntegrable_const (c := bound w))
      (fun y hy => (le_abs_self _).trans (kernel_abs w (hdom y hy)))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
    exact hi.trans (by nlinarith [(upper_loss (x := x) ht).2, bound_nonneg w])

theorem outer_strip_integrable (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) :
    IntervalIntegrable (strip w t) volume alpha beta := by
  apply ((outer_integrable w (t := 0) le_rfl (by norm_num)).sub
    (outer_integrable w ht ht')).congr
  intro x hx
  rw [uIoc_of_le fixed_bounds.2.1.le] at hx
  exact fibre_difference w ht ht' ⟨hx.1.le,hx.2⟩

theorem Gamma_difference (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/1000) :
    Gamma w 0 - Gamma w t = 4 * ∫ x in alpha..beta, strip w t x := by
  rw [Gamma_eq_fibres w le_rfl (by norm_num), Gamma_eq_fibres w ht ht', ← mul_sub,
    ← intervalIntegral.integral_sub (outer_integrable w (t := 0) le_rfl (by norm_num))
      (outer_integrable w ht ht')]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le fixed_bounds.2.1.le] at hx
  exact fibre_difference w ht ht' hx

def loss (w : Fin 21 → ℝ) : ℝ := 4 * (beta-alpha) * bound w

theorem loss_nonneg (w : Fin 21 → ℝ) : 0 ≤ loss w :=
  mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr fixed_bounds.2.1.le)) (bound_nonneg w)

theorem Gamma_loss {w : Fin 21 → ℝ} (hw : ∀ j, 0 ≤ w j) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/1000) :
    0 ≤ Gamma w 0 - Gamma w t ∧ Gamma w 0 - Gamma w t ≤ loss w * t := by
  rw [Gamma_difference w ht ht']
  constructor
  · exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg fixed_bounds.2.1.le
      (fun x hx => (strip_bounds hw ht ht' hx).1))
  · have hi := intervalIntegral.integral_mono_on fixed_bounds.2.1.le
      (outer_strip_integrable w ht ht') (intervalIntegrable_const (c := bound w*t))
      (fun x hx => (strip_bounds hw ht ht' hx).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
    dsimp [loss]
    nlinarith only [hi]

end

end DirectFiniteF6

end

section

-- Source: DirectCount

open Set MeasureTheory QuarterTrim Wu2008DoubleSieve ActualNineFeedback

open scoped Classical

namespace DirectFiniteF6

noncomputable section

def C (n : ℕ) : ℝ := Gamma (transferredLower n) 0

def E (n : ℕ) : ℝ := Gamma (transferredDebit n) 0

theorem transferredLower_nonneg (n : ℕ) (j : Fin 21) : 0 ≤ transferredLower n j :=
  matrixApply_nonneg NodeExtension.transferMatrix_nonneg (lowerIterate_nonneg n) j

theorem C_nonneg (n : ℕ) : 0 ≤ C n := Gamma_nonneg (transferredLower_nonneg n) le_rfl

theorem E_nonneg (n : ℕ) : 0 ≤ E n := Gamma_nonneg (transferredDebit_nonneg n) le_rfl

theorem clipped_uniform_le_actual {δ t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hd : 0 < δ) (hdt : δ ≤ t/2) (n : ℕ) (v : ℝ × ℝ) :
    uniform (clipped n δ) t v ≤ truncatedSixthMassHKernel δ v := by
  by_cases hv : v ∈ StaircaseShrink.domain t
  · have hvt : truncatedSixthLowerAdmissibleRegion t v.1 v.2 := by
      have he := congrArg (fun S : Set (ℝ × ℝ) => v ∈ S) (StaircaseActual.domain_eq ht.le)
      exact he.mp hv
    have hvd := StaircaseActual.region_mono (show δ ≤ t by linarith) hvt
    rw [uniform, ite_eq_left hv, truncatedSixthMassHKernel, ite_eq_left hvd]
    have hb := truncatedSixthLower_region_bounds hd.le hvd.1
    have hz : v.1*v.2*(truncatedSixthLowerC δ-v.1-v.2) ≤ v.1*v.2*(1/2-v.1-v.2) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hb.1.le hb.2.1.le)
      unfold truncatedSixthLowerC
      linarith
    have hp := profile_nonneg (clipped_nonneg n δ) (u v.1 v.2)
    have hl := clipped_profile_lower ht ht' hd hdt n hv
    exact div_le_div₀ (hp.trans hl) hl (StaircaseActual.denominator_pos hd.le hvd) hz
  · rw [uniform, ite_eq_right hv]
    exact (truncatedSixthMass_kernels_bounds hd (by linarith) v).2.1

theorem clipped_Gamma_payment {δ t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hd : 0 < δ) (hdt : δ ≤ t/2) (n : ℕ) :
    Gamma (clipped n δ) t ≤ truncatedSixthLowerHadmdelta δ := by
  rw [Gamma, (truncatedSixthMass_literal_integrals hd (by linarith)).2]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (uniform_integrable _ ht.le) (truncatedSixthMass_kernels_integrable hd (by linarith)).2
      (clipped_uniform_le_actual ht ht' hd hdt n)) (by norm_num)

theorem finite_Gamma_payment {δ t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hd : 0 < δ) (hdt : δ ≤ t/2) (n : ℕ) :
    C n - loss (transferredLower n)*t - deltaLoss δ*E n ≤ truncatedSixthLowerHadmdelta δ := by
  have hpos := deltaLoss_nonneg hd (show δ ≤ 1/10 by linarith)
  have hw := (Gamma_loss (transferredLower_nonneg n) ht.le ht').2
  have hd' := (Gamma_loss (transferredDebit_nonneg n) ht.le ht').1
  have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mp hd') hpos
  have hv := Gamma_mono (fun j => le_max_right 0
    (transferredLower n j - deltaLoss δ*transferredDebit n j)) ht.le
  rw [Gamma_sub_mul _ _ _ ht.le] at hv
  have hp := clipped_Gamma_payment ht ht' hd hdt n
  change Gamma (fun j => max 0 (transferredLower n j - deltaLoss δ*transferredDebit n j)) t ≤ _ at hp
  dsimp [C,E]
  linarith only [hw,hm,hv,hp]

theorem actual_count_lower (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (truncatedSixthLowerF6lin + C n - ε)*wuSingularSeries N*N/Real.log N^(2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
        ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
        ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  let B := loss (transferredLower n)
  have hB : 0 ≤ B := loss_nonneg _
  let t : ℝ := min (1/1000) (ε/(4*(B+1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht' : t ≤ 1/1000 := min_le_left _ _
  have htp : t ≤ ε/(4*(B+1)) := min_le_right _ _
  have hpayt : B*t < ε/4 := by
    have h := (le_div_iff₀ (show 0 < 4*(B+1) by positivity)).mp htp
    nlinarith only [h,ht]
  obtain ⟨a,ha,_,hc⟩ := truncatedSixthZeroDelta_actual_lower (half_pos hε)
  let d : ℝ := min a (min (t/2) (marginRadius (E n) (ε/4)))
  have hd : 0 < d := lt_min ha (lt_min (half_pos ht)
    (marginRadius_pos (E_nonneg n) (by positivity)))
  let δ : ℝ := d/2
  have hδ : 0 < δ := half_pos hd
  have hδd : δ < d := half_lt_self hd
  have hδa : δ < a := hδd.trans_le (min_le_left _ _)
  have hδt : δ ≤ t/2 := hδd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : δ < marginRadius (E n) (ε/4) :=
    hδd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hpayd := deltaLoss_mul_lt_margin (E_nonneg n) (show 0 < ε/4 by positivity) hδ hδr
  have hp := finite_Gamma_payment ht ht' hδ hδt n
  obtain ⟨T,hT,hN⟩ := hc δ hδ hδa
  refine ⟨max 512 T, le_max_left _ _, ?_⟩
  intro N hNT he
  have hTN : T ≤ N := (le_max_right _ _).trans hNT
  have hcoef : truncatedSixthLowerF6lin+C n-ε ≤
      truncatedSixthLowerF6lin+truncatedSixthLowerHadmdelta δ-ε/2 := by
    change C n-B*t-deltaLoss δ*E n ≤ _ at hp
    linarith only [hpayt,hpayd,hp]
  have hm := mul_le_mul_of_nonneg_right hcoef
    (truncatedSixthClosure_scale_nonneg (hT.trans hTN))
  have hm' : (truncatedSixthLowerF6lin+C n-ε)*wuSingularSeries N*N/Real.log N^(2 : ℕ) ≤
      (truncatedSixthLowerF6lin+truncatedSixthLowerHadmdelta δ-ε/2)*
        wuSingularSeries N*N/Real.log N^(2 : ℕ) := by
    simpa only [truncatedSixthMassScale,mul_div_assoc,mul_assoc] using hm
  exact hm'.trans (hN N hTN he)

end

end DirectFiniteF6

end

section

-- Source: W03Weights

namespace WuTarget.W03

open Set MeasureTheory QuarterTrim DirectFiniteF6 ActualNineFeedback NodeExtension

open scoped Classical BigOperators

noncomputable section

def basis (j k : Fin 21) : ℝ := if k = j then 1 else 0

theorem basis_nonneg (j k : Fin 21) : 0 ≤ basis j k := by
  unfold basis
  split_ifs <;> norm_num

theorem eval_expansion (L : List (Fin 21)) (w : Fin 21 → ℝ) (s : ℝ) :
    Wu08Staircase.eval (L.map (row w)) s =
      ∑ j : Fin 21, w j * Wu08Staircase.eval (L.map (row (basis j))) s := by
  induction L with
  | nil => simp [Wu08Staircase.eval]
  | cons k L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval]
    by_cases h : (originalRow k).1 < s ∧ s ≤ (originalRow k).2.1
    · simp [h, basis]
    · simpa only [ite_eq_right h] using ih

theorem profile_expansion (w : Fin 21 → ℝ) (s : ℝ) :
    profile w s = ∑ j : Fin 21, w j * profile (basis j) s :=
  eval_expansion _ w s

theorem uniform_expansion (w : Fin 21 → ℝ) (t : ℝ) (v : ℝ × ℝ) :
    uniform w t v = ∑ j : Fin 21, w j * uniform (basis j) t v := by
  unfold uniform
  by_cases h : v ∈ StaircaseShrink.domain t
  · simp only [ite_eq_left h, kernel, profile_expansion w, Finset.sum_div]
    simp only [mul_div_assoc]
  · simp [h]

def weight (j : Fin 21) : ℝ := Gamma (basis j) 0

theorem Gamma_expansion (w : Fin 21 → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Gamma w t = ∑ j : Fin 21, Gamma (basis j) t * w j := by
  unfold Gamma
  simp_rw [uniform_expansion w]
  rw [integral_finsetSum _ (fun j _ => (uniform_integrable (basis j) ht).const_mul (w j))]
  simp only [integral_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem Gamma_eq_weights (w : Fin 21 → ℝ) :
    Gamma w 0 = ∑ j : Fin 21, weight j * w j :=
  Gamma_expansion w le_rfl

theorem lower_weights_consumer {q w : Fin 21 → ℝ}
    (hq : ∀ j, q j ≤ weight j) (hw : ∀ j, 0 ≤ w j) :
    (∑ j : Fin 21, q j * w j) ≤ Gamma w 0 := by
  rw [Gamma_eq_weights]
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hq j) (hw j))

theorem originalRow_left (j : Fin 21) : (originalRow j).1 = rNode j.val := by
  fin_cases j <;> norm_num [originalRow, Wu08Staircase.table, rNode]

def cell (j : Fin 21) (s : ℝ) : Prop :=
  rNode j.val < s ∧ s ≤ rNode (j.val + 1)

theorem cell_unique {i j : Fin 21} {s : ℝ} (hi : cell i s) (hj : cell j s) :
    i = j := by
  apply Fin.ext
  have h1 : ¬ i.val < j.val := by
    intro h
    exact (not_lt_of_ge (hi.2.trans (rNode_mono (show i.val + 1 ≤ j.val by omega)))) hj.1
  have h2 : ¬ j.val < i.val := by
    intro h
    exact (not_lt_of_ge (hj.2.trans (rNode_mono (show j.val + 1 ≤ i.val by omega)))) hi.1
  omega

theorem eval_basis (L : List (Fin 21)) (j : Fin 21) (s : ℝ) :
    Wu08Staircase.eval (L.map (row (basis j))) s =
      if j ∈ L ∧ cell j s then 1 else 0 := by
  induction L with
  | nil => simp [Wu08Staircase.eval]
  | cons k L ih =>
    simp only [List.map_cons, row, Wu08Staircase.eval, originalRow_left, originalRow_node]
    by_cases hk : rNode k.val < s ∧ s ≤ rNode (k.val + 1)
    · rw [ite_eq_left hk]
      by_cases hkj : k = j
      · subst k
        simp [basis, cell, hk]
      · have hj : ¬ cell j s := fun hj => hkj (cell_unique hk hj)
        simp [basis, hkj, hj]
    · rw [ite_eq_right hk, ih]
      by_cases hkj : k = j
      · subst k
        simp [cell, hk]
      · simp [List.mem_cons, Ne.symm hkj]

theorem profile_basis (j : Fin 21) (s : ℝ) :
    profile (basis j) s = if cell j s then 1 else 0 := by
  simpa only [profile, rows, List.mem_finRange, true_and] using
    eval_basis (List.finRange 21) j s

end

end WuTarget.W03

end
