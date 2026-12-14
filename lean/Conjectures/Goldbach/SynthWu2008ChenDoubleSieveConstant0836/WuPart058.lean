import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart056
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart057

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingParameter

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

theorem reboxing_support_product_bounds {i N d : ℕ} {Δ : ℝ} {V : Fin i → ℝ}
    (hΔ : 0 < Δ) (hV : ∀ j, 0 ≤ V j)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ (∏ j, V j) / Δ ^ i ≤ (d : ℝ) ∧ (d : ℝ) ≤ ∏ j, V j := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
  have hv' := Fintype.mem_piFinset.mp hv
  refine ⟨prod_pos (fun j _ => (mem_convolutionWuWindows.mp (hv' j)).1.pos), ?_, ?_⟩
  · rw [Nat.cast_prod]
    have hp : (∏ j, V j / Δ) ≤ ∏ j, (v j : ℝ) :=
      prod_le_prod₀ (fun j _ => div_nonneg (hV j) hΔ.le)
        (fun j _ => (mem_convolutionWuWindows.mp (hv' j)).2.2.1)
    simpa [prod_div_distrib] using hp
  · rw [Nat.cast_prod]
    exact prod_le_prod₀ (fun j _ => Nat.cast_nonneg _)
      (fun j _ => (mem_convolutionWuWindows.mp (hv' j)).2.2.2.le)

theorem reboxing_support_level_bounds {i N d : ℕ} {Q Δ : ℝ} {V : Fin i → ℝ}
    (hQ : 0 ≤ Q) (hΔ : 0 < Δ) (hV : ∀ j, 0 < V j)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    Q / (∏ j, V j) ≤ Q / d ∧
      Q / d ≤ (Q / (∏ j, V j)) * Δ ^ i := by
  obtain ⟨hd0, hlo, hhi⟩ := reboxing_support_product_bounds hΔ (fun j => (hV j).le) hd
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hprod : 0 < ∏ j, V j := prod_pos (fun j _ => hV j)
  constructor
  · exact div_le_div_of_nonneg_left hQ hd0' hhi
  · calc
      _ ≤ Q / ((∏ j, V j) / Δ ^ i) :=
        div_le_div_of_nonneg_left hQ (div_pos hprod (pow_pos hΔ _)) hlo
      _ = _ := by field_simp

theorem reboxing_support_cutoff_bounds {i N d : ℕ} {Q Δ s : ℝ} {V : Fin i → ℝ}
    (hQ : 0 ≤ Q) (hΔ : 0 < Δ) (hV : ∀ j, 0 < V j) (hs : 0 < s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    (Q / (∏ j, V j)) ^ (1 / s) ≤ (Q / d) ^ (1 / s) ∧
      (Q / d) ^ (1 / s) ≤ (Q / (∏ j, V j)) ^ (1 / s) * Δ ^ ((i : ℝ) / s) := by
  have hh := reboxing_support_level_bounds hQ hΔ hV hd
  have hq : 0 ≤ Q / (∏ j, V j) := div_nonneg hQ (prod_nonneg (fun j _ => (hV j).le))
  constructor
  · exact rpow_le_rpow hq hh.1 (by positivity)
  · calc
      _ ≤ ((Q / (∏ j, V j)) * Δ ^ i) ^ (1 / s) :=
        rpow_le_rpow (div_nonneg hQ (Nat.cast_nonneg _)) hh.2 (by positivity)
      _ = _ := by
        rw [mul_rpow hq (pow_nonneg hΔ.le _), ← rpow_natCast, ← rpow_mul hΔ.le]
        congr 1
        ring

noncomputable def reboxingS1 (q Δ t j : ℝ) : ℝ :=
  log (q / reboxingAlpha q Δ t j) / log (reboxingAlpha q Δ t j)

noncomputable def reboxingS2 (q Δ t i j : ℝ) : ℝ :=
  log (q / reboxingAlpha q Δ t (j - i - 1)) /
    log (reboxingAlpha q Δ t (j - 1))

theorem reboxingAlpha_log {q Δ t j : ℝ} (hq : 0 < q) (hΔ : 0 < Δ) :
    log (reboxingAlpha q Δ t j) = log q / t + j * log Δ := by
  rw [reboxingAlpha, log_mul (rpow_pos_of_pos hq _).ne' (rpow_pos_of_pos hΔ _).ne',
    log_rpow hq, log_rpow hΔ]
  ring

theorem reboxingS1_formula {q Δ t j : ℝ} (hq : 0 < q) (hΔ : 0 < Δ)
    (ha : 1 < reboxingAlpha q Δ t j) :
    reboxingS1 q Δ t j = log q / log (reboxingAlpha q Δ t j) - 1 := by
  rw [reboxingS1, log_div hq.ne' (reboxingAlpha_pos hq hΔ).ne', sub_div,
    div_self (log_pos ha).ne']

theorem reboxingS2_formula {q Δ t i j : ℝ} (hq : 0 < q) (hΔ : 0 < Δ)
    (ha : 1 < reboxingAlpha q Δ t (j - 1)) :
    reboxingS2 q Δ t i j =
      (log q + i * log Δ) / log (reboxingAlpha q Δ t (j - 1)) - 1 := by
  rw [reboxingS2, log_div hq.ne' (reboxingAlpha_pos hq hΔ).ne']
  have he : log (reboxingAlpha q Δ t (j - i - 1)) =
      log (reboxingAlpha q Δ t (j - 1)) - i * log Δ := by
    rw [reboxingAlpha_log hq hΔ, reboxingAlpha_log hq hΔ]
    ring
  rw [he]
  field_simp [(log_pos ha).ne']
  ring

theorem reboxing_parameter_bounds {q D Δ t j : ℝ} {i : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ)
    (hDlo : q ≤ D) (hDhi : D ≤ q * Δ ^ i)
    (hlo : 1 < reboxingAlpha q Δ t (j - 1))
    {p : ℝ} (hp : reboxingAlpha q Δ t (j - 1) ≤ p)
    (hp' : p < reboxingAlpha q Δ t j) :
    reboxingS1 q Δ t j ≤ log D / log p - 1 ∧
      log D / log p - 1 ≤ reboxingS2 q Δ t i j := by
  have hq0 : 0 < q := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hD0 : 0 < D := hq0.trans_le hDlo
  have hp1 : 1 < p := hlo.trans_le hp
  have ha1 : 1 < reboxingAlpha q Δ t j := hp1.trans hp'
  have hLp : 0 < log p := log_pos hp1
  have hLa : 0 < log (reboxingAlpha q Δ t (j - 1)) := log_pos hlo
  have hLD : 0 ≤ log D := (log_pos (hq.trans_le hDlo)).le
  have hLqD := log_le_log hq0 hDlo
  have hLpA := log_le_log (by linarith : 0 < p) hp'.le
  have hLAp := log_le_log (reboxingAlpha_pos hq0 hΔ0) hp
  have hLDhi : log D ≤ log q + (i : ℝ) * log Δ := by
    have hh := log_le_log hD0 hDhi
    simpa [log_mul hq0.ne' (pow_pos hΔ0 i).ne', log_pow] using hh
  rw [reboxingS1_formula hq0 hΔ0 ha1, reboxingS2_formula hq0 hΔ0 hlo]
  constructor
  · have h1 := div_le_div_of_nonneg_left (log_pos hq).le hLp hLpA
    have h2 := div_le_div_of_nonneg_right hLqD hLp.le
    linarith
  · have h1 := div_le_div_of_nonneg_left hLD hLa hLAp
    have h2 := div_le_div_of_nonneg_right hLDhi hLa.le
    linarith

theorem reboxing_parameter_domain {q Δ s t j : ℝ} {i : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hj : 1 ≤ j) (hα : reboxingAlpha q Δ t j ≤ q ^ (1 / s))
    (hmesh : 10 * (i : ℝ) * log Δ ≤ log q) :
    1 ≤ reboxingS1 q Δ t j ∧ reboxingS1 q Δ t j ≤ 10 ∧
      1 ≤ reboxingS2 q Δ t i j ∧ reboxingS2 q Δ t i j ≤ 10 := by
  have hq0 : 0 < q := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hbase : 1 < reboxingAlpha q Δ t 0 := by
    rw [reboxingAlpha_zero]
    exact one_lt_rpow hq (by positivity)
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have hprev : 1 < reboxingAlpha q Δ t (j - 1) :=
    hbase.trans_le (hm (by linarith))
  have hcur : 1 < reboxingAlpha q Δ t j :=
    hbase.trans_le (hm (by linarith))
  have hLcur := log_pos hcur
  have hLprev := log_pos hprev
  have hl : log (reboxingAlpha q Δ t j) ≤ log q / s := by
    have hh := log_le_log (reboxingAlpha_pos hq0 hΔ0) hα
    simpa [log_rpow hq0, div_eq_mul_inv, mul_comm] using hh
  have hlo : 1 ≤ reboxingS1 q Δ t j := by
    rw [reboxingS1_formula hq0 hΔ0 hcur]
    have hh : 2 ≤ log q / log (reboxingAlpha q Δ t j) := by
      apply (le_div_iff₀ hLcur).2
      have := (le_div_iff₀ hs0).1 hl
      nlinarith
    linarith
  have hcomp : reboxingS1 q Δ t j ≤ reboxingS2 q Δ t i j := by
    rw [reboxingS1_formula hq0 hΔ0 hcur, reboxingS2_formula hq0 hΔ0 hprev]
    have hlog := log_le_log (reboxingAlpha_pos hq0 hΔ0) (hm (by linarith : j - 1 ≤ j))
    have h1 := div_le_div_of_nonneg_left (log_pos hq).le hLprev hlog
    have h2 : log q / log (reboxingAlpha q Δ t (j - 1)) ≤
        (log q + (i : ℝ) * log Δ) / log (reboxingAlpha q Δ t (j - 1)) :=
      div_le_div_of_nonneg_right (by nlinarith [log_pos hΔ]) hLprev.le
    linarith
  have hhi : reboxingS2 q Δ t i j ≤ 10 := by
    rw [reboxingS2_formula hq0 hΔ0 hprev]
    have hden : log q / 10 ≤ log (reboxingAlpha q Δ t (j - 1)) := by
      rw [reboxingAlpha_log hq0 hΔ0]
      have hh := div_le_div_of_nonneg_left (log_pos hq).le ht0 ht
      nlinarith [log_pos hΔ]
    have hh : (log q + (i : ℝ) * log Δ) /
        log (reboxingAlpha q Δ t (j - 1)) ≤ 11 := by
      apply (div_le_iff₀ hLprev).2
      nlinarith
    linarith
  exact ⟨hlo, hcomp.trans hhi, hlo.trans hcomp, hhi⟩

theorem reboxing_parameter_mesh_eventually (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
        1 < Δ ∧ 1 < (N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j) ∧
          10 * (i : ℝ) * log Δ ≤
            log ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) := by
  have ha : 0 < δ ^ (k + 1) := pow_pos hδ _
  have hlim : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_ge_atTop (max 1 (20 * (k : ℝ) / δ ^ (k + 1)))))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hL := hT N ((le_max_right _ _).trans hN)
  have hL1 : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans hL
  have hL0 : 0 < log (N : ℝ) := by linarith
  have hΔ : 1 < Δ := by
    have hp := rpow_pos_of_pos hL0 (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ3 : Δ ≤ 3 := by
    have hp := rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num : (-4 : ℝ) ≤ 0)
    linarith [hb.2.2.1]
  have hlogΔ : log Δ ≤ 2 := by
    have hh := log_le_sub_one_of_pos (by linarith : 0 < Δ)
    linarith
  have hqlo := reboxing_box_level_ge_lower (show 2 ≤ N by omega) hδ hδhi hb
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hq1 := (one_lt_rpow hN1 ha).trans_le hqlo
  have hlogq := log_le_log (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _) hqlo
  rw [log_rpow (by linarith : (0 : ℝ) < N)] at hlogq
  have hik : (i : ℝ) ≤ k := by exact_mod_cast hb.1
  have hlarge := (div_le_iff₀ ha).1 ((le_max_right _ _).trans hL)
  refine ⟨hΔ, hq1, ?_⟩
  nlinarith [show (0 : ℝ) ≤ i by positivity]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingParameterSource

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxing_atom_cutoff {D p : ℝ} (hD : 0 < D) (hp : 1 < p)
    (hs : 0 < log D / log p - 1) :
    (D / p) ^ (1 / (log D / log p - 1)) = p := by
  have hp0 : 0 < p := by linarith
  have hLp : 0 < log p := log_pos hp
  have hL : 0 < log D - log p := by
    have hh : 1 < log D / log p := by linarith
    have := (lt_div_iff₀ hLp).1 hh
    linarith
  have hbase : 0 < D / p := div_pos hD hp0
  have hbase1 : D / p ≠ 1 := by
    intro he
    have hh := log_div hD.ne' hp0.ne'
    rw [he, log_one] at hh
    linarith
  have he : 1 / (log D / log p - 1) = logb (D / p) p := by
    rw [logb, log_div hD.ne' hp0.ne']
    field_simp
  rw [he]
  exact rpow_logb hbase hbase1 hp0

theorem reboxingAlpha_previous {q Δ t j : ℝ} (hΔ : 0 < Δ) :
    reboxingAlpha q Δ t j / Δ = reboxingAlpha q Δ t (j - 1) := by
  have hh := reboxingAlpha_step (q := q) (t := t) (j := j - 1) hΔ
  have he : j - 1 + 1 = j := by ring
  rw [he] at hh
  rw [hh, mul_div_cancel_right₀ _ hΔ.ne']

theorem reboxing_source_parameters (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
      ∃ r : ℕ, reboxingAlpha q Δ t r ≤ q ^ (1 / s) ∧
        q ^ (1 / s) < reboxingAlpha q Δ t (r + 1) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ r →
          q ^ (1 / t) ≤ reboxingAlpha q Δ t j ∧
          reboxingAlpha q Δ t j ≤ q ^ (1 / s) ∧
          reboxingAlpha q Δ t j / Δ = reboxingAlpha q Δ t ((j : ℝ) - 1) ∧
          1 ≤ reboxingS1 q Δ t j ∧ reboxingS1 q Δ t j ≤ 10 ∧
          1 ≤ reboxingS2 q Δ t i j ∧ reboxingS2 q Δ t i j ≤ 10 ∧
          ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
          ∀ p ∈ primeWindow N (reboxingAlpha q Δ t ((j : ℝ) - 1))
              (reboxingAlpha q Δ t j),
            let u := log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1
            reboxingS1 q Δ t j ≤ u ∧ u ≤ reboxingS2 q Δ t i j ∧
              1 ≤ u ∧ u ≤ 10 ∧ wuLocalCutoff N δ (d * p) u = p := by
  obtain ⟨T, hT4, hT⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht
  dsimp only
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  obtain ⟨hΔ, hq, hmesh⟩ := hT N hN i Δ V hb
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hΔ0 : 0 < Δ := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨r, hrlo, hrhi⟩ := reboxingAlpha_exists_terminal hq.le hΔ hs0 hst
  refine ⟨r, hrlo, hrhi, ?_⟩
  intro j hj hjr
  have hj0 : (0 : ℝ) ≤ j := by positivity
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have hαlo : q ^ (1 / t) ≤ reboxingAlpha q Δ t j := by
    simpa only [reboxingAlpha_zero] using hm hj0
  have hαhi : reboxingAlpha q Δ t j ≤ q ^ (1 / s) :=
    (hm (by exact_mod_cast hjr)).trans hrlo
  have hdom := reboxing_parameter_domain hq hΔ hs hst ht hj1 hαhi hmesh
  refine ⟨hαlo, hαhi, reboxingAlpha_previous hΔ0,
    hdom.1, hdom.2.1, hdom.2.2.1, hdom.2.2.2, ?_⟩
  intro d hd p hp
  have hN4 : 4 ≤ N := hT4.trans hN
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).trans_le
      (hb.2.2.2.2.1 l)
  have hQ : 0 ≤ (N : ℝ) ^ (1 / 2 - δ) := rpow_nonneg (Nat.cast_nonneg _) _
  have hD := reboxing_support_level_bounds hQ hΔ0 hV hd
  have hprev : 1 < reboxingAlpha q Δ t ((j : ℝ) - 1) := by
    have hh : 1 < reboxingAlpha q Δ t 0 := by
      rw [reboxingAlpha_zero]
      exact one_lt_rpow hq (by positivity)
    exact hh.trans_le (hm (by linarith))
  have hp' := mem_primeWindow.mp hp
  have hbnd := reboxing_parameter_bounds hq hΔ hD.1 hD.2 hprev hp'.2.2.1 hp'.2.2.2
  have hu1 := hdom.1.trans hbnd.1
  have hu10 := hbnd.2.trans hdom.2.2.2
  refine ⟨hbnd.1, hbnd.2, hu1, hu10, ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
  have hD0 : 0 < (N : ℝ) ^ (1 / 2 - δ) / d := hq0.trans_le hD.1
  have hid := reboxing_atom_cutoff hD0 hp1 (by linarith : 0 <
    log ((N : ℝ) ^ (1 / 2 - δ) / d) / log p - 1)
  simpa only [wuLocalCutoff, Nat.cast_mul, div_div] using hid

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingParameterWidth

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxing_parameter_width {q Δ t j : ℝ} {i : ℕ}
    (hq : 1 < q) (hΔ : 1 < Δ) (ht : 0 < t) (ht10 : t ≤ 10) (hj : 1 ≤ j) :
    0 ≤ reboxingS2 q Δ t i j - reboxingS1 q Δ t j ∧
      reboxingS2 q Δ t i j - reboxingS1 q Δ t j ≤
        (100 + 10 * (i : ℝ)) * log Δ / log q := by
  have hq0 : 0 < q := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hL : 0 < log q := log_pos hq
  have hE : 0 < log Δ := log_pos hΔ
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have ha0 : 1 < reboxingAlpha q Δ t 0 := by
    rw [reboxingAlpha_zero]
    exact one_lt_rpow hq (by positivity)
  have hB1 : 1 < reboxingAlpha q Δ t (j - 1) := ha0.trans_le (hm (by linarith))
  have hC1 : 1 < reboxingAlpha q Δ t j := ha0.trans_le (hm (by linarith))
  have hB : 0 < log (reboxingAlpha q Δ t (j - 1)) := log_pos hB1
  have hC : 0 < log (reboxingAlpha q Δ t j) := log_pos hC1
  have hBC : log (reboxingAlpha q Δ t j) =
      log (reboxingAlpha q Δ t (j - 1)) + log Δ := by
    rw [reboxingAlpha_log hq0 hΔ0, reboxingAlpha_log hq0 hΔ0]
    ring
  have hBlow : log q / 10 ≤ log (reboxingAlpha q Δ t (j - 1)) := by
    rw [reboxingAlpha_log hq0 hΔ0]
    have hh := div_le_div_of_nonneg_left hL.le ht ht10
    nlinarith
  have hClow : log q / 10 ≤ log (reboxingAlpha q Δ t j) := by linarith
  have hquot : log q / log (reboxingAlpha q Δ t j) ≤ 10 :=
    (div_le_iff₀ hC).2 (by linarith)
  have hEquot : log Δ / log (reboxingAlpha q Δ t (j - 1)) ≤ 10 * log Δ / log q := by
    calc
      _ ≤ log Δ / (log q / 10) :=
        div_le_div_of_nonneg_left hE.le (by positivity) hBlow
      _ = _ := by ring
  have he : reboxingS2 q Δ t i j - reboxingS1 q Δ t j =
      (log q / log (reboxingAlpha q Δ t j) + (i : ℝ)) *
        (log Δ / log (reboxingAlpha q Δ t (j - 1))) := by
    rw [reboxingS1_formula hq0 hΔ0 hC1, reboxingS2_formula hq0 hΔ0 hB1]
    field_simp
    rw [hBC]
    ring
  rw [he]
  constructor
  · positivity
  · calc
      _ ≤ (10 + (i : ℝ)) * (10 * log Δ / log q) := by
        apply mul_le_mul (by linarith : log q / log (reboxingAlpha q Δ t j) +
          (i : ℝ) ≤ 10 + (i : ℝ)) hEquot
        · positivity
        · positivity
      _ = _ := by ring

theorem reboxing_source_parameter_width {i k N : ℕ} {δ Δ t j : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hL : 1 ≤ log (N : ℝ)) (hb : wuSourceBox k δ N i Δ V)
    (ht : 0 < t) (ht10 : t ≤ 10) (hj : 1 ≤ j) :
    let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
    0 ≤ reboxingS2 q Δ t i j - reboxingS1 q Δ t j ∧
      reboxingS2 q Δ t i j - reboxingS1 q Δ t j ≤
        ((200 + 20 * (k : ℝ)) / δ ^ (k + 1)) / log (N : ℝ) ^ (5 : ℕ) := by
  dsimp only
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  have hL0 : 0 < log (N : ℝ) := by linarith
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hL0 (-4 : ℝ)
    linarith [hb.2.1]
  have hΔlog : log Δ ≤ 2 / log (N : ℝ) ^ (4 : ℕ) := by
    have hh := log_le_sub_one_of_pos (by linarith : 0 < Δ)
    have hp : log (N : ℝ) ^ (-4 : ℝ) = 1 / log (N : ℝ) ^ (4 : ℕ) := by
      rw [rpow_neg hL0.le]
      norm_num
    have hhi := hb.2.2.1
    rw [hp, mul_one_div] at hhi
    linarith
  have ha : 0 < δ ^ (k + 1) := pow_pos hδ _
  have hqlo := reboxing_box_level_ge_lower hN hδ hδhi hb
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hq : 1 < q := (one_lt_rpow hN1 ha).trans_le hqlo
  have hlogq : δ ^ (k + 1) * log (N : ℝ) ≤ log q := by
    have hh := log_le_log (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _) hqlo
    simpa only [log_rpow (by linarith : (0 : ℝ) < N)] using hh
  have hw := reboxing_parameter_width (i := i) hq hΔ ht ht10 hj
  refine ⟨hw.1, hw.2.trans ?_⟩
  have hik : (i : ℝ) ≤ k := by exact_mod_cast hb.1
  calc
    _ ≤ ((100 + 10 * (k : ℝ)) * (2 / log (N : ℝ) ^ (4 : ℕ))) /
        (δ ^ (k + 1) * log (N : ℝ)) := by
      apply div_le_div₀
      · positivity
      · apply mul_le_mul (by linarith : 100 + 10 * (i : ℝ) ≤ 100 + 10 * (k : ℝ))
          hΔlog (log_pos hΔ).le (by positivity)
      · positivity
      · exact hlogq
    _ = _ := by
      rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ]
      field_simp
      ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2Atom

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

theorem reboxing_replacement_window_bounds {D p a b : ℝ}
    (hD : 0 < D) (hp : 1 < p) (ha : 1 ≤ a)
    (hau : a ≤ log D / log p - 1) (hub : log D / log p - 1 ≤ b) :
    p ≤ (D / p) ^ (1 / a) ∧
      log (((D / p) ^ (1 / a)) / p) ≤ (b - a) * log p := by
  have hp0 : 0 < p := by linarith
  have hLp : 0 < log p := log_pos hp
  have ha0 : 0 < a := by linarith
  have hZ0 : 0 < (D / p) ^ (1 / a) := rpow_pos_of_pos (div_pos hD hp0) _
  have he : log ((D / p) ^ (1 / a)) =
      ((log D / log p - 1) / a) * log p := by
    rw [log_rpow (div_pos hD hp0), log_div hD.ne' hp0.ne']
    field_simp
  have hratio : 1 ≤ (log D / log p - 1) / a := (one_le_div ha0).2 hau
  have hloglo : log p ≤ log ((D / p) ^ (1 / a)) := by rw [he]; nlinarith
  have hle : p ≤ (D / p) ^ (1 / a) := (log_le_log_iff hp0 hZ0).1 hloglo
  refine ⟨hle, ?_⟩
  rw [log_div hZ0.ne' hp0.ne', he]
  have hdiv := div_le_self (sub_nonneg.mpr hau) ha
  have hid : (log D / log p - 1) / a - 1 = ((log D / log p - 1) - a) / a := by
    field_simp
  have hquot : (log D / log p - 1) / a - 1 ≤ b - a := by
    rw [hid]
    linarith
  nlinarith

theorem reboxing_source_difference_le_prime_mass {N m : ℕ} {z w : ℝ}
    (hN : 4 ≤ N) (he : Even N) (hm : 0 < m) (hzw : z ≤ w) :
    0 ≤ (sourceSieveCount N m (m * N) z : ℝ) -
        (sourceSieveCount N m (m * N) w : ℝ) ∧
      (sourceSieveCount N m (m * N) z : ℝ) -
        (sourceSieveCount N m (m * N) w : ℝ) ≤
      ((N : ℝ) / m) * ∑ q ∈ primeWindow N z w, (1 : ℝ) / q := by
  have hid := source_buchstab_selected_modulus N m hzw
  have hdiff :
      (sourceSieveCount N m (m * N) z : ℝ) -
        (sourceSieveCount N m (m * N) w : ℝ) =
        ∑ q ∈ primeWindow (m * N) z w,
          (sourceSieveCount N (m * q) ((m * q) * N) (q : ℝ) : ℝ) := by linarith
  rw [hdiff]
  refine ⟨sum_nonneg (fun q _ => by simp only [sourceSieveCount, Int.cast_natCast]; positivity), ?_⟩
  have hsub : primeWindow (m * N) z w ⊆ primeWindow N z w := by
    intro q hq
    obtain ⟨hp, hc, hlo, hhi⟩ := mem_primeWindow.mp hq
    exact mem_primeWindow.mpr ⟨hp, (Nat.coprime_mul_iff_right.mp hc).2, hlo, hhi⟩
  calc
    _ ≤ ∑ q ∈ primeWindow (m * N) z w, (N : ℝ) / ((m : ℝ) * q) := by
      apply sum_le_sum
      intro q hq
      simpa only [Nat.cast_mul] using reboxing_source_count_le_divisor ((m * q) * N) (q : ℝ)
        hN he (Nat.mul_pos hm (mem_primeWindow.mp hq).1.pos)
    _ ≤ ∑ q ∈ primeWindow N z w, (N : ℝ) / ((m : ℝ) * q) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      ring

theorem reboxingR2_atom_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ B : ℝ, 0 < B ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r ≤
          ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t ((j : ℝ) - 1))
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j),
      let a := reboxingS1 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j
      0 ≤ (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) a) : ℝ) ∧
        (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) a) : ℝ) ≤
        ((N : ℝ) / ((d : ℝ) * p)) * (B / log (N : ℝ) ^ (5 : ℕ)) := by
  let α := δ ^ (k + 2)
  let K := (200 + 20 * (k : ℝ)) / δ ^ (k + 1)
  have hα : 0 < α := pow_pos hδ _
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hlogt.eventually (eventually_ge_atTop 1))
  refine ⟨2 * K / α + 2, by positivity, max 4 (max T1 (max T2 T3)), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht r hr j hj hjr d hd p hp
  dsimp only
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hL1 := hT3 N hN3
  have hL : 0 < log (N : ℝ) := by linarith
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let D := Q / d
  let a := reboxingS1 q Δ t j
  let b := reboxingS2 q Δ t i j
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N hN2 i Δ V hb
  have hq0 : 0 < q := by dsimp [q, Q]; linarith
  have hΔ0 : 0 < Δ := by linarith
  have hQ0 : 0 < Q := rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hD := reboxing_support_level_bounds hQ0.le hΔ0 hV hd
  have hD0 : 0 < D := hq0.trans_le hD.1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have hαhi : reboxingAlpha q Δ t j ≤ q ^ (1 / s) :=
    (hm (by exact_mod_cast hjr)).trans hr
  have hdom := reboxing_parameter_domain hq hΔ hs hst ht hj1 hαhi hmesh
  have hprev0 : q ^ (1 / t) ≤ reboxingAlpha q Δ t ((j : ℝ) - 1) := by
    simpa only [reboxingAlpha_zero] using hm (show (0 : ℝ) ≤ j - 1 by linarith)
  have ht0 : 0 < t := by linarith
  have hprev1 : 1 < reboxingAlpha q Δ t ((j : ℝ) - 1) :=
    (one_lt_rpow hq (by positivity : 0 < 1 / t)).trans_le hprev0
  have hp' := mem_primeWindow.mp hp
  have hpar := reboxing_parameter_bounds hq hΔ hD.1 hD.2 hprev1 hp'.2.2.1 hp'.2.2.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
  have hwindow := reboxing_replacement_window_bounds hD0 hp1 hdom.1 hpar.1 hpar.2
  have hwidth := reboxing_source_parameter_width (show 2 ≤ N by omega) hδ hδhi hL1 hb
    (show 0 < t by linarith) ht hj1
  have hheight : (N : ℝ) ^ α ≤ p :=
    (reboxing_endpoint_lower (show 2 ≤ N by omega) hδ hδhi hb
      (show 0 < t by linarith) ht hprev0).trans hp'.2.2.1
  have hpN : (p : ℝ) ≤ N := by
    have hDcut := reboxing_support_cutoff_bounds hQ0.le hΔ0 hV (show 0 < s by linarith) hd
    have hQN : Q ≤ N := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
        (show 1 / 2 - δ ≤ 1 by linarith)
    have hd0 := (reboxing_support_product_bounds hΔ0 (fun l => (hV l).le) hd).1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hDN : D ≤ N := by
      calc
        _ ≤ Q := div_le_self hQ0.le hd1
        _ ≤ N := hQN
    have hD1 : 1 ≤ D := hq.le.trans hD.1
    calc
      _ ≤ reboxingAlpha q Δ t j := hp'.2.2.2.le
      _ ≤ q ^ (1 / s) := hαhi
      _ ≤ D ^ (1 / s) := hDcut.1
      _ ≤ D ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hD1 ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ s)).trans_eq (by norm_num))
      _ = D := rpow_one D
      _ ≤ N := hDN
  have hlogp : log (p : ℝ) ≤ log (N : ℝ) :=
    log_le_log (by linarith : (0 : ℝ) < p) hpN
  have hlogwidth : log (((D / p) ^ (1 / a)) / p) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    calc
      _ ≤ (b - a) * log (p : ℝ) := hwindow.2
      _ ≤ (K / log (N : ℝ) ^ (5 : ℕ)) * log (N : ℝ) :=
        mul_le_mul hwidth.2 hlogp (log_pos hp1).le (by positivity)
      _ = _ := by field_simp
  have hmass := hT1 N hN1 (p : ℝ) ((D / p) ^ (1 / a)) hheight hwindow.1 hlogwidth
  have hcut : wuLocalCutoff N δ (d * p) a = (D / p) ^ (1 / a) := by
    simp only [wuLocalCutoff, Nat.cast_mul, div_div, D, Q]
  have hd0 := (reboxing_support_product_bounds hΔ0 (fun l => (hV l).le) hd).1
  have hf := reboxing_source_difference_le_prime_mass hN4 he (Nat.mul_pos hd0 hp'.1.pos) hwindow.1
  rw [hcut]
  refine ⟨hf.1, hf.2.trans ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (N : ℝ) / (d * p : ℕ) by positivity)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingGeometricBoundary

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem reboxing_terminal_boundary_geometry {i k N r : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hL : 1 ≤ log (N : ℝ)) (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hrlo : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s))
    (hrhi : ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s) <
      reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (r + 1)) :
    let Y := reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r
    (N : ℝ) ^ (δ ^ (k + 1) / 10) ≤ Y ∧
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
        Y ≤ wuLocalCutoff N δ d s ∧
          log (wuLocalCutoff N δ d s / Y) ≤
            (2 + (k : ℝ)) / log (N : ℝ) ^ (4 : ℕ) := by
  dsimp only
  let q := (N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)
  let Y := reboxingAlpha q Δ t r
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hL0 : 0 < log (N : ℝ) := by linarith
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hL0 (-4 : ℝ)
    linarith [hb.2.1]
  have hΔ0 : 0 < Δ := by linarith
  have hΔlog : log Δ ≤ 2 / log (N : ℝ) ^ (4 : ℕ) := by
    have hh := log_le_sub_one_of_pos hΔ0
    have hp : log (N : ℝ) ^ (-4 : ℝ) = 1 / log (N : ℝ) ^ (4 : ℕ) := by
      rw [rpow_neg hL0.le]
      norm_num
    have hhi := hb.2.2.1
    rw [hp, mul_one_div] at hhi
    linarith
  have ha : 0 < δ ^ (k + 1) := pow_pos hδ _
  have hqlo := reboxing_box_level_ge_lower hN hδ hδhi hb
  have hq : 1 < q := (one_lt_rpow hN1 ha).trans_le hqlo
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hY0 : 0 < Y := reboxingAlpha_pos hq0 hΔ0
  have hYlo : q ^ (1 / t) ≤ Y := by
    have hh := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
      (show (0 : ℝ) ≤ r by positivity)
    simpa only [reboxingAlpha_zero] using hh
  constructor
  · calc
      _ = ((N : ℝ) ^ (δ ^ (k + 1))) ^ (1 / 10 : ℝ) := by
        rw [← rpow_mul hN0.le]
        congr 1
        ring
      _ ≤ q ^ (1 / 10 : ℝ) := rpow_le_rpow (rpow_nonneg hN0.le _) hqlo (by norm_num)
      _ ≤ q ^ (1 / t) :=
        rpow_le_rpow_of_exponent_le hq.le (one_div_le_one_div_of_le ht0 ht)
      _ ≤ Y := hYlo
  · intro d hd
    have hV : ∀ l, 0 < V l := fun l =>
      (rpow_pos_of_pos hN0 _).trans_le (hb.2.2.2.2.1 l)
    have hcuts := reboxing_support_cutoff_bounds
      (rpow_nonneg hN0.le (1 / 2 - δ)) hΔ0 hV hs0 hd
    have hlow : Y ≤ wuLocalCutoff N δ d s := hrlo.trans hcuts.1
    refine ⟨hlow, ?_⟩
    have hterm : q ^ (1 / s) ≤ Y * Δ := by
      have hh := hrhi.le
      rw [reboxingAlpha_step hΔ0] at hh
      exact hh
    have hhigh : wuLocalCutoff N δ d s ≤ Y * Δ ^ (1 + (i : ℝ) / s) := by
      calc
        _ ≤ q ^ (1 / s) * Δ ^ ((i : ℝ) / s) := hcuts.2
        _ ≤ (Y * Δ) * Δ ^ ((i : ℝ) / s) :=
          mul_le_mul_of_nonneg_right hterm (rpow_nonneg hΔ0.le _)
        _ = _ := by rw [rpow_add hΔ0, rpow_one]; ring
    have hratio : wuLocalCutoff N δ d s / Y ≤ Δ ^ (1 + (i : ℝ) / s) :=
      (div_le_iff₀ hY0).2 (by simpa only [mul_comm] using hhigh)
    have hZ0 : 0 < wuLocalCutoff N δ d s := hY0.trans_le hlow
    have hlog := log_le_log (div_pos hZ0 hY0) hratio
    rw [log_rpow hΔ0] at hlog
    have hik : (i : ℝ) ≤ k := by exact_mod_cast hb.1
    have his : (i : ℝ) / s ≤ (k : ℝ) / 2 := by
      calc
        _ ≤ (i : ℝ) / 2 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hs
        _ ≤ _ := div_le_div_of_nonneg_right hik (by norm_num)
    calc
      _ ≤ (1 + (i : ℝ) / s) * log Δ := hlog
      _ ≤ (1 + (k : ℝ) / 2) * (2 / log (N : ℝ) ^ (4 : ℕ)) := by
        apply mul_le_mul (by linarith) hΔlog (log_pos hΔ).le (by positivity)
      _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2ReverseAtom

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

theorem reboxing_reverse_replacement_window_bounds {D p a b : ℝ}
    (hD : 0 < D) (hp : 1 < p) (ha : 1 ≤ a)
    (hau : a ≤ log D / log p - 1) (hub : log D / log p - 1 ≤ b)
    (hb : b ≤ 10) :
    (D / p) ^ (1 / b) ≤ p ∧
      p ^ (1 / 10 : ℝ) ≤ (D / p) ^ (1 / b) ∧
      log (p / ((D / p) ^ (1 / b))) ≤ (b - a) * log p := by
  have hp0 : 0 < p := by linarith
  have hLp : 0 < log p := log_pos hp
  have hb1 : 1 ≤ b := ha.trans (hau.trans hub)
  have hb0 : 0 < b := by linarith
  have hZ0 : 0 < (D / p) ^ (1 / b) := rpow_pos_of_pos (div_pos hD hp0) _
  have he : log ((D / p) ^ (1 / b)) =
      ((log D / log p - 1) / b) * log p := by
    rw [log_rpow (div_pos hD hp0), log_div hD.ne' hp0.ne']
    field_simp
  have hratio : (log D / log p - 1) / b ≤ 1 := (div_le_one hb0).2 hub
  have hratiolo : (1 / 10 : ℝ) ≤ (log D / log p - 1) / b := by
    apply (le_div_iff₀ hb0).2
    linarith
  have hle : (D / p) ^ (1 / b) ≤ p := by
    apply (log_le_log_iff hZ0 hp0).1
    rw [he]
    nlinarith
  have hlo : p ^ (1 / 10 : ℝ) ≤ (D / p) ^ (1 / b) := by
    apply (log_le_log_iff (rpow_pos_of_pos hp0 _) hZ0).1
    rw [log_rpow hp0, he]
    nlinarith
  refine ⟨hle, hlo, ?_⟩
  rw [log_div hp0.ne' hZ0.ne', he]
  have hdiv := div_le_self (sub_nonneg.mpr hub) hb1
  have hid : 1 - (log D / log p - 1) / b =
      (b - (log D / log p - 1)) / b := by field_simp
  have hquot : 1 - (log D / log p - 1) / b ≤ b - a := by
    rw [hid]
    linarith
  nlinarith

theorem reboxingR2Reverse_atom_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ B : ℝ, 0 < B ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
          ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s)) →
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t ((j : ℝ) - 1))
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j),
      let b := reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i j
      0 ≤ (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) b) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ) ∧
        (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) b) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ) ≤
        ((N : ℝ) / ((d : ℝ) * p)) * (B / log (N : ℝ) ^ (5 : ℕ)) := by
  let α := δ ^ (k + 2) / 10
  let K := (200 + 20 * (k : ℝ)) / δ ^ (k + 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hlogt.eventually (eventually_ge_atTop 1))
  refine ⟨2 * K / α + 2, by positivity, max 4 (max T1 (max T2 T3)), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht r hr j hj hjr d hd p hp
  dsimp only
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hL1 := hT3 N hN3
  have hL : 0 < log (N : ℝ) := by linarith
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let D := Q / d
  let a := reboxingS1 q Δ t j
  let b := reboxingS2 q Δ t i j
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N hN2 i Δ V hb
  have hq0 : 0 < q := by dsimp [q, Q]; linarith
  have hΔ0 : 0 < Δ := by linarith
  have hQ0 : 0 < Q := rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hD := reboxing_support_level_bounds hQ0.le hΔ0 hV hd
  have hD0 : 0 < D := hq0.trans_le hD.1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have hαhi : reboxingAlpha q Δ t j ≤ q ^ (1 / s) :=
    (hm (by exact_mod_cast hjr)).trans hr
  have hdom := reboxing_parameter_domain hq hΔ hs hst ht hj1 hαhi hmesh
  have hprev0 : q ^ (1 / t) ≤ reboxingAlpha q Δ t ((j : ℝ) - 1) := by
    simpa only [reboxingAlpha_zero] using hm (show (0 : ℝ) ≤ j - 1 by linarith)
  have ht0 : 0 < t := by linarith
  have hprev1 : 1 < reboxingAlpha q Δ t ((j : ℝ) - 1) :=
    (one_lt_rpow hq (by positivity : 0 < 1 / t)).trans_le hprev0
  have hp' := mem_primeWindow.mp hp
  have hpar := reboxing_parameter_bounds hq hΔ hD.1 hD.2 hprev1 hp'.2.2.1 hp'.2.2.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
  have hwindow := reboxing_reverse_replacement_window_bounds hD0 hp1 hdom.1
    hpar.1 hpar.2 hdom.2.2.2
  have hwidth := reboxing_source_parameter_width (show 2 ≤ N by omega) hδ hδhi hL1 hb
    ht0 ht hj1
  have hheightp : (N : ℝ) ^ (δ ^ (k + 2)) ≤ p :=
    (reboxing_endpoint_lower (show 2 ≤ N by omega) hδ hδhi hb
      ht0 ht hprev0).trans hp'.2.2.1
  have hheight : (N : ℝ) ^ α ≤ (D / p) ^ (1 / b) := by
    calc
      _ = ((N : ℝ) ^ (δ ^ (k + 2))) ^ (1 / 10 : ℝ) := by
        rw [← rpow_mul (by linarith : (0 : ℝ) ≤ N)]
        congr 1
        dsimp [α]
        ring
      _ ≤ (p : ℝ) ^ (1 / 10 : ℝ) :=
        rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hheightp (by norm_num)
      _ ≤ _ := hwindow.2.1
  have hpN : (p : ℝ) ≤ N := by
    have hDcut := reboxing_support_cutoff_bounds hQ0.le hΔ0 hV (show 0 < s by linarith) hd
    have hQN : Q ≤ N := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
        (show 1 / 2 - δ ≤ 1 by linarith)
    have hd0 := (reboxing_support_product_bounds hΔ0 (fun l => (hV l).le) hd).1
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    have hDN : D ≤ N := (div_le_self hQ0.le hd1).trans hQN
    have hD1 : 1 ≤ D := hq.le.trans hD.1
    calc
      _ ≤ reboxingAlpha q Δ t j := hp'.2.2.2.le
      _ ≤ q ^ (1 / s) := hαhi
      _ ≤ D ^ (1 / s) := hDcut.1
      _ ≤ D ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le hD1
          ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ s)).trans_eq (by norm_num))
      _ = D := rpow_one D
      _ ≤ N := hDN
  have hlogp : log (p : ℝ) ≤ log (N : ℝ) :=
    log_le_log (by linarith : (0 : ℝ) < p) hpN
  have hlogwidth : log (p / ((D / p) ^ (1 / b))) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    calc
      _ ≤ (b - a) * log (p : ℝ) := hwindow.2.2
      _ ≤ (K / log (N : ℝ) ^ (5 : ℕ)) * log (N : ℝ) :=
        mul_le_mul hwidth.2 hlogp (log_pos hp1).le (by positivity)
      _ = _ := by field_simp
  have hmass := hT1 N hN1 ((D / p) ^ (1 / b)) (p : ℝ) hheight hwindow.1 hlogwidth
  have hcut : wuLocalCutoff N δ (d * p) b = (D / p) ^ (1 / b) := by
    simp only [wuLocalCutoff, Nat.cast_mul, div_div, D, Q]
  have hd0 := (reboxing_support_product_bounds hΔ0 (fun l => (hV l).le) hd).1
  have hf := reboxing_source_difference_le_prime_mass hN4 he
    (Nat.mul_pos hd0 hp'.1.pos) hwindow.1
  rw [hcut]
  refine ⟨hf.1, hf.2.trans ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (N : ℝ) / (d * p : ℕ) by positivity)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

theorem reboxing_prime_mass_le_harmonic (N : ℕ) {Y Z : ℝ} (hZ : Z ≤ N) :
    (∑ p ∈ primeWindow N Y Z, (1 : ℝ) / p) ≤ 1 + log (N : ℝ) := by
  have hsub : primeWindow N Y Z ⊆ Icc 1 N := by
    intro p hp
    have hh := mem_primeWindow.mp hp
    exact mem_Icc.mpr ⟨hh.1.pos, by exact_mod_cast hh.2.2.2.le.trans hZ⟩
  calc
    _ ≤ ∑ p ∈ Icc 1 N, (1 : ℝ) / p :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    _ = harmonic N := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ _ := harmonic_le_one_add_log N

noncomputable def reboxingR2 {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (t : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      ((sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ) -
        (sourceSieveCount N (d * p) ((d * p) * N)
          (wuLocalCutoff N δ (d * p)
            (reboxingS1 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1))) : ℝ))

theorem reboxingR2_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s) →
      0 ≤ reboxingR2 N δ Δ V t r ∧ reboxingR2 N δ Δ V t r ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨B, hB, T1, hT1⟩ := reboxingR2_atom_bound k hδ hδhi
  have hU := liuUniversalProduct_pos
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop,
      B / (liuUniversalProduct * ε) ≤ log (N : ℝ) ^ (2 : ℕ) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlogt).eventually (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop (4 : ℕ), hbudget,
    hlogt.eventually (eventually_ge_atTop 1)] with N hN1 hN4 hbud hL1
  intro he i Δ V hb s t hs hst ht r hr
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ l, V l)
  let L := log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hL (-4 : ℝ)
    dsimp [L] at hh
    linarith [hb.2.1]
  have hq : 1 < q := (one_lt_rpow hNreal (pow_pos hδ _)).trans_le
    (reboxing_box_level_ge_lower (by omega) hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hQ : 1 < Q := one_lt_rpow hNreal (by linarith)
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hw1 : 1 < (N : ℝ) ^ (δ ^ (k + 1)) := one_lt_rpow hNreal (pow_pos hδ _)
  have hsupport := fun d hd => boxSquaredPrefixes_support hw1 hQ hQN hb.2.2.2.2.1
    hb.2.2.2.2.2 (Δ := Δ) (d := d) hd
  have hatom := hT1 N hN1 he i Δ V hb s t hs hst ht r hr
  have hnon : 0 ≤ reboxingR2 N δ Δ V t r := by
    unfold reboxingR2
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro d hd
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro p hp
    have hjr := mem_range.mp hj
    have hh := hatom (j + 1) (by omega) (by omega) d hd p
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
    exact (hh hp).1
  have haggregate : reboxingR2 N δ Δ V t r ≤
      (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p := by
    calc
      _ ≤ ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1)),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) := by
        unfold reboxingR2
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro p hp
        have hjr := mem_range.mp hj
        have hh := hatom (j + 1) (by omega) (by omega) d hd p
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
        exact (hh hp).2
      _ = ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) :=
        (reboxingAlpha_convolution_sum_partition hq0 hΔ N r W _).symm
      _ = _ := by
        unfold boxConvolutionReciprocalMass
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro p _
        ring
  have hprod1 : 1 ≤ ∏ l, V l :=
    one_le_prod₀ (fun l _ => hw1.le.trans (hb.2.2.2.2.1 l))
  have hqN : q ≤ N := (div_le_self (by linarith : 0 ≤ Q) hprod1).trans hQN
  have hZ : reboxingAlpha q Δ t r ≤ N := by
    calc
      _ ≤ q ^ (1 / s) := hr
      _ ≤ q ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hq.le
        ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ s)).trans_eq (by norm_num))
      _ = q := rpow_one q
      _ ≤ N := hqN
  have hprime :
      (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p) ≤
        2 * L := (reboxing_prime_mass_le_harmonic N hZ).trans (by dsimp [L]; linarith)
  have hmass : 0 ≤ boxConvolutionReciprocalMass W := by
    unfold boxConvolutionReciprocalMass
    exact sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hTheta := boxTheta_lower_of_support W hN4 (fun d hd => (hsupport d hd).1)
    (fun d hd => (hsupport d hd).2)
  have hθ : 0 ≤ boxTheta N Q W := (by positivity :
    0 ≤ 2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
      boxConvolutionReciprocalMass W).trans hTheta
  have hpay : B / liuUniversalProduct / L ^ (2 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ (mul_pos hU hε)).1 hbud
    apply (div_le_iff₀ hU).2
    dsimp [L]
    nlinarith
  refine ⟨hnon, ?_⟩
  calc
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p :=
      haggregate
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W * (2 * L) :=
      mul_le_mul_of_nonneg_left hprime (by positivity)
    _ = (B / liuUniversalProduct / L ^ (2 : ℕ)) *
        (2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
          boxConvolutionReciprocalMass W) := by dsimp [L]; field_simp
    _ ≤ (B / liuUniversalProduct / L ^ (2 : ℕ)) * boxTheta N Q W :=
      mul_le_mul_of_nonneg_left hTheta (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hpay hθ

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR2Reverse

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable def reboxingR2Reverse {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (t : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      ((sourceSieveCount N (d * p) ((d * p) * N)
          (wuLocalCutoff N δ (d * p)
            (reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i (j + 1))) : ℝ) -
        (sourceSieveCount N (d * p) ((d * p) * N) (p : ℝ) : ℝ))

theorem reboxingR2Reverse_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s) →
      0 ≤ reboxingR2Reverse N δ Δ V t r ∧ reboxingR2Reverse N δ Δ V t r ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨B, hB, T1, hT1⟩ := reboxingR2Reverse_atom_bound k hδ hδhi
  have hU := liuUniversalProduct_pos
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop,
      B / (liuUniversalProduct * ε) ≤ log (N : ℝ) ^ (2 : ℕ) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlogt).eventually (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop (4 : ℕ), hbudget,
    hlogt.eventually (eventually_ge_atTop 1)] with N hN1 hN4 hbud hL1
  intro he i Δ V hb s t hs hst ht r hr
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ l, V l)
  let L := log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hL (-4 : ℝ)
    dsimp [L] at hh
    linarith [hb.2.1]
  have hq : 1 < q := (one_lt_rpow hNreal (pow_pos hδ _)).trans_le
    (reboxing_box_level_ge_lower (by omega) hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hQ : 1 < Q := one_lt_rpow hNreal (by linarith)
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hw1 : 1 < (N : ℝ) ^ (δ ^ (k + 1)) := one_lt_rpow hNreal (pow_pos hδ _)
  have hsupport := fun d hd => boxSquaredPrefixes_support hw1 hQ hQN hb.2.2.2.2.1
    hb.2.2.2.2.2 (Δ := Δ) (d := d) hd
  have hatom := hT1 N hN1 he i Δ V hb s t hs hst ht r hr
  have hnon : 0 ≤ reboxingR2Reverse N δ Δ V t r := by
    unfold reboxingR2Reverse
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro d hd
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro p hp
    have hjr := mem_range.mp hj
    have hh := hatom (j + 1) (by omega) (by omega) d hd p
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
    exact (hh hp).1
  have haggregate : reboxingR2Reverse N δ Δ V t r ≤
      (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p := by
    calc
      _ ≤ ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1)),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) := by
        unfold reboxingR2Reverse
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro p hp
        have hjr := mem_range.mp hj
        have hh := hatom (j + 1) (by omega) (by omega) d hd p
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
        exact (hh hp).2
      _ = ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) :=
        (reboxingAlpha_convolution_sum_partition hq0 hΔ N r W _).symm
      _ = _ := by
        unfold boxConvolutionReciprocalMass
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro p _
        ring
  have hprod1 : 1 ≤ ∏ l, V l :=
    one_le_prod₀ (fun l _ => hw1.le.trans (hb.2.2.2.2.1 l))
  have hqN : q ≤ N := (div_le_self (by linarith : 0 ≤ Q) hprod1).trans hQN
  have hZ : reboxingAlpha q Δ t r ≤ N := by
    calc
      _ ≤ q ^ (1 / s) := hr
      _ ≤ q ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hq.le
        ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ s)).trans_eq (by norm_num))
      _ = q := rpow_one q
      _ ≤ N := hqN
  have hprime :
      (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p) ≤
        2 * L := (reboxing_prime_mass_le_harmonic N hZ).trans (by dsimp [L]; linarith)
  have hmass : 0 ≤ boxConvolutionReciprocalMass W := by
    unfold boxConvolutionReciprocalMass
    exact sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hTheta := boxTheta_lower_of_support W hN4 (fun d hd => (hsupport d hd).1)
    (fun d hd => (hsupport d hd).2)
  have hθ : 0 ≤ boxTheta N Q W := (by positivity :
    0 ≤ 2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
      boxConvolutionReciprocalMass W).trans hTheta
  have hpay : B / liuUniversalProduct / L ^ (2 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ (mul_pos hU hε)).1 hbud
    apply (div_le_iff₀ hU).2
    dsimp [L]
    nlinarith
  refine ⟨hnon, ?_⟩
  calc
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p :=
      haggregate
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W * (2 * L) :=
      mul_le_mul_of_nonneg_left hprime (by positivity)
    _ = (B / liuUniversalProduct / L ^ (2 : ℕ)) *
        (2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
          boxConvolutionReciprocalMass W) := by dsimp [L]; field_simp
    _ ≤ (B / liuUniversalProduct / L ^ (2 : ℕ)) * boxTheta N Q W :=
      mul_le_mul_of_nonneg_left hTheta (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hpay hθ

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingBoundaryR1

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

noncomputable def reboxingR1 {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (s t : ℝ) (r : ℕ) : ℝ :=
  reboxingBoundaryCount N (convolutionWuWindows N Δ V)
    (fun _ => reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r)
    (fun d => ((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s))

theorem reboxingR1_endpoint_bounds {i k N r : ℕ} {δ Δ s t : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10)
    (hb : wuSourceBox k δ N i Δ V)
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hr : reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r ≤
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) ∧
      ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) <
        reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t (r + 1))
    {d : ℕ} (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    let Y := reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r
    let Z := ((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s)
    (N : ℝ) ^ (δ ^ (k + 2)) ≤ Y ∧ Y ≤ Z ∧
      log (Z / Y) ≤ (2 * ((k : ℝ) + 1)) / log (N : ℝ) ^ (4 : ℕ) := by
  dsimp only
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL : 1 ≤ log (N : ℝ) := by
    apply (le_log_iff_exp_le (by linarith : (0 : ℝ) < N)).2
    have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith [exp_one_lt_three]
  obtain ⟨hheight, hwindow⟩ := reboxing_terminal_boundary_geometry
    (show 2 ≤ N by omega) hδ hδhi hL hb hs hst ht hr.1 hr.2
  have hexp : δ ^ (k + 2) ≤ δ ^ (k + 1) / 10 := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hδhi (pow_nonneg hδ.le (k + 1))]
  refine ⟨(rpow_le_rpow_of_exponent_le hN1.le hexp).trans hheight, (hwindow d hd).1, ?_⟩
  exact (hwindow d hd).2.trans (div_le_div_of_nonneg_right
    (by nlinarith [show (0 : ℝ) ≤ k by positivity])
    (pow_nonneg (log_pos hN1).le 4))

theorem reboxingR1_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ r : ℕ,
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r ≤
          ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) ∧
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) ^ (1 / s) <
          reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t (r + 1)) →
      0 ≤ reboxingR1 N δ Δ V s t r ∧
        reboxingR1 N δ Δ V s t r ≤
          ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T, hT⟩ := reboxing_boundary_relative (pow_pos hδ (k + 2))
    (show 0 < 2 * ((k : ℝ) + 1) by positivity) hε
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (4 : ℕ)] with N hN hN4
  intro he i Δ V hb s t hs hst ht r hr
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hQ1 : 1 < (N : ℝ) ^ (1 / 2 - δ) := one_lt_rpow hN1 (by linarith)
  have hw1 : 1 < (N : ℝ) ^ (δ ^ (k + 1)) := one_lt_rpow hN1 (pow_pos hδ _)
  have hQN : (N : ℝ) ^ (1 / 2 - δ) ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hsupport := fun d hd => boxSquaredPrefixes_support hw1 hQ1 hQN
    hb.2.2.2.2.1 hb.2.2.2.2.2 (Δ := Δ) (d := d) hd
  refine ⟨reboxingBoundaryCount_nonneg _ _ _ _, ?_⟩
  apply hT N hN he i ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V)
    (fun _ => reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ j, V j)) Δ t r)
    (fun d => ((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / s))
    (fun d hd => (hsupport d hd).1) (fun d hd => (hsupport d hd).2)
  intro d hd
  exact reboxingR1_endpoint_bounds (by omega) hδ hδhi hb hs hst ht hr hd

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2Parameter

namespace Wu2008DoubleSieve

open Real

open scoped Classical

noncomputable def omega2ParameterTransform (t x : ℝ) : ℝ :=
  t * (1 - 1 / (x + 1))

theorem omega2ParameterTransform_mono {t a b : ℝ}
    (ht : 0 ≤ t) (ha : 1 ≤ a) (hab : a ≤ b) :
    omega2ParameterTransform t a ≤ omega2ParameterTransform t b := by
  unfold omega2ParameterTransform
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) 1) ht

theorem omega2ParameterTransform_domain {t x : ℝ}
    (ht : 3 ≤ t) (ht5 : t ≤ 5) (hx : 1 ≤ x) :
    1 ≤ omega2ParameterTransform t x ∧ omega2ParameterTransform t x ≤ 10 := by
  have hden : 0 < x + 1 := by linarith
  have hr : 1 / (x + 1) ≤ (1 / 2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr0 : 0 ≤ 1 / (x + 1) := by positivity
  unfold omega2ParameterTransform
  constructor <;> nlinarith

theorem omega2ParameterTransform_width {t a b : ℝ}
    (ht : 0 ≤ t) (ht5 : t ≤ 5) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ omega2ParameterTransform t b - omega2ParameterTransform t a ∧
      omega2ParameterTransform t b - omega2ParameterTransform t a ≤ 5 * (b - a) := by
  have ha0 : 0 < a + 1 := by linarith
  have hb0 : 0 < b + 1 := by linarith
  have hden : 1 ≤ (a + 1) * (b + 1) := by nlinarith
  have he : omega2ParameterTransform t b - omega2ParameterTransform t a =
      t * ((b - a) / ((a + 1) * (b + 1))) := by
    unfold omega2ParameterTransform
    field_simp
    ring
  refine ⟨sub_nonneg.mpr (omega2ParameterTransform_mono ht ha hab), ?_⟩
  rw [he]
  exact (mul_le_mul_of_nonneg_left (div_le_self (sub_nonneg.mpr hab) hden) ht).trans
    (mul_le_mul_of_nonneg_right ht5 (sub_nonneg.mpr hab))

theorem omega2_fixed_cutoff_ratio {D p t : ℝ}
    (hD : 1 < D) (hp : 0 < p) (ht : 0 < t) :
    log (D / p) / log (D ^ (1 / t)) = t * (1 - log p / log D) := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < log D := log_pos hD
  rw [log_rpow hD0, log_div hD0.ne' hp.ne']
  field_simp

theorem omega2_fixed_cutoff_transform {D p t : ℝ}
    (_hD : 1 < D) (_hp : 1 < p) :
    omega2ParameterTransform t (log D / log p - 1) =
      t * (1 - log p / log D) := by
  simp only [omega2ParameterTransform, sub_add_cancel, one_div_div]

theorem omega2_fixed_cutoff_domain {D p s t : ℝ}
    (hD : 1 < D) (hs : 2 ≤ s) (ht : 3 ≤ t)
    (hcondition : 2 ≤ t - t / s)
    (hp : D ^ (1 / t) ≤ p) (hp' : p ≤ D ^ (1 / s)) :
    2 ≤ t * (1 - log p / log D) ∧ t * (1 - log p / log D) ≤ t - 1 := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < log D := log_pos hD
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hp0 : 0 < p := (rpow_pos_of_pos hD0 _).trans_le hp
  have hlo := log_le_log (rpow_pos_of_pos hD0 (1 / t)) hp
  have hhi := log_le_log hp0 hp'
  rw [log_rpow hD0] at hlo hhi
  have hl : 1 / t ≤ log p / log D := (le_div_iff₀ hL).2 (by nlinarith)
  have hh : log p / log D ≤ 1 / s := (div_le_iff₀ hL).2 (by nlinarith)
  have htl : t * (1 / t) = 1 := by field_simp
  have hts : t * (1 / s) = t / s := by ring
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl ht0.le,
    mul_le_mul_of_nonneg_left hh ht0.le]

theorem omega2_fixed_replacement_window_bounds {D p t a b : ℝ}
    (hD : 1 < D) (hp : 1 < p) (ht : 3 ≤ t) (ht5 : t ≤ 5)
    (ha : 1 ≤ a) (hau : a ≤ log D / log p - 1)
    (hub : log D / log p - 1 ≤ b) :
    let w := D ^ (1 / t)
    let v := omega2ParameterTransform t b
    (D / p) ^ (1 / v) ≤ w ∧ w ^ (1 / 10 : ℝ) ≤ (D / p) ^ (1 / v) ∧
      log (w / ((D / p) ^ (1 / v))) ≤ 5 * (b - a) * log w := by
  dsimp only
  let x := log D / log p - 1
  let u := omega2ParameterTransform t x
  let v := omega2ParameterTransform t b
  let w := D ^ (1 / t)
  have hD0 : 0 < D := by linarith
  have hp0 : 0 < p := by linarith
  have ht0 : 0 < t := by linarith
  have hw1 : 1 < w := one_lt_rpow hD (by positivity)
  have hw0 : 0 < w := by linarith
  have hLw : 0 < log w := log_pos hw1
  have hx : 1 ≤ x := ha.trans hau
  have hb : 1 ≤ b := hx.trans hub
  have hu := omega2ParameterTransform_domain ht ht5 hx
  have hv := omega2ParameterTransform_domain ht ht5 hb
  have huv : u ≤ v := omega2ParameterTransform_mono ht0.le hx hub
  have hv0 : 0 < v := by dsimp [v]; linarith [hv.1]
  have hz0 : 0 < (D / p) ^ (1 / v) := rpow_pos_of_pos (div_pos hD0 hp0) _
  have hr : log (D / p) / log w = u := by
    rw [omega2_fixed_cutoff_ratio hD hp0 ht0]
    exact (omega2_fixed_cutoff_transform hD hp).symm
  have he : log ((D / p) ^ (1 / v)) = (u / v) * log w := by
    rw [log_rpow (div_pos hD0 hp0)]
    have hh := (div_eq_iff hLw.ne').1 hr
    rw [hh]
    ring
  have hratio : u / v ≤ 1 := (div_le_one hv0).2 huv
  have hratiolo : (1 / 10 : ℝ) ≤ u / v := (le_div_iff₀ hv0).2 (by
    dsimp [u, v]
    linarith [hu.1, hv.2])
  have hle : (D / p) ^ (1 / v) ≤ w := by
    apply (log_le_log_iff hz0 hw0).1
    rw [he]
    nlinarith
  have hlo : w ^ (1 / 10 : ℝ) ≤ (D / p) ^ (1 / v) := by
    apply (log_le_log_iff (rpow_pos_of_pos hw0 _) hz0).1
    rw [log_rpow hw0, he]
    nlinarith
  refine ⟨hle, hlo, ?_⟩
  have hwidth := (omega2ParameterTransform_width ht0.le ht5 ha (hau.trans hub)).2
  have hua := omega2ParameterTransform_mono ht0.le ha hau
  have hquot : 1 - u / v ≤ 5 * (b - a) := by
    have hid : 1 - u / v = (v - u) / v := by field_simp
    rw [hid]
    have hh := div_le_self (sub_nonneg.mpr huv) hv.1
    dsimp [u, v] at hh ⊢
    linarith
  rw [log_div hw0.ne' hz0.ne', he]
  nlinarith

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2RawCutoffAtom

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

theorem omega2_fixed_cutoff_atom_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) :
    ∃ B : ℝ, 0 < B ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → ∀ r : ℕ,
      reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s) →
      ∀ j : ℕ, 1 ≤ j → j ≤ r →
      ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t ((j : ℝ) - 1))
        (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j),
      let b := omega2ParameterTransform t
        (reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i j)
      0 ≤ (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) b) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) : ℝ) ∧
        (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ (d * p) b) : ℝ) -
          (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) : ℝ) ≤
        ((N : ℝ) / ((d : ℝ) * p)) * (B / log (N : ℝ) ^ (5 : ℕ)) := by
  let α := δ ^ (k + 2) / 10
  let K := 5 * ((200 + 20 * (k : ℝ)) / δ ^ (k + 1))
  have hα : 0 < α := by dsimp [α]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨T1, hT1⟩ := reboxing_short_prime_mass hα hK
  obtain ⟨T2, _, hT2⟩ := reboxing_parameter_mesh_eventually k hδ hδhi
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3, hT3⟩ := eventually_atTop.mp (hlogt.eventually (eventually_ge_atTop 1))
  refine ⟨2 * K / α + 2, by positivity, max 4 (max T1 (max T2 T3)), ?_⟩
  intro N hN he i Δ V hb s t hs hst ht3 ht5 r hr j hj hjr d hd p hp
  dsimp only
  have hN4 : 4 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hL1 := hT3 N hN3
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let q := Q / (∏ l, V l)
  let D := Q / d
  let a := reboxingS1 q Δ t j
  let b := reboxingS2 q Δ t i j
  let v := omega2ParameterTransform t b
  let w := D ^ (1 / t)
  obtain ⟨hΔ, hq, hmesh⟩ := hT2 N hN2 i Δ V hb
  have hq0 : 0 < q := by dsimp [q, Q]; linarith
  have hΔ0 : 0 < Δ := by linarith
  have hQ0 : 0 < Q := rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _
  have hV : ∀ l, 0 < V l := fun l =>
    (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) _).trans_le (hb.2.2.2.2.1 l)
  have hD := reboxing_support_level_bounds hQ0.le hΔ0 hV hd
  have hD1 : 1 < D := hq.trans_le hD.1
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm := (reboxingAlpha_strictMono (t := t) hq0 hΔ).monotone
  have hαhi : reboxingAlpha q Δ t j ≤ q ^ (1 / s) :=
    (hm (by exact_mod_cast hjr)).trans hr
  have hdom := reboxing_parameter_domain hq hΔ hs hst (show t ≤ 10 by linarith)
    hj1 hαhi hmesh
  have hprev0 : q ^ (1 / t) ≤ reboxingAlpha q Δ t ((j : ℝ) - 1) := by
    simpa only [reboxingAlpha_zero] using hm (show (0 : ℝ) ≤ j - 1 by linarith)
  have ht0 : 0 < t := by linarith
  have hprev1 : 1 < reboxingAlpha q Δ t ((j : ℝ) - 1) :=
    (one_lt_rpow hq (by positivity : 0 < 1 / t)).trans_le hprev0
  have hp' := mem_primeWindow.mp hp
  have hpar := reboxing_parameter_bounds hq hΔ hD.1 hD.2 hprev1 hp'.2.2.1 hp'.2.2.2
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
  have hwindow := omega2_fixed_replacement_window_bounds hD1 hp1 ht3 ht5
    hdom.1 hpar.1 hpar.2
  have hwidth := reboxing_source_parameter_width (show 2 ≤ N by omega) hδ hδhi hL1 hb
    ht0 (show t ≤ 10 by linarith) hj1
  have hheightw : (N : ℝ) ^ (δ ^ (k + 2)) ≤ w :=
    (reboxing_endpoint_lower (show 2 ≤ N by omega) hδ hδhi hb
      ht0 (show t ≤ 10 by linarith) (le_refl (q ^ (1 / t)))).trans
      (reboxing_support_cutoff_bounds hQ0.le hΔ0 hV ht0 hd).1
  have hheight : (N : ℝ) ^ α ≤ (D / p) ^ (1 / v) := by
    calc
      _ = ((N : ℝ) ^ (δ ^ (k + 2))) ^ (1 / 10 : ℝ) := by
        rw [← rpow_mul (by linarith : (0 : ℝ) ≤ N)]
        congr 1
        dsimp [α]
        ring
      _ ≤ w ^ (1 / 10 : ℝ) :=
        rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg _) _) hheightw (by norm_num)
      _ ≤ _ := hwindow.2.1
  have hsupport := reboxing_support_product_bounds hΔ0 (fun l => (hV l).le) hd
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hsupport.1
  have hDN : D ≤ N := (div_le_self hQ0.le hd1).trans hQN
  have hwN : w ≤ N := by
    calc
      _ ≤ D ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hD1.le
        ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ t)).trans_eq
          (by norm_num))
      _ = D := rpow_one D
      _ ≤ N := hDN
  have hw1 : 1 < w := one_lt_rpow hD1 (by positivity)
  have hlogw : log w ≤ log (N : ℝ) := log_le_log (by linarith : 0 < w) hwN
  have hlogwidth : log (w / ((D / p) ^ (1 / v))) ≤ K / log (N : ℝ) ^ (4 : ℕ) := by
    calc
      _ ≤ 5 * (b - a) * log w := hwindow.2.2
      _ ≤ (5 * (((200 + 20 * (k : ℝ)) / δ ^ (k + 1)) /
          log (N : ℝ) ^ (5 : ℕ))) * log (N : ℝ) := by
        apply mul_le_mul _ hlogw (log_pos hw1).le (by positivity)
        nlinarith [hwidth.2]
      _ = _ := by dsimp [K]; field_simp
  have hmass := hT1 N hN1 ((D / p) ^ (1 / v)) w hheight hwindow.1 hlogwidth
  have hcut : wuLocalCutoff N δ (d * p) v = (D / p) ^ (1 / v) := by
    simp only [wuLocalCutoff, Nat.cast_mul, div_div, D, Q]
  have hf := reboxing_source_difference_le_prime_mass hN4 he
    (Nat.mul_pos hsupport.1 hp'.1.pos) hwindow.1
  rw [hcut]
  refine ⟨hf.1, hf.2.trans ?_⟩
  simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (N : ℝ) / (d * p : ℕ) by positivity)

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega2RawCutoff

namespace Wu2008DoubleSieve

open Finset Filter Real

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable def omega2CutoffError {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (t : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ p ∈ primeWindow N
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t j)
      (reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t (j + 1)),
      ((sourceSieveCount N (d * p) ((d * p) * N)
          (wuLocalCutoff N δ (d * p) (omega2ParameterTransform t
            (reboxingS2 ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t i (j + 1)))) : ℝ) -
        (sourceSieveCount N (d * p) ((d * p) * N) (wuLocalCutoff N δ d t) : ℝ))

theorem omega2CutoffError_relative (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 10) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → ∀ r : ℕ,
      reboxingAlpha ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) Δ t r ≤
        ((N : ℝ) ^ (1 / 2 - δ) / (∏ l, V l)) ^ (1 / s) →
      0 ≤ omega2CutoffError N δ Δ V t r ∧ omega2CutoffError N δ Δ V t r ≤
        ε * boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨B, hB, T1, hT1⟩ := omega2_fixed_cutoff_atom_bound k hδ hδhi
  have hU := liuUniversalProduct_pos
  have hlogt : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbudget : ∀ᶠ N : ℕ in atTop,
      B / (liuUniversalProduct * ε) ≤ log (N : ℝ) ^ (2 : ℕ) :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hlogt).eventually (eventually_ge_atTop _)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop T1, eventually_ge_atTop (4 : ℕ), hbudget,
    hlogt.eventually (eventually_ge_atTop 1)] with N hN1 hN4 hbud hL1
  intro he i Δ V hb s t hs hst ht3 ht5 r hr
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let W := convolutionWuWindows N Δ V
  let q := Q / (∏ l, V l)
  let L := log (N : ℝ)
  have hL : 0 < L := by dsimp [L]; linarith
  have hNreal : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hΔ : 1 < Δ := by
    have hh := rpow_pos_of_pos hL (-4 : ℝ)
    dsimp [L] at hh
    linarith [hb.2.1]
  have hq : 1 < q := (one_lt_rpow hNreal (pow_pos hδ _)).trans_le
    (reboxing_box_level_ge_lower (by omega) hδ hδhi hb)
  have hq0 : 0 < q := by linarith
  have hQ : 1 < Q := one_lt_rpow hNreal (by linarith)
  have hQN : Q ≤ N := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hNreal.le
      (show 1 / 2 - δ ≤ 1 by linarith)
  have hw1 : 1 < (N : ℝ) ^ (δ ^ (k + 1)) := one_lt_rpow hNreal (pow_pos hδ _)
  have hsupport := fun d hd => boxSquaredPrefixes_support hw1 hQ hQN hb.2.2.2.2.1
    hb.2.2.2.2.2 (Δ := Δ) (d := d) hd
  have hatom := hT1 N hN1 he i Δ V hb s t hs hst ht3 ht5 r hr
  have hnon : 0 ≤ omega2CutoffError N δ Δ V t r := by
    unfold omega2CutoffError
    apply sum_nonneg
    intro j hj
    apply sum_nonneg
    intro d hd
    apply mul_nonneg (Nat.cast_nonneg _)
    apply sum_nonneg
    intro p hp
    have hjr := mem_range.mp hj
    have hh := hatom (j + 1) (by omega) (by omega) d hd p
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
    exact (hh hp).1
  have haggregate : omega2CutoffError N δ Δ V t r ≤
      (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p := by
    calc
      _ ≤ ∑ j ∈ range r, ∑ d ∈ boxConvolutionSupport W,
          (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t j) (reboxingAlpha q Δ t (j + 1)),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) := by
        unfold omega2CutoffError
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro p hp
        have hjr := mem_range.mp hj
        have hh := hatom (j + 1) (by omega) (by omega) d hd p
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hh
        exact (hh hp).2
      _ = ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
          ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r),
            ((N : ℝ) / ((d : ℝ) * p)) * (B / L ^ (5 : ℕ)) :=
        (reboxingAlpha_convolution_sum_partition hq0 hΔ N r W _).symm
      _ = _ := by
        unfold boxConvolutionReciprocalMass
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro p _
        ring
  have hprod1 : 1 ≤ ∏ l, V l :=
    one_le_prod₀ (fun l _ => hw1.le.trans (hb.2.2.2.2.1 l))
  have hqN : q ≤ N := (div_le_self (by linarith : 0 ≤ Q) hprod1).trans hQN
  have hZ : reboxingAlpha q Δ t r ≤ N := by
    calc
      _ ≤ q ^ (1 / s) := hr
      _ ≤ q ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hq.le
        ((one_div_le_one_div_of_le (by norm_num) (by linarith : 1 ≤ s)).trans_eq (by norm_num))
      _ = q := rpow_one q
      _ ≤ N := hqN
  have hprime :
      (∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p) ≤
        2 * L := (reboxing_prime_mass_le_harmonic N hZ).trans (by dsimp [L]; linarith)
  have hmass : 0 ≤ boxConvolutionReciprocalMass W := by
    unfold boxConvolutionReciprocalMass
    exact sum_nonneg (fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hTheta := boxTheta_lower_of_support W hN4 (fun d hd => (hsupport d hd).1)
    (fun d hd => (hsupport d hd).2)
  have hθ : 0 ≤ boxTheta N Q W := (by positivity :
    0 ≤ 2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
      boxConvolutionReciprocalMass W).trans hTheta
  have hpay : B / liuUniversalProduct / L ^ (2 : ℕ) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have hh := (div_le_iff₀ (mul_pos hU hε)).1 hbud
    apply (div_le_iff₀ hU).2
    dsimp [L]
    nlinarith
  refine ⟨hnon, ?_⟩
  calc
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W *
        ∑ p ∈ primeWindow N (reboxingAlpha q Δ t 0) (reboxingAlpha q Δ t r), (1 : ℝ) / p :=
      haggregate
    _ ≤ (N : ℝ) * (B / L ^ (5 : ℕ)) * boxConvolutionReciprocalMass W * (2 * L) :=
      mul_le_mul_of_nonneg_left hprime (by positivity)
    _ = (B / liuUniversalProduct / L ^ (2 : ℕ)) *
        (2 * liuUniversalProduct * (N : ℝ) / log (N : ℝ) ^ (2 : ℕ) *
          boxConvolutionReciprocalMass W) := by dsimp [L]; field_simp
    _ ≤ (B / liuUniversalProduct / L ^ (2 : ℕ)) * boxTheta N Q W :=
      mul_le_mul_of_nonneg_left hTheta (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hpay hθ

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.ReboxingPrimeTransport

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem primeWindow_mul_eq_filter (N d : ℕ) (z w : ℝ) :
    primeWindow (d * N) z w = (primeWindow N z w).filter (fun p => ¬p ∣ d) := by
  ext p
  simp only [mem_filter, mem_primeWindow, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨hp, ⟨hpd, hpN⟩, hz, hw⟩
    exact ⟨⟨hp, hpN, hz, hw⟩, hp.coprime_iff_not_dvd.mp hpd⟩
  · rintro ⟨⟨hp, hpN, hz, hw⟩, hpd⟩
    exact ⟨hp, ⟨hp.coprime_iff_not_dvd.mpr hpd, hpN⟩, hz, hw⟩

theorem primeWindow_modulus_sum_difference (N d : ℕ) (z w : ℝ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N z w, f p) - (∑ p ∈ primeWindow (d * N) z w, f p) =
      ∑ p ∈ (primeWindow N z w).filter (fun p => p ∣ d), f p := by
  rw [primeWindow_mul_eq_filter]
  have h := sum_filter_add_sum_filter_not (primeWindow N z w) (fun p => p ∣ d) f
  linarith

theorem reboxing_prime_transport_abs_le {N d : ℕ} {q η B z w : ℝ} {g : ℕ → ℝ}
    (hN : 1 < N) (hd : 0 < d) (hdN : d ≤ N) (hη : 0 < η)
    (hlarge : 4 ≤ (N : ℝ) ^ η) (hq : 1 < q) (hB : 0 ≤ B)
    (hz : (N : ℝ) ^ η ≤ z) (hw : w ≤ q ^ (1 / 2 : ℝ))
    (hg : ∀ p ∈ primeWindow N z w, |g p| ≤ B) :
    |(∑ p ∈ primeWindow N z w,
        g p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q))) -
      (∑ p ∈ primeWindow (d * N) z w,
        g p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q)))| ≤
      B * (4 / (η * (N : ℝ) ^ η)) := by
  let P := (primeWindow N z w).filter (fun p => p ∣ d)
  let T := (primeWindow N ((N : ℝ) ^ η) (q ^ (1 / 2 : ℝ))).filter (fun p => p ∣ d)
  have hsub : P ⊆ T := by
    intro p hp
    obtain ⟨hp, hpd⟩ := mem_filter.mp hp
    obtain ⟨hpp, hcop, hlow, hhigh⟩ := mem_primeWindow.mp hp
    exact mem_filter.mpr ⟨mem_primeWindow.mpr ⟨hpp, hcop, hz.trans hlow, hhigh.trans_le hw⟩, hpd⟩
  have hnon : ∀ p ∈ T,
      0 ≤ 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q)) := by
    intro p hp
    have hp' := mem_primeWindow.mp (mem_filter.mp hp).1
    exact (reboxing_prime_weight_le_four_div hq (hlarge.trans hp'.2.2.1) hp'.2.2.2.le).1
  rw [primeWindow_modulus_sum_difference]
  calc
    _ ≤ ∑ p ∈ P, |g p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, B * (1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q))) := by
      apply sum_le_sum
      intro p hp
      have hi : 0 ≤ (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q))⁻¹ := by
        simpa only [one_div] using hnon p (hsub hp)
      rw [div_eq_mul_inv, abs_mul, abs_of_nonneg hi]
      simpa only [one_div] using
        mul_le_mul_of_nonneg_right (hg p (mem_filter.mp hp).1) (hnon p (hsub hp))
    _ = B * ∑ p ∈ P, 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q)) :=
      (mul_sum _ _ _).symm
    _ ≤ B * ∑ p ∈ T, 1 / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log q)) :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnon p hp)) hB
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (reboxing_repeated_prime_sum_le hN hd hdN hη hlarge hq) hB

theorem wu_buchstab_prime_window_bounds {i k N d : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ d ≤ N ∧ 1 < (N : ℝ) ^ (1 / 2 - δ) / d ∧
      (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ wuLocalCutoff N δ d t ∧
      wuLocalCutoff N δ d s ≤ (((N : ℝ) ^ (1 / 2 - δ) / d) ^ (1 / 2 : ℝ)) := by
  have hsp := wuLocal_support_bounds (show 1 ≤ N by omega) hδ hδhi
    hb.2.2.2.2.1 ((boxSquaredPrefixes_iff _ _).mp hb.2.2.2.2.2) hd
  have hq : 1 < (N : ℝ) ^ (1 / 2 - δ) / d :=
    (one_lt_rpow (by exact_mod_cast (show 1 < N by omega))
      (wuLocalExponent_pos k hδ hδhi)).trans_le hsp.2.2
  refine ⟨hsp.1, hsp.2.1, hq,
    wuLocalCutoff_lower (show 1 ≤ N by omega) hδ hδhi (by linarith) ht hsp.2.2, ?_⟩
  exact rpow_le_rpow_of_exponent_le hq.le
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hs)

theorem wu_buchstab_prime_parameter_mem {i k N d p : ℕ} {δ Δ s t : ℝ}
    {V : Fin i → ℝ} (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    (hp : p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s)) :
    1 ≤ log (((N : ℝ) ^ (1 / 2 - δ) / d) / p) / log p ∧
      log (((N : ℝ) ^ (1 / 2 - δ) / d) / p) / log p ≤ 10 := by
  have hb' := wu_buchstab_prime_window_bounds hN hδ hδhi hb hs hst ht hd
  have hp' := mem_primeWindow.mp hp
  have hpr : (1 : ℝ) < p := by exact_mod_cast hp'.1.one_lt
  have hshift := buchstab_shifted_parameter hb'.2.2.1 hpr
    (show 0 < s by linarith) (show 0 < t by linarith) hp'.2.2.1 hp'.2.2.2
  constructor <;> linarith [hshift.1, hshift.2]

noncomputable def reboxingPrimeSum {i : ℕ} (selected : Bool) (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  4 * logarithmicIntegral N *
    ∑ d ∈ boxConvolutionSupport W,
      ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log ((N : ℝ) ^ (1 / 2 - δ) / d))) *
      ∑ p ∈ primeWindow (if selected then d * N else N)
          (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
        g d p / (((p : ℝ) - 2) *
          (1 - log (p : ℝ) / log ((N : ℝ) ^ (1 / 2 - δ) / d)))

theorem reboxingPrimeSum_transport_bound {i k N : ℕ} {δ Δ s t B : ℝ}
    {V : Fin i → ℝ} {g : ℕ → ℕ → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hB : 0 ≤ B) (hlarge : 4 ≤ (N : ℝ) ^ (wuLocalExponent k δ / 10))
    (hg : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      ∀ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s), |g d p| ≤ B) :
    |reboxingPrimeSum false N δ s t (convolutionWuWindows N Δ V) g -
        reboxingPrimeSum true N δ s t (convolutionWuWindows N Δ V) g| ≤
      (B * (4 / ((wuLocalExponent k δ / 10) *
        (N : ℝ) ^ (wuLocalExponent k δ / 10)))) *
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ) ^ (1 / 2 - δ)
  let η := wuLocalExponent k δ / 10
  let c := B * (4 / (η * (N : ℝ) ^ η))
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (by positivity : (0 : ℝ) ≤ N / (2 * log N)).trans (box_trueLi_lower hN)
  have hf := fun d hd => wu_buchstab_prime_window_bounds (show 2 ≤ N by omega)
    hδ hδhi hb hs hst ht (d := d) hd
  have hw : ∀ d ∈ boxConvolutionSupport W,
      0 ≤ (convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
        ((Nat.totient d : ℝ) * log (Q / d)) := by
    intro d hd
    have hd' := hf d hd
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (wuSingularSeries_pos _ (Nat.mul_pos hd'.1 (by omega))).le)
      (mul_nonneg (Nat.cast_nonneg _) (log_pos hd'.2.2.1).le)
  unfold reboxingPrimeSum
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hli0)]
  unfold boxTheta
  rw [mul_left_comm c]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hli0)
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W,
        |((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
          ((Nat.totient d : ℝ) * log (Q / d))) *
          ((∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
              g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) -
            (∑ p ∈ primeWindow (d * N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
              g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))))| := by
      simpa only [mul_sub] using
        (abs_sum_le_sum_abs
          (fun d => ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
            ((Nat.totient d : ℝ) * log (Q / d))) *
            ((∑ p ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
                g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d)))) -
              (∑ p ∈ primeWindow (d * N) (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
                g d p / (((p : ℝ) - 2) * (1 - log (p : ℝ) / log (Q / d))))))
          (boxConvolutionSupport W))
    _ ≤ ∑ d ∈ boxConvolutionSupport W,
        ((convolutionCoeff W d : ℝ) * wuSingularSeries (d * N) /
          ((Nat.totient d : ℝ) * log (Q / d))) * c := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (hw d hd)]
      have hd' := hf d hd
      apply mul_le_mul_of_nonneg_left _ (hw d hd)
      exact reboxing_prime_transport_abs_le (show 1 < N by omega)
        hd'.1 hd'.2.1 hη hlarge hd'.2.2.1 hB hd'.2.2.2.1 hd'.2.2.2.2 (hg d hd)
    _ = _ := by rw [← sum_mul, mul_comm]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3SourceBounds

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

theorem omega3_source_support_le_Q {i k N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
    0 < d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) := by
  have h := wu_buchstab_prime_window_bounds (s := 2) (t := 2)
    hN hδ hδhi hb le_rfl le_rfl (by norm_num) hd
  refine ⟨h.1, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast h.1
  have := (lt_div_iff₀ hd0).mp h.2.2.1
  linarith

theorem omega3_source_window_lower (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ j p, p ∈ convolutionWuWindows N Δ V j →
        p.Prime ∧ p.Coprime N ∧ (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ p := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (convolutionWuWindows_eventually_lower_cutoff (pow_pos hδ (k + 1)))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN i Δ V hb j p hp
  have hp' := mem_convolutionWuWindows.mp hp
  refine ⟨hp'.1, hp'.2.1, ?_⟩
  have hη := wuLocalExponent_pos k hδ hδhi
  have hηle : wuLocalExponent k δ / 10 ≤ δ ^ (k + 1) / 2 := by
    have : wuLocalExponent k δ ≤ δ ^ (k + 1) := min_le_left _ _
    linarith
  exact (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (show 1 ≤ N by have := (le_max_left 4 T).trans hN; omega))
    hηle).trans ((hT N ((le_max_right _ _).trans hN) Δ hb.2.1 hb.2.2.1
      (V j) (hb.2.2.2.2.1 j)).trans hp'.2.2.1)

theorem omega3_support_prime_lower {i d : ℕ} {Y : ℝ} (W : Fin i → Finset ℕ)
    (hW : ∀ j p, p ∈ W j → p.Prime ∧ Y ≤ (p : ℝ))
    (hd : d ∈ boxConvolutionSupport W) {q : ℕ} (hq : q.Prime) (hqd : q ∣ d) :
    Y ≤ (q : ℝ) := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
  obtain ⟨j, _, hj⟩ := hq.prime.dvd_finsetProd_iff v |>.mp hqd
  have hp := hW j (v j) (Fintype.mem_piFinset.mp hv j)
  have he : q = v j := (Nat.dvd_prime hp.1).mp hj |>.resolve_left hq.ne_one
  simpa only [he] using hp.2

theorem omega3_source_theta_lower {i k N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1 / 2)
    (hb : wuSourceBox k δ N i Δ V) :
    2 * liuUniversalProduct * (N : ℝ) / log N ^ 2 *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) ≤
        boxTheta N ((N : ℝ) ^ (1 / 2 - δ)) (convolutionWuWindows N Δ V) := by
  apply boxTheta_lower_of_support _ hN
  · intro d hd
    exact (omega3_source_support_le_Q (by omega) hδ hδhi hb hd).1
  · intro d hd
    have h := wu_buchstab_prime_window_bounds (s := 2) (t := 2)
      (show 2 ≤ N by omega) hδ hδhi hb le_rfl le_rfl (by norm_num) hd
    refine ⟨h.2.2.1, ?_⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast h.1
    exact (div_le_self (rpow_nonneg (Nat.cast_nonneg N) _) hd1).trans
      (by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
          (by exact_mod_cast (show 1 ≤ N by omega)) (show 1 / 2 - δ ≤ 1 by linarith))

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3CofactorGeometry

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_cofactor_prime_lower {d n p1 p2 q : ℕ} {Y : ℝ}
    (hp1 : p1.Prime) (hp2 : p2.Prime)
    (hd : ∀ r, r.Prime → r ∣ d → Y ≤ (r : ℝ))
    (h1 : Y ≤ (p1 : ℝ)) (h2 : Y ≤ (p2 : ℝ))
    (hn : ∀ r : ℕ, r.Prime → (r : ℝ) < p2 → r ≠ p1 → ¬r ∣ n)
    (hq : q.Prime) (hqe : q ∣ d * n * p1 * p2) :
    Y ≤ (q : ℝ) := by
  rcases hq.dvd_mul.mp hqe with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · exact hd q hq h
      · by_cases he : q = p1
        · simpa only [he] using h1
        · by_contra hlow
          exact hn q hq ((lt_of_not_ge hlow).trans_le h2) he h
    · have he : q = p1 := (Nat.dvd_prime hp1).mp h |>.resolve_left hq.ne_one
      simpa only [he] using h1
  · have he : q = p2 := (Nat.dvd_prime hp2).mp h |>.resolve_left hq.ne_one
    simpa only [he] using h2

theorem omega3_cofactor_coprime {N d n p1 p2 : ℕ}
    (hd : d.Coprime N) (hn : n.Coprime N)
    (h1 : p1.Coprime N) (h2 : p2.Coprime N) :
    (d * n * p1 * p2).Coprime N :=
  ((hd.mul_left hn).mul_left h1).mul_left h2

theorem omega3_cofactor_power_gap {N e p : ℕ} {η : ℝ}
    (hN : 0 < N) (hp : (N : ℝ) ^ η ≤ p) (hep : e * p ≤ N) :
    (e : ℝ) ≤ (N : ℝ) ^ (1 - η) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hr : 0 < (N : ℝ) ^ η := rpow_pos_of_pos hNr _
  have he : (e : ℝ) * (N : ℝ) ^ η ≤ N := by
    exact (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg e)).trans (by exact_mod_cast hep)
  rw [rpow_sub hNr, rpow_one]
  exact (le_div_iff₀ hr).mpr he

theorem omega3_source_cofactor_geometry (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ (d n p1 p2 : ℕ) (s t : ℝ),
        d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V) →
        2 ≤ s → s ≤ t → t ≤ 10 →
        p1 ∈ primeWindow N (wuLocalCutoff N δ d t) (p2 : ℝ) →
        p2 ∈ primeWindow N (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s) →
        0 < n → n.Coprime N →
        (∀ r : ℕ, r.Prime → (r : ℝ) < p2 → r ≠ p1 → ¬r ∣ n) →
        d * n * p1 * p2 * p2 ≤ N →
        0 < d * n * p1 * p2 ∧ (d * n * p1 * p2).Coprime N ∧
        (d * n * p1 * p2 : ℕ) ≤ N ∧
        (d * n * p1 * p2 : ℕ) ≤ (N : ℝ) ^ (1 - wuLocalExponent k δ / 10) ∧
        ∀ r, r.Prime → r ∣ d * n * p1 * p2 →
          (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ r := by
  obtain ⟨T, hT4, hT⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb d n p1 p2 s t hd hs hst ht hp1 hp2 hn hnN hrough hsize
  have hN4 : 4 ≤ N := hT4.trans hN
  have hsp := wu_buchstab_prime_window_bounds (by omega) hδ hδhi hb hs hst ht hd
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hdN : d.Coprime N :=
    convolutionCoeff_coprime (fun j p hp => (mem_convolutionWuWindows.mp hp).2.1)
      (mem_boxConvolutionSupport.mp hd)
  have hpos : 0 < d * n * p1 * p2 := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hsp.1 hn) h1.1.pos) h2.1.pos
  have heN : d * n * p1 * p2 ≤ N :=
    (Nat.le_mul_of_pos_right _ h2.1.pos).trans hsize
  refine ⟨hpos, omega3_cofactor_coprime hdN hnN h1.2.1 h2.2.1, heN,
    omega3_cofactor_power_gap (by omega) (hsp.2.2.2.1.trans h2.2.2.1) hsize, ?_⟩
  intro r hr hrd
  exact omega3_cofactor_prime_lower h1.1 h2.1
    (fun r hr hrd => omega3_support_prime_lower _ (fun j p hp =>
      ⟨(hT N hN i Δ V hb j p hp).1, (hT N hN i Δ V hb j p hp).2.2⟩) hd hr hrd)
    (hsp.2.2.2.1.trans h1.2.2.1) (hsp.2.2.2.1.trans h2.2.2.1) hrough hr hrd

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3CofactorSource

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_cofactor_labels_geometry (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      ∀ c ∈ omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V),
        0 < omega3CofactorValue c ∧ (omega3CofactorValue c).Coprime N ∧
        omega3CofactorValue c ≤ N ∧
        (omega3CofactorValue c : ℝ) ≤ (N : ℝ) ^ (1 - wuLocalExponent k δ / 10) ∧
        ∀ r : ℕ, r.Prime → r ∣ omega3CofactorValue c →
          (N : ℝ) ^ (wuLocalExponent k δ / 10) ≤ r := by
  obtain ⟨T, hT4, hT⟩ := omega3_source_cofactor_geometry k hδ hδhi
  refine ⟨T, hT4, ?_⟩
  intro N hN i Δ V hb s t hs hst ht c hc
  rcases c with ⟨d, p2, p1, n⟩
  obtain ⟨hd, h2, h1, _, hn, hsize, hgood⟩ := mem_omega3CofactorLabels.mp hc
  exact hT N hN i Δ V hb d n p1 p2 s t hd hs hst ht h1 h2 hn
    (Nat.coprime_mul_iff_right.mp hgood.2.1).2 hgood.2.2 hsize

theorem omega3_cofactor_labels_subset {i : ℕ} (N : ℕ) (δ s t : ℝ)
    (W : Fin i → Finset ℕ) (e : ℕ) :
    (omega3CofactorLabels N δ s t W).filter (fun c => omega3CofactorValue c = e) ⊆
      omega3CofactorMultiplicityCarrier N e W
        (fun d => wuLocalCutoff N δ d t) (fun d => wuLocalCutoff N δ d s) := by
  rintro ⟨d, p2, p1, n⟩ hc
  obtain ⟨hc, he⟩ := mem_filter.mp hc
  obtain ⟨hd, h2, h1, hnN, hn, _, _⟩ := mem_omega3CofactorLabels.mp hc
  exact mem_sigma.mpr ⟨hd, mem_sigma.mpr ⟨h2, mem_sigma.mpr
    ⟨h1, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hnN), hn, he⟩⟩⟩⟩

theorem omega3_cofactor_labels_fibre_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1 / 2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      ∀ e : ℕ,
        (∑ c ∈ (omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V)).filter
            (fun c => omega3CofactorValue c = e),
          (convolutionCoeff (convolutionWuWindows N Δ V) c.1 : ℝ)) ≤
        (max 1 (1 / (wuLocalExponent k δ / 10))) ^ (k + 2) := by
  obtain ⟨T1, hT14, hT1⟩ := omega3_source_window_lower k hδ hδhi
  obtain ⟨T2, _, hT2⟩ := omega3_cofactor_labels_geometry k hδ hδhi
  refine ⟨max T1 T2, hT14.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb s t hs hst ht e
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hN4 := hT14.trans hN1
  by_cases hne : ((omega3CofactorLabels N δ s t (convolutionWuWindows N Δ V)).filter
      (fun c => omega3CofactorValue c = e)).Nonempty
  · obtain ⟨c, hc⟩ := hne
    obtain ⟨hc, he⟩ := mem_filter.mp hc
    have hg := hT2 N hN2 i Δ V hb s t hs hst ht c hc
    apply omega3_cofactor_subcarrier_weight_le _ _ _ _
      (omega3_cofactor_labels_subset N δ s t _ e) hb.1 (by omega)
      (he ▸ hg.1) (he ▸ hg.2.2.1)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num))
    · intro j p hp
      exact ⟨(hT1 N hN1 i Δ V hb j p hp).1, (hT1 N hN1 i Δ V hb j p hp).2.2⟩
    · intro d hd
      exact (wu_buchstab_prime_window_bounds (d := d) (show 2 ≤ N by omega)
        hδ hδhi hb hs hst ht hd).2.2.2.1
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    positivity

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3NonCoprime

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_reciprocal_multiples_le (N p : ℕ) (hp : 0 < p) :
    (∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ)) ≤
      (1 + log N) / p := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp
  have hsum :
      (∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ)) ≤
        ∑ a ∈ Icc 1 N, 1 / ((p : ℝ) * a) := by
    let S := (Icc 1 N).filter (fun e => p ∣ e)
    have hinj : Set.InjOn (fun e => e / p) S := by
      intro e he f hf h
      have he' := (mem_filter.mp he).2
      have hf' := (mem_filter.mp hf).2
      have := congrArg (fun a => a * p) h
      simpa only [Nat.div_mul_cancel he', Nat.div_mul_cancel hf'] using this
    have hsub : S.image (fun e => e / p) ⊆ Icc 1 N := by
      intro a ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp ha
      obtain ⟨he, hd⟩ := mem_filter.mp he
      have he0 : 0 < e := (mem_Icc.mp he).1
      have hpE : p ≤ e := Nat.le_of_dvd he0 hd
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using hpE),
        (Nat.div_le_self _ _).trans (mem_Icc.mp he).2⟩
    calc
      _ = ∑ a ∈ S.image (fun e => e / p), 1 / ((p : ℝ) * a) := by
        rw [sum_image hinj]
        apply sum_congr rfl
        intro e he
        have hd := (mem_filter.mp he).2
        have hmul : (p : ℝ) * (e / p : ℕ) = e := by
          exact_mod_cast Nat.mul_div_cancel' hd
        rw [hmul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
  calc
    _ ≤ ∑ a ∈ Icc 1 N, 1 / ((p : ℝ) * a) := hsum
    _ = (∑ a ∈ Icc 1 N, (a : ℝ)⁻¹) / p := by
      rw [sum_div]
      apply sum_congr rfl
      intro a _
      ring
    _ = (harmonic N : ℝ) / p := by
      rw [harmonic_eq_sum_Icc]
      simp
    _ ≤ _ := div_le_div_of_nonneg_right (harmonic_le_one_add_log N) hpr.le

theorem omega3_rough_non_coprime_reciprocal_le (N q : ℕ) (E : Finset ℕ)
    {Y : ℝ} (hY : 0 < Y) (hq : 0 < q) (hqN : q ≤ N)
    (hE : ∀ e ∈ E, 0 < e ∧ e ≤ N)
    (hrough : ∀ e ∈ E, ∀ p : ℕ, p.Prime → p ∣ e → Y ≤ p) :
    (∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ)) ≤
      (1 + log N) * log N / (Y * log 2) := by
  let P := q.primeFactors.filter (fun p : ℕ => Y ≤ (p : ℝ))
  have hlog : 0 ≤ log (N : ℝ) := log_natCast_nonneg N
  have hsum :
      (∑ e ∈ E.filter (fun e => ¬ e.Coprime q), 1 / (e : ℝ)) ≤
        ∑ p ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ) := by
    calc
      _ ≤ ∑ e ∈ E.filter (fun e => ¬ e.Coprime q),
          ∑ p ∈ P, if p ∣ e then 1 / (e : ℝ) else 0 := by
        apply sum_le_sum
        intro e he
        obtain ⟨he, hbad⟩ := mem_filter.mp he
        obtain ⟨p, hp, hpe, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
        have hpP : p ∈ P := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, Nat.ne_of_gt hq⟩, hrough e he p hp hpe⟩
        simpa only [ite_eq_left hpe] using
          (single_le_sum (f := fun r : ℕ => if r ∣ e then 1 / (e : ℝ) else 0)
            (fun r _ => by positivity) hpP :
            (if p ∣ e then 1 / (e : ℝ) else 0) ≤
              ∑ r ∈ P, if r ∣ e then 1 / (e : ℝ) else 0)
      _ = ∑ p ∈ P, ∑ e ∈ E.filter (fun e => ¬ e.Coprime q),
          if p ∣ e then 1 / (e : ℝ) else 0 := sum_comm
      _ ≤ _ := by
        apply sum_le_sum
        intro p _
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨he, hp⟩ := mem_filter.mp he
          have heE := (mem_filter.mp he).1
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hE e heE).1, (hE e heE).2⟩, hp⟩
        · intro e _ _
          positivity
  have hcard : (P.card : ℝ) ≤ log N / log 2 := by
    have hω := primeFactors_card_mul_log_two_le q hq
    have hl : log (q : ℝ) ≤ log N :=
      log_le_log (by exact_mod_cast hq) (by exact_mod_cast hqN)
    apply (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr
    have hc : (P.card : ℝ) ≤ q.primeFactors.card := by
      exact_mod_cast card_le_card (filter_subset _ _)
    nlinarith [log_pos (by norm_num : (1 : ℝ) < 2)]
  calc
    _ ≤ ∑ p ∈ P, ∑ e ∈ (Icc 1 N).filter (fun e => p ∣ e), 1 / (e : ℝ) := hsum
    _ ≤ ∑ _p ∈ P, (1 + log N) / Y := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp, hYp⟩ := mem_filter.mp hp
      exact (omega3_reciprocal_multiples_le N p
        (Nat.prime_of_mem_primeFactors hp).pos).trans
          (div_le_div_of_nonneg_left (by positivity) hY hYp)
    _ = (P.card : ℝ) * ((1 + log N) / Y) := by simp
    _ ≤ (log N / log 2) * ((1 + log N) / Y) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3LayerFinite

namespace Wu2008DoubleSieve

open Finset

open scoped Classical

def omega3LayerFibre (L : Finset Omega3CofactorIndex) (e : ℕ) :
    Finset Omega3CofactorIndex :=
  L.filter fun c => omega3CofactorValue c = e

noncomputable def omega3LayerRank (L : Finset Omega3CofactorIndex) (e B : ℕ)
    (hB : (omega3LayerFibre L e).card ≤ B) :
    ↥(omega3LayerFibre L e) → Fin B :=
  fun c => Fin.castLE (by simpa only [Fintype.card_coe] using hB)
    (Fintype.equivFin ↥(omega3LayerFibre L e) c)

theorem omega3LayerRank_injective (L : Finset Omega3CofactorIndex) (e B : ℕ)
    (hB : (omega3LayerFibre L e).card ≤ B) :
    Function.Injective (omega3LayerRank L e B hB) := by
  intro a b hab
  apply (Fintype.equivFin ↥(omega3LayerFibre L e)).injective
  apply Fin.ext
  exact congrArg (fun x : Fin B => x.val) hab

noncomputable def omega3LayerSupport (L : Finset Omega3CofactorIndex) (j : ℕ) :
    Finset ℕ :=
  (L.image omega3CofactorValue).filter fun e => j < (omega3LayerFibre L e).card

noncomputable def omega3LayerLabel (L : Finset Omega3CofactorIndex) (j e : ℕ) :
    Omega3CofactorIndex :=
  if hj : j < (omega3LayerFibre L e).card then
    ((Fintype.equivFin ↥(omega3LayerFibre L e)).symm
      ⟨j, by simpa only [Fintype.card_coe] using hj⟩).val
  else ⟨0, 0, 0, 0⟩

theorem omega3LayerLabel_mem_fibre {L : Finset Omega3CofactorIndex} {j e : ℕ}
    (hj : j < (omega3LayerFibre L e).card) :
    omega3LayerLabel L j e ∈ omega3LayerFibre L e := by
  simp only [omega3LayerLabel, dite_eq_left hj]
  exact Subtype.property _

theorem omega3LayerLabel_mem {L : Finset Omega3CofactorIndex} {j e : ℕ}
    (he : e ∈ omega3LayerSupport L j) :
    omega3LayerLabel L j e ∈ L ∧ omega3CofactorValue (omega3LayerLabel L j e) = e :=
  mem_filter.mp (omega3LayerLabel_mem_fibre (mem_filter.mp he).2)

theorem omega3LayerLabel_rank {L : Finset Omega3CofactorIndex} {e B : ℕ}
    (hB : (omega3LayerFibre L e).card ≤ B) (c : ↥(omega3LayerFibre L e)) :
    omega3LayerLabel L (omega3LayerRank L e B hB c).val e = c.val := by
  have hc : (omega3LayerRank L e B hB c).val < (omega3LayerFibre L e).card := by
    simpa only [omega3LayerRank, Fin.val_castLE, Fintype.card_coe] using
      (Fintype.equivFin ↥(omega3LayerFibre L e) c).isLt
  rw [omega3LayerLabel, dite_eq_left hc]
  change ((Fintype.equivFin ↥(omega3LayerFibre L e)).symm
    (Fintype.equivFin ↥(omega3LayerFibre L e) c)).val = c.val
  exact congrArg Subtype.val
    ((Fintype.equivFin ↥(omega3LayerFibre L e)).symm_apply_apply c)

theorem omega3Layer_fibre_sum (L : Finset Omega3CofactorIndex) (e B : ℕ)
    (hB : (omega3LayerFibre L e).card ≤ B) (F : Omega3CofactorIndex → ℝ) :
    (∑ c ∈ omega3LayerFibre L e, F c) =
      ∑ j ∈ range B, if j < (omega3LayerFibre L e).card
        then F (omega3LayerLabel L j e) else 0 := by
  rw [← sum_filter]
  rw [← sum_attach]
  apply sum_bij (fun c _ => (omega3LayerRank L e B hB c).val)
  · intro c _
    exact mem_filter.mpr ⟨mem_range.mpr (omega3LayerRank L e B hB c).isLt, by
      simpa only [omega3LayerRank, Fin.val_castLE, Fintype.card_coe] using
        (Fintype.equivFin ↥(omega3LayerFibre L e) c).isLt⟩
  · intro a _ b _ hab
    exact omega3LayerRank_injective L e B hB (Fin.ext hab)
  · intro j hj
    obtain ⟨_, hj⟩ := mem_filter.mp hj
    refine ⟨(Fintype.equivFin ↥(omega3LayerFibre L e)).symm
      ⟨j, by simpa only [Fintype.card_coe] using hj⟩, mem_attach _ _, ?_⟩
    simp only [omega3LayerRank, Equiv.apply_symm_apply, Fin.val_castLE]
  · intro c _
    rw [omega3LayerLabel_rank]

theorem omega3Layer_sum (L : Finset Omega3CofactorIndex) (B : ℕ)
    (hB : ∀ e, (omega3LayerFibre L e).card ≤ B) (F : Omega3CofactorIndex → ℝ) :
    (∑ c ∈ L, F c) =
      ∑ j ∈ range B, ∑ e ∈ omega3LayerSupport L j, F (omega3LayerLabel L j e) := by
  calc
    (∑ c ∈ L, F c) =
        ∑ e ∈ L.image omega3CofactorValue, ∑ c ∈ omega3LayerFibre L e, F c :=
      (sum_fiberwise_of_maps_to (fun _ hc => mem_image_of_mem _ hc) F).symm
    _ = ∑ e ∈ L.image omega3CofactorValue, ∑ j ∈ range B,
        if j < (omega3LayerFibre L e).card then F (omega3LayerLabel L j e) else 0 := by
      apply sum_congr rfl
      intro e _
      exact omega3Layer_fibre_sum L e B (hB e) F
    _ = _ := by
      rw [sum_comm]
      simp only [omega3LayerSupport, sum_filter]

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3XReciprocal

namespace Wu2008DoubleSieve

open Finset Real

open scoped Classical

theorem omega3_triple_reciprocal_le (N : ℕ) (S : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ a ∈ S, a.1 ∈ Icc 1 N ∧ a.2.1 ∈ Icc 1 N ∧ a.2.2 ∈ Icc 1 N) :
    (∑ a ∈ S, (1 / (a.1 : ℝ)) * (1 / (a.2.1 : ℝ)) * (1 / (a.2.2 : ℝ))) ≤
      (1 + log N) ^ 3 := by
  let H : ℝ := ∑ n ∈ Icc 1 N, 1 / (n : ℝ)
  have hH0 : 0 ≤ H := sum_nonneg fun n _ => by positivity
  have hH : H ≤ 1 + log N := by
    simpa [H] using omega3_reciprocal_multiples_le N 1 (by decide)
  have hsub : S ⊆ (Icc 1 N).product ((Icc 1 N).product (Icc 1 N)) := by
    intro a ha
    exact mem_product.mpr ⟨(hS a ha).1, mem_product.mpr (hS a ha).2⟩
  calc
    _ ≤ ∑ a ∈ (Icc 1 N).product ((Icc 1 N).product (Icc 1 N)),
        (1 / (a.1 : ℝ)) * (1 / (a.2.1 : ℝ)) * (1 / (a.2.2 : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => by positivity)
    _ = H ^ 3 := by
      simp only [product_eq_sprod, sum_product]
      dsimp [H]
      rw [pow_succ, pow_two]
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro p1 _
      apply sum_congr rfl
      intro p2 _
      apply sum_congr rfl
      intro p3 _
      ring
    _ ≤ _ := pow_le_pow_left₀ hH0 hH 3

theorem omega3_triple_repeated_floor_le (N d : ℕ) (S : Finset (ℕ × ℕ × ℕ))
    {Y : ℝ} (hd : 0 < d) (hY : 0 < Y)
    (hS : ∀ a ∈ S, a.1 ∈ Icc 1 N ∧ a.2.1 ∈ Icc 1 N ∧ a.2.2 ∈ Icc 1 N)
    (hlow : ∀ a ∈ S, Y ≤ (a.1 : ℝ)) :
    (∑ a ∈ S, (⌊((N : ℝ) / ((d : ℝ) * a.1 * a.2.1 * a.2.2)) / a.1⌋₊ : ℝ)) ≤
      ((N : ℝ) / ((d : ℝ) * Y)) * (1 + log N) ^ 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ ∑ a ∈ S, ((N : ℝ) / ((d : ℝ) * Y)) *
        ((1 / (a.1 : ℝ)) * (1 / (a.2.1 : ℝ)) * (1 / (a.2.2 : ℝ))) := by
      apply sum_le_sum
      intro a ha
      have h1 : (0 : ℝ) < a.1 := by exact_mod_cast (mem_Icc.mp (hS a ha).1).1
      have h2 : (0 : ℝ) < a.2.1 := by exact_mod_cast (mem_Icc.mp (hS a ha).2.1).1
      have h3 : (0 : ℝ) < a.2.2 := by exact_mod_cast (mem_Icc.mp (hS a ha).2.2).1
      calc
        _ ≤ ((N : ℝ) / ((d : ℝ) * a.1 * a.2.1 * a.2.2)) / a.1 :=
          Nat.floor_le (by positivity)
        _ ≤ ((N : ℝ) / ((d : ℝ) * a.1 * a.2.1 * a.2.2)) / Y :=
          div_le_div_of_nonneg_left (by positivity) hY (hlow a ha)
        _ = _ := by ring
    _ = ((N : ℝ) / ((d : ℝ) * Y)) *
        ∑ a ∈ S, (1 / (a.1 : ℝ)) * (1 / (a.2.1 : ℝ)) * (1 / (a.2.2 : ℝ)) :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (omega3_triple_reciprocal_le N S hS) (by positivity)

end Wu2008DoubleSieve

end
