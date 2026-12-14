import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.OddPrimeBijection
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai36
import Conjectures.Goldbach.DyadicChowlaOai007H1BaseBridge.Oai37

/-!
Uniform 2^s-strided block matrices, spectral compression, and retained-bin estimates
for l = 1, E = {2}. Adapts §§04 and 07 of OpenAI Family 007 (openai/math commit
231fff3d, Apache License 2.0) to strided blocks I_t^(2^s) = {t + 1 + j * 2^s : 1 <= j <= M}.
-/

namespace DyadicChowlaOai007
namespace TwoPointCorrelations

open Finset Filter
open scoped Classical

/-- The average of `D` strided positive translates `n |-> n + h * (m + 1)`. -/
noncomputable def stridedTranslatedPrefixAverage (u : ℕ → ℂ) (h Y D : ℕ) : ℂ :=
  (D : ℂ)⁻¹ * ∑ m ∈ range D, positivePrefix (fun n => u (n + h * (m + 1))) Y

theorem norm_stridedTranslatedPrefixAverage_sub_le (u : ℕ → ℂ) (h Y D : ℕ)
    (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖stridedTranslatedPrefixAverage u h Y D - positivePrefix u Y‖ ≤
      2 * ((h * D : ℕ) : ℝ) * B := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have heq : stridedTranslatedPrefixAverage u h Y D - positivePrefix u Y =
      (D : ℂ)⁻¹ * ∑ m ∈ range D,
        (positivePrefix (fun n => u (n + h * (m + 1))) Y - positivePrefix u Y) := by
    simp only [stridedTranslatedPrefixAverage, sum_sub_distrib, sum_const,
      card_range, nsmul_eq_mul, mul_sub]
    field_simp
  rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (D : ℝ)⁻¹ * ∑ m ∈ range D,
        ‖positivePrefix (fun n => u (n + h * (m + 1))) Y - positivePrefix u Y‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hDr.le)
    _ ≤ (D : ℝ)⁻¹ * ∑ _m ∈ range D, (2 * ((h * D : ℕ) : ℝ) * B) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hDr.le)
      apply sum_le_sum
      intro m hm
      apply (norm_positivePrefix_translate_sub_le u Y (h * (m + 1)) B hu).trans
      have hmD : ((h * (m + 1) : ℕ) : ℝ) ≤ ((h * D : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_left h (Nat.succ_le_of_lt (mem_range.mp hm))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmD (by norm_num : (0 : ℝ) ≤ 2)) hB
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; field_simp

theorem norm_normalized_strided_translation_error (u : ℕ → ℂ) (h Y D : ℕ)
    (hY : 0 < Y) (hD : 0 < D) (B : ℝ) (hB : 0 ≤ B)
    (hu : ∀ n, 0 < n → ‖u n‖ ≤ B) :
    ‖(stridedTranslatedPrefixAverage u h Y D - positivePrefix u Y) / (Y : ℂ)‖ ≤
      2 * ((h * D : ℕ) : ℝ) / Y * B := by
  rw [norm_div, Complex.norm_natCast]
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  apply (div_le_div_of_nonneg_right
    (norm_stridedTranslatedPrefixAverage_sub_le u h Y D hD B hB hu) hYr.le).trans
  exact le_of_eq (by ring)

/-- Strided block sum over `I_t^(h) = {t + 1 + h * (i + 1) : i in range M}`. -/
noncomputable def stridedEdgeBlockSum {E : Type*} (edges : Finset E) (r0 : E → ℕ)
    (h : ℕ) (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, if i + 1 + r0 e ≤ M then c e (t + 1 + h * (i + 1)) else 0

noncomputable def stridedFullBlockSum {E : Type*} (edges : Finset E)
    (h : ℕ) (c : E → ℕ → ℂ) (M t : ℕ) : ℂ :=
  ∑ i ∈ range M, ∑ e ∈ edges, c e (t + 1 + h * (i + 1))

lemma stridedEdgeBlockSum_error {E : Type*} (edges : Finset E) (r0 : E → ℕ)
    (h : ℕ) (c : E → ℕ → ℂ) (M R0 t : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hr : ∀ e ∈ edges, r0 e ≤ R0)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖stridedEdgeBlockSum edges r0 h c M t - stridedFullBlockSum edges h c M t‖ ≤ R0 * D := by
  have hterm (i : ℕ) :
      ‖(∑ e ∈ edges, if i + 1 + r0 e ≤ M then c e (t + 1 + h * (i + 1)) else 0) -
        ∑ e ∈ edges, c e (t + 1 + h * (i + 1))‖ ≤ if M - R0 ≤ i then D else 0 := by
    by_cases hi : M - R0 ≤ i
    · rw [ite_eq_left hi, ← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (hc (t + 1 + h * (i + 1)) (by omega))
      apply sum_le_sum
      intro e _
      split_ifs <;> simp
    · rw [ite_eq_right hi]
      have he (e : E) (he : e ∈ edges) : i + 1 + r0 e ≤ M := by
        have := hr e he
        omega
      have hz : (∑ e ∈ edges, if i + 1 + r0 e ≤ M then c e (t + 1 + h * (i + 1)) else 0) =
          ∑ e ∈ edges, c e (t + 1 + h * (i + 1)) := by
        apply sum_congr rfl
        intro e he'
        rw [ite_eq_left (he e he')]
      simp only [hz, sub_self, norm_zero, le_refl]
  have hfilter : (range M).filter (fun i => M - R0 ≤ i) = Ico (M - R0) M := by
    ext i
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  calc
    _ = ‖∑ i ∈ range M,
        ((∑ e ∈ edges, if i + 1 + r0 e ≤ M then c e (t + 1 + h * (i + 1)) else 0) -
          ∑ e ∈ edges, c e (t + 1 + h * (i + 1)))‖ := by rw [sum_sub_distrib]; rfl
    _ ≤ ∑ i ∈ range M, ‖(∑ e ∈ edges,
        if i + 1 + r0 e ≤ M then c e (t + 1 + h * (i + 1)) else 0) -
          ∑ e ∈ edges, c e (t + 1 + h * (i + 1))‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range M, if M - R0 ≤ i then D else 0 := sum_le_sum (fun i _ => hterm i)
    _ = (M - (M - R0) : ℕ) * D := by
      rw [← sum_filter, hfilter]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show M - (M - R0) ≤ R0 by omega)) hD

lemma stridedFullBlockSum_identity {E : Type*} (edges : Finset E)
    (h : ℕ) (c : E → ℕ → ℂ) (M N : ℕ) :
    (M : ℂ)⁻¹ * ∑ t ∈ range N, stridedFullBlockSum edges h c M t =
      stridedTranslatedPrefixAverage (fun n => ∑ e ∈ edges, c e n) h N M := by
  unfold stridedFullBlockSum stridedTranslatedPrefixAverage positivePrefix
  rw [sum_comm]

lemma stridedEdgeBlockSum_error_bound {E : Type*} (edges : Finset E) (r0 : E → ℕ)
    (h : ℕ) (c : E → ℕ → ℂ) (M R0 N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (D : ℝ) (hD : 0 ≤ D) (hr : ∀ e ∈ edges, r0 e ≤ R0)
    (hc : ∀ n, 0 < n → (∑ e ∈ edges, ‖c e n‖) ≤ D) :
    ‖((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) / (N : ℂ) -
        positivePrefix (fun n => ∑ e ∈ edges, c e n) N / (N : ℂ)‖ ≤
      (R0 : ℝ) / M * D + 2 * ((h * M : ℕ) : ℝ) / N * D := by
  let F := fun n => ∑ e ∈ edges, c e n
  let T := stridedTranslatedPrefixAverage F h N M
  have htranslate := norm_normalized_strided_translation_error F h N M hN hM D hD
    (fun n hn => (norm_sum_le _ _).trans (hc n hn))
  have hblock : ‖((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) /
      (N : ℂ) - T / (N : ℂ)‖ ≤ (R0 : ℝ) / M * D := by
    have heq : ((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ) =
        ((∑ t ∈ range N, (stridedEdgeBlockSum edges r0 h c M t - stridedFullBlockSum edges h c M t)) /
          (M : ℂ)) / (N : ℂ) := by
      dsimp [T, F]
      rw [← stridedFullBlockSum_identity edges h c M N, sum_sub_distrib]
      ring
    rw [heq, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hs : ‖∑ t ∈ range N, (stridedEdgeBlockSum edges r0 h c M t - stridedFullBlockSum edges h c M t)‖ ≤
        (N : ℝ) * ((R0 : ℝ) * D) := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _t ∈ range N, (R0 : ℝ) * D :=
          sum_le_sum (fun t _ => stridedEdgeBlockSum_error edges r0 h c M R0 t D hD hr hc)
        _ = _ := by simp
    have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
    have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
    calc
      _ ≤ ((N : ℝ) * ((R0 : ℝ) * D) / M) / N :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs hMr.le) hNr.le
      _ = _ := by field_simp
  calc
    _ ≤ ‖((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) /
        (N : ℂ) - T / (N : ℂ)‖ + ‖(T - positivePrefix F N) / (N : ℂ)‖ := by
      have heq : ((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) /
          (N : ℂ) - positivePrefix F N / (N : ℂ) =
          (((∑ t ∈ range N, stridedEdgeBlockSum edges r0 h c M t) / (M : ℂ)) /
            (N : ℂ) - T / (N : ℂ)) + (T - positivePrefix F N) / (N : ℂ) := by ring
      rw [heq]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add hblock htranslate

lemma stridedEdgeBlockSum_norm_average_le {E : Type*} [Fintype E]
    (r0 : E → ℕ) (h : ℕ) (c : E → ℕ → ℂ) (M N : ℕ) :
    ‖((∑ t ∈ range N, stridedEdgeBlockSum univ r0 h c M t) / (M : ℂ)) / (N : ℂ)‖ ≤
      uniformAverage (fun t : Fin N => ‖stridedEdgeBlockSum univ r0 h c M t.val‖) / M := by
  simp only [norm_div, Complex.norm_natCast]
  calc
    _ ≤ ((∑ t ∈ range N, ‖stridedEdgeBlockSum univ r0 h c M t‖) / (M : ℝ)) / N := by
      gcongr
      exact norm_sum_le _ _
    _ = _ := by
      rw [uniformAverage, Fintype.card_fin, Fin.sum_univ_eq_sum_range
        (fun t => ‖stridedEdgeBlockSum univ r0 h c M t‖) N]
      ring

theorem strided_block_form_bound {E : Type*} [Fintype E]
    (r0 : E → ℕ) (h : ℕ) (c : E → ℕ → ℂ) (A : ℕ → ℂ)
    (M R0 N : ℕ) (hM : 0 < M) (hN : 0 < N) (L B D : ℝ)
    (hL : 0 < L) (hD : 0 ≤ D) (hr : ∀ e, r0 e ≤ R0)
    (hrow : ∀ n : ℕ, 0 < n → (∑ e : E, ‖c e n‖) ≤ D)
    (hA : ∀ t, A t = (2 * (L : ℂ)) * stridedEdgeBlockSum univ r0 h c M t)
    (havg : uniformAverage (fun t : Fin N => ‖A t.val‖) ≤ B) :
    ‖positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)‖ ≤
      B / (2 * L * M) + (R0 : ℝ) / M * D + 2 * ((h * M : ℕ) : ℝ) / N * D := by
  have he : uniformAverage (fun t : Fin N => ‖A t.val‖) =
      (2 * L) * uniformAverage (fun t : Fin N => ‖stridedEdgeBlockSum univ r0 h c M t.val‖) := by
    simp only [hA, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    unfold uniformAverage
    rw [← mul_sum]
    ring
  have hb : uniformAverage (fun t : Fin N => ‖stridedEdgeBlockSum univ r0 h c M t.val‖) ≤ B / (2 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * L)).mpr
    rw [mul_comm, ← he]
    exact havg
  have herr := stridedEdgeBlockSum_error_bound univ r0 h c M R0 N hM hN D hD
    (fun e _ => hr e) hrow
  let Z := ((∑ t ∈ range N, stridedEdgeBlockSum univ r0 h c M t) / (M : ℂ)) / (N : ℂ)
  have hZ : ‖Z‖ ≤ B / (2 * L * M) := by
    apply (stridedEdgeBlockSum_norm_average_le r0 h c M N).trans
    calc
      _ ≤ (B / (2 * L)) / M := div_le_div_of_nonneg_right hb (Nat.cast_nonneg _)
      _ = _ := by ring
  have ht := norm_sub_le Z
    (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ))
  have hid : Z - (Z - positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ)) =
      positivePrefix (fun n => ∑ e : E, c e n) N / (N : ℂ) := by ring
  rw [hid] at ht
  dsimp only [Z] at ht hZ
  linarith

lemma strided_block_endpoint_sum (M h r0 : ℕ) (hh : 0 < h) (i : Fin M) (c : ℤ) (F : ℤ → ℂ) :
    (∑ j : Fin M, if ((h * j.val : ℕ) : ℤ) + c = ((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ)
      then F (((h * j.val : ℕ) : ℤ) + c) else 0) =
      if i.val + r0 < M then F (((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ)) else 0 := by
  by_cases hi : i.val + r0 < M
  · let j0 : Fin M := ⟨i.val + r0, hi⟩
    have he (j : Fin M) :
        ((h * j.val : ℕ) : ℤ) + c = ((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ) ↔ j = j0 := by
      constructor
      · intro hj
        apply Fin.ext
        dsimp only [j0]
        have hnat : h * j.val = h * (i.val + r0) := by
          have : ((h * j.val : ℕ) : ℤ) = ((h * (i.val + r0) : ℕ) : ℤ) := by
            push_cast at hj ⊢; linarith
          exact_mod_cast this
        exact Nat.eq_of_mul_eq_mul_left hh hnat
      · rintro rfl
        dsimp only [j0]
        push_cast; ring
    simp only [he, sum_ite_eq', mem_univ, ite_true, hi]
    congr 1
    dsimp [j0]
    ring
  · have he (j : Fin M) :
        ((h * j.val : ℕ) : ℤ) + c ≠ ((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ) := by
      intro hj
      have hnat : h * j.val = h * (i.val + r0) := by
        have : ((h * j.val : ℕ) : ℤ) = ((h * (i.val + r0) : ℕ) : ℤ) := by
          push_cast at hj ⊢; linarith
        exact_mod_cast this
      have hjEq : j.val = i.val + r0 := Nat.eq_of_mul_eq_mul_left hh hnat
      have hjM := j.isLt
      omega
    simp only [he, ↓reduceIte, sum_const_zero, hi]

lemma strided_block_supported_edge_sum (M h r0 : ℕ) (hh : 0 < h) (c : ℤ) (F : ℤ → ℤ → ℂ)
    (hsupport : ∀ n m : ℤ, m ≠ n + ((h * r0 : ℕ) : ℤ) → F n m = 0) (i : Fin M) :
    (∑ j : Fin M, F (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c)) =
      if i.val + r0 < M then
        F (((h * i.val : ℕ) : ℤ) + c) (((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ))
      else 0 := by
  have he (j : Fin M) :
      F (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c) =
      if ((h * j.val : ℕ) : ℤ) + c = ((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ) then
        F (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c) else 0 := by
    split_ifs with hcond
    · rfl
    · exact hsupport _ _ hcond
  calc
    _ = ∑ j : Fin M, if ((h * j.val : ℕ) : ℤ) + c = ((h * i.val : ℕ) : ℤ) + c + ((h * r0 : ℕ) : ℤ)
        then F (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c) else 0 :=
      sum_congr rfl (fun j _ => he j)
    _ = _ := strided_block_endpoint_sum M h r0 hh i c (F (((h * i.val : ℕ) : ℤ) + c))

theorem strided_directed_block_form_eq {E : Type*} [Fintype E] (r0 : E → ℕ) (h : ℕ) (hh : 0 < h)
    (F : E → ℤ → ℤ → ℂ)
    (hsupport : ∀ (e : E) (n m : ℤ), m ≠ n + ((h * r0 e : ℕ) : ℤ) → F e n m = 0) (M t : ℕ) :
    (∑ e : E, ∑ i : Fin M, ∑ j : Fin M,
      F e (((h * i.val : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ))
          (((h * j.val : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ))) =
      stridedEdgeBlockSum univ r0 h (fun e n => F e n ((n : ℤ) + ((h * r0 e : ℕ) : ℤ))) M t := by
  let g (i : ℕ) := ∑ e : E, if i + r0 e < M then
    F e (((h * i : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ))
        (((h * i : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ) + ((h * r0 e : ℕ) : ℤ)) else 0
  calc
    _ = ∑ i : Fin M, ∑ e : E, ∑ j : Fin M,
        F e (((h * i.val : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ))
            (((h * j.val : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ)) := sum_comm
    _ = ∑ i : Fin M, g i.val := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      exact strided_block_supported_edge_sum M h (r0 e) hh ((t + 1 + h : ℕ) : ℤ) (F e) (hsupport e) i
    _ = ∑ i ∈ range M, g i := Fin.sum_univ_eq_sum_range g M
    _ = _ := by
      unfold stridedEdgeBlockSum g
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro e _
      have he : i + r0 e < M ↔ i + 1 + r0 e ≤ M := by omega
      have hsite : (((h * i : ℕ) : ℤ) + ((t + 1 + h : ℕ) : ℤ)) =
          ((t + 1 + h * (i + 1) : ℕ) : ℤ) := by
        push_cast; ring
      simp only [he, hsite]

noncomputable def stridedPrimeBlockCompression {J : ℕ} (P : Fin J → Finset ℕ)
    (M : ℕ) (Q : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (g : ℤ → ℝ) (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (c : ℤ) :
    EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin M) :=
  let B := primeFamilyGraphOperator (fun j (p : P j) => p.val) (fun _ _ => 0)
    (fun i : Fin M => ((h * i.val : ℕ) : ℤ) + c) Q u eligible g L K extra h
    (fun _ i j => True ∧ keep (((h * i.val : ℕ) : ℤ) + c) ∧ keep (((h * j.val : ℕ) : ℤ) + c))
  let proj := coordinateProjection (fun i : Fin M =>
    (actualPaddingDegree (univ.biUnion P) (((h * i.val : ℕ) : ℤ) + c) : ℝ) ≤ 6 * W * J)
  proj * (∑ d, B d) * proj

theorem stridedPrimeBlockCompression_retained_identity {J : ℕ} (P : Fin J → Finset ℕ)
    (hprime : ∀ j, ∀ p ∈ P j, p.Prime)
    (hdisjoint : ∀ j l, l ≠ j → Disjoint (P j) (P l))
    (M : ℕ) (Q Qp : Finset ℕ) (u : ℕ → ℝ) (eligible : ℕ → ℕ → Prop)
    (L K W : ℝ) (extra : ℕ → ℤ → Prop) (h : ℕ)
    (keep : ℤ → Prop) (c : ℤ) :
    let v := paddingTestVector Qp L (fun i : Fin M => ((h * i.val : ℕ) : ℤ) + c) integerLiouville
    inner ℂ v (stridedPrimeBlockCompression P M Q u eligible (actualPaddingVertex Qp)
      L K W extra h keep c v) =
      (2 * (L : ℂ)) * ∑ e : ((j : Fin J) → P j) × Q, ∑ i : Fin M, ∑ j : Fin M,
        retainedPrimeEdge P Q Qp u eligible L K W extra h (fun _ _ _ => True) keep e
          (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c) := by
  dsimp only
  have hg : ∀ (d : ℕ) (i j : Fin M),
      (True ∧ keep (((h * i.val : ℕ) : ℤ) + c) ∧ keep (((h * j.val : ℕ) : ℤ) + c)) ↔
      (True ∧ keep (((h * j.val : ℕ) : ℤ) + c) ∧ keep (((h * i.val : ℕ) : ℤ) + c)) := by
    intro _ _ _
    tauto
  have hi := projected_prime_liouville_quadratic P hprime hdisjoint
    (fun i : Fin M => ((h * i.val : ℕ) : ℤ) + c) Q Qp u eligible L K W extra h
    (fun _ i j => True ∧ keep (((h * i.val : ℕ) : ℤ) + c) ∧ keep (((h * j.val : ℕ) : ℤ) + c)) hg
  dsimp only at hi
  rw [stridedPrimeBlockCompression, hi]
  congr 1
  have hs := sum_gated_edges (D := (j : Fin J) → P j) (V := Fin M) Q
    (fun _ i j => True ∧ keep (((h * i.val : ℕ) : ℤ) + c) ∧ keep (((h * j.val : ℕ) : ℤ) + c))
    (fun d q i j => retainedLiouvilleEdge Q u (eligible (∏ k, (d k).val))
      (actualPaddingVertex Qp) (centeredTuple (∏ k, (d k).val).primeFactors) L K
      (extra (∏ k, (d k).val))
      (fun n => (actualPaddingDegree (univ.biUnion P) n : ℝ) ≤ 6 * W * J ∧
        actualPaddingDegreeCut Qp L n) h (∏ k, (d k).val) q
      (((h * i.val : ℕ) : ℤ) + c) (((h * j.val : ℕ) : ℤ) + c))
  refine hs.trans ?_
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold retainedPrimeEdge
  split_ifs <;> rfl

noncomputable def stridedBaseStep {J : ℕ} {P : Fin J → Finset ℕ}
    {Q : Finset ℕ} (eligible : ℕ → ℕ → Prop)
    (e : ((j : Fin J) → P j) × Q) : ℕ :=
  if eligible (∏ j, (e.1 j).val) e.2.val then e.2.val * ∏ j, (e.1 j).val else 0

lemma retainedPrimeStep_eq_mul_stridedBaseStep {J : ℕ} {P : Fin J → Finset ℕ}
    {Q : Finset ℕ} (eligible : ℕ → ℕ → Prop) (h : ℕ)
    (e : ((j : Fin J) → P j) × Q) :
    retainedPrimeStep eligible h e = h * stridedBaseStep eligible e := by
  unfold retainedPrimeStep stridedBaseStep
  split_ifs <;> ring

lemma stridedBaseStep_le {J : ℕ} {P : Fin J → Finset ℕ} {Q : Finset ℕ}
    {L η : ℝ} {eligible : ℕ → ℕ → Prop}
    (hη : 0 < η) (hηone : η ≤ 1)
    (heligible : ∀ d q, eligible d q → PaddingPairEligible L η d q)
    (e : ((j : Fin J) → P j) × Q) :
    stridedBaseStep eligible e ≤ ⌊Real.exp (100 * L + 1)⌋₊ := by
  unfold stridedBaseStep
  split_ifs with he
  · rw [mul_comm]
    exact paddingPairEligible_product_upper hη hηone (heligible _ _ he)
  · exact Nat.zero_le _

lemma progressionEdgeGate_one_eq_true (h d q : ℕ) (n : ℤ) :
    progressionEdgeGate h 1 0 d n (n + (h * q * d : ℕ)) := by
  refine ⟨q, Or.inl ⟨rfl, ?_⟩⟩
  exact Int.modEq_one

lemma canonicalRetainedPrefix_one_eq_true_gate (s : ℕ) (W L : ℝ)
    (eligible : ℕ → ℕ → Prop) (hL : 1 ≤ L) (hW : 1 ≤ W) (N : ℕ) :
    let E : Finset ℕ := {2}
    let J := primeSupplyCount W L
    let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
    let Qp := paddingPrimeSupply E L
    let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
    let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
    let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
      (fun d q => (d, q) ∈ data.pairs) z
    canonicalRetainedPrefix (2 ^ s) 1 0 E W L eligible hL hW (dyadicExcluded_dvd s) N =
      retainedPrimePrefix P Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
        L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L)
        (2 ^ s) (fun _ _ _ => True) keep N := by
  dsimp only
  unfold canonicalRetainedPrefix retainedPrimePrefix positivePrefix
  dsimp only
  congr 1
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro e _
  unfold retainedPrimeEdge
  have hg : progressionEdgeGate (2 ^ s) 1 0 (∏ j, (e.1 j).val) ((v + 1 : ℕ) : ℤ)
      (((v + 1 : ℕ) : ℤ) + (2 ^ s * e.2.val * ∏ j, (e.1 j).val : ℕ)) :=
    progressionEdgeGate_one_eq_true (2 ^ s) (∏ j, (e.1 j).val) e.2.val ((v + 1 : ℕ) : ℤ)
  simp only [hg, true_and]

theorem ModFiveThetaInput.eventually_strided_prime_word_comparison
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let B := ⌊Real.exp L⌋₊
      let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
        (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ (w : ColumnPrimeAssignment J (2 * ⌊L⌋₊) P) (forward : Fin (2 * ⌊L⌋₊) → Bool)
        (padding : Fin (2 * ⌊L⌋₊) → Q),
      wordDisplacement (2 ^ s) (columnTupleWord w forward (fun i => (padding i).val)) = 0 →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      |uniformAverage (fun x : Fin N => scalarWalkProduct (2 ^ s) weight (a + 1 * x.val)
          (columnTupleWord w forward (fun i => (padding i).val))) -
        (data.residueLaw B hB).average (fun r => scalarWalkProduct (2 ^ s) weight (data.residueOrigin r)
          (columnTupleWord w forward (fun i => (padding i).val)))| ≤ Real.exp (-(L ^ 9)) := by
  obtain ⟨A, hA, hcompare⟩ := hBr.eventually_actual_affine_word_comparison
  refine ⟨A, hA, ?_⟩
  intro W hW
  let E : Finset ℕ := {2}
  filter_upwards [hcompare, hprime.eventually_actual_pool_masses E W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hcompare hmasses hlarge
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  have hpool : (data.P ∪ data.Q).Nonempty := by
    by_contra hn
    have hempty : data.P = ∅ := not_nonempty_iff_eq_empty.mp
      (fun hp => hn (hp.mono subset_union_left))
    have hp := hmasses.2.2.1
    change 1 ≤ primeHarmonicMass data.P at hp
    rw [hempty] at hp
    norm_num [primeHarmonicMass] at hp
  have hdegree := prime_trace_degree_budget W L hW hL
  have hlog : Real.log L ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hJM : ((J + ⌊100 * Real.log L⌋₊ : ℕ) : ℝ) ≤ L ^ 2 :=
    hdegree.1.trans (by nlinarith)
  have hs : (⌊L ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ L := by
    apply (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1 / 10 : ℝ) ≤ 1 by norm_num)
  have hk : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hkpos : 0 < ⌊L⌋₊ := by
    apply (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr
    simpa using hL
  have hRL : ((2 * ⌊L⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hJ : (J : ℝ) ≤ L / 2 := by
    have hc := primeSupplyCount_mul_bound W L (by linarith) hL
    change (J : ℝ) * (6 * W) ≤ (1 / 200 : ℝ) * Real.log L at hc
    have hj : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hRJ : ((2 * ⌊L⌋₊ * J : ℕ) : ℝ) ≤ L ^ 2 := by
    push_cast
    nlinarith [mul_le_mul hk hJ (Nat.cast_nonneg J) (by linarith : 0 ≤ L)]
  have hpair : (data.pairs.card : ℝ) ≤ Real.exp (101 * L) :=
    actualProhibitedPrimeFamily_pairs_card (2 ^ s) J ⌊100 * Real.log L⌋₊ E
      (L ^ (199 / 200 : ℝ)) W L η eligible (Real.rpow_nonneg (by linarith) _)
      (by linarith) (dyadicExcluded_dvd s) hL hη hηone he
  intro w forward padding hclosed a N hN
  have hq : Q ⊆ retainedPrimeDivisors data.Q := fun q hq => (mem_filter.mp hq).1
  exact hcompare (2 ^ s) J ⌊100 * Real.log L⌋₊ (2 * ⌊L⌋₊) ⌊L ^ (1 / 10 : ℝ)⌋₊
    ⌊Real.exp L⌋₊ data hB hpool (Nat.floor_le (Real.exp_pos _).le) hs hJM hpair
    (by omega) hRL hRJ Q hq P w forward (fun i => (padding i).val)
    (centeredPrimeBands_prime E _ W J)
    (centeredPrimeBands_disjoint E _ W J (Real.rpow_nonneg (by linarith) _) (by linarith))
    (fun i => (show (((padding i).val.primeFactors.card : ℕ) : ℝ) ≤
      (⌊100 * Real.log L⌋₊ : ℝ) by exact_mod_cast (mem_filter.mp (padding i).property).2).trans hdegree.2)
    (actualColumnLabel data (fun j => centeredPrimeBand_subset_pool E _ W J j) w)
    (fun _ _ => rfl) hclosed (fun d q => (d, q) ∈ data.pairs) (Real.exp (4 * J)) a 1 N
    (fun p _ => Nat.coprime_one_left p) hN

theorem ModFiveThetaInput.eventually_strided_interval_matrix_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
        (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => matrixFrobeniusSq
        (shiftMatrix (stridedPrimeBlockEmbedding (P := P) (2 ^ s) ⌈Real.exp (103 * L)⌉₊)
          (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
          (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
            (fun t n => weight t (n + (a + x.val : ℕ)))) ^ ⌊L⌋₊)) ≤
        (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J) ^ (2 * ⌊L⌋₊) + 1 := by
  obtain ⟨A, hA, hword⟩ := hprime.eventually_strided_prime_word_comparison hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  let E : Finset ℕ := {2}
  filter_upwards [hword W hW, hprime.eventually_strided_block_trace_uniform W hW,
    eventually_ge_atTop (4800 : ℝ)] with L hword htrace hlarge
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let hB := canonicalTraceFamily_residue_bound (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
    (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
    (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
  let D := (j : Fin J) → P j
  let M := ⌈Real.exp (103 * L)⌉₊
  let V := D × Fin M
  let embed : V → D × ℤ := stridedPrimeBlockEmbedding (2 ^ s) M
  let tuple : D → ℕ := fun d => ∏ j, (d j).val
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hP (j : Fin J) : P j ⊆ data.P := centeredPrimeBand_subset_pool E _ W J j
  have hsq (q : ℕ) (hq : q ∈ Q) : Squarefree q :=
    retainedPrimeDivisor_squarefree Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  have hpool (q : ℕ) (hq : q ∈ Q) : q.primeFactors ⊆ data.Q :=
    retainedPrimeDivisor_factors Qp (fun _ hp => paddingPrimeSupply_prime hp) (mem_filter.mp hq).1
  intro a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hcompare := physicalMatrix_moment_comparison embed
    (stridedPrimeBlockEmbedding_injective (2 ^ s) M (by positivity)) Q tuple (2 ^ s)
    (fun _ _ _ => True) weight
    (maskedSignedIntegerWeight_flip Q actualPaddingCoefficient _ _ _ _ _ _ (2 ^ s) _)
    (FiniteLaw.uniform (Fin N)) (data.residueLaw ⌊Real.exp L⌋₊ hB)
    (fun x => (a + x.val : ℕ)) data.residueOrigin ⌊L⌋₊ (Real.exp (-(L ^ 9)))
    (Real.exp_pos _).le ?_
  · rw [FiniteLaw.uniform_average] at hcompare
    have herr := trace_interval_error_le_one L ⌊L⌋₊ (Fintype.card V)
      (Fintype.card (D × (Q × Bool))) hlarge (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (actual_prime_block_dimension E W L hW hL)
      (actual_prime_alphabet_size E W L hW hlarge)
    have hupper := htrace hL η hη hηone eligible he s
    have hdiff := (le_abs_self _).trans (hcompare.trans herr)
    dsimp only [embed, V, D, tuple, M, weight, data, Q, Qp, P, J] at hdiff
    linarith
  · intro i b c hend
    let enc := closedTraceEncoding Q (b, c)
    have hclosed : wordDisplacement (2 ^ s) (columnTupleWord enc.2.1 enc.1 (fun j => (enc.2.2 j).val)) = 0 := by
      rw [closedTraceEncoding_word]
      exact integer_closed_word_displacement Q tuple (2 ^ s) (embed i) b c hend
    have hw := hword s hL η hη hηone eligible he enc.2.1 enc.1 enc.2.2 hclosed
      (a + 2 ^ s * i.2.val) N hN
    rw [closedTraceEncoding_word] at hw
    have ht := data.residue_average_translate hB
      (fun n => scalarWalkProduct (2 ^ s) weight n (integerClosedWordCode Q tuple (b, c)))
      (fun n m hnm => scalarWalkProduct_residue_congr (data.P ∪ data.Q) (2 ^ s) weight _
        (fun t ht z z' hz => primeClosedPair_residue_congr data hB hP hprimeP hdisjoint
          ⌊L ^ (1 / 10 : ℝ)⌋₊ Q actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs)
          (actualPaddingVertex Qp) L (Real.exp (4 * J)) (fun _ => actualPaddingDegreeCut Qp L)
          hsq hpool (actualPaddingVertex_residue_congr Qp)
          (fun _ n m hnm => actualPaddingDegreeCut_residue_congr Qp L n m hnm)
          b c t ht z z' (fun p => hz p.val p.property)) n m (fun p hp => hnm ⟨p, hp⟩))
      (embed i).2
    have havg : (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
        scalarWalkProduct (2 ^ s) weight ((embed i).2 + data.residueOrigin r)
          (integerClosedWordCode Q tuple (b, c))) =
        (data.residueLaw ⌊Real.exp L⌋₊ hB).average (fun r =>
          scalarWalkProduct (2 ^ s) weight (data.residueOrigin r)
            (integerClosedWordCode Q tuple (b, c))) := by
      simpa only [add_comm (embed i).2] using ht
    rw [FiniteLaw.uniform_average, havg]
    simpa only [embed, stridedPrimeBlockEmbedding, one_mul, Nat.cast_add, add_assoc,
      Nat.cast_mul, add_left_comm (a : ℤ)] using hw

theorem ModFiveThetaInput.eventually_strided_spectral_tail_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let weight := maskedSignedIntegerWeight Q actualPaddingCoefficient
        (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
        (fun d => centeredTuple d.primeFactors) L (Real.exp (4 * J))
        (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
        (fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ (fun d q => (d, q) ∈ data.pairs) z)
      let matrix := fun c : ℤ => shiftMatrix
        (stridedPrimeBlockEmbedding (P := P) (2 ^ s) ⌈Real.exp (103 * L)⌉₊)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
          (fun t n => weight t (n + c)))
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J)) <
          realMatrixSpectralRadius (matrix (a + x.val : ℕ)) then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htrace⟩ := hprime.eventually_strided_interval_matrix_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  filter_upwards [htrace W hW] with L htrace
  intro s hL η hη hηone eligible he
  dsimp only
  intro a N hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := (Real.exp_pos _).trans_le hN
    exact_mod_cast this
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hk : 0 < ⌊L⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ L)).mpr (by simpa using hL)
  have hsqrt : 1 ≤ Real.sqrt W := by simpa using Real.sqrt_le_sqrt hW
  have hbase : 1 ≤ Real.exp (4 * (primeSupplyCount W L : ℝ)) *
      (2 * Real.exp 150 * Real.sqrt W) ^ primeSupplyCount W L := by
    have hinner : 1 ≤ 2 * Real.exp 150 * Real.sqrt W := by
      have hx : 1 ≤ 2 * Real.exp 150 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 150 by norm_num)]
      simpa only [one_mul] using mul_le_mul hx hsqrt zero_le_one (by positivity)
    simpa only [one_mul] using mul_le_mul
      (Real.one_le_exp (show 0 ≤ 4 * (primeSupplyCount W L : ℝ) by positivity))
      (one_le_pow₀ hinner) zero_le_one (Real.exp_pos _).le
  have hm := htrace s hL η hη hηone eligible he a N hN
  rw [← FiniteLaw.uniform_average] at hm
  have ht := (FiniteLaw.uniform (Fin N)).matrix_spectral_tail_add_one _ ⌊L⌋₊ hk _ hbase hm
  simpa only [FiniteLaw.probability, FiniteLaw.uniform_average] using ht

theorem ModFiveThetaInput.eventually_strided_compression_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      uniformAverage (fun x : Fin N => if
        3 * (Real.exp 1 * (2 * (Real.exp (4 * J) *
          (2 * Real.exp 150 * Real.sqrt W) ^ J))) <
        ‖stridedPrimeBlockCompression P ⌈Real.exp (103 * L)⌉₊ Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L (Real.exp (4 * J)) W (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep
          (a + x.val : ℕ)‖ then (1 : ℝ) else 0) ≤
        Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨A, hA, htail⟩ := hprime.eventually_strided_spectral_tail_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  let E : Finset ℕ := {2}
  filter_upwards [htail W hW, hprime.eventually_actual_pool_masses E W hW] with L htail hmass
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let M := ⌈Real.exp (103 * L)⌉₊
  have hbounds := actual_spectral_scale_bounds J K W (Real.exp_pos _).le hW
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  have hsite_inj : Function.Injective (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ)) := by
    intro i j hij
    dsimp only at hij
    apply Fin.ext
    have hnat : 2 ^ s * i.val = 2 ^ s * j.val := by exact_mod_cast hij
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hnat
  intro a N hN
  have ht := htail s hL η hη hηone eligible he a N hN
  apply le_trans _ ht
  unfold uniformAverage
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  by_cases hr : R < realMatrixSpectralRadius
      (shiftMatrix (stridedPrimeBlockEmbedding (P := P) (2 ^ s) M)
        (integerShiftNext Q (fun d => ∏ j, (d j).val) (2 ^ s))
        (physicalShiftWeight Q (fun d => ∏ j, (d j).val) (2 ^ s) (fun _ _ _ => True)
          (fun t n => maskedSignedIntegerWeight Q actualPaddingCoefficient
            (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
            (fun d => centeredTuple d.primeFactors) L K
            (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep t
            (n + (a + x.val : ℕ)))))
  · change (if _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_left hr]
    split_ifs <;> norm_num
  · have hc := prime_physical_compression P hprimeP hdisjoint
      (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ)) hsite_inj Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) (fun _ _ _ => Iff.rfl)
      keep (a + x.val : ℕ)
      (by linarith) (Real.exp_pos _).le (fun q _ => actualPaddingCoefficient_nonneg q)
      (actualPaddingVertex_pos Qp) hV R hbounds.1 hbounds.2.1 hbounds.2.2
      (le_of_not_gt hr)
    change ‖stridedPrimeBlockCompression P M Q actualPaddingCoefficient
      (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp) L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep (a + x.val : ℕ)‖ ≤ 3 * R at hc
    change (if 3 * R < _ then (1 : ℝ) else 0) ≤ if R < _ then 1 else 0
    rw [ite_eq_right (not_lt.mpr hc), ite_eq_right hr]

theorem ModFiveThetaInput.eventually_strided_testing_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
      let Qp := paddingPrimeSupply E L
      let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
      let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
      let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
        (fun d q => (d, q) ∈ data.pairs) z
      ∀ f : ℤ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      ∀ a N : ℕ, Real.exp (L ^ A / 2) ≤ (N : ℝ) →
      let M := ⌈Real.exp (103 * L)⌉₊
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      uniformAverage (fun x : Fin N =>
        let v := paddingTestVector Qp L
          (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ) + (a + x.val : ℕ)) f
        ‖inner ℂ v (stridedPrimeBlockCompression P M Q actualPaddingCoefficient
          (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
          L K W (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep
          (a + x.val : ℕ) v)‖) ≤
        (3 * R) * (2 * M * paddingTiltNormalizer Qp) +
          ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
            Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
  obtain ⟨Ac, hAc, hcomp⟩ := hprime.eventually_strided_compression_uniform hBr
  obtain ⟨Av, hAv, hnorm⟩ := hBr.eventually_padding_test_norm
  refine ⟨Ac + Av, by omega, ?_⟩
  intro W hW
  let E : Finset ℕ := {2}
  filter_upwards [hcomp W hW, hnorm, hprime.eventually_actual_pool_masses E W hW]
    with L hcomp hnorm hmass
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊
    (fun d q => (d, q) ∈ data.pairs) z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hprimeP := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hdisjoint := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  intro f hf a N hN
  have hNc : Real.exp (L ^ Ac / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_right Ac Av)) (by norm_num))).trans hN
  have hNv : Real.exp (L ^ Av / 2) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (pow_le_pow_right₀ hL (Nat.le_add_left Av Ac)) (by norm_num))).trans hN
  have hNpos : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  let : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let T (x : Fin N) := stridedPrimeBlockCompression P M Q actualPaddingCoefficient
    (fun d q => (d, q) ∈ data.pairs) (actualPaddingVertex Qp)
    L K W (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep (a + x.val : ℕ)
  let v (x : Fin N) := paddingTestVector Qp L
    (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ) + (a + x.val : ℕ)) f
  have hb := hcomp s hL η hη hηone eligible he a N hNc
  have hv := hnorm Qp (fun p hp => paddingPrimeSupply_prime hp)
    (fun p hp => paddingPrimeSupply_bounds E L hp)
    (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ)) f hf a N hNv
  have hv' : uniformAverage (fun x : Fin N => ‖v x‖ ^ 2) ≤
      2 * M * paddingTiltNormalizer Qp := by
    simpa only [v, add_comm ((a + _ : ℕ) : ℤ), Fintype.card_fin] using hv
  have htest := (FiniteLaw.uniform (Fin N)).average_operator_test T v
    (3 * R) ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L))
    (2 * M * paddingTiltNormalizer Qp) (Real.exp (-(2 * ⌊L⌋₊ : ℕ)))
    (by positivity) (by positivity) ?_ ?_ ?_
  · simpa only [FiniteLaw.uniform_average, T, v, R, K, M, keep, data, Q, Qp, P, J] using htest
  · simpa only [FiniteLaw.uniform_average] using hv'
  · simpa only [FiniteLaw.probability, FiniteLaw.uniform_average, T, R, K, M, keep, data, Q, Qp, P, J] using hb
  · intro x _
    have hsite_inj : Function.Injective
        (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ) + (a + x.val : ℕ)) := by
      intro i j hij
      apply Fin.ext
      have hnat : 2 ^ s * i.val = 2 ^ s * j.val := by exact_mod_cast add_right_cancel hij
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hnat
    have ht := projected_padding_graph_test P hprimeP hdisjoint
      (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ) + (a + x.val : ℕ)) hsite_inj
      Q Qp actualPaddingCoefficient (fun d q => (d, q) ∈ data.pairs) L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s)
      (fun _ i j => True ∧ keep (((2 ^ s * i.val : ℕ) : ℤ) + (a + x.val : ℕ)) ∧
        keep (((2 ^ s * j.val : ℕ) : ℤ) + (a + x.val : ℕ)))
      (by linarith) (Real.exp_pos _).le (by linarith)
      (fun q _ => actualPaddingCoefficient_nonneg q) hV f hf
    simpa only [stridedPrimeBlockCompression, T, v, Fintype.card_fin] using ht

lemma strided_retained_boundary_error_bound (L D h M N X : ℝ)
    (hL : 16 ≤ L) (hD0 : 0 ≤ D) (_hh0 : 0 ≤ h) (hX : 0 < X)
    (hD : D ≤ Real.exp (L / 4))
    (hMlo : Real.exp (103 * L) ≤ M) (hMhi : M ≤ 2 * Real.exp (103 * L))
    (hNlo : X / 2 ≤ N) (hhX : h ≤ X * Real.exp (-105 * L)) :
    1 * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) +
        Real.exp (100 * L + 1) / M * D + 2 * (h * M) / N * D ≤
      3 * Real.exp (-L) := by
  have hMp : 0 < M := (Real.exp_pos _).trans_le hMlo
  have hNp : 0 < N := by linarith
  have hfloor := Nat.lt_floor_add_one L
  have htail : Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-(3 * L / 2)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hfirst : 1 * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) ≤ Real.exp (-L) := by
    have hone : (1 : ℝ) ≤ Real.exp (L / 4) := Real.one_le_exp (by linarith)
    calc
      _ ≤ Real.exp (L / 4) * Real.exp (L / 4) * Real.exp (-(3 * L / 2)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hsecond : Real.exp (100 * L + 1) / M * D ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp (100 * L + 1) / Real.exp (103 * L) * Real.exp (L / 4) := by gcongr
      _ = Real.exp (1 - 11 * L / 4) := by
        rw [← Real.exp_sub, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have height : (8 : ℝ) ≤ Real.exp (L / 2) := by
    have hx := Real.add_one_le_exp (L / 2)
    linarith
  have hthird : 2 * (h * M) / N * D ≤ Real.exp (-L) := by
    have hhN : h / N ≤ 2 * Real.exp (-105 * L) := by
      calc
        h / N ≤ (X * Real.exp (-105 * L)) / (X / 2) :=
          div_le_div₀ (by positivity) hhX (by linarith) hNlo
        _ = 2 * Real.exp (-105 * L) := by field_simp
    have hstep : 2 * (h * M) / N * D = 2 * (h / N) * M * D := by ring
    rw [hstep]
    calc
      2 * (h / N) * M * D ≤ 2 * (2 * Real.exp (-105 * L)) * (2 * Real.exp (103 * L)) * Real.exp (L / 4) := by
        gcongr
      _ = 8 * Real.exp (-7 * L / 4) := by
        rw [show 2 * (2 * Real.exp (-105 * L)) * (2 * Real.exp (103 * L)) * Real.exp (L / 4) =
          8 * (Real.exp (-105 * L) * Real.exp (103 * L) * Real.exp (L / 4)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      _ ≤ Real.exp (L / 2) * Real.exp (-7 * L / 4) :=
        mul_le_mul_of_nonneg_right height (Real.exp_pos _).le
      _ = Real.exp (-5 * L / 4) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem ModFiveThetaInput.eventually_strided_retained_bin_uniform
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ A : ℕ, 1000 ≤ A ∧
      ∀ (W : ℝ) (hW : 1 ≤ W),
      ∀ᶠ L : ℝ in atTop,
      ∀ (s : ℕ) (hL : 1 ≤ L) (η : ℝ), 0 < η → η ≤ 1 →
      ∀ eligible : ℕ → ℕ → Prop,
      (∀ d q, eligible d q → PaddingPairEligible L η d q) →
      let E : Finset ℕ := {2}
      let J := primeSupplyCount W L
      let Qp := paddingPrimeSupply E L
      let K := Real.exp (4 * J)
      let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
      ∀ (X : ℝ) (N : ℕ), 0 < X → ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
        Real.exp (L ^ A / 2) ≤ (N : ℝ) → X / 2 ≤ (N : ℝ) →
      ‖canonicalRetainedPrefix (2 ^ s) 1 0 E W L eligible hL hW (dyadicExcluded_dvd s) N‖ ≤
        3 * paddingTiltNormalizer Qp * R / L + 3 * Real.exp (-L) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_strided_testing_uniform hBr
  refine ⟨A, hA, ?_⟩
  intro W hW
  let E : Finset ℕ := {2}
  filter_upwards [hb W hW, hprime.eventually_actual_pool_masses E W hW,
    eventually_retained_row_scale W hW, eventually_ge_atTop (212 : ℝ)]
    with L hb hmass hrow hlarge
  intro s hL η hη hηone eligible he
  dsimp only
  let J := primeSupplyCount W L
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let Qp := paddingPrimeSupply E L
  let Q := boundedPaddingDivisors Qp ⌊100 * Real.log L⌋₊
  let data := canonicalTraceFamily (2 ^ s) E W L eligible hL hW (dyadicExcluded_dvd s)
  let active := fun d q => (d, q) ∈ data.pairs
  let keep := fun z => ¬ProhibitedSite (2 ^ s) ⌊L ^ (1 / 10 : ℝ)⌋₊ active z
  let M := ⌈Real.exp (103 * L)⌉₊
  let K := Real.exp (4 * J)
  let R := Real.exp 1 * (2 * (K * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  let D := K / L * (5 : ℝ) ^ (400 * Real.log L) * (8 * W) ^ J
  intro X N hX hhX hN hNX
  have hLp : 0 < L := by linarith
  have hNp : 0 < N := by exact_mod_cast (Real.exp_pos _).trans_le hN
  have hMp : 0 < M := Nat.one_le_ceil_iff.mpr (Real.exp_pos _)
  have hMpr : (0 : ℝ) < M := by exact_mod_cast hMp
  have hMlo : Real.exp (103 * L) ≤ (M : ℝ) := Nat.le_ceil _
  have hMhi : (M : ℝ) ≤ 2 * Real.exp (103 * L) := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ Real.exp (103 * L) from (Real.exp_pos _).le)
    have he1 : 1 ≤ Real.exp (103 * L) := Real.one_le_exp (by linarith)
    dsimp only [M]; linarith
  have hp := centeredPrimeBands_prime E (L ^ (199 / 200 : ℝ)) W J
  have hd := centeredPrimeBands_disjoint E (L ^ (199 / 200 : ℝ)) W J
    (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hV : ∀ j, primeHarmonicMass (P j) ≤ 2 * W := fun j => (hmass.2.1 j).2.1
  let F (t : ℕ) : ℂ :=
    let v := paddingTestVector Qp L
      (fun i : Fin M => ((2 ^ s * i.val : ℕ) : ℤ) + ((t + 1 + 2 ^ s : ℕ) : ℤ)) integerLiouville
    inner ℂ v (stridedPrimeBlockCompression P M Q actualPaddingCoefficient active
      (actualPaddingVertex Qp) L K W (fun _ => actualPaddingDegreeCut Qp L)
      (2 ^ s) keep ((t + 1 + 2 ^ s : ℕ) : ℤ) v)
  let B := (3 * R) * (2 * M * paddingTiltNormalizer Qp) +
    ((M : ℝ) * (2 * K * (8 * W) ^ J) * (5 : ℝ) ^ (400 * Real.log L)) *
      Real.exp (-(2 * ⌊L⌋₊ : ℕ))
  have havg : uniformAverage (fun t : Fin N => ‖F t.val‖) ≤ B := by
    have ht := hb s hL η hη hηone eligible he integerLiouville integerLiouville_norm_le_one
      (1 + 2 ^ s) N hN
    have hshift (t : Fin N) : ((1 + 2 ^ s + t.val : ℕ) : ℤ) = ((t.val + 1 + 2 ^ s : ℕ) : ℤ) := by
      push_cast; ring
    simpa only [F, hshift] using ht
  have hF_eq (t : ℕ) :
      F t = (2 * (L : ℂ)) * stridedEdgeBlockSum univ (stridedBaseStep active) (2 ^ s)
        (fun e n => retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep e n
          ((n : ℤ) + ((2 ^ s * stridedBaseStep active e : ℕ) : ℤ))) M t := by
    unfold F
    rw [stridedPrimeBlockCompression_retained_identity P hp hd M Q Qp actualPaddingCoefficient
      active L K W (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) keep]
    rw [strided_directed_block_form_eq (stridedBaseStep active) (2 ^ s) (by positivity)]
    intro e n m hm
    rw [← retainedPrimeStep_eq_mul_stridedBaseStep] at hm
    exact retainedPrimeEdge_support_active P Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep e n m hm
  have hrow_bd (n : ℕ) (_hn : 0 < n) :
      (∑ e : ((j : Fin J) → P j) × Q,
        ‖retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep e n
          ((n : ℤ) + ((2 ^ s * stridedBaseStep active e : ℕ) : ℤ))‖) ≤ D := by
    simp only [← retainedPrimeStep_eq_mul_stridedBaseStep, retainedPrimeEdge_active_step_eq]
    exact retainedPrimeEdge_row_bound P hp hd Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep
      hLp (Real.exp_pos _).le (by linarith) (fun q _ => actualPaddingCoefficient_nonneg q) hV n
  have hstep_bd (e : ((j : Fin J) → P j) × Q) :
      stridedBaseStep active e ≤ ⌊Real.exp (100 * L + 1)⌋₊ :=
    stridedBaseStep_le hη hηone
      (fun d q hmem => he d q (canonicalTraceFamily_pair_eligible (2 ^ s) E W L eligible hL hW
        (dyadicExcluded_dvd s) d q hmem)) e
  have hblock := strided_block_form_bound (stridedBaseStep active) (2 ^ s)
    (fun e n => retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
      (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep e n
      ((n : ℤ) + ((2 ^ s * stridedBaseStep active e : ℕ) : ℤ)))
    F M ⌊Real.exp (100 * L + 1)⌋₊ N hMp hNp L B D
    hLp (by dsimp [D, K]; positivity) hstep_bd hrow_bd hF_eq havg
  have hrew :
      positivePrefix (fun n => ∑ e : ((j : Fin J) → P j) × Q,
        retainedPrimeEdge P Q Qp actualPaddingCoefficient active L K W
          (fun _ => actualPaddingDegreeCut Qp L) (2 ^ s) (fun _ _ _ => True) keep e n
          ((n : ℤ) + ((2 ^ s * stridedBaseStep active e : ℕ) : ℤ))) N / (N : ℂ) =
      canonicalRetainedPrefix (2 ^ s) 1 0 E W L eligible hL hW (dyadicExcluded_dvd s) N := by
    rw [canonicalRetainedPrefix_one_eq_true_gate s W L eligible hL hW N]
    unfold retainedPrimePrefix positivePrefix
    congr 1
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro e _
    rw [← retainedPrimeStep_eq_mul_stridedBaseStep, retainedPrimeEdge_active_step_eq]
  rw [hrew] at hblock
  have hnorm := block_test_normalization L K ((8 * W) ^ J)
    ((5 : ℝ) ^ (400 * Real.log L)) R (paddingTiltNormalizer Qp) M 1
    (Real.exp (-(2 * ⌊L⌋₊ : ℕ))) hLp.ne' hMpr.ne'
  have hBnorm : B / (2 * L * M) =
      3 * paddingTiltNormalizer Qp * R / L +
      1 * D * Real.exp (-(2 * ⌊L⌋₊ : ℕ)) := by
    dsimp only [B, D]
    simp only [one_mul, one_pow] at hnorm
    linarith
  have hR0 : (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) / M * D ≤ Real.exp (100 * L + 1) / M * D := by
    have hfl : (⌊Real.exp (100 * L + 1)⌋₊ : ℝ) ≤ Real.exp (100 * L + 1) :=
      Nat.floor_le (Real.exp_pos _).le
    gcongr
  have herr := strided_retained_boundary_error_bound L D ((2 ^ s : ℕ) : ℝ) M N X
    (by linarith) (by dsimp [D, K]; positivity) (Nat.cast_nonneg _) hX
    hrow hMlo hMhi hNX hhX
  have hcast : ((2 ^ s * M : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * (M : ℝ) := by push_cast; rfl
  rw [hBnorm, hcast] at hblock
  linarith

lemma strided_retained_spectral_scale (L W : ℝ) (J : ℕ) (B : ℝ)
    (hL : 0 < L) (hW : 0 < W) (_hB : 0 ≤ B)
    (hbins : B ≤ 101 * L / Real.exp (-(J : ℝ)))
    (hchoice : Real.exp 5 * ((2 * Real.exp 150) / Real.sqrt W) ≤ Real.exp (-1))
    (herr : L / Real.exp (-(J : ℝ)) * Real.exp (-L) ≤ Real.exp (-(J : ℝ))) :
    (6 * B * (1 : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) +
      6 * B * Real.exp (-L) ≤
        (1212 * Real.exp 1 + 606) * Real.exp (-(J : ℝ)) := by
  have hs : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW
  have hratio : (2 * Real.exp 150 * Real.sqrt W) / W =
      (2 * Real.exp 150) / Real.sqrt W := by
    apply (div_eq_div_iff hW.ne' hs.ne').mpr
    rw [mul_assoc, ← pow_two, Real.sq_sqrt hW.le]
  have hspec := quantitative_spectral_term (2 * Real.exp 150) W J (by positivity) hW hchoice
  have hmain : (6 * B * (1 : ℝ) ^ 2 / L) *
      ((Real.exp 1 * (2 * (Real.exp (4 * J) *
        (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) ≤
      1212 * Real.exp 1 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ (6 * (101 * L / Real.exp (-(J : ℝ))) * (1 : ℝ) ^ 2 / L) *
          ((Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J) := by gcongr
      _ = (1212 * Real.exp 1) *
          (Real.exp (5 * J) * ((2 * Real.exp 150) / Real.sqrt W) ^ J) := by
        have he : Real.exp (5 * (J : ℝ)) = Real.exp (4 * J) * Real.exp (J : ℝ) := by
          rw [← Real.exp_add]; congr 1; ring
        have hr : (Real.exp 1 * (2 * (Real.exp (4 * J) *
            (2 * Real.exp 150 * Real.sqrt W) ^ J))) / W ^ J =
            2 * Real.exp 1 * Real.exp (4 * J) *
              ((2 * Real.exp 150) / Real.sqrt W) ^ J := by
          calc
            _ = (2 * Real.exp 1 * Real.exp (4 * J)) *
                ((2 * Real.exp 150 * Real.sqrt W) ^ J / W ^ J) := by ring
            _ = _ := by rw [← div_pow, hratio]
        rw [hr, he, Real.exp_neg]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hspec (by positivity)
  have herror : 6 * B * Real.exp (-L) ≤ 606 * Real.exp (-(J : ℝ)) := by
    calc
      _ ≤ 6 * (101 * L / Real.exp (-(J : ℝ))) * Real.exp (-L) := by gcongr
      _ = 606 * (L / Real.exp (-(J : ℝ)) * Real.exp (-L)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left herr (by norm_num)
  nlinarith

theorem ModFiveThetaInput.eventually_strided_retained_weighted_saving
    (hprime : ModFiveThetaInput) (hBr : BravermanDepth22Input) :
    ∃ (A : ℕ) (W : ℝ), 1000 ≤ A ∧ ∃ hW : 10 ≤ W,
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 1 ≤ L) (s : ℕ) (X : ℝ),
        0 < X → ((2 ^ s : ℕ) : ℝ) ≤ X * Real.exp (-105 * L) →
        let E : Finset ℕ := {2}
        let J := primeSupplyCount W L
        let η := Real.exp (-(J : ℝ))
        let bins := paddingBinIndices L η
        ∀ eligible : ℤ → ℕ → ℕ → Prop,
          (∀ j ∈ bins, ∀ d q, eligible j d q → PaddingPairEligible L η d q) →
        ∀ (N : ℤ → ℕ) (v : ℤ → ℂ),
          (∀ j ∈ bins, Real.exp (L ^ A / 2) ≤ (N j : ℝ)) →
          (∀ j ∈ bins, X / 2 ≤ (N j : ℝ)) →
          (∀ j ∈ bins, ‖v j‖ ≤ 1) →
        let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
        ‖∑ j ∈ bins, v j * canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL
          (by linarith) (dyadicExcluded_dvd s) (N j)‖ /
            totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η ≤
          (1212 * Real.exp 1 + 606) * Real.exp (-(J : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := hprime.eventually_strided_retained_bin_uniform hBr
  obtain ⟨W, hW, hchoice⟩ := exists_fixed_spectral_parameter (2 * Real.exp 150) (by positivity)
  refine ⟨A, W, hA, hW, ?_⟩
  have hWone : 1 ≤ W := by linarith
  let E : Finset ℕ := {2}
  filter_upwards [hb W hWone, hprime.eventually_canonical_retained_mass E W hWone,
    eventually_bin_error_saving W hWone, eventually_ge_atTop (1 : ℝ)]
    with L hb hm herr hL0
  intro hL s X hX hhX
  dsimp only
  intro eligible he N v hN hNX hv
  let J := primeSupplyCount W L
  let η := Real.exp (-(J : ℝ))
  let bins := paddingBinIndices L η
  let P := centeredPrimeBands E (L ^ (199 / 200 : ℝ)) W J
  let S := paddingTiltNormalizer (paddingPrimeSupply E L)
  let V := ∏ j, primeHarmonicMass (P j)
  let R := Real.exp 1 * (2 * (Real.exp (4 * J) * (2 * Real.exp 150 * Real.sqrt W) ^ J))
  have hη : 0 < η := Real.exp_pos _
  have hηone : η ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg J))
  have hmass := hm hL η hη
  have hbound (j : ℤ) (hj : j ∈ bins) :
      ‖v j * canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL hWone
        (dyadicExcluded_dvd s) (N j)‖ ≤
        3 * ((1 : ℕ) : ℝ) ^ 2 * S * R / L + 3 * Real.exp (-L) := by
    rw [norm_mul]
    have h1 : ‖v j‖ * ‖canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL hWone
        (dyadicExcluded_dvd s) (N j)‖ ≤
        1 * ‖canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL hWone
          (dyadicExcluded_dvd s) (N j)‖ :=
      mul_le_mul_of_nonneg_right (hv j hj) (norm_nonneg _)
    rw [one_mul] at h1
    apply h1.trans
    have hb' := hb s hL η hη hηone (eligible j) (he j hj) X (N j) hX hhX (hN j hj) (hNX j hj)
    simpa only [Nat.cast_one, one_pow, mul_one] using hb'
  have hsum := retained_bin_sum_mass_lower bins
    (fun j => v j * canonicalRetainedPrefix (2 ^ s) 1 0 E W L (eligible j) hL hWone
      (dyadicExcluded_dvd s) (N j))
    S V (totalPaddingBinMass (primeTupleDivisors P) (paddingPrimeSupply E L) L η)
    L 1 R (Real.exp (-L)) W J (paddingTiltNormalizer_one_le _) hWone hmass.1
    (by linarith) hmass.2 (by positivity) (Real.exp_pos _).le hbound
  apply hsum.trans
  simpa only [Nat.cast_one] using strided_retained_spectral_scale L W J bins.card (by linarith)
    (by linarith) (Nat.cast_nonneg _) (paddingBinIndices_card_linear L η hL hη hηone)
    hchoice herr

end TwoPointCorrelations
end DyadicChowlaOai007
